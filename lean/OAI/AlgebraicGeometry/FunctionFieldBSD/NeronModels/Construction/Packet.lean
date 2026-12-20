module
public import OAI.NumberTheory.Transcendence.Geo.Proj.VectorLine
import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.SplitBundle
import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.ProjEncode

/-!
Projective encoding in packets. Given coordinates for a projective embedding
after a field extension, coming from an original line bundle, expand them
in a basis of a fixed finite-dimensional space. This gives projective
embeddings downstairs with explicit recovery, and change-of-basis formula.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Neron

open PSpace Module

variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable {A A' : Scheme.{0}} {π : A ⟶ Sp K} {π' : A' ⟶ Sp F} {b : A' ⟶ A}
variable {σ : Type} {g : A' ⟶ PSpace σ}

namespace Packet

variable {W : Submodule K F} {n : ℕ}

def coeff (π : A ⟶ Sp K) {T : Type} [Fintype T]
    (a : T → W) (m : T → A.Raw)
    (u : Basis (Fin n) K W) (c : K) (i : Fin n) : A.Raw :=
  ∑ t, π.spCoord (c * u.repr (a t) i) * m t

variable {T : Type} [Fintype T] (a : T → W) (m : T → A.Raw)

lemma coeff_relation (π : A ⟶ Sp K) (u u' : Basis (Fin n) K W)
    (c c' : K) (h : c ≠ 0) (k : Fin n) :
    coeff π a m u' c' k = ∑ l,
      π.spCoord (c' / c * u'.repr (u l) k) * coeff π a m u c l := by
  unfold coeff
  simp only [Finset.mul_sum, ← mul_assoc, ← map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.sum_mul, ← map_sum]
  have q := congrArg (u'.coord k) (u.sum_repr (a t))
  rw [map_sum] at q
  congr 2
  change c' * u'.coord k _ = _
  rw [← q, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, Basis.coord_apply, smul_eq_mul]
  field_simp

lemma coeff_eval (sq : IsPullback b π' π (Sp.map (algebraMap K F)))
    (u : Basis (Fin n) K W) (c : K) :
    π'.spCoord (algebraMap K F c) * ∑ t, π'.spCoord (a t) * b.rawMap (m t) =
    ∑ l, π'.spCoord (u l) * b.rawMap (coeff π a m u c l) := by
  simp only [coeff, map_sum, map_mul, ← Scheme.Hom.comp_spCoord, sq.w,
    Scheme.Hom.spCoord_comp_map]
  simp only [Finset.mul_sum, ← mul_assoc, ← map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.sum_mul, ← map_sum]
  have q := congrArg W.subtype (u.sum_repr (a t))
  rw [map_sum] at q
  congr 2
  change _ * W.subtype (a t) = _
  rw [← q,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, Submodule.coe_subtype, Algebra.smul_def]
  rw [map_mul]; ring

lemma coeff_reg (π : A ⟶ Sp K) (u : Basis (Fin n) K W) (c : K) (i : Fin n)
    {L : A.Line} (r : ∀ t, L.Reg (m t)) : L.Reg (coeff π a m u c i) := by
  refine LineBundle.reg_sum fun t _ => ?_
  rw [← one_mul L]
  exact LineBundle.Reg.mul (fun x => (π.regAt_spCoord _ x).line) (r t)

end Packet

open Packet

theorem packets [Finite σ] [CompactSpace A] [QuasiSeparatedSpace A]
    (sq : IsPullback b π' π (Sp.map (algebraMap K F))) [Mono (prod.lift π' g)]
    {L : A.Line} (h : (g.lineMap (O1 σ)).Isomorphic (b.lineMap L)) :
    ∃ W : Submodule K F, Module.Finite K W ∧
      ∀ {n : ℕ} {I : Type} [Nonempty I] (u : I → Basis (Fin n) K W) (c : I → K),
      (∀ i, c i ≠ 0) →
      ∃ e : A ⟶ PSpace (I × σ × Fin n), Mono (prod.lift π e) ∧
        (∀ (i j : I) (s : σ) (k : Fin n) {R : Type} [CommRing R] [IsLocalRing R]
          (x : A.pt R) {T}, Rep (e.pt x) T →
          T (j,s,k) = ∑ l, (π.pt x).toRingHom
            (c j / c i * (u j).repr (u i l) k) * T (i,s,l)) ∧
        (∀ (i : I) {R : Type} [CommRing R] [IsLocalRing R]
          (y : A'.pt R) {T}, Rep (e.pt (b.pt y)) T →
          Rep (g.pt y) (fun s => ∑ l, (π'.pt y).toRingHom (u i l) * T (i,s,l))) := by
  obtain ⟨T,ft,m,a,r,f⟩ := expansion sq h
  let W := Submodule.span K (Set.range (Sigma.uncurry a))
  refine ⟨W,?_,?_⟩
  · exact Module.Finite.span_of_finite K (Set.finite_range _)
  let α (s : σ) (t : T s) : W := ⟨a s t, Submodule.subset_span ⟨⟨s,t⟩,rfl⟩⟩
  rintro n I ⟨i₀⟩ u c z
  let v (p : I × σ × Fin n) := coeff π (α p.2.1) (m p.2.1) (u p.1) (c p.1) p.2.2
  have d (i) : Decode b π' g v (fun s l => (i,s,l)) (fun l => u i l) :=
    f.scale_of ((((z i).isUnit.map (algebraMap K F)).map π'.spCoord).unit)
      (fun s => coeff_eval (α s) (m s) sq _ _)
  have reg : ∀ p, L.Reg (v p) := fun _ => coeff_reg _ _ _ _ _ _ (r _)
  obtain ⟨e,p⟩ := (d i₀).exists_hom reg sq
  refine ⟨e,(d i₀).mono sq p,?_,fun i _ _ _ y => (d i).eval p y⟩
  intro i j s k R _ _ x t ht
  exact eval_relation p (coeff_relation (α s) (m s) π _ _ _ _ (z i) k) ht

end OAI.AlgebraicGeometry.FunctionFieldBSD.Neron
