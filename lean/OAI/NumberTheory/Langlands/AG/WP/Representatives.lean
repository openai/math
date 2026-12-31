module

public import OAI.NumberTheory.Langlands.AG.WPCone
public import OAI.NumberTheory.Langlands.AG.QC.Line.Frame
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Cone representatives compatible with a frame
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.WP

variable {k : Type} [CommRing k] {X : Space k}
    {I : Type} [Finite I] {w : Weights I} {E : I → QC X}
    {A B : CommAlgCat.{0} k} {p : space w E A}

def Lifts (e : (line w E).Frame p) (z : Vec E p.val.base) : Prop :=
  ∀ a, z.eval w a = e.coeff ((q w E).app p a)

variable {e : (line w E).Frame p} {z : Vec E p.val.base}

lemma Lifts.regular (h : Lifts e z) : z.Regular w := by
  intro b
  obtain ⟨v,rfl⟩ := e.coeffL.surjective b
  obtain ⟨a,rfl⟩ := p.val.pt.kernel.mkQ_surjective v
  exact ⟨a,h a⟩

lemma Lifts.rep (h : Lifts e z) : Rep w p.val z := by
  refine ⟨h.regular,?_⟩
  ext a
  rw [LinearMap.mem_ker,h a]
  exact (map_eq_zero_iff e.coeffL e.coeffL.injective).trans (Submodule.Quotient.mk_eq_zero _)

lemma Lifts.pt (h : Lifts e z) : z.pt h.regular = p := z.pt_of_rep p h.rep

lemma Lifts.boundary (h : Lifts e z) :
    e.coeff ((boundary w E).eval p) = z.u ^ w.D := by
  change e.coeff ((q w E).app p ((U w E).app _ (1 : A))) = _
  erw [← h]
  exact (z.eval_U w 1).trans (mul_one _)

lemma Lifts.edge (h : Lifts e z) (i a) :
    e.coeff ((WP.edge w E i).app p a) =
      WordTensor.eval z.v (w.power i).val a :=
  (h ((mono w i).app _ a)).symm.trans (eval_mono ..)

lemma Lifts.edge_power (h : Lifts e z) (i) (a : (E i).obj p.val.base) :
    e.coeff ((WP.edge w E i).app p (WordTensor.power i a (w.mult i))) =
      z.v i a ^ w.mult i :=
  (h ((mono w i).app _ _)).symm.trans (z.eval_power w i a)


lemma descend (e : (line w E).Frame p)
    (φ : A ⟶ B) (hinj : Function.Injective φ)
    (hroot : ∀ (n : ℕ), 0 < n → ∀ (x : B) (a : A), x ^ n = φ a → ∃ b, φ b = x)
    (h : ∃ z, Lifts (e.map φ rfl) z) :
    ∃ z, Lifts e z := by
  obtain ⟨z,hz⟩ := h
  let y := (space w E).map φ p
  obtain ⟨u,hu⟩ := hroot w.D w.posD z.u (e.coeff ((boundary w E).eval p)) (by
    rw [← e.coeff_map φ (y := y) rfl, QC.Sec.naturality]
    exact hz.boundary.symm)
  let m (i) := (E i).mapL φ (x := p.val.base) (y := ((space w E).map φ p).val.base) rfl
  have hv (i : I) (a) :
      ∃ v, φ v = z.v i (m i a) := by
    let t := WordTensor.power (M := fun i => (E i).obj p.val.base) i a (w.mult i)
    apply hroot _ (w.mult_pos i) _ (e.coeff ((edge w E i).app p t))
    erw [← e.coeff_map φ (y := y) rfl, ← QC.Hom.naturality]
    have et := WordTensor.map_power m i a (w.mult i)
    exact (hz.edge_power i (m i a)).symm.trans
      (congrArg (fun b => (e.map φ (y := y) rfl).coeff ((edge w E i).app y b))
        et.symm)
  choose v hv using hv
  let z' : Vec E p.val.base := ⟨u,fun i => {
    toFun := v i
    map_add' := fun a b => hinj (by rw [map_add, hv,hv,hv,map_add,map_add])
    map_smul' := fun s a => hinj (by
      rw [smul_eq_mul, map_mul,hv,hv,map_smulₛₗ,map_smul]
      rfl)
  }⟩
  have hz' : z'.map φ rfl = z :=
    (Vec.map_eq_iff ..).mpr ⟨hu.symm,fun i a => (hv i a).symm⟩
  refine ⟨z',fun a => hinj ?_⟩
  erw [← e.coeff_map φ (y := y) rfl, ← QC.Hom.naturality,
    ← Vec.eval_map w φ rfl, hz']
  exact hz _

variable {K : Type} [Field K] [IsAlgClosed K]

open Polynomial in
lemma root {S : Type} [CommRing S] [IsDomain S] (φ : K →+* S)
    (n : ℕ) (hn : 0 < n) (x : S) (a : K) (h : x ^ n = φ a) :
    ∃ b, φ b = x := by
  let f : K[X] := Polynomial.X ^ n - C a
  have nz := ((monic_X_pow_sub_C a hn.ne').map φ).ne_zero
  have hx : x ∈ (f.map φ).roots := by
    rw [mem_roots nz]
    simp [IsRoot, h]
  rw [(IsAlgClosed.splits f).roots_map] at hx
  obtain ⟨b,-,hb⟩ := Multiset.mem_map.mp hx
  exact ⟨b,hb⟩

variable [Algebra k K]

lemma lift_of_pt {p : space w E (CommAlgCat.of k K)}
    {x} (z : Vec E x) (hz : z.Regular w) (hp : z.pt hz = p)
    (e : (line w E).Frame p) :
    ∃ z, Lifts e z := by
  subst p
  let e' := z.frame hz
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (k := K)
    ((e'.ratio e)⁻¹).val w.posD
  refine ⟨z.scale w s,fun a => ?_⟩
  erw [Vec.eval_scale,hs]
  exact (congrArg (fun f => QC.Line.Frame.coeff f ((q w E).app _ a))
    (e'.scale_ratio e))


lemma lift_field {p : space w E (CommAlgCat.of k K)} (e : (line w E).Frame p) :
    ∃ z, Lifts e z := by
  have : IsLocalRing (CommAlgCat.of k K) := inferInstanceAs (IsLocalRing K)
  have hp := p.property _ (𝟙 _)
  rw [Space.map_id] at hp
  obtain ⟨B, φ, hφ, z, hz⟩ := hp
  have he := Vec.pt_of_rep ((space w E).map φ p) z hz
  have : Nontrivial B := hφ.nontrivial
  obtain ⟨m,hm⟩ := Ideal.exists_maximal B
  let S := AlgebraicClosure m.ResidueField
  let ρ : B →+* S := (algebraMap m.ResidueField S).comp (algebraMap B _)
  let := (ρ.comp (algebraMap k B)).toAlgebra
  let ψ : B ⟶ CommAlgCat.of k S := CommAlgCat.ofHom (show B →ₐ[k] S from
    { ρ with commutes' := fun _ => rfl })
  let f : K →+* S := (φ ≫ ψ).hom
  apply descend _ (φ ≫ ψ) f.injective (root f)
  refine lift_of_pt (z.map ψ rfl) (hz.1.map _ _) ?_ _
  rw [Space.map_comp]
  exact (Vec.map_pt ψ rfl hz.1).symm.trans (congrArg ((space w E).map ψ) he)

lemma exists_pt (p : space w E (CommAlgCat.of k K)) :
    ∃ (z : Vec E p.val.base) (hz : z.Regular w), z.pt hz = p := by
  have : IsLocalRing (CommAlgCat.of k K) := inferInstanceAs (IsLocalRing K)
  obtain ⟨e⟩ := QC.Line.Frame.nonempty (line w E) p
  obtain ⟨z,h⟩ := lift_field e
  exact ⟨z,_,h.pt⟩

lemma lift_domain (K : Type) [Field K] [IsAlgClosed K]
    [IsDomain A] [IsIntegrallyClosed A] [Algebra A K] [IsFractionRing A K]
    (e : (line w E).Frame p) :
    ∃ z, Lifts e z := by
  let := ((algebraMap A K).comp (algebraMap k A)).toAlgebra
  let φ : A ⟶ CommAlgCat.of k K := CommAlgCat.ofHom (show A →ₐ[k] K from
    { algebraMap A K with commutes' := fun _ => rfl })
  refine descend _ φ (IsFractionRing.injective A K) ?_ (lift_field _)
  intro n hn x a h
  exact IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := A) (K := K) hn (IsIntegrallyClosed.isIntegral_iff.mpr ⟨a,h.symm⟩)

end OAI.NumberTheory.Langlands.AG.WP

