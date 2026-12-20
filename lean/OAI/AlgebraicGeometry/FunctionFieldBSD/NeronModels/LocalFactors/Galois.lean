module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Tate
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Motive
import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Division
import OAI.NumberTheory.Transcendence.Geo.Point.Residue
import OAI.NumberTheory.Transcendence.MixedTate.AV.FieldDescent
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Galois descent of rational Tate vectors over possibly imperfect fields

Prime-to-characteristic torsion points descend from the algebraic to
the separable closure, by étaleness (via FFPoly.bij_torMap). Then
Galois descent works. Rationalizing does not pose problems as Tate
modules are torsion free.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.LocalPoly

variable {K Ω F : Type} [Field K] [Field F] [Field Ω] [Algebra F Ω]
  {A : AGp (Sp K)} {s : (Sp K).pt F} {t : (Sp K).pt Ω}
  (e : s.map (algebraMap F Ω) = t)

include e in
lemma stable (σ : Ω ≃ₐ[F] Ω) : t.map σ = t := by
  rw [← e, Scheme.pt.map_map]
  exact congrArg _ (RingHom.ext σ.commutes)

variable [IsAlgClosed Ω] [IsAlgClosure F Ω]

omit [IsAlgClosed Ω] in
private lemma sep_fixed (x : Ω) (hx : x ∈ separableClosure F Ω)
    (h : ∀ σ : Ω ≃ₐ[F] Ω, σ x = x) : x ∈ Set.range (algebraMap F Ω) := by
  let y : separableClosure F Ω := ⟨x, hx⟩
  obtain ⟨z, hz⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) y).mpr fun σ =>
    (algebraMap (separableClosure F Ω) Ω).injective (by
      rw [← σ.liftNormal_commutes]; exact h _)
  exact ⟨z, congrArg Subtype.val hz⟩

include e in
omit [IsAlgClosure F Ω] in
private lemma eval_sep (a : A.Good) {n : ℕ} (hn : (n : K) ≠ 0)
    (x : A.pt t) (hx : n • x = 0) (f : A.alg.X.Raw) :
    x.val.eval f ∈ separableClosure F Ω := by
  let L := ↥(separableClosure F Ω)
  have : IsSepClosed L := IsSepClosure.sep_closed F
  have u : (s.map (algebraMap F L)).map (algebraMap L Ω) = t := by
    rw [Scheme.pt.map_map]
    exact e
  obtain ⟨y, hy⟩ := (FFPoly.bij_torMap a _ u hn).surjective ⟨x, hx⟩
  have hy' : A.map _ u y.1 = x := congrArg Subtype.val hy
  rw [← hy', AGp.val_map, Scheme.pt.eval_map]
  exact (y.val.val.eval f).property

lemma desc_torsion (a : A.Good) {n : ℕ} (hn : (n : K) ≠ 0)
    (x : A.pt t) (hx : n • x = 0)
    (h : ∀ σ : Ω ≃ₐ[F] Ω, A.map _ (stable e σ) x = x) :
    ∃ y, A.map _ e y = x := by
  have im : Set.range x.val.eval ⊆ Set.range (algebraMap F Ω) := by
    rintro _ ⟨f, rfl⟩
    apply sep_fixed _ (eval_sep e a hn x hx f)
    intro σ
    change (σ : Ω →+* Ω) _ = _
    rw [← Scheme.pt.eval_map, ← AGp.val_map _ (stable e σ), h]
  obtain ⟨y, hy⟩ := (Scheme.pt.exists_map_field_iff ..).mpr im
  have base : A.alg.π.pt y = s := Scheme.pt.map_field_injective (algebraMap F Ω) (by
    beta_reduce
    rw [← Scheme.pt.pt_map, hy, x.property, e])
  exact ⟨A.mkPt y base, AGp.pt.ext hy⟩

variable {ℓ : ℕ} [Fact ℓ.Prime]

private lemma desc_invariant {M N I : Type*} [AddCommGroup M] [AddCommGroup N]
    (f : M →+ N) (hf : Function.Injective f) (g : I → N →+ N)
    (d : ∀ n : ℕ, ∀ x : N, ℓ^n • x = 0 → (∀ i, g i x = x) → ∃ y, f y = x)
    (z : Tate.V N ℓ) (h : ∀ i, Tate.map ℓ (g i) z = z) :
    ∃ w, Tate.map ℓ f w = z := by
  obtain ⟨q,x,rfl⟩ := Deep.ATower.exists_smul_toRat _ z
  by_cases hq : q = 0
  · exact ⟨0, by simp [hq]⟩
  have fixed (n) (i) : g i (x n).val = (x n).val := by
    specialize h i
    rw [map_smul, Tate.map_toRat] at h
    have h₂ := Tate.toRat_injective N ℓ (smul_right_injective _ hq h)
    exact congrArg (fun y : Tate.T N ℓ => (y n).val) h₂
  choose y hy using fun n => d n (x n).val (x n).property (fixed n)
  have kill n : ℓ^n • y n = 0 := hf (by rw [map_nsmul,hy,map_zero]; exact (x n).property)
  let t : Tate.T M ℓ := ⟨fun n => ⟨y n, kill n⟩, fun h => Subtype.ext (hf (by
    change f (_ • y _) = f (y _)
    rw [map_nsmul, hy, hy]
    exact congrArg Subtype.val (x.compat h)))⟩
  refine ⟨q • (Tate.tower M ℓ).toRat t, ?_⟩
  have ht : (Tate.towerMap ℓ f).lim t = x := by
    ext1 n
    exact Subtype.ext (hy n)
  rw [map_smul, Tate.map_toRat, ht]

lemma desc_V (a : A.Good) (hℓ : (ℓ : K) ≠ 0)
    (x : Tate.V (A.pt t) ℓ)
    (h : ∀ σ : Ω ≃ₐ[F] Ω, Tate.map ℓ (A.map _ (stable e σ)) x = x) :
    ∃ y, Tate.map ℓ (A.map _ e) y = x :=
  desc_invariant _ (A.map_field_injective ..) _
    (fun n => desc_torsion e a (by rw [Nat.cast_pow]; exact pow_ne_zero n hℓ)) x h

omit [IsAlgClosure F Ω] in
lemma changeClosure [IsAlgClosed F] (a : A.Good) (hℓ : (ℓ : K) ≠ 0) :
    Function.Bijective (Tate.map ℓ (A.map _ e)) :=
  Tate.map_bijective_of_tor ℓ fun n =>
    FFPoly.bij_torMap a _ _ (by rw [Nat.cast_pow]; exact pow_ne_zero n hℓ)

lemma tate_injective {S : Scheme} (G : AGp S)
    {F E : Type} [Field F] [Field E] {s : S.pt F} {t : S.pt E}
    (i : F →+* E) (e : s.map i = t) :
    Function.Injective (Tate.map ℓ (G.map _ e)) :=
  Tate.map_injective _ (G.map_field_injective ..)

end OAI.AlgebraicGeometry.FunctionFieldBSD.LocalPoly
