module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Billow.Keys
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage.Tests
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Uniform equations for a fixed spectral condition
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage

open Module Function Polynomial
open scoped TensorProduct

open Common.Faltings.Billow

variable {n : ℕ}

section

variable {R : Type} [CommRing R]
variable (l : Scale n) (p : R[X]) (m : R)

private lemma eliminates [IsNoetherianRing R] (hp : p.Monic) :
    ∃ s : Finset R, ∀ {K : Type} [Field K] [IsAlgClosed K] (f : R →+* K),
      Sounds l (p.map f) (f m) ↔ ∀ x ∈ s, f x = 0 := by
  let P := MvPolynomial (Key n) R
  let i := algebraMap R P
  let w : Key n → P := MvPolynomial.X
  let c : ℕ → P := fun j => (form w).coeff j - (p.map i).coeff j
  let a : Bar n × Bar n → P := fun q => play w q.1 - play w q.2
  let I := Ideal.span (Set.range c ∪ insert (w none - i m) (a '' l))
  have universal {K : Type} [CommRing K] (g : P →+* K) :
      I ≤ RingHom.ker g ↔
        form (g ∘ w) = p.map (g.comp i) ∧
        (g ∘ w) none = g (i m) ∧ l ⊆ scale (g ∘ w) := by
    rw [Ideal.span_le, Set.union_subset_iff, Set.range_subset_iff,
      Set.insert_subset_iff, Set.image_subset_iff]
    refine and_congr ?_ (and_congr ?_ ?_)
    · rw [form_map, ← Polynomial.map_map, Polynomial.ext_iff]
      simp [c, sub_eq_zero]
    · simp [sub_eq_zero]
    · apply forall_congr'
      rintro ⟨x, y⟩
      simp [a, scale, play_map, sub_eq_zero]
  let S := P ⧸ I
  let q := Ideal.Quotient.mk I
  have uq : I ≤ RingHom.ker q := fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr h
  obtain ⟨h1, h2, _⟩ := (universal q).mp uq
  have int (k) : IsIntegral R (q (w k)) := by
    cases k with
    | none =>
      change q (w none) = algebraMap R S m at h2
      rw [h2]
      exact isIntegral_algebraMap
    | some k =>
      refine ⟨p, hp, ?_⟩
      have hr := form_root (q ∘ w) k
      rw [h1, IsRoot, eval_map] at hr
      exact hr
  have : Algebra.IsIntegral R S := by
    constructor
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction x using MvPolynomial.induction_on with
    | C _ => exact isIntegral_algebraMap
    | add _ _ ih jh => rw [map_add];exact ih.add jh
    | mul_X _ k ih => rw [map_mul];exact ih.mul (int k)
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian (RingHom.ker (algebraMap R S)))
  refine ⟨s, ?_⟩
  intro K _ _ f
  change _ ↔ (s : Set R) ⊆ RingHom.ker f
  rw [←Submodule.span_le, hs]
  constructor
  · rintro ⟨t, ht, hm, hl⟩
    let g := MvPolynomial.eval₂Hom f t
    have gi (x) : g (i x) = f x := MvPolynomial.eval₂Hom_C ..
    have tw : g ∘ w = t := by ext; simp [g, w]
    have ug := (universal g).mpr (by
      rw [tw, gi, show g.comp i = f from RingHom.ext gi]
      exact ⟨ht, hm, hl⟩)
    intro x hx
    rw [RingHom.mem_ker, ←gi]
    exact ug (Ideal.Quotient.eq_zero_iff_mem.mp hx)
  · intro h
    obtain ⟨j, hj⟩ := Common.Faltings.Billow.extend f h
    let g := j.comp q
    have ug : I ≤ RingHom.ker g := by
      intro x hx
      change j (q x) = 0
      rw [show q x = 0 from uq hx, map_zero]
    rw [←hj]
    exact ⟨_, (universal g).mp ug⟩

end

private lemma universal_cost {ι : Type} (P : MvPolynomial ι ℤ) :
    ∃ d, ∀ {F V : Type} [Field F] [AddCommGroup V] [Module F V]
      (x : GLV F V → ι → F), (∀ i, Low 2 (fun g => x g i)) →
        Low d (fun g => MvPolynomial.aeval (x g) P) := by
  induction P using MvPolynomial.induction_on with
  | C _ =>
    refine ⟨0, fun x _ => ?_⟩
    simp only [MvPolynomial.aeval_C]
    exact Low.const _
  | add _ _ ih jh =>
    obtain ⟨d, h⟩ := ih
    obtain ⟨e, h'⟩ := jh
    refine ⟨max d e, fun x hx => ?_⟩
    simp only [map_add]
    exact ((h x hx).mono (le_max_left ..)).add ((h' x hx).mono (le_max_right ..))
  | mul_X _ i ih =>
    obtain ⟨d, h⟩ := ih
    refine ⟨d + 2, fun x hx => ?_⟩
    simp only [map_mul, MvPolynomial.aeval_X]
    exact (h x hx).mul (hx i)

section

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
variable {K : Type} [Field K] [Algebra F K]
variable [FiniteDimensional F V]

variable (K) in
def heard (l : Scale n) (m : GLV F V → F) (g : GLV F V) : Prop :=
  Sounds l (g.toLinearMap.charpoly.map (algebraMap F K)) (algebraMap F K (m g))

end

private def ClosedAt (l : Scale n) (d : ℕ) : Prop :=
  ∀ {F V K : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [Field K] [Algebra F K] [IsAlgClosed K], finrank F V = n →
    ∀ {m : GLV F V → F}, Low 2 m → ∀ {g}, ¬heard K l m g →
      ∃ f, Low d f ∧ f g ≠ 0 ∧ ∀ x, heard K l m x → f x = 0

private theorem closed (l : Scale n) : ∃ d, ClosedAt l d := by
  let ι := Option (Fin n × Fin n)
  let R := MvPolynomial ι ℤ
  let M : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => MvPolynomial.X (some (i, j))
  obtain ⟨s, hs⟩ := eliminates l M.charpoly (MvPolynomial.X none) M.charpoly_monic
  choose d hd using universal_cost (ι := ι)
  refine ⟨s.sup d, ?_⟩
  intro F V K _ _ _ _ _ _ _ hn m hm g h
  let b := finBasisOfFinrankEq F V hn
  let Y (x : GLV F V) := LinearMap.toMatrix b b x.toLinearMap
  let y (x : GLV F V) : ι → F := Option.rec (m x) (fun i => Y x i.1 i.2)
  have eq (x : GLV F V) :
      heard K l m x ↔ ∀ P ∈ s, MvPolynomial.aeval (y x) P = 0 := by
    let r : R →+* F := (MvPolynomial.aeval (y x)).toRingHom
    have mat : M.map r = Y x := Matrix.ext fun i j => MvPolynomial.aeval_X _ _
    have h := hs ((algebraMap F K).comp r)
    rw [←Polynomial.map_map, ←Matrix.charpoly_map, mat] at h
    unfold Y at h
    rw [LinearMap.charpoly_toMatrix, RingHom.comp_apply,
      show r (MvPolynomial.X none) = m x from MvPolynomial.aeval_X _ _] at h
    simp only [RingHom.comp_apply, map_eq_zero] at h
    exact h
  rw [eq] at h
  push Not at h
  obtain ⟨P, hP, hg⟩ := h
  refine ⟨_, (hd P y ?_).mono (Finset.le_sup hP), hg, fun x hx => (eq x).mp hx P hP⟩
  rintro (_|⟨i, j⟩)
  · exact hm
  change Low _ (fun x => LinearMap.toMatrix _ _ _ i j)
  simp only [LinearMap.toMatrix_apply]
  exact (Low.entry (b.coord i) (b j)).mono (by decide)

@[no_expose] def cost (l : Scale n) : ℕ := (closed l).choose

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
variable {K : Type} [Field K] [Algebra F K]
variable [FiniteDimensional F V] [IsAlgClosed K]

theorem separating (hn : finrank F V = n) {l : Scale n} {m : GLV F V → F}
    (hm : Low 2 m) {g} (h : ¬heard K l m g) :
    ∃ f, Low (cost l) f ∧ f g ≠ 0 ∧ ∀ x, heard K l m x → f x = 0 :=
  (closed l).choose_spec hn hm h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage
