module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Duo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Series.BJetUnit

/-!
# Top coefficient lemma for formal restoration

Positive-degree coefficients of Einstein density depend affinely on the
metric coefficient of the same degree, with linear part the linearized
density at degree zero. This is used repeatedly in the ADS bchirp construction
to solve, or to analyze the dependence on parameters.
See `EE.density_top`.

Over the subring of pairs of series agreeing below degree n, difference
at degree n is a derivation into scalars (module action by the common
constant coefficient). Thus we can compute using dual numbers, via
`EE.topRel`; the relation also tracks agreement below n.

This file works purely algebraically on arbitrary metric jets, with
ordinary formal series. Matrix, determinant and square-root results are
also here.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
noncomputable section

variable {σ R : Type} {n : MI σ}

namespace Series

/-- Agreement of two series below degree n, with specified common constant
term and difference in degree n. The difference is first minus second. -/
structure Change [Sub R] (n : MI σ) (f g : Series σ R) (a δ : R) : Prop where
  agree : Agree {m | m < n} f g
  head : f 0 = a
  diff : f n - g n = δ

namespace Change

variable [Ring R] {f g f' g' : Series σ R} {a a' δ δ' : R}

theorem of_agree (h : Agree {m | m < n} f g) :
    Change n f g (f 0) (f n - g n) :=
  ⟨h, rfl, rfl⟩

theorem refl (f : Series σ R) : Change n f f (f 0) 0 :=
  ⟨.refl f, rfl, sub_self _⟩

theorem head' (h : Change n f g a δ) (hn : n ≠ 0) : g 0 = a :=
  (h.agree (MI.down_lt hn).zero).symm.trans h.head

theorem zero : Change n (0 : Series σ R) 0 0 0 := refl 0

theorem add (h : Change n f g a δ) (h' : Change n f' g' a' δ') :
    Change n (f + f') (g + g') (a + a') (δ + δ') := by
  refine ⟨h.agree.add h'.agree, congrArg₂ _ h.head h'.head, ?_⟩
  rw [add_apply, add_apply, ← h.diff, ← h'.diff, sub_add_sub_comm]

theorem neg (h : Change n f g a δ) : Change n (-f) (-g) (-a) (-δ) := by
  refine ⟨h.agree.neg, congrArg _ h.head, ?_⟩
  rw [neg_apply, neg_apply, ← h.diff, neg_sub']

variable [Finite σ]

theorem C (a : R) : Change n (C a) (C a) a 0 := ⟨.refl _, C_zero _, sub_self _⟩

theorem one : Change n (1 : Series σ R) 1 1 0 := C 1

private theorem mul_left (h : Agree {m | m < n} f g) (z : Series σ R) :
    (f * z) n - (g * z) n = (f n - g n) * z 0 := by
  rw [← sub_apply, ← sub_mul, mul_apply, MI.split_sum_eq,
    Finset.sum_eq_single_of_mem n (MI.mem_box.mpr le_rfl)]
  · rw [sub_apply, tsub_self]
  · intro m hm hmn
    rw [sub_apply, h (lt_of_le_of_ne (MI.mem_box.mp hm) hmn), sub_self, zero_mul]

private theorem mul_right (h : Agree {m | m < n} f g) (z : Series σ R) :
    (z * f) n - (z * g) n = z 0 * (f n - g n) := by
  rw [← sub_apply, ← mul_sub, mul_apply, MI.split_swap, MI.split_sum_eq,
    Finset.sum_eq_single_of_mem n (MI.mem_box.mpr le_rfl)]
  · dsimp only [Prod.swap]
    rw [sub_apply, tsub_self]
  · intro m hm hmn; dsimp only [Prod.swap]
    rw [sub_apply, h (lt_of_le_of_ne (MI.mem_box.mp hm) hmn), sub_self, mul_zero]

theorem mul (hn : n ≠ 0) (h : Change n f g a δ) (h' : Change n f' g' a' δ') :
    Change n (f * f') (g * g') (a * a') (a * δ' + δ * a') := by
  refine ⟨h.agree.mul (MI.down_lt hn) h'.agree, ?_, ?_⟩
  · rw [mul_apply_zero, h.head, h'.head]
  · rw [← sub_add_sub_cancel ((f * f') n) ((f * g') n), mul_right h'.agree,
      mul_left h.agree, h.head, h'.head' hn, h.diff, h'.diff]

/-- Top coefficient of inverse. -/
theorem inverse (hn : n ≠ 0) (h : Change n f g a δ) {u v : Series σ R} {b : R}
    (huf : u * f = 1) (hgv : g * v = 1) (hu : u 0 = b) :
    Change n u v b (-(b * δ * b)) := by
  have e := Agree.mul (MI.down_lt hn) (.refl u)
    (h.agree.mul (MI.down_lt hn) (.refl v))
  rw [hgv, mul_one, ← mul_assoc, huf, one_mul] at e
  refine ⟨e.symm, hu, ?_⟩
  have id : v - u = u * (f - g) * v := by
    rw [mul_sub, sub_mul, huf, one_mul, mul_assoc, hgv, mul_one]
  rw [← neg_inj, neg_sub, neg_neg, ← sub_apply, id, mul_sub, sub_mul, sub_apply,
    mul_left (Agree.mul (MI.down_lt hn) (.refl u) h.agree),
    mul_right h.agree, h.diff, e (MI.down_lt hn).zero, hu]

end Change

theorem change_mat_iff {ι : Type} [Sub R] {g g' : Matrix ι ι (Series σ R)} {a δ : Matrix ι ι R} :
    Change n (mat g) (mat g') a δ ↔ ∀ i j, Change n (g i j) (g' i j) (a i j) (δ i j) := by
  constructor
  · intro h i j
    exact ⟨fun _ hm => Matrix.ext_iff.mpr (h.agree hm) i j,
      Matrix.ext_iff.mpr h.head i j, Matrix.ext_iff.mpr h.diff i j⟩
  · intro h
    exact ⟨fun _ hm => Matrix.ext fun i j => (h i j).agree hm,
      Matrix.ext fun i j => (h i j).head, Matrix.ext fun i j => (h i j).diff⟩

end Series

variable [Finite σ] {ι : Type} [Fintype ι] [DecidableEq ι] [CommRing R]

open EE

namespace Series

theorem unit_mat_iff (g : Matrix ι ι (Series σ R)) :
    IsUnit g.det ↔ IsUnit (mat g 0).det := by
  rw [isUnit_iff, det_zero]
  rfl

/-- Top coefficient of inverse matrix. -/
theorem Change.inv_mat (hn : n ≠ 0) {g g' : Matrix ι ι (Series σ R)} {a δ : Matrix ι ι R}
    (h : Change n (mat g) (mat g') a δ) (ha : IsUnit a.det) :
    Change n (mat g⁻¹) (mat (g')⁻¹) a⁻¹ (linInv a⁻¹ δ) := by
  have hu : IsUnit g.det := by rwa [unit_mat_iff, h.head]
  refine h.inverse hn ?_ ?_ ?_
  · rw [← mat_mul, Matrix.nonsing_inv_mul _ hu, mat_one]
  · rw [← mat_mul, Matrix.mul_nonsing_inv, mat_one]
    rwa [unit_mat_iff, h.head' hn]
  · rw [← h.head]; exact (inv_map Series.head hu).symm

end Series

open Series
open scoped DualNumber

variable [Algebra ℚ R]

/-- Relation for computing top differences using dual numbers. -/
def EE.topRel (hn : n ≠ 0) : Rel R[ε] (Bool → Series σ R) where
  r _ a f := Change n (f true) (f false) a.fst a.snd
  mono h _ := h
  zero := .zero
  one := .one
  half := Change.C half
  add := Change.add
  neg := Change.neg
  mul := Change.mul hn

private def pairBool {X : Type} (a b : X) : Bool → X
  | true => a
  | false => b

namespace Series.Change

variable {g g' : Matrix ι ι (Series σ R)} {a δ : Matrix ι ι R}

theorem det (hn : n ≠ 0) (h : Change n (mat g) (mat g') a δ) :
    Change n g.det g'.det (duoM a δ).det.fst (duoM a δ).det.snd :=
  (topRel hn).det_pi (p := 0) (g := duoM a δ) (g' := pairBool g g')
    (change_mat_iff.mp h)

theorem det_rule (hn : n ≠ 0) (h : Change n (mat g) (mat g') a δ) (ha : IsUnit a.det) :
    Change n g.det g'.det a.det (a.det * (a⁻¹ * δ).trace) := by
  have hc := h.det hn
  rw [det_duoM ha] at hc
  exact hc

/-- Top coefficient of volume factor. -/
theorem volume (hn : n ≠ 0) (h : Change n (mat g) (mat g') a δ) (ha : IsMetric a)
    {μ μ' c : Series σ R}
    (he : μ * μ = c * g.det) (he' : μ' * μ' = c * g'.det)
    (hu : IsUnit (μ 0)) (h0 : μ 0 = μ' 0) :
    Change n μ μ' (μ 0) (linVol (μ 0) a⁻¹ δ) := by
  have hc := Change.mul hn (.refl c) (h.det hn)
  rw [← he, ← he'] at hc
  have hu' : IsUnit (μ 0 + μ' 0) := by
    rw [← h0, ← two_mul]; exact isUnit_two.mul hu
  have k := of_agree (Agree.of_square (MI.down_lt hn) hc.agree hu')
  have k2 := k.mul hn k
  refine ⟨k.agree, rfl, eq_linVol_of_duo_sq (c := c 0) ha hu ?_⟩
  rw [pow_two]
  ext
  · exact k2.head.symm.trans hc.head
  · exact k2.diff.symm.trans hc.diff

end Series.Change

variable {g g' : Matrix ι ι (Series σ R)} {dg dg' : ι → Matrix ι ι (Series σ R)}
  {ddg ddg' : ι → ι → Matrix ι ι (Series σ R)} {μ μ' c : Series σ R}

/-- Top coefficient lemma in terms of the Change relation. -/
theorem Series.Change.density (hn : n ≠ 0) {a δ : Matrix ι ι R}
    {da dδ : ι → Matrix ι ι R} {dda ddδ : ι → ι → Matrix ι ι R}
    (h : Change n (mat g) (mat g') a δ) (ha : IsMetric a)
    (hd : ∀ i, Change n (mat (dg i)) (mat (dg' i)) (da i) (dδ i))
    (hdd : ∀ i j, Change n (mat (ddg i j)) (mat (ddg' i j)) (dda i j) (ddδ i j))
    (he : μ * μ = c * g.det) (he' : μ' * μ' = c * g'.det)
    (hu : IsUnit (μ 0)) (h0 : μ 0 = μ' 0)
    (Λ : Series σ R) :
    Change n (mat (density Λ μ g g⁻¹ dg ddg)) (mat (density Λ μ' g' g'⁻¹ dg' ddg'))
      (density (Λ 0) (μ 0) a a⁻¹ da dda) (linDensity (Λ 0) (μ 0) a a⁻¹ da dda δ dδ ddδ) := by
  have hμ := h.volume hn ha he he' hu h0
  have hi := h.inv_mat hn ha.isUnit_det
  apply change_mat_iff.mpr
  intro i j
  have hp := (topRel hn).density_pi (p := 0) (Λ := duo (Λ 0) 0) (Λ' := fun _ => Λ)
    (μ := duo (μ 0) (linVol (μ 0) a⁻¹ δ)) (μ' := pairBool μ μ')
    (g := duoM a δ) (g' := pairBool g g')
    (u := duoM a⁻¹ (linInv a⁻¹ δ)) (u' := pairBool g⁻¹ g'⁻¹)
    (dg := fun k => duoM (da k) (dδ k)) (dg' := pairBool dg dg')
    (ddg := fun k l => duoM (dda k l) (ddδ k l)) (ddg' := pairBool ddg ddg')
    (Change.refl Λ) hμ (change_mat_iff.mp h) (change_mat_iff.mp hi)
    (fun k => change_mat_iff.mp (hd k)) (fun k l => change_mat_iff.mp (hdd k l))
  rw [density_duo] at hp
  exact hp i j

/-- **Top coefficient lemma**. For jets agreeing in degrees strictly below n,
the density difference in degree n is given by linearized density at the
common base jet. No equations for the jets are needed (other than inverse
and volume conventions, symmetry in degree zero of the metric). -/
theorem EE.density_top (hn : n ≠ 0)
    (h : Agree {m | m < n} (mat g) (mat g')) (ha : IsMetric (mat g 0))
    (hd : ∀ i, Agree {m | m < n} (mat (dg i)) (mat (dg' i)))
    (hdd : ∀ i j, Agree {m | m < n} (mat (ddg i j)) (mat (ddg' i j)))
    (he : μ * μ = c * g.det) (he' : μ' * μ' = c * g'.det)
    (hu : IsUnit (μ 0)) (h0 : μ 0 = μ' 0) (Λ : Series σ R) :
    mat (density Λ μ g g⁻¹ dg ddg) n - mat (density Λ μ' g' g'⁻¹ dg' ddg') n =
      linDensity (Λ 0) (μ 0) (mat g 0) (mat g 0)⁻¹
        (fun i => mat (dg i) 0) (fun i j => mat (ddg i j) 0)
        (mat g n - mat g' n)
        (fun i => mat (dg i) n - mat (dg' i) n)
        (fun i j => mat (ddg i j) n - mat (ddg' i j) n) :=
  ((Change.of_agree h).density hn ha (fun i => .of_agree (hd i)) (fun i j => .of_agree (hdd i j))
    he he' hu h0 Λ).diff

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
