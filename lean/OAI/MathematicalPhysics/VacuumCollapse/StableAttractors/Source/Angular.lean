module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Read
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Bracket
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLeibniz
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Angular slices and vanishing orders

For triangularity of the bracket action (see BracketAPI, FrameHigh).
Main tools for the angular calculation: the top term of a product with
one flat factor; vanishing by combined flatness; weighted Euler identity.

`Match.pure`, `Match.angular`: key calculations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Angular

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open Cyl Filter Topology

open scoped EO Est PD

abbrev S := X 2 → ℝ

variable {f g : S} {n m d : ℕ} {w : List (Fin 2)}

/-- Vanishing to order n (degree ≥ n for every surviving term). -/
def Van (n : ℕ) (f : S) :=
  ∀ (w : List (Fin 2)), w.length < n → pds w f 0 = 0

namespace Van

theorem lower (h : Van n f) (hle : m ≤ n) : Van m f :=
  fun w hw => h w (hw.trans_le hle)

theorem base (f : S) : Van 0 f := by intro _ h; omega

theorem value (h : Van n f) (hn : 0 < n) : f 0 = 0 := h [] hn

theorem first (h : f 0 = 0) : Van 1 f := by
  rintro (_ | _) hw
  · exact h
  · simp at hw

theorem pd (h : Van n f) (i : Fin 2) : Van (n-1) (pd i f) := by
  intro w hw
  rw [← pds_snoc]
  exact h _ (by simp; omega)

theorem of_am (d : ℕ) (hd : n ≤ d + 1) (hf : CAt d f 0)
    (h : ∀ a : AM d, a.deg < n → pds a.list f 0 = 0) : Van n f := by
  intro w hw
  have hw' : w.length ≤ d := by omega
  have hp := (AM.perm_counts ⟨w, hw'⟩).symm
  exact (pds_perm hp (hf.lower (Nat.cast_le.mpr hw'))).trans
    (h _ (by rw [← AM.length_list, ← hp.length_eq]; exact hw))

end Van

structure Coeff (w : List (Fin 2)) (f : S) (x : ℝ) : Prop where
  reg : CAt w.length f 0
  eq : pds w f 0 = x

namespace Coeff

variable {x y : ℝ}

theorem of_reg (w : List (Fin 2)) (hf : CAt w.length f 0) :
    Coeff w f (pds w f 0) := ⟨hf, rfl⟩

theorem cong (hf : Coeff w f x) (he : f =ᶠ[𝓝 0] g) :
    Coeff w g x :=
  ⟨hf.reg.congr he.symm, (pds_congr w he.symm).trans hf.eq⟩

theorem add (hf : Coeff w f x) (hg : Coeff w g y) :
    Coeff w (fun θ => f θ + g θ) (x + y) :=
  ⟨hf.reg.add hg.reg, by rw [pds_add w hf.reg hg.reg, hf.eq, hg.eq]⟩

theorem sub (hf : Coeff w f x) (hg : Coeff w g y) :
    Coeff w (fun θ => f θ - g θ) (x - y) :=
  ⟨hf.reg.sub hg.reg, by rw [pds_sub w hf.reg hg.reg, hf.eq, hg.eq]⟩

theorem sum {ι : Type} [Fintype ι] {f : ι → S} {x : ι → ℝ}
    (h : ∀ i, Coeff w (f i) (x i)) :
    Coeff w (fun θ => ∑ i, f i θ) (∑ i, x i) := by
  refine ⟨ContDiffAt.sum (fun i _ => (h i).reg), ?_⟩
  rw [pds_sum _ (fun i _ => (h i).reg)]
  exact Finset.sum_congr rfl (fun i _ => (h i).eq)

theorem scale (hf : Coeff w f x) (a : ℝ) :
    Coeff w (fun θ => a * f θ) (a * x) := by
  rw [← hf.eq]
  exact ⟨contDiffAt_const.mul hf.reg, pds_clm (a • ContinuousLinearMap.id ℝ ℝ) _ hf.reg⟩

theorem mul_van (w : List (Fin 2)) (vf : Van n f) (vg : Van m g) (hw : w.length < n+m)
    (hf : CAt w.length f 0) (hg : CAt w.length g 0) :
    Coeff w (fun θ => f θ * g θ) 0 := by
  refine ⟨hf.mul hg, ?_⟩
  rw [pds_mul w hf hg]
  apply List.sum_eq_zero
  intro a ha
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
  have e := (splits_perm hp).length_eq
  rw [List.length_append] at e
  exact mul_eq_zero.mpr (by
    by_cases h : p.1.length < n
    · exact .inl (vf _ h)
    · exact .inr (vg _ (by omega)))

theorem mul_cut (w : List (Fin 2)) (vf : Van n f)
    (h : w.length < n ∨ (g =ᶠ[𝓝 0] fun _ => 0))
    (hf : CAt w.length f 0) (hg : CAt w.length g 0) :
    Coeff w (fun θ => f θ * g θ) 0 := by
  rcases h with h | h
  · exact mul_van _ vf (Van.base _) h hf hg
  · refine cong (f := fun _ => 0) ⟨contDiffAt_const, pds_zero w⟩ ?_
    exact h.mono fun _ e => by simp [e]

theorem mul_top (hg : Coeff w g y) (vg : Van w.length g) (hf : CAt w.length f 0) :
    Coeff w (fun θ => f θ * g θ) (f 0 * y) := by
  have h0 : Van 1 (fun θ => f θ - f 0) := .first (sub_self _)
  simpa [sub_mul] using
    (mul_van w h0 vg (by omega) (hf.sub contDiffAt_const) hg.reg).add (hg.scale (f 0))

end Coeff

/-- Euler identity for jets. -/
theorem count (w : List (Fin 2)) (hf : CAt (w.length + 1) f 0) (i : Fin 2) :
    pds w (fun θ => θ i * pd i f θ) 0 = w.count i * pds w f 0 := by
  induction w using List.reverseRecOn generalizing f with
  | nil => simp
  | append_singleton w j ih =>
    have hk : CAt (w.length + 1) (pd j f) 0 := hf.pd _ (by simp)
    have e : pd j (fun θ => θ i * pd i f θ) =ᶠ[𝓝 0]
        fun θ => θ i * pd i (pd j f) θ + axis (X 2) j i * pd i f θ := by
      filter_upwards [hf.ev (by simp)] with θ h
      pdiff
      rw [pd_comm i j (h.lower (by rw [List.length_append, List.length_singleton]; enat_omega))]
      ring
      simp
    rw [pds_snoc, pds_snoc, pds_congr w e]
    have c : Coeff w (fun θ => θ i * pd i (pd j f) θ) _ :=
      ⟨by est, ih hk⟩
    rw [(c.add ((Coeff.of_reg w (hf.pd i (by simp))).scale _)).eq]
    by_cases e : j = i
    · subst j; simp [add_mul]
    · simp [e, Ne.symm e]

/-- If the multiplier is linear through some order, and its error
times the other factor has higher order. -/
theorem coeff_dilate (w : List (Fin 2)) (i : Fin 2) (b : ℝ)
    (hf : CAt w.length f 0) (hg : CAt (w.length+1) g 0)
    (vf : Van n (fun θ => f θ - b * θ i))
    (vg : Van m g) (hw : w.length < n + (m-1)) :
    Coeff w (fun θ => f θ * pd i g θ)
      ((w.count i * b) * pds w g 0) := by
  have h := Coeff.mul_van w vf (vg.pd i) hw (by est) (by est)
  have c : Coeff w (fun θ => θ i * pd i g θ) _ :=
    ⟨by est, count w hg i⟩
  rw [mul_comm _ b, mul_assoc]
  simpa [sub_mul, mul_assoc] using h.add (c.scale b)

theorem coeff_grad (w : List (Fin 2)) (i j : Fin 2) (b : ℝ)
    (hf : CAt (w.length+1) f 0) (hg : CAt w.length g 0)
    (vf : Van n (fun θ => f θ - b * θ i))
    (vg : Van m g) (hw : w.length < n-1+m) :
    Coeff w (fun θ => pd j f θ * g θ)
      ((if j = i then b else 0) * pds w g 0) := by
  have h := Coeff.mul_van w (vf.pd j) vg hw (by est) hg
  rw [← zero_add (_ * _)]
  refine (h.add ((Coeff.of_reg _ hg).scale _)).cong ?_
  filter_upwards [hf.ev (by simp)] with θ h
  pdiff
  by_cases e : j = i
  · simp [e, sub_mul]
  · simp [e, Ne.symm e]

/-! ### Angular slice formulas -/

def T (h : Stage → ℝ) : S := h ∘ angleSlice
def P (i : Fin 2) (h : Stage → ℝ) : S := T (pd (.inr i) h)
def V (h : Stage → ℝ) : S := T (pd (.inl 0) h)

variable {h R : Stage → ℝ} {θ : X 2} {k : ℕ∞}

@[local est]
theorem reg (hh : CAt k h pole) : CAt k (T h) 0 :=
  ((angleSlice_reg 0).lower le_top).thenPost (by simpa)

theorem pd_T (hh : CAt 1 h (angleSlice θ)) (j : Fin 2) :
    pd j (T h) θ = pd (.inl j.succ) h (angleSlice θ) :=
  angleSlice_pds [j] hh

/- Compute derivatives of bracket in the p and vertical directions at the angular slice.
Use coordinate expression in dot products and sums. Group the contact
terms to avoid differentiated cancellations later. -/

theorem bracket_explicit (h R : Stage → ℝ) (u : Stage) :
    bracket h R u =
      pd (.inl 0) h u * R u -
      (h u - u.2 ⬝ᵥ (fun j => pd (.inr j) h u)) * pd (.inl 0) R u -
      (∑ j, pd (.inr j) h u * pd (.inl j.succ) R u) +
      (∑ j, (pd (.inl j.succ) h u - pd (.inl 0) h u * u.2 j) * pd (.inr j) R u) := by
  unfold bracket
  rw [fderiv_eq_sum]
  simp only [drift, smul_eq_mul, Fintype.sum_sum_type, Axes.coord_inl, Axes.coord_inr, Axes.coord_pi]
  rw [Fin.sum_univ_succ]
  simp_rw [X.cons_zero, X.cons_succ, ← neg_sub (pd _ h u) (_ * _), neg_mul, Finset.sum_neg_distrib]
  abel

theorem T_bracket (hh : CAt 1 h (angleSlice θ)) (hR : CAt 1 R (angleSlice θ)) :
    T (bracket h R) θ =
      V h θ * T R θ -
      T h θ * V R θ -
      (∑ j, P j h θ * pd j (T R) θ) +
      (∑ j, pd j (T h) θ * P j R θ) := by
  simp_rw [pd_T hh, pd_T hR]
  simp [T, P, V, bracket_explicit, angleSlice]

theorem P_bracket (hh : CAt 2 h (angleSlice θ)) (hR : CAt 2 R (angleSlice θ))
    (i : Fin 2) :
    P i (bracket h R) θ =
      P i (pd (.inl 0) h) θ * T R θ -
      T h θ * P i (pd (.inl 0) R) θ -
      (∑ j, P i (pd (.inr j) h) θ * pd j (T R) θ) -
      (∑ j, P j h θ * pd j (P i R) θ) +
      (∑ j, pd j (P i h) θ * P j R θ) +
      (∑ j, pd j (T h) θ * P i (pd (.inr j) R) θ) := by
  have dh : CAt 1 (pd (.inr i) h) (angleSlice θ) := hh.pd _ le_rfl
  have dR : CAt 1 (pd (.inr i) R) (angleSlice θ) := hR.pd _ le_rfl
  unfold P
  simp_rw [pd_T (hR.lower (by decide)), pd_T (hh.lower (by decide)), pd_T dR, pd_T dh]
  simp_rw [fun j => pd_comm (.inl j) (.inr i) hh, fun j => pd_comm (.inl j) (.inr i) hR]
  simp only [T, Function.comp_apply]
  rw [funext (bracket_explicit h R)]
  pdiff
  have e : (angleSlice θ).2 = 0 := rfl
  unfold dotProduct
  simp only [Fin.isValue, axis_inr, axis_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, e, Pi.zero_apply, Finset.sum_const_zero, add_zero, sub_self,
    sub_zero, zero_add, Finset.sum_add_distrib, mul_zero, mul_ite, mul_one, sub_mul,
    Finset.sum_sub_distrib]
  abel

/-! ### Reading off triangularity -/

variable {c : Config}

theorem dot_eq_sum (a : AM n) (b : X 2) :
    a.dot b = ∑ i, a.list.count i * b i := by
  simp [AM.dot, Fin.sum_univ_two, AM.list, List.count_replicate]

theorem inc_perm (a : AM n) (i : Fin 2) :
    (a.list ++ [i]).Perm (a.inc i).list := by
  apply List.perm_iff_count.mpr
  intro j
  fin_cases i <;> fin_cases j <;> simp [AM.inc, AM.list, List.count_replicate]

theorem vanish_T (hr : CAt ((c.N : ℕ∞)+1) h pole)
    (hh : ∀ a : AM (c.N+1), a.deg < n → read c h (.pure a) = 0)
    (hn : n ≤ c.N+2) :
    Van n (T h) :=
  Van.of_am (c.N+1) hn (by simpa using reg hr) hh

theorem vanish_P (hr : CAt ((c.N : ℕ∞)+1) h pole)
    (hh : ∀ i (a : AM c.N), a.deg < n → read c h (.angular i a) = 0)
    (hn : n ≤ c.N+1) (i : Fin 2) :
    Van n (P i h) :=
  Van.of_am c.N hn (reg (hr.pd _ le_rfl)) (hh i)

theorem angle_tend : Tendsto angleSlice (𝓝 0) (𝓝 pole) := by
  simpa [ContinuousAt] using (angleSlice_reg 0).continuousAt

/-- Matching at order m, e.g. m=1 for matching the graph through degree 2. -/
structure Match (c : Config) (m : ℕ) (v : Rates) (h : Stage → ℝ) : Prop where
  pos : 1 ≤ m
  reg : CAt ((c.N : ℕ∞)+2) h pole
  vert : pd (.inl 0) h pole = v.κ
  van : Van (m+2) (T h)
  err : ∀ i, Van (m+1) (fun θ => P i h θ - v.b i * θ i)

/-- Side condition for doing arbitrary high degrees near low alignment:
no vertical dependence, no nonlinear momentum dependence. -/
structure Narrow (R : Stage → ℝ) : Prop where
  vert : V R =ᶠ[𝓝 0] fun _ => 0
  mixed (i) : P i (pd (.inl 0) R) =ᶠ[𝓝 0] fun _ => 0
  second (i j) : P i (pd (.inr j) R) =ᶠ[𝓝 0] fun _ => 0

variable {v : Rates}

/- Two coefficient calculations. Assume vanishing of R's pure and angular
readings up to suitable orders; read the diagonal (and, in angular, one
coupling). In each calculation we apply the coefficient rules term-by-term in
the order from T_bracket or P_bracket, summing them up in H.

For the full match used in BracketAPI there is no need for narrowness.
Narrowness lets FrameHigh use only m=1! -/

private theorem weak (hr : CAt ((c.N : ℕ∞)+2) R pole)
    (hp : ∀ b : AM (c.N+1), b.deg < d → read c R (.pure b) = 0)
    (hq : ∀ j (b : AM c.N), b.deg < d - m → read c R (.angular j b) = 0)
    (hd : d ≤ c.N+1) : Van d (T R) ∧ ∀ j, Van (d-m) (P j R) := by
  have hk := hr.lower (l := (c.N : ℕ∞)+1) (by enat_omega)
  exact ⟨vanish_T hk hp (by omega), vanish_P hk hq (by omega)⟩

theorem Match.pure (hM : Match c m v h) (hr : CAt ((c.N : ℕ∞)+2) R pole)
    (a : AM (c.N+1))
    (hp : ∀ b : AM (c.N+1), b.deg < a.deg → read c R (.pure b) = 0)
    (hq : ∀ j (b : AM c.N), b.deg < a.deg - m → read c R (.angular j b) = 0)
    (ha : m = c.N ∨ Narrow R) :
    read c (bracket h R) (.pure a) =
      Key.rate v (c := c) (.pure a) * read c R (.pure a) := by
  have hs := hM.reg
  have mp := hM.pos
  have hl : a.list.length ≤ c.N+1 := a.length_list.trans_le a.deg_le
  have e := a.length_list
  obtain ⟨hf, hg⟩ := weak hr hp hq (by omega)
  have ev := Coeff.of_reg a.list (Angular.reg (hr.lower (by enat_omega)))
  have c₀ := ev.mul_top (by rw [e]; exact hf)
    (by unfold V; est : CAt _ (V h) 0)
  have c₁ := Coeff.mul_cut a.list hM.van (ha.imp (by omega) Narrow.vert)
    (by est) (by unfold V; est)
  have c₂ := Coeff.sum fun i =>
    coeff_dilate a.list i _ (by unfold P; est) (by est) (hM.err i) hf (by omega)
  have c₃ := Coeff.sum fun i =>
    Coeff.mul_van a.list (hM.van.pd i) (hg i) (by omega) (by est) (by unfold P; est)
  have H := ((c₀.sub c₁).sub c₂).add c₃
  have e₀ : V h 0 = v.κ := by simpa [V, T] using hM.vert
  change pds _ (T (bracket h R)) 0 = (v.κ - a.dot v.b) * pds a.list (T R) 0
  rw [sub_mul, dot_eq_sum, Finset.sum_mul]
  simp only [Finset.sum_const_zero, add_zero, sub_zero, e₀] at H
  refine (H.cong ?_).eq
  filter_upwards [angle_tend.eventually (hs.ev (by simp)), angle_tend.eventually (hr.ev (by simp))]
    with θ hh hv using (T_bracket (hh.lower (by enat_omega)) (hv.lower (by enat_omega))).symm

theorem Match.angular (hM : Match c m v h) (hr : CAt ((c.N : ℕ∞)+2) R pole)
    (i : Fin 2) (a : AM c.N)
    (hp : ∀ b : AM (c.N+1), b.deg < a.deg+1 → read c R (.pure b) = 0)
    (hq : ∀ j (b : AM c.N), b.deg < a.deg+1 - m → read c R (.angular j b) = 0)
    (ha : m = c.N ∨ Narrow R) :
    read c (bracket h R) (.angular i a) =
      Key.rate v (c := c) (.angular i a) * read c R (.angular i a) -
      ∑ j, pp h pole i j * read c R (.pure (a.inc j)) := by
  have hs := hM.reg
  have hl : a.list.length ≤ c.N := a.length_list.trans_le a.deg_le
  have e := a.length_list
  obtain ⟨hf, hg⟩ := weak hr hp hq (by omega)
  have c₀ := Coeff.mul_van a.list (Van.base (P i (pd (.inl 0) h))) hf
    (by omega) (by unfold P; est) (by est)
  have c₁ := Coeff.mul_cut a.list hM.van (ha.imp (by omega) fun k => k.mixed i)
    (by est) (by unfold P; est)
  have top (j : Fin 2) :
      Coeff a.list (fun θ => P i (pd (.inr j) h) θ * pd j (T R) θ)
        (pp h pole i j * read c R (.pure (a.inc j))) := by
    rw [show pp h pole i j = P i (pd (.inr j) h) 0 by simp [P, T, pp]]
    refine Coeff.mul_top ⟨by est, ?_⟩ ((hf.pd j).lower (by omega)) (by unfold P; est)
    rw [← pds_snoc]
    refine pds_perm (inc_perm _ _) (Angular.reg (hr.lower ?_))
    rw [List.length_append, List.length_singleton]; enat_omega
  have c₃ := Coeff.sum fun j =>
    coeff_dilate a.list j _ (by unfold P; est) (by unfold P; est) (hM.err j) (hg i) (by omega)
  have c₄ := Coeff.sum fun j =>
    coeff_grad a.list i j _ (by unfold P; est) (by unfold P; est) (hM.err i) (hg j) (by omega)
  have c₅ := Coeff.sum fun j =>
    Coeff.mul_cut a.list (hM.van.pd j) (ha.imp (by omega) fun k => k.second i j)
      (by est) (by unfold P; est)
  have H := ((((c₀.sub c₁).sub (.sum top)).sub c₃).add c₄).add c₅
  simp only [Finset.sum_const_zero, add_zero, sub_zero, zero_sub, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at H
  change pds _ (P i (bracket h R)) 0 = (v.b i - a.dot v.b) * pds a.list (P i R) 0 - _
  rw [sub_mul, dot_eq_sum, Finset.sum_mul]
  refine (H.cong (g := P i (bracket h R)) ?_).eq.trans (by abel)
  filter_upwards [angle_tend.eventually (hs.ev (by simp)), angle_tend.eventually (hr.ev (by simp))]
    with θ hh hv using (P_bracket (hh.lower (by enat_omega)) (hv.lower (by enat_omega)) i).symm

def Quiet (h : Stage → ℝ) :=
  h pole = 0 ∧ (∀ j : Fin 2, pd (.inl j.succ) h pole = 0) ∧ (∀ j, pd (.inr j) h pole = 0)

theorem Quiet.drift (hq : Quiet h) : drift h pole = 0 := by
  have hp : pole.2 = 0 := rfl
  simp [Source.drift, hq.1, hp, hq.2.1, hq.2.2, ← Pi.zero_def]

theorem quiet (hr : CAt 1 h pole) (hf : Van 2 (T h)) (hg : ∀ i, P i h 0 = 0) :
    Quiet h := by
  refine ⟨by simpa [T] using hf.value (by decide), fun j => ?_, by simpa [P, T] using hg⟩
  have e := (hf.pd j).value (by decide)
  rwa [pd_T (by simpa using hr), angleSlice_zero] at e

theorem Match.quiet (hM : Match c m v h) : Quiet h :=
  Angular.quiet (hM.reg.lower (by enat_omega)) (hM.van.lower (by omega))
    (fun i => by simpa using (hM.err i).value (by omega))

theorem Quiet.vert (hq : Quiet h) (hq' : Quiet R) (hh : CAt 2 h pole) (hr : CAt 2 R pole) :
    pd (.inl 0) (bracket h R) pole = 0 := by
  rw [funext (bracket_explicit h R)]
  pdiff
  have hp : pole.2 = 0 := rfl
  simp [hp, hq.1, hq.2.1, hq.2.2, hq'.1, hq'.2.1, hq'.2.2]

/-- Triangular formula. In the full-match case, among lower-height
**angular** inputs we only need vanishing for degree zero. -/
theorem Match.diag (hM : Match c m v h) (hr : CAt ((c.N : ℕ∞)+2) R pole)
    (ha : m = c.N ∨ Narrow R) (σ η : Stage → ℝ) (r : Row c)
    (hp : ∀ b : AM (c.N+1), 2*b.deg < r.height → read c R (.pure b) = 0)
    (hq : ∀ j (b : AM c.N), 2*b.deg+3 < r.height → (m ≠ c.N ∨ b.deg = 0) →
      read c R (.angular j b) = 0) :
    r.get (extract c (bracket h R) (bracketSpin h σ R η)) =
      r.rate v * r.get (extract c R η) := by
  have mp := hM.pos
  have ends (hl : 4 ≤ r.height) : Quiet R := by
    have hk := hr.lower (l := (c.N : ℕ∞)+1) (by enat_omega)
    have hf := vanish_T hk (n := 2) (fun b hb => hp b (by omega)) (by omega)
    have hg := vanish_P hk (n := 1) (fun j b hb => hq j b (by omega) (by omega)) (by omega)
    exact Angular.quiet (hr.lower (by enat_omega)) hf fun i => (hg i).value (by decide)
  match r with
  | none =>
    simp [Row.get, Row.rate, extract, bracketSpin, hM.quiet.drift, (ends le_rfl).drift]
  | some .vert =>
    rw [Row.rate, Key.rate, zero_mul]
    exact hM.quiet.vert (ends le_rfl) (hM.reg.lower (by enat_omega)) (hr.lower (by enat_omega))
  | some (.pure a) =>
    have := a.deg_le
    simp only [Row.height] at hp hq
    exact hM.pure hr a (fun b hb => hp b (by omega))
      (fun j b hb => hq j b (by omega) (by omega)) ha
  | some (.angular i a) =>
    have := a.deg_le
    simp only [Row.height] at hp hq
    refine (hM.angular hr i a (fun b hb => hp b (by omega))
      (fun j b hb => hq j b (by omega) (by omega)) ha).trans ?_
    have inc (j : Fin 2) : (a.inc j).deg = a.deg+1 := by
      simp only [AM.deg, AM.inc]; split <;> omega
    simp only [fun j => hp (a.inc j) (by rw [inc]; omega),
      mul_zero, Finset.sum_const_zero, sub_zero]
    rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Angular
