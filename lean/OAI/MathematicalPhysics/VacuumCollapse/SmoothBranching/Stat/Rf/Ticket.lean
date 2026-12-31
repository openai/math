module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Vertices
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOStdAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.FreqBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatRfBasic

/-!
# Ticket from local quadratic division to worldline estimates

For localized quadratic interactions in Rf. The vertex identity
(`LocalDivision`, Rf5.3) is used on a pair trajectory. We want to capture the
`1/min` gain for prices of *responses*, including in open estimates.

* `Ticket`: normal-form correction and its cost.
* Linear leakage estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf

set_option autoImplicit false

@[expose] public section

noncomputable section

open Micro Ultra Set
open scoped FastInstances

variable {I : Type} {X : Indices}
open Freq (N)

/-! ## Ticket -/

/-- An account specifies whether a family of fields has been paid for.
It is additive, neglects tiny errors, permits sharp postprocessing without
parameter dependence, and can run on its own clock (needed when the charge
can spike but integrates to the correct cost). -/
structure Account [Freq] {P : Hy Type} (paid : Family (P → FSeq 3 I) → Prop) : Prop where
  add {x y : Family (P → FSeq 3 I)} : paid x → paid y → paid (x + y)
  congr {x y : Family (P → FSeq 3 I)} : paid x → Ev (x = y) → paid y
  free {x : Family (P → FSeq 3 I)} : Ev (∀ i, Capped N (x i)) →
    (∀ i : Family P, x i ≋ 0) → paid x
  map {x : Family (P → FSeq 3 I)} {A : Hy (FOp 3 I I)} :
    paid x → OBd sharp 1 1 A 1 → paid (fun i => A (x i))
  clock {b : Hy ℝ} {c r : Hy (ℝ → ℝ)} {x y : Family (ℝ → P → FSeq 3 I)} :
    Ev (0 ≤ b) → Ev (|c b - c 0| ≤ 1) → Ev (∀ t ∈ Icc 0 b, 0 < r t) →
    Ev (∀ t ∈ Icc 0 b, HasDerivWithinAt c (r t) (Icc 0 b) t) →
    Ev (∀ i, PathDerivOn (Icc 0 b) (x · i) (fun t => r t • y t i)) →
    Ev (x 0 = 0) →
    (∀ t : Hy ℝ, Ev (t ∈ Icc 0 b) → paid (y t)) →
    paid (x b)

/-- Relative derivative on a pair (using the unperturbed generator on both legs).
No continuity assumed of the derivative. -/
def PairMotion (s : Sys I X) (N τ : ℝ)
    (x dx : ℝ → Arr (Port I × Port I)) : Prop :=
  PathDerivOn (Icc 0 τ) x (fun t =>
    onFst _ (s.lin N t) (x t) + onSnd _ (s.lin N t) (x t) + dx t)

/-- A correction for a source y. It differentiates relative to the
**local** output generator to y minus a new error source e. Both
the correction and the error are still localized. -/
structure Correction (s : Sys I X) (N o τ : ℝ) (y w e : ℝ → FSeq 3 I) : Prop where
  deriv : PathDerivOn (Icc 0 τ) w (fun t => s.localGen N o t (w t) + y t - e t)
  supp {t} : t ∈ Icc 0 τ → Supported (ann 256 o) (w t)
  supp_err {t} : t ∈ Icc 0 τ → Supported (ann 2048 o) (e t)

/--
Normal form for a quadratic interaction on a pair trajectory x:

* Suppose that for **any** vertex with improved fees on the three (widened)
  bands we can pay for its application to x and to its pair derivative dx.
* Then for the original quadratic source on x, we can make a correction
  and pay for both the correction and the resulting error.

More generally we can charge μ times as much for x, in which case we can
afford μ times the correction (useful if it goes through a potential).

In the single-trajectory version we just require ℓ² estimates on each such
application. We obtain Sobolev estimates for the *response* (to the original
source, using the unperturbed generator), as if we had the same ℓ² bound for
the source itself.
-/
class Ticket [Engine] : Prop where
  ticket {I : Type} [Fintype I] {X : Indices} [Freq] [Later]
      {s : Hy (Sys I X)} (hs : Good s)
      {p q o : Hy ℝ} (hr : DivRegion p q o) {A B C : Hy (FOp 3 I I)}
      (hA : Band 16 p A) (hB : Band 16 q B) (hC : Band 16 o C)
      {τ : Hy ℝ} (hτ : Ev (τ ∈ Icc 0 1))
      {P : Hy Type} {x dx : Family (ℝ → P → Arr (Port I × Port I))}
      (hx : Ev (∀ i, PairMotion s N τ (x · i) (dx · i)))
      (mx : ∀ t : Hy ℝ, Ev (t ∈ Icc 0 τ) → ∀ i : Family P, ModArr (x t i))
      {μ : Hy ℝ} (hm : Ev (1 ≤ μ))
      {paid : Family (P → FSeq 3 I) → Prop} (ha : Account paid)
      (test : ∀ t : Hy ℝ, Ev (t ∈ Icc 0 τ) → ∀ v : Hy (FVertex I I I),
        Ev (VertexAnn 2048 p q o v) → Fee sharp p q o v (divCost p q o) →
        paid (fun i => μ • v (x t i)) ∧ paid (fun i => v (dx t i))) :
      ∃ w e : Family (ℝ → P → FSeq 3 I),
        Ev (∀ i, Correction s N o τ (fun t => s.vertex N t A B C (x t i)) (w · i) (e · i)) ∧
        ∀ t : Hy ℝ, Ev (t ∈ Icc 0 τ) → paid (μ • w t) ∧ paid (e t)
  ticket_response {I : Type} [Fintype I] {X : Indices} [Freq] [Later]
      {s : Hy (Sys I X)} (hs : Good s)
      {p q o : Hy ℝ} (hr : DivRegion p q o) {A B C : Hy (FOp 3 I I)}
      (hA : Band 16 p A) (hB : Band 16 q B) (hC : Band 16 o C)
      {τ : Hy ℝ} (hτ : Ev (τ ∈ Icc 0 1))
      {x dx : Hy (ℝ → Arr (Port I × Port I))} (hx : Ev (PairMotion s N τ x dx))
      (mx : ∀ t : Hy ℝ, Ev (t ∈ Icc 0 τ) → ModArr (x t))
      {b : Budget} (hb : sharp ≤ b) {cost : Hy ℝ} (hc : 1 ≲[poly] cost)
      (test : ∀ t : Hy ℝ, Ev (t ∈ Icc 0 τ) → ∀ v : Hy (FVertex I I I),
        Ev (VertexAnn 2048 p q o v) → Fee sharp p q o v (divCost p q o) →
        OBall b 1 (v (x t)) cost ∧ OBall b 1 (v (dx t)) cost)
      {t : Hy ℝ} (ht : Ev (t ∈ Icc 0 τ)) (j : ℝ) :
      OBall b (vsob j) (respond (s.lin N) 0 (fun r => s.vertex N r A B C (x r)) t) (o ^ j * cost)

namespace Good

export Ticket (ticket ticket_response)

end Good

/-! ## Continuity of the source -/

theorem Pass.continuous {A : Hy (FOp 3 I I)} (h : Pass A) : Ev (Continuous A) := by
  filter_upwards [h.diag] with _ ⟨d, hd⟩
  rw [hd]
  exact continuous_pi fun i => continuous_const.mul (continuous_apply i)

section

variable [Fintype I] {N : ℝ} {s : Sys I X}
  {α : Type*} [TopologicalSpace α] {S : Set α} {t : α → ℝ}
  {x : α → Arr (Port I × Port I)} {A B C : FOp 3 I I}

theorem GenBase.joint_on (h : GenBase N s) (hN : 1 ≤ N)
    (ht : ContinuousOn t S) (hx : ContinuousOn x S) :
    ContinuousOn (fun r => joint (s.q N (t r)) (x r)) S := by
  refine continuousOn_apply_of_inSupp ((finite_cap _).prod (finite_cap _))
    (fun _ _ => (s.box_joint_q hN _).inp) (fun j i => ?_) hx
  simp only [mat_joint]
  exact continuousOn_pi.mp (h.q_on ht continuousOn_const continuousOn_const) j

theorem GenBase.vertex_on (h : GenBase N s) (hN : 1 ≤ N)
    (hA : Continuous A) (hB : Continuous B) (hC : Continuous C)
    (ht : ContinuousOn t S) (hx : ContinuousOn x S) :
    ContinuousOn (fun r => s.vertex N (t r) A B C (x r)) S := by
  simp only [Sys.vertex, LinearMap.comp_apply, crossOp_eq]
  refine hC.comp_continuousOn (h.joint_on hN ht ?_)
  refine continuousOn_pi.mpr fun i => ?_
  simp only [onFst_apply, onSnd_apply]
  exact continuousOn_pi.mp (hA.comp_continuousOn (continuousOn_pi.mpr fun _ =>
    continuousOn_pi.mp (hB.comp_continuousOn (continuousOn_pi.mpr fun _ =>
      continuousOn_pi.mp hx _)) _)) _

end

/-! ## Inserting input buffers when testing -/

theorem read_buf_cross {M p q : ℝ} {v : FVertex I I I}
    (h : InSupp (ann M p ×ˢ ann M q) v)
    (hM : 1 ≤ M) (hp : 1 ≤ p) (hq : 1 ≤ q) (x) :
    v (crossOp (buf M p) (buf M q) x) = v x := by
  refine h.read fun i hi => ?_
  rw [crossOp_eq, LinearMap.comp_apply, onFst_apply, buf_eqOn hM hp _ hi.1,
    onSnd_apply, buf_eqOn hM hq _ hi.2]

/-! ## Linear leakage

We need Sobolev estimates when passing from local to global linear
generators. First an elementary Schur estimate.
-/

private theorem byRows_inSupp {I J : Type} {S : Set I} {A : Op I J} {w}
    (h : InSupp S A) (hf : S.Finite) :
    ByRows w A := by
  refine .of_tendsto fun x _ => tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop hf.toFinset] with _ ht
  exact (h.read fun _ hi => projOp_eqOn (ht (hf.mem_toFinset.mpr hi))).symm

section

variable [Fintype I] [Freq] {s : Hy (Sys I X)}

namespace Raw
open scoped FilterAll Ultra.Grow

omit [Fintype I] [Freq] in
private theorem widen {p : ℝ} {i k : Port I} (h : i ∈ ann 256 p)
    (r : Power.Radial i.1 k.1) : k ∈ ann 512 p :=
  ⟨by linarith only [h.1, r.1], by linarith only [h.2, r.2]⟩

omit [Fintype I] [Freq] in
private theorem gap_control {p : ℝ} (hp : 1 ≤ p) (s : Sys I X) (N t : ℝ)
    {i k : Port I} (h : i ∈ ann 256 p ∨ k ∈ ann 256 p)
    (hn : mat (s.lin N t - s.localGen N p t) i k ≠ 0) :
    ‖mat (s.lin N t - s.localGen N p t) i k‖ ≤ 2 * ‖mat (s.lin N t) i k‖ ∧
    (¬Power.Radial i.1 k.1) := by
  simp only [Sys.localGen, buf, mat_sub, mat_diagOp_comp, mat_comp_diagOp] at hn ⊢
  constructor
  · rw [two_mul]
    refine (norm_sub_le ..).trans (add_le_add le_rfl ?_)
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (by positivity) (abs_bufSym_le_one ..)).trans
      (mul_le_of_le_one_right (norm_nonneg _) (abs_bufSym_le_one ..))
  · have sub : ann (I := I) 256 p ⊆ ann 512 p :=
      ann_mono (by norm_num) (by norm_num) (zero_le_one.trans hp)
    have sep (hi : i ∈ ann 512 p) (hk : k ∈ ann 512 p) : False := by
      rw [bufSym_one (by norm_num) hp hi, bufSym_one (by norm_num) hp hk,
        Complex.ofReal_one, one_mul, mul_one, sub_self] at hn
      exact hn rfl
    intro r
    exact h.elim (fun hi => sep (sub hi) (widen hi r)) (fun hk => sep (widen hk ⟨r.2,r.1⟩) (sub hk))

variable {p : Hy ℝ}

private theorem gap (h : Raw s) (t : Hy ℝ) (hp : Ev (1 ≤ p)) (j d : ℝ)
    {A : Hy (FOp 3 I I)} (hw : ∀ r : ℝ, Ev (ByRows (vsob r) A))
    (side : Ev (InSupp (ann 256 p) A) ∨ Ev (OutSupp (ann 256 p) A))
    (hA : Ev (∀ i k, mat A i k ≠ 0 →
      mat A i k = mat (s.lin N t - s.localGen N p t) i k)) :
    OBd sharp 1 (vsob j) A (p ^ d) := by
  have smooth (x y : ℝ) : OBd sharp (vsob x) (vsob y) A 1 := by
    have g : Power.Hush sharp A := by
      refine (h.lin_decay t).scrap hw ?_
      intro i k nz
      have pin : Ev (i ∈ ann 256 p ∨ k ∈ ann 256 p) := by
        rcases side with a|a
        · exact filter_all _ => .inr (of_not_not fun e => (¡nz) ((¡a).mat_eq_zero i e))
        · exact filter_all _ => .inl (of_not_not fun e => (¡nz) ((¡a).mat_eq_zero e k))
      have e : Ev _ := filter_all _ => (¡hA) i k ¡nz
      have b : Ev _ := filter_all _ => gap_control ¡hp s N t ¡pin (¡e ▸ ¡nz)
      exact ⟨.trans (.of_ev_eq (e.mono fun f => congrArg _ f))
        (.trans (.of_le (.of_forall (norm_nonneg _)) (b.mono And.left))
          (.mul_left (.const _) .rfl)), b.mono And.right⟩
    simpa only [add_sub_cancel] using (g (x-y)).bd y
  refine .of_ap_one fun u hu => ?_
  have hm : (0 : ℝ) < 256 := by norm_num
  rcases side with a|a
  · have f := (smooth d j).ap₁ ((hu.proj (ann 256 p)).ann_up hm
      (.of_forall (supported_projOp _ _)) d)
    simp only [mul_one] at f
    exact f.congr (a.mono fun b => b.proj u)
  · have f := smooth 0 (j-d)
    simp only [vsob_zero] at f
    simpa only [sub_sub_cancel, mul_one] using
      (f.ap₁ hu).ann_shift hm (a.mono fun b => b.write u) j

/-- Leakage in the linear generator on a narrowed source band maps L² into any
Sobolev order, gaining any number of powers of the scale p. -/
theorem leak (h : Raw s) (t : Hy ℝ) (hp : Ev (1 ≤ p)) (j d : ℝ) :
    OBd sharp 1 (vsob j) ((s.lin N t - s.localGen N p t) ∘ₗ projOp (ann 256 p)) (p ^ d) := by
  refine h.gap t hp j d
    (fun _ => .of_forall <| by intro; exact byRows_inSupp (inSupp_projOp.comp _) (finite_ann ..))
    (.inl (.of_forall <| by intro; exact inSupp_projOp.comp _))
    (.of_forall ?_)
  intro _ i k hk
  have hw : k ∈ ann 256 p := by
    by_contra hn
    exact hk ((inSupp_projOp.comp _).mat_eq_zero i hn)
  rw [mat, LinearMap.comp_apply, (supported_unit hw).proj]
  rfl

/-- Variant with the *output* narrowed. -/
theorem leak_left (h : Raw s) (t : Hy ℝ) (hp : Ev (1 ≤ p)) (j d : ℝ) :
    OBd sharp 1 (vsob j) (projOp (ann 256 p) ∘ₗ (s.lin N t - s.localGen N p t)) (p ^ d) := by
  refine h.gap t hp j d ?_
    (.inr (.of_forall <| by intro; exact outSupp_projOp.comp _)) (.of_forall ?_)
  · intro _
    filter_upwards [Freq.huge.one_lt, hp] with _ hn hp'
    exact byRows_inSupp
      ((((s.inSupp_lin hn.le _).mono subset_union_left).sub
        ((s.box_localGen _ hp' _).inp.mono subset_union_right)).comp _)
      ((finite_cap _).union (finite_ann ..))
  · intro _ i k hk
    have hw : i ∈ ann 256 p := by
      by_contra hn
      exact hk ((outSupp_projOp.comp _).mat_eq_zero hn k)
    exact projOp_eqOn hw

variable [Later]

omit [Fintype I] in
private theorem rapid_tiny {A : Hy (FOp 3 I I)}
    (hp : Ev (1 ≤ p)) (hi : 1 ≺ₛ p)
    (h : ∀ d : ℝ, OBd sharp 1 (vsob 0) A (p ^ d)) : RBd poly.Little 1 1 A 1 := by
  simp only [vsob_zero] at h
  refine RBd.iff.mpr ⟨(RBd.iff.mp (h 0)).1, Or.inr (tiny_of_decay
    (show p⁻¹ ≺ₛ 1 by ugrow [hi]) (.refl 1) fun k => ?_)⟩
  simp only [inv_pow, mul_one]
  refine ((h (-k)).norm.mono sharp_le).trans (.of_ev_eq ?_)
  exact hp.mono fun g => by rw [Real.rpow_neg (zero_le_one.trans g), Real.rpow_natCast]

theorem leak_left_tiny (h : Raw s) (t : Hy ℝ) (hp : Ev (1 ≤ p)) (hi : 1 ≺ₛ p) :
    RBd poly.Little 1 1 (projOp (ann 256 p) ∘ₗ (s.lin N t - s.localGen N p t)) 1 :=
  rapid_tiny hp hi (h.leak_left t hp 0)

end Raw

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf
