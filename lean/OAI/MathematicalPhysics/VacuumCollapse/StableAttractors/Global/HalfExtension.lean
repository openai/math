module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# C¹ extension from an open half-space (in four dimensions)

Given values and derivatives inside, admitting limits throughout (up to boundary),
`fill` continuously up to the closed half-space, then `reflect` to
extend C¹ across. Works locally (`reflect_ok`). Compatible with taking
tangential derivatives (`reflect_tangential`).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.HalfExtension

set_option autoImplicit false

open Set Filter Topology

variable {x : X 4}

def left : Set (X 4) := {x | x 0 ≤ 0}
def neg : Set (X 4) := {x | x 0 < 0}
def right : Set (X 4) := {x | 0 ≤ x 0}

lemma closed : IsClosed left := isClosed_le (continuous_apply _) continuous_const
lemma closed' : IsClosed right := isClosed_le continuous_const (continuous_apply _)
lemma both : left ∪ right = univ := eq_univ_of_forall (fun x => le_total (x 0) _)
lemma open_neg : IsOpen neg := isOpen_lt (continuous_apply _) continuous_const
lemma sub : neg ⊆ left := fun x h => le_of_lt (show x 0 < 0 from h)

def step : X 4 := fun _ => -1

lemma inward (hx : x ∈ left) :
    Tendsto (fun t : ℝ => x + t • step) (𝓝[>] 0) (𝓝[neg] x) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa using (show Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) from tendsto_id'.mpr nhdsWithin_le_nhds)
      |>.smul (tendsto_const_nhds (x := step)) |>.const_add x
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact add_neg_of_nonpos_of_neg (show x 0 ≤ 0 from hx)
      (mul_neg_of_pos_of_neg (show 0 < t from ht) (show step 0 < 0 by norm_num [step]))

lemma ne (hx : x ∈ left) : (𝓝[neg] x).NeBot := (inward hx).neBot
lemma dense : left ⊆ closure neg := fun _ hx => mem_closure_iff_nhdsWithin_neBot.mpr (ne hx)

/-! ## Continuous boundary values -/

variable {Y : Type} [NormedAddCommGroup Y] {f : X 4 → Y}

/-- Fill in the limiting value at the boundary. -/
def fill (f : X 4 → Y) (x : X 4) :=
  if x 0 < 0 then f x else limUnder (𝓝[neg] x) f

lemma fill_neg (f : X 4 → Y) (hx : x ∈ neg) : fill f x = f x := ite_eq_left hx

def Limit (f : X 4 → Y) (x : X 4) := ∃ y, Tendsto f (𝓝[neg] x) (𝓝 y)

lemma fill_eq (hx : x ∈ left) {y : Y} (h : Tendsto f (𝓝[neg] x) (𝓝 y)) :
    fill f x = y := by
  unfold fill
  split
  next hn => exact tendsto_nhds_unique (tendsto_pure_nhds f x) (h.mono_left (pure_le_nhdsWithin hn))
  exact letI := ne hx; h.limUnder_eq

lemma Limit.trend (h : Limit f x) (hx : x ∈ left) : Tendsto f (𝓝[neg] x) (𝓝 (fill f x)) := by
  obtain ⟨y, h⟩ := h; rwa [fill_eq hx h]

lemma fill_cont (hx : x ∈ left) (h : ∀ᶠ y in 𝓝 x, y ∈ left → Limit f y) :
    ContinuousWithinAt (fill f) left x := by
  intro S hs
  obtain ⟨K, hk, kc, ks⟩ := exists_mem_nhds_isClosed_subset hs
  have ev := eventually_nhdsWithin_iff.mp ((h.self_of_nhds hx).trend hx |>.eventually hk)
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [h, eventually_eventually_nhds.mpr ev] with y hy e yl
  let := ne yl
  exact ks (kc.mem_of_tendsto ((hy yl).trend yl) (eventually_nhdsWithin_iff.mpr e))

/-! ## Differentiability within the closed half-space -/

def t : X 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0

abbrev End := X 4 →L[ℝ] X 4

variable [NormedSpace ℝ Y]

def Nice (s : Set (X 4)) (f : X 4 → Y) (v : X 4 → X 4 →L[ℝ] Y) (x : X 4) :=
  HasFDerivWithinAt f (v x) s x ∧ ContinuousWithinAt v s x

/-- Require throughout a neighbourhood of a boundary point: differentiability
in negative half-space and limits of function and derivative up to boundary. -/
def Data (f : X 4 → Y) (x : X 4) :=
  x ∈ left → Limit f x ∧ Limit (fderiv ℝ f) x ∧ (x ∈ neg → DifferentiableAt ℝ f x)

open Metric in
lemma fill_nice (h : ∀ᶠ y in 𝓝 x, Data f y) (hx : x ∈ left) :
    Nice left (fill f) (fill (fderiv ℝ f)) x := by
  refine ⟨?_, fill_cont hx (h.mono fun _ h hy => (h hy).2.1)⟩
  obtain ⟨r, hr, hb⟩ := nhds_basis_closedBall.mem_iff.mp h
  let s := ball x r ∩ neg
  have ho : IsOpen s := isOpen_ball.inter open_neg
  have hd (y) (hy : y ∈ s) : DifferentiableAt ℝ f y :=
    (hb (ball_subset_closedBall hy.1) (sub hy.2)).2.2 hy.2
  have he : EqOn (fill f) f s := fun _ hy => fill_neg f hy.2
  have ht := ((h.self_of_nhds hx).2.1.trend hx).mono_left
    (nhdsWithin_mono x (show s ⊆ neg from inter_subset_right))
  have H : HasFDerivWithinAt (fill f) (fill (fderiv ℝ f) x) (closure s) x := by
    apply hasFDerivWithinAt_closure_of_tendsto_fderiv _ _ ho
    · intro y hy
      have hyb : y ∈ closedBall x r :=
        closure_minimal (inter_subset_left.trans ball_subset_closedBall) isClosed_closedBall hy
      have yl : y ∈ left := closure_minimal (inter_subset_right.trans sub) closed hy
      exact (((hb hyb yl).1.trend yl).mono_left
        (nhdsWithin_mono y inter_subset_right)).congr'
          (eventuallyEq_of_mem self_mem_nhdsWithin he.symm)
    · apply ht.congr'
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (eventuallyEq_of_mem (ho.mem_nhds hy) he.symm).fderiv_eq
    · exact (show DifferentiableOn ℝ f s from
        fun y hy => (hd y hy).differentiableWithinAt).congr he
    · exact (convex_ball x r).inter (convex_halfSpace_lt t.isLinear 0)
  apply H.mono_of_mem_nhdsWithin
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr), self_mem_nhdsWithin]
    with y hy yl
  exact isOpen_ball.inter_closure ⟨hy, dense yl⟩

lemma Nice.congr {s : Set (X 4)} {g : X 4 → Y} {v w : X 4 → X 4 →L[ℝ] Y}
    (h : Nice s f v x) (hx : x ∈ s) (e : EqOn g f s) (d : EqOn w v s) : Nice s g w x :=
  ⟨by rw [d hx]; exact h.1.congr e (e hx), h.2.congr (fun _ hy => d hy) (d hx)⟩

lemma Nice.closed {s : Set (X 4)} {v : X 4 → X 4 →L[ℝ] Y} (hc : IsClosed s)
    (h : x ∈ s → Nice s f v x) : Nice s f v x := by
  by_cases hx : x ∈ s
  · exact h hx
  · have hn : x ∉ closure s := by rwa [hc.closure_eq]
    exact ⟨.of_notMem_closure hn, continuousWithinAt_of_notMem_closure hn⟩

lemma Nice.comp {s t : Set (X 4)} {v : X 4 → X 4 →L[ℝ] Y} {g : End}
    (h : Nice t f v (g x)) (m : MapsTo g s t) :
    Nice s (f ∘ g) (fun y => (v (g y)).comp g) x := by
  refine ⟨h.1.comp x g.hasFDerivAt.hasFDerivWithinAt m, ?_⟩
  exact (h.2.comp g.continuous.continuousWithinAt m).clm_comp
    (show ContinuousWithinAt (fun _ => g) s x from continuousWithinAt_const)

/-! ## Extension across

Along the direction `step`, outside values are twice the value at
the boundary (`A`) minus the value as far inside (`B`). The
linear relation `B = 2A - id` ensures that the derivatives
agree at the boundary.
-/

def Shift : End := t.smulRight step
def A : End := ContinuousLinearMap.id _ _ + Shift
def B : End := A + Shift

lemma A_eq : A x = x + x 0 • step := rfl
lemma B_eq : B x = A x + x 0 • step := rfl
lemma A_zero : A x 0 = 0 := by simp [A_eq, step]
lemma A_left : A x ∈ left := A_zero.le
lemma B_left (hx : x ∈ right) : B x ∈ left := by
  change B x 0 ≤ 0
  simpa [B_eq, A_zero, step] using (show 0 ≤ x 0 from hx)
lemma fix_A (hx : x 0 = 0) : A x = x := by simp [A_eq, hx]
lemma fix_B (hx : x 0 = 0) : B x = x := by simp [B_eq, A_eq, hx]

lemma tendsto_A (hx : x 0 = 0) : Tendsto A (𝓝 x) (𝓝 x) := by
  simpa only [fix_A hx] using A.continuous.tendsto x

lemma tendsto_B (hx : x 0 = 0) : Tendsto B (𝓝 x) (𝓝 x) := by
  simpa only [fix_B hx] using B.continuous.tendsto x

/-- Use the boundary value and a reflected value to extend across. -/
def reflect (f : X 4 → Y) (x : X 4) :=
  if x 0 ≤ 0 then fill f x else (2 : ℝ) • fill f (A x) - fill f (B x)

lemma reflect_left (hx : x ∈ left) : reflect f x = fill f x := ite_eq_left hx

lemma reflect_neg (f : X 4 → Y) (hx : x ∈ neg) : reflect f =ᶠ[𝓝 x] f :=
  (open_neg.eventually_mem hx).mono fun _ hy =>
    (reflect_left (sub hy)).trans (fill_neg f hy)

lemma reflect_right (hx : x ∈ right) :
    reflect f x = (2 : ℝ) • fill f (A x) - fill f (B x) := by
  unfold reflect
  split
  next he => rw [fix_A (he.antisymm hx), fix_B (he.antisymm hx), two_smul, add_sub_cancel_right]
  rfl

def gradient (f : X 4 → Y) (x : X 4) :=
  let v := fill (fderiv ℝ f)
  if x 0 ≤ 0 then v x else (2 : ℝ) • (v (A x)).comp A - (v (B x)).comp B

lemma grad_left (hx : x ∈ left) :
    gradient f x = fill (fderiv ℝ f) x := ite_eq_left hx

lemma grad_right (hx : x ∈ right) : gradient f x =
    (2 : ℝ) • (fill (fderiv ℝ f) (A x)).comp A - (fill (fderiv ℝ f) (B x)).comp B := by
  simp only [gradient]
  split
  next he =>
    rw [fix_A (he.antisymm hx), fix_B (he.antisymm hx)]
    simp only [A, B, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_id, two_smul]
    abel
  rfl

/-- This reflection gives a C¹ extension. -/
lemma reflect_ok (h : ∀ᶠ y in 𝓝 x, Data f y) (hx : x 0 = 0) :
    CAt 1 (reflect f) x ∧ fderiv ℝ (reflect f) =ᶠ[𝓝 x] gradient f := by
  let v := fill (fderiv ℝ f)
  let g y := (2 : ℝ) • fill f (A y) - fill f (B y)
  let w y := (2 : ℝ) • (v (A y)).comp A - (v (B y)).comp B
  suffices e : ∀ᶠ y in 𝓝 x, Nice univ (reflect f) (gradient f) y by
    refine ⟨?_, e.mono (fun _ hy => (hasFDerivWithinAt_univ.mp hy.1).fderiv)⟩
    refine contDiffAt_one_iff.mpr ⟨_, _, e, ?_, fun _ hy => hasFDerivWithinAt_univ.mp hy.1⟩
    exact fun _ hy => hy.2.mono (subset_univ _)
  have hn : ∀ᶠ y in 𝓝 x, y ∈ left → Nice left (fill f) v y :=
    (eventually_eventually_nhds.mpr h).mono fun _ => fill_nice
  filter_upwards [hn, (tendsto_A hx).eventually hn, (tendsto_B hx).eventually hn] with y hl ha hb
  have l := Nice.closed closed (fun hy => (hl hy).congr hy
    (fun _ => reflect_left) (fun _ => grad_left))
  suffices r : Nice right (reflect f) (gradient f) y by
    rw [← both]
    exact ⟨l.1.union r.1, l.2.union r.2⟩
  apply Nice.closed closed'
  intro hy
  specialize ha A_left
  specialize hb (B_left hy)
  have Am : MapsTo A right left := fun _ _ => A_left
  have Bm : MapsTo B right left := fun _ => B_left
  have hg : Nice right g w y := by
    have a := ha.comp Am
    have b := hb.comp Bm
    exact ⟨(a.1.const_smul (2 : ℝ)).sub b.1, (a.2.const_smul (2 : ℝ)).sub b.2⟩
  exact hg.congr hy (fun _ => reflect_right) (fun _ => grad_right)

/-- If the tangential derivative separately admits this extension, then
the tangential derivative of the extension is also C¹. (Indeed it's the
extension of the tangential derivative as germs at x.) -/
lemma reflect_tangential {i : Fin 4} (hi : i ≠ 0)
    (h : ∀ᶠ y in 𝓝 x, Data f y) (h' : ∀ᶠ y in 𝓝 x, Data (pd i f) y)
    (hx : x 0 = 0) :
    CAt 1 (pd i (reflect f)) x := by
  have key : ∀ᶠ y in 𝓝 x, y ∈ left →
      fill (fderiv ℝ f) y (axis (X 4) i) = fill (pd i f) y := by
    filter_upwards [h] with y a hy
    have hc : Continuous (fun F : X 4 →L[ℝ] Y => F (axis (X 4) i)) := by fun_prop
    exact (fill_eq hy (hc.continuousAt.tendsto.comp ((a hy).2.1.trend hy))).symm
  have hi' : axis (X 4) i 0 = 0 := Pi.single_eq_of_ne (Ne.symm hi) _
  refine (reflect_ok h' hx).1.congr_of_eventuallyEq ?_
  filter_upwards [(reflect_ok h hx).2, key, (tendsto_A hx).eventually key,
    (tendsto_B hx).eventually key] with y a b c d
  rw [pd, a]
  rcases le_total (y 0) 0 with hy | hy
  · rw [reflect_left hy, grad_left hy, b hy]
  · rw [reflect_right hy, grad_right hy, sub_apply,
      smul_apply, ContinuousLinearMap.comp_apply, fix_A hi',
      ContinuousLinearMap.comp_apply, fix_B hi', c A_left, d (B_left hy)]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.HalfExtension
