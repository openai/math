module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Skein
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Theory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisBlind

/-!
# Short chords: reducing the probe tests

We reduce most of the pen checks to **single-wing** calculations at
the poses. These will supply a language of velocity stamps, with a
cash property for the mixed speeds. The poses need one robustness
property: we will also have to allow tiny displacements of the
spacetime point while moving along the pose.

First, the basic angular checks, including the calculation with a
varying frame (`Writing`). Then, the reduction (`Reader`).

This file contains no coil-specific calculations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo

set_option autoImplicit false

@[expose] public section
noncomputable section

/-!
# Relative precision for angular clearance

Each speed involves two covectors. Their time components are acceptable
as factors, so we may normalize. Whenever the spatial directions differ
at some price, the separation costs that many units. We charge twice this
for the speed itself, but **not** for its relative precision: using
polarization, we can instead charge the relative precision of the difference
of directions (plus high precision for any residual of the characteristic
equation). This works even for sensors with a changing coordinate frame.

Here we do this calculation for angles against an annulus pen.
-/

section
open ZoomCalc Silo Silo.Tabs Wing
open scoped Matrix

variable [Zoom]

/-- With relative precision `w` at price `p`. -/
structure Steady {E : Type} [Arcs E] [Prices E] [Sub E]
    (w p : ℝ) (f : K → E) : Prop where
  arc : Arc f
  price : ∀ t ∈ delta, Price p (f t)
  variation : ∀ t ∈ delta, High (p+w) (f t - f 0)

variable {w p q : ℝ}
namespace Steady

section Add
variable {E : Type} [AddCommGroup E] [Prices E] [Arcs E] {f g : K → E}

theorem center (h : Steady w p f) : Price p (f 0) :=
  h.price 0 zero_mem_delta

theorem congr (h : Steady w p f) (he : Set.EqOn f g delta) :
    Steady w p g where
  arc := h.arc.congr he
  price t ht := he ht ▸ h.price t ht
  variation t ht := by
    rw [← he ht, ← he zero_mem_delta]
    exact h.variation t ht

theorem mono {u : ℝ} (h : Steady w p f) (hp : q ≤ p) (hs : q+u ≤ p+w) :
    Steady u q f :=
  ⟨h.arc, fun _ ht => (h.price _ ht).mono hp,
    fun _ ht => (h.variation _ ht).mono hs⟩

theorem weaken {u : ℝ} (h : Steady w p f) (hu : u ≤ w) :
    Steady u p f := h.mono le_rfl (by gcongr)

variable [Module K E] [Cart E]

theorem of_center (hw : 0 ≤ w) (ha : Arc f) (hp : Price p (f 0))
    (hv : ∀ t ∈ delta, High (p+w) (f t - f 0)) :
    Steady w p f :=
  ⟨ha, fun t ht => by
    simpa using (((hv t ht).mono (le_add_of_nonneg_right hw)).price.add hp), hv⟩

theorem low (h : Steady w p f) (hw : 0 ≤ w) (hp : Low p (f 0)) :
    ∀ t ∈ delta, Low p (f t) := fun t ht => by
  simpa using hp.add ((h.variation t ht).mono (le_add_of_nonneg_right hw))

theorem const {c : E} (h : Price p c) : Steady w p (fun _ => c) :=
  ⟨.const c, fun _ _ => h, fun _ _ => by rw [sub_self]; exact .zero⟩

theorem neg (h : Steady w p f) : Steady w p (fun t => -f t) :=
  ⟨h.arc.neg, fun _ ht => (h.price _ ht).neg, fun t ht => by
    rw [show -f t - -f 0 = -(f t - f 0) by abel]
    exact (h.variation t ht).neg⟩

theorem add (h : Steady w p f) (k : Steady w p g) :
    Steady w p (fun t => f t + g t) :=
  ⟨h.arc.add k.arc, fun _ ht => (h.price _ ht).add (k.price _ ht),
    fun t ht => by
      rw [add_sub_add_comm]
      exact (h.variation t ht).add (k.variation t ht)⟩

theorem sub (h : Steady w p f) (k : Steady w p g) :
    Steady w p (fun t => f t - g t) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

theorem smul {a : K → K} (h : Steady w p a) (k : Steady w q f) :
    Steady w (p+q) (fun t => a t • f t) :=
  ⟨h.arc.smul k.arc, fun _ ht => (h.price _ ht).smul (k.price _ ht),
    fun t ht => by
      rw [← sub_add_sub_cancel (a t • f t) (a t • f 0), ← smul_sub, ← sub_smul]
      exact (((h.price t ht).smul_high (k.variation t ht)).mono (by rw [add_assoc])).add
        (((h.variation t ht).smul_price k.center).mono (by rw [add_right_comm]))⟩
end Add

section Scalar
variable {f g : K → K}

theorem clear (h : Steady w p f) (hl : Low p (f 0)) :
    Clear Tabs.arc w f :=
  ⟨h.arc, arc_firm.mpr ⟨p, ⟨h.center, hl⟩, h.variation⟩⟩

theorem quiet (h : Steady w p f) {u : ℝ} (hu : u ≤ p+w) :
    Tabs.arc.Quiet u f :=
  arc_quiet.mpr ⟨h.arc, fun _ ht => (h.variation _ ht).mono hu⟩

theorem mul (h : Steady w p f) (k : Steady w q g) :
    Steady w (p+q) (fun t => f t * g t) := h.smul k

theorem mul_zero (h : Steady w 0 f) (k : Steady w 0 g) :
    Steady w 0 (fun t => f t * g t) := by
  simpa using h.mul k

theorem inv [ArcTheory] (h : Steady w p f) (hw : 0 ≤ w) (hl : Low p (f 0)) :
    Steady w (-p) (fun t => (f t)⁻¹) :=
  ⟨h.arc.inv h.price hl, fun _ ht => (h.low hw hl _ ht).inv, fun t ht => by
    have ht' := h.low hw hl t ht
    rw [inv_sub_inv' ht'.ne_zero hl.ne_zero]
    exact (((ht'.inv.mul_high (h.variation t ht).sub_symm).mul_price hl.inv)).mono
      (by linarith only)⟩

theorem sum {ι : Type} {s : Finset ι} {a : ι → K → K}
    (h : ∀ i ∈ s, Steady w p (a i)) :
    Steady w p (fun t => ∑ i ∈ s, a i t) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (const (w := w) (p := p) (c := (0:K)) .zero)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem prod {ι : Type} {s : Finset ι} {a : ι → K → K}
    (h : ∀ i ∈ s, Steady w 0 (a i)) :
    Steady w 0 (fun t => ∏ i ∈ s, a i t) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (const (w := w) (c := (1:K)) .one)
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (by simp)).mul_zero (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
end Scalar

section Matrix
variable {m n o : Type} {x y : K → n → K} {A : K → Matrix m n K}

theorem eval (h : Steady w p x) (i : n) : Steady w p (fun t => x t i) :=
  ⟨h.arc.apply i, fun t ht => (h.price t ht).apply i, fun t ht => (h.variation t ht).apply i⟩

theorem vec [Finite n] (h : ∀ i, Steady w p (fun t => x t i)) :
    Steady w p x :=
  ⟨arc_pi_iff.mpr fun i => (h i).arc,
   fun t ht => price_pi_iff.mpr fun i => (h i).price t ht,
   fun t ht => high_pi_iff.mpr fun i => (h i).variation t ht⟩

theorem entry (h : Steady w p A) (i : m) (j : n) :
    Steady w p (fun t => A t i j) :=
  ⟨h.arc.entry i j, fun t ht => (h.price t ht).entry i j,
    fun t ht => (h.variation t ht).entry i j⟩

theorem mat [Finite m] [Finite n]
    (h : ∀ i j, Steady w p (fun t => A t i j)) : Steady w p A :=
  ⟨arc_matrix_iff.mpr fun i j => (h i j).arc,
   fun t ht => price_matrix_iff.mpr fun i j => (h i j).price t ht,
   fun t ht => high_matrix_iff.mpr fun i j => (h i j).variation t ht⟩

theorem transpose [Finite m] [Finite n] (h : Steady w p A) :
    Steady w p (fun t => (A t)ᵀ) := mat fun i j => h.entry j i

variable [Finite m] [Fintype n] [Finite o]

theorem dot (h : Steady w p x) (k : Steady w q y) :
    Steady w (p+q) (fun t => x t ⬝ᵥ y t) := by
  unfold dotProduct
  apply sum
  exact fun i _ => (h.eval i).mul (k.eval i)

theorem mulVec (h : Steady w p A) (k : Steady w q x) :
    Steady w (p+q) (fun t => A t *ᵥ x t) :=
  vec fun i => (vec (x := fun t => A t i) (h.entry i)).dot k

theorem mmul {B : K → Matrix n o K} (h : Steady w p A) (k : Steady w q B) :
    Steady w (p+q) (fun t => A t * B t) :=
  mat fun i j =>
    (vec (x := fun t => A t i) (h.entry i)).dot
      (vec (x := fun t u => B t u j) fun u => k.entry u j)

variable [DecidableEq n] {M : K → Matrix n n K}

theorem det (h : Steady w 0 M) : Steady w 0 (fun t => (M t).det) := by
  simp only [Matrix.det_apply']
  apply sum
  intro σ _
  apply mul_zero (const (.intCast _))
  apply prod
  exact fun i _ => h.entry _ _

theorem adjugate (h : Steady w 0 M) : Steady w 0 (fun t => (M t).adjugate) := by
  apply mat
  intro i j
  simp only [Matrix.adjugate_apply]
  apply det
  apply mat
  intro k l
  obtain rfl | hkj := eq_or_ne k j
  · simp only [Matrix.updateRow_self, Pi.single_apply]
    split
    · exact const .one
    · exact const .zero
  · simp only [Matrix.updateRow_ne hkj]
    exact h.entry k l

theorem mat_inv [ArcTheory] (h : Steady w 0 M) (hw : 0 ≤ w)
    (hl : Low 0 (M 0).det) : Steady w 0 (fun t => (M t)⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  simpa using (h.det.inv hw hl).smul h.adjugate
end Matrix

end Steady

namespace Pair

/-- Co-pairing. -/
def gram (g : M4) (x y : K4) : K := x ⬝ᵥ (g⁻¹ *ᵥ y)

variable {g : M4}

theorem gram_smul (a b : K) (x y : K4) :
    gram g (a • x) (b • y) = a*b*gram g x y := by
  rw [gram, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul, gram, mul_assoc]

theorem gram_symm (hg : Healthy g) (x y : K4) :
    gram g x y = gram g y x := by
  unfold gram
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    hg.symm.inv.eq, dotProduct_comm]

/-- Polarization. -/
theorem polarize (hg : Healthy g) (x y : K4) :
    gram g x y =
      (2:K)⁻¹ * ((gram g x x + gram g y y) - gram g (x-y) (x-y)) := by
  have h := gram_symm hg y x
  unfold gram at *
  rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, h]
  ring

theorem coercive_zero (hg : Healthy g) {x : K4} (hx : Low 0 x) (h0 : x 0 = 0) :
    Low 0 (gram g x x) := by
  have hy : Low 0 (Fin.tail x) := by
    intro h
    exact hx (high_pi_iff.mpr (Fin.cases (by rw [h0]; exact .zero) (fun i => h.apply i)))
  convert hg.spatial_low _ hy using 1
  rw [← h0, Fin.cons_self_tail]
  rfl

theorem coercive (hg : Healthy g) {x : K4} (hx : Low p x) (h0 : x 0 = 0) :
    Low (p+p) (gram g x x) := by
  have m := ExactPrice.mon (-p)
  have h := coercive_zero hg (x := mon (-p) • x) (by simpa using m.2.smul hx) (by simp [h0])
  rw [gram_smul] at h
  intro e
  exact h (((m.1.mul m.1).mul_high e).mono (by linarith only))

private theorem half_price : ExactPrice 0 (2:K)⁻¹ := by
  have h2 : ExactPrice 0 (2:K) := by
    simpa only [map_ofNat] using ExactPrice.real (by norm_num : (2:ℝ) ≠ 0)
  simpa using h2.inv

end Pair
namespace Pair

/-- A scalar whose price is sufficiently low, controlled to relative
precision on an arc. -/
structure Cash (w p : ℝ) (f : K → K) : Prop where
  low : Low p (f 0)
  clear : Tabs.Clear arc w f

namespace Cash

variable {f g : K → K}

theorem mk' (h : Steady w p f) (hl : Low p (f 0)) :
    Cash w p f := ⟨hl, h.clear hl⟩

theorem weaken (h : Cash w p f) (hp : p ≤ q) :
    Cash w q f := ⟨h.low.mono hp, h.clear⟩

theorem steady (h : Cash w p f) (hw : 0 ≤ w) :
    ∃ l, Steady w l f ∧ Low l (f 0) := by
  obtain ⟨l, hl, hv⟩ := arc_firm.mp h.clear.2
  exact ⟨l, .of_center hw h.clear.1 hl.1 hv, hl.2⟩

theorem congr (h : Cash w p f) (hw : 0 ≤ w) (he : Set.EqOn f g delta) :
    Cash w p g := by
  obtain ⟨l, hl, hp⟩ := h.steady hw
  have he0 := he zero_mem_delta
  exact ⟨he0 ▸ h.low, (hl.congr he).clear (he0 ▸ hp)⟩

theorem mul (h : Cash w p f) (k : Cash w q g) (hw : 0 ≤ w) :
    Cash w (p+q) (fun t => f t * g t) := by
  obtain ⟨_, hl, hp⟩ := h.steady hw
  obtain ⟨_, kl, kp⟩ := k.steady hw
  exact ⟨h.low.mul k.low, (hl.mul kl).clear (hp.mul kp)⟩

theorem neg (h : Cash w p f) (hw : 0 ≤ w) :
    Cash w p (fun t => -f t) := by
  obtain ⟨_, hl, hp⟩ := h.steady hw
  exact ⟨h.low.neg, hl.neg.clear hp.neg⟩

theorem ne_zero (h : Cash w p f) (hw : 0 ≤ w) {t : K} (ht : t ∈ delta) :
    f t ≠ 0 := by
  obtain ⟨_, hl, hp⟩ := h.steady hw
  exact (hl.low hw hp t ht).ne_zero

end Cash

/-- Metric along an arc. -/
structure Pace (w : ℝ) (g : K → M4) : Prop where
  healthy : ∀ t ∈ delta, Healthy (g t)
  steady : Steady w 0 g

variable [ArcTheory] {g : K → M4} {X Y : K → K4} {d : ℝ}

omit [ArcTheory] in
theorem Pace.weaken (h : Pace w g) (hp : p ≤ w) : Pace p g :=
  ⟨h.healthy, h.steady.weaken hp⟩

theorem Pace.dual (h : Pace w g) (hw : 0 ≤ w) : Steady w 0 (fun t => (g t)⁻¹) :=
  h.steady.mat_inv hw (h.healthy 0 zero_mem_delta).det_low

theorem Pace.gram (h : Pace w g) (hw : 0 ≤ w)
    (hx : Steady w p X) (hy : Steady w q Y) :
    Steady w (p+q) (fun t => Pair.gram (g t) (X t) (Y t)) := by
  simpa [Pair.gram] using hx.dot ((h.dual hw).mulVec hy)

/-- Small null residual (below separation scale squared). -/
structure Residual (w d : ℝ) (g : K → M4) (X : K → K4) : Prop where
  steady : Steady w (d+d) (fun t => gram (g t) (X t) (X t))
  high : High (d+d) (gram (g 0) (X 0) (X 0))

/-- Relative speed control for the normalized covectors. -/
theorem cash_normal (hg : Pace w g) (hw : 0 ≤ w)
    (hs : Steady w d (fun t => X t - Y t))
    (hl : Low d (X 0 - Y 0)) (htime : X 0 0 = Y 0 0)
    (rx : Residual w d g X) (ry : Residual w d g Y) :
    Cash w (d+d) (fun t => gram (g t) (X t) (Y t)) := by
  apply Cash.mk'
  · have hs' := (rx.steady.add ry.steady).sub (hg.gram hw hs hs)
    have h := (Steady.const half_price.1).mul hs'
    rw [zero_add] at h
    exact h.congr fun t ht => (polarize (hg.healthy t ht) _ _).symm
  · have hp := hg.healthy 0 zero_mem_delta
    rw [polarize hp, sub_eq_add_neg (gram _ _ _ + _), add_comm _ (-_)]
    simpa using half_price.2.mul
      ((coercive hp hl (sub_eq_zero.mpr htime)).neg.add (rx.high.add ry.high))

omit [ArcTheory] in
theorem normed_time {Q : K4} (h : Q 0 ≠ 0) : normed Q 0 = 1 := by
  simp [normed, h]

omit [ArcTheory] in
theorem time_normed {Q : K4} (h : Q 0 ≠ 0) : Q 0 • normed Q = Q := by
  simp [normed, smul_smul, h]

theorem cash (hg : Pace w g) (hw : 0 ≤ w)
    (tx : Cash w p (fun t => X t 0)) (ty : Cash w q (fun t => Y t 0))
    (hs : Steady w d (fun t => normed (X t) - normed (Y t)))
    (hl : Low d (normed (X 0) - normed (Y 0)))
    (rx : Residual w d g (fun t => normed (X t)))
    (ry : Residual w d g (fun t => normed (Y t))) :
    Cash w (p + q + (d+d)) (fun t => gram (g t) (X t) (Y t)) := by
  have ht : normed (X 0) 0 = normed (Y 0) 0 := by
    rw [normed_time tx.low.ne_zero, normed_time ty.low.ne_zero]
  refine ((tx.mul ty hw).mul (cash_normal hg hw hs hl ht rx ry) hw).congr hw ?_
  intro t ht'
  beta_reduce
  rw [← gram_smul,
      time_normed (tx.ne_zero hw ht'), time_normed (ty.ne_zero hw ht')]

/-! ## The axial test -/

/-- A nearly meridional optical covector along an arc. -/
structure Minor (w σ b : ℝ) (g : K → M4) (x X : K → K4) : Prop where
  width : 0 ≤ w
  yaw : 0 ≤ σ
  limit : σ ≤ b/8
  pace : Pace (w + 2*σ) g
  axis : Price 0 (AxK.axis (x 0))
  time : Cash w (b/8) (fun t => X t 0)
  steady : Steady (w+2*σ) 0 (fun t => normed (X t))
  axial : High σ (normed (X 0) ⬝ᵥ AxK.axis (x 0))
  null : ∀ t ∈ delta, gram (g t) (normed (X t)) (normed (X t)) = 0

variable {σ b o : ℝ} {x : K → K4}

omit [ArcTheory] in
theorem Minor.residual (h : Minor w σ b g x X) :
    Residual w d g (fun t => normed (X t)) where
  steady := (Steady.const .zero).congr (fun t ht => (h.null t ht).symm)
  high := (h.null 0 zero_mem_delta).symm ▸ High.zero

omit [ArcTheory] in
theorem high_dot {u v : K4} (hu : High p u) (hv : Price q v) :
    High (p+q) (u ⬝ᵥ v) :=
  High.sum fun i _ => (hu.apply i).mul_price (hv.apply i)

theorem Minor.major (h : Minor w σ b g x X)
    (k : SmoothMajor w σ b o g x Y) :
    Cash w (b+o) (fun t => gram (g t) (X t) (Y t)) := by
  have hw := h.width
  have hy := h.yaw
  have hi : w ≤ w+2*σ := le_add_of_nonneg_right (by positivity)
  -- axial separation
  have sep : Low σ (normed (X 0) - normed (Y 0)) := by
    intro e
    have a := high_dot e h.axis
    rw [add_zero, sub_dotProduct] at a
    apply k.center.axial
    simpa using h.axial.sub a
  obtain ⟨d, ed⟩ := exists_exact sep.ne_zero
  have hd := ed.1.le sep
  -- precision of the major's direction
  have tm : Cash w (o+b/8) (fun t => Y t 0) :=
    ⟨k.center.low, k.arc.apply 0, k.firm⟩
  have dir : Steady (w+2*σ) 0 (fun t => normed (Y t)) := by
    refine .of_center (hw.trans hi) ?_ k.center.price
      (fun t ht => by rw [zero_add]; exact k.variation t ht)
    obtain ⟨_, st, lo⟩ := tm.steady hw
    exact (st.inv hw lo).arc.smul k.arc
  -- charge twice the separation
  have diff := h.steady.sub dir
  have hs : Steady w d (fun t => normed (X t) - normed (Y t)) :=
    .of_center hw diff.arc ed.1 fun t ht =>
      (diff.variation t ht).mono (by linarith only [hd, hy])
  refine (cash (h.pace.weaken hi) hw h.time tm hs ed.2 h.residual ?_).weaken
    (by linarith only [hd, hy, h.limit])
  have res := h.pace.gram (hw.trans hi) dir dir
  have h0 := k.center.null.mono (by linarith only [hd] : d+d ≤ 2*σ)
  exact ⟨.of_center hw res.arc h0.price fun t ht =>
    (res.variation t ht).mono (by linarith only [hd]), h0⟩

omit [ArcTheory] in
theorem Major.smooth {G : M4} {a Q : K4} (h : Major σ b o G a Q) :
    SmoothMajor w σ b o (fun _ => G) (fun _ => a) (fun _ => Q) where
  center := h
  arc := .const Q
  firm := by
    obtain ⟨p, hp⟩ := exists_exact h.low.ne_zero
    exact arc_firm.mpr ⟨p, hp, fun _ _ => by rw [sub_self]; exact .zero⟩
  variation _ _ := by rw [sub_self]; exact .zero

/-! ## Two short directions: use precision in a common frame -/

omit [ArcTheory] in
theorem high_mulVec {A : M4} {u : K4} (h : Price p A) (k : High q u) :
    High (p+q) (A *ᵥ u) :=
  high_pi_iff.mpr fun i =>
    High.sum (s := Finset.univ) fun j _ => (h.entry i j).mul_high (k.apply j)

variable {T : K → M4} {U V : K → K4}

theorem steady_mulVec_low (h : Steady w 0 T) (hw : 0 ≤ w)
    (hd : Low 0 (T 0).det) {u : K4} (hu : Low p u) :
    Low p (T 0 *ᵥ u) := by
  intro e
  have he := high_mulVec (h.mat_inv hw hd).center e
  rw [Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd.ne_zero),
    Matrix.one_mulVec, zero_add] at he
  exact hu he

theorem Minor.both (h : Minor w σ b g x X)
    (k : Minor w σ b g x Y)
    (s : Steady w 0 T) (sd : Low 0 (T 0).det)
    (e : ∀ t ∈ delta, normed (X t) = T t *ᵥ U t)
    (f : ∀ t ∈ delta, normed (Y t) = T t *ᵥ V t)
    (u : Steady (p+w) 0 U) (v : Steady (p+w) 0 V)
    (sep : Low p (U 0 - V 0)) (hp : p ≤ b/8) :
    Cash w b (fun t => gram (g t) (X t) (Y t)) := by
  obtain ⟨d, ed⟩ := exists_exact sep.ne_zero
  have hd := ed.1.le sep
  have diff : Steady w d (fun t => U t - V t) :=
    .of_center h.width (u.sub v).arc ed.1 fun t ht =>
      ((u.sub v).variation t ht).mono (by linarith only [hd])
  have hs := s.mulVec diff
  rw [zero_add] at hs
  have eq (t) (ht : t ∈ delta) :
      T t *ᵥ (U t - V t) = normed (X t) - normed (Y t) := by
    rw [e t ht, f t ht, Matrix.mulVec_sub]
  have hw : w ≤ w+2*σ := by linarith only [h.yaw]
  refine (cash (h.pace.weaken hw) h.width h.time k.time
    (hs.congr eq) ?_ h.residual k.residual).weaken (by
      linarith only [hp, hd, h.yaw, h.limit])
  rw [← eq 0 zero_mem_delta]
  exact steady_mulVec_low s h.width sd ed.2

end Pair
namespace Pair

/-! ## A frame change

Here the optical covector is given by lowering a velocity,
itself observed in a moving frame. In the frame, we have a
time normalization and a clean axial test. We're also able to
ask directly for the precision of the velocity.
-/

theorem gram_lower {g : M4} (hg : Healthy g) (x y : K4) :
    gram g x (g *ᵥ y) = x ⬝ᵥ y := by
  rw [gram, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg.det_low.ne_zero),
    Matrix.one_mulVec]

/-- From a time-normalized null velocity in the frame
to the ambient time-normalized covector. `N` has frame
vectors in its columns; `r` is the time dilation. -/
def bridge (r : K) (g N : M4) : M4 := (-r) • (g * N)

/-- Frame, and direction with its scale at one point.
We have a Cartesian covector `X` and a framed velocity `U`.
The latter has time component −1 **after** lowering
with the frame metric. -/
structure Script (r : K) (g N G : M4) (x X U : K4) (a : K) : Prop where
  time_col (i) : N i 0 = if i = 0 then r else 0
  axial_col (i) : AxK.axis x i = 3 * N i 1
  pull : Nᵀ * g * N = G
  time : (G *ᵥ U) 0 = -1
  null : U ⬝ᵥ (G *ᵥ U) = 0
  eq : X = g *ᵥ (a • (N *ᵥ U))

namespace Script
variable {r a : K} {g N G : M4} {x X U : K4}

theorem frame (h : Script r g N G x X U a) :
    Nᵀ *ᵥ X = a • (G *ᵥ U) := by
  rw [h.eq, Matrix.mulVec_smul, Matrix.mulVec_smul, ← h.pull,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

theorem dilation (h : Script r g N G x X U a) (hr : r ≠ 0) :
    X 0 = a * (-r⁻¹) := by
  have hp := congrFun h.frame 0
  rw [Pi.smul_apply, h.time, smul_eq_mul] at hp
  simp [Matrix.mulVec, dotProduct, h.time_col] at hp
  apply mul_left_cancel₀ hr
  rw [hp, mul_left_comm, mul_neg, mul_inv_cancel₀ hr]
  ring

theorem direction (h : Script r g N G x X U a) (hr : r ≠ 0) (ha : a ≠ 0) :
    normed X = bridge r g N *ᵥ U := by
  rw [normed, h.dilation hr, h.eq, Matrix.mulVec_smul, smul_smul, bridge,
    Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    mul_inv_rev, mul_assoc, inv_mul_cancel₀ ha, inv_neg, inv_inv, mul_one]

theorem null_ambient (h : Script r g N G x X U a) (hg : Healthy g) :
    gram g (normed X) (normed X) = 0 := by
  have e : X ⬝ᵥ (N *ᵥ U) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h.frame, dotProduct_comm,
      dotProduct_smul, h.null, smul_zero]
  rw [normed, gram_smul]
  nth_rw 4 [h.eq]
  rw [gram_lower hg, dotProduct_smul, e, smul_zero, mul_zero]

theorem axial_ambient (h : Script r g N G x X U a) (hr : r ≠ 0) (ha : a ≠ 0) :
    normed X ⬝ᵥ AxK.axis x = 3 * (-r) * (G *ᵥ U) 1 := by
  have e : AxK.axis x = (3:K) • (Nᵀ 1) := by
    ext i
    exact h.axial_col i
  rw [e, normed, dotProduct_comm, smul_dotProduct, dotProduct_smul]
  change (3:K) * ((X 0)⁻¹ * (Nᵀ *ᵥ X) 1) = _
  rw [h.frame, h.dilation hr, Pi.smul_apply, smul_eq_mul, mul_inv_rev, mul_assoc,
    inv_mul_cancel_left₀ ha, inv_neg, inv_inv, mul_assoc]

end Script

/-- Precision criteria in the moving frame, at a fee `p`
for the depth of the short chord (length price). -/
structure Writing (w σ b p : ℝ) (r : K) (g N G : K → M4)
    (x X U : K → K4) (a : K → K) : Prop where
  width : 0 ≤ w
  yaw : 0 ≤ σ
  lo : 2*σ ≤ p
  hi : p ≤ b/8
  dilation : ExactPrice 0 r
  pace : Pace (w + 2*σ) g
  frame : Steady (w + 2*σ) 0 N
  det : Low 0 (N 0).det
  precision : Steady (p+w) 0 U
  factor : Cash w (b/8) a
  script : ∀ t ∈ delta, Script r (g t) (N t) (G t) (x t) (X t) (U t) (a t)
  axial : High σ ((G 0 *ᵥ U 0) 1)

namespace Writing
variable {σ b : ℝ} {r : K} {g N G : K → M4}
    {x X U : K → K4} {a : K → K}
variable (h : Writing w σ b p r g N G x X U a)
include h

theorem direction (t) (ht : t ∈ delta) :
    normed (X t) = bridge r (g t) (N t) *ᵥ U t :=
  (h.script t ht).direction h.dilation.ne_zero (h.factor.ne_zero h.width ht)

theorem steady :
    Steady (w+2*σ) 0 (fun t => bridge r (g t) (N t)) := by
  simpa [bridge] using
    (Steady.const h.dilation.1.neg).smul (h.pace.steady.mmul h.frame)

theorem low : Low 0 (bridge r (g 0) (N 0)).det := by
  rw [bridge, Matrix.det_smul, Matrix.det_mul]
  simpa using (h.dilation.2.neg.pow (Fintype.card (Fin 4))).mul
    ((h.pace.healthy 0 zero_mem_delta).det_low.mul h.det)

/-- Ambient clearance. -/
theorem minor : Minor w σ b g x X where
  width := h.width
  yaw := h.yaw
  limit := by linarith only [h.lo, h.hi, h.yaw]
  pace := h.pace
  axis := price_pi_iff.mpr fun i => by
    rw [(h.script 0 zero_mem_delta).axial_col]
    simpa using (Price.ofNat 3).mul (h.frame.center.entry i 1)
  time := by
    have hr : ExactPrice 0 (-r⁻¹) := by simpa using h.dilation.inv.neg
    have cash := h.factor.mul (Cash.mk' (.const hr.1) hr.2) h.width
    rw [add_zero] at cash
    exact cash.congr h.width fun t ht => ((h.script t ht).dilation h.dilation.ne_zero).symm
  steady := by
    have s := h.steady.mulVec (h.precision.weaken (by linarith only [h.lo]))
    rw [add_zero] at s
    exact s.congr fun t ht => (h.direction t ht).symm
  axial := by
    rw [(h.script 0 zero_mem_delta).axial_ambient h.dilation.ne_zero h.factor.low.ne_zero]
    simpa using ((Price.ofNat 3).mul h.dilation.1.neg).mul_high h.axial
  null t ht := (h.script t ht).null_ambient (h.pace.healthy t ht)

variable {N' G' : K → M4} {Y U' : K → K4} {a' : K → K}

/-- Clearance when using the same ambient frame field. -/
theorem cash [ArcTheory] (k : Writing w σ b q r g N' G' x Y U' a')
    (he : Set.EqOn N N' delta)
    (sep : Low (min p q) (U 0 - U' 0)) :
    Cash w b (fun t => gram (g t) (X t) (Y t)) := by
  refine h.minor.both k.minor (h.steady.weaken (by linarith only [h.yaw]))
    h.low h.direction ?_ (h.precision.weaken ?_) (k.precision.weaken ?_)
    sep ((min_le_left ..).trans h.hi)
  · intro t ht
    rw [k.direction t ht, he ht]
  · gcongr
    exact min_le_left ..
  · gcongr
    exact min_le_right ..

end Writing
end Pair
end

/-!
# Reading through the angular checks
-/

section
namespace Pair

open ZoomCalc DSL Silo Silo.Tabs Wing Stave Skein
open scoped Matrix

variable [Zoom] {W σ b : ℝ} {c : Skein} {ρ : Type}

/-! ## Criteria -/

/-- Language for stamping optical covectors `X`, at the respective
points `x`, for each skein and each W, σ and b. -/
abbrev Language := Skein → ℝ → ℝ → ℝ → (K → K4) → (K → K4) → Prop

abbrev CartG (c : Skein) (x : K → K4) := fun t => c.b.gCart (x t)

abbrev last (w : Wing K) (z : K) (a : Coord K) : K4 := fun i => w.jac z a i 3

structure Reading (stamp : Language) (c : Skein) (W σ b : ℝ) (w : K → Wing K)
    (x : K → K4) : Prop where
  moves : Arc x
  quiet : arc.Quiet 0 (fun t => (w t).chart.pad (x t))
  bright : ∀ t ∈ delta, Bright ((w t).chart.pad (x t))
  sees : ∃ a, Lit arc x (fun t => (w t).chart) a ∧
    Range arc W (fun t => ruling (w t)) a ∧
    Steady W c.fee (fun t => (w t).warp.stretch ((w t).warp.bend (a t))) ∧
    ∀ r (g : K → K4 → M4), (∀ t, (w t).Legal r (g t)) → Snap arc r W w a
  earlier : stamp c W σ b x
    (fun t => CartG c x t *ᵥ (ruling (w t)).velocity (x t))
  later (z) {a} : Lit arc x (fun t => (w t).chart) a →
    stamp c W σ b x (fun t => CartG c x t *ᵥ last (w t) z (a t))

abbrev touches (w : K → Wing K) (x : K → K4) : Prop :=
  ∃ t ∈ delta, Bright ((w t).chart.pad (x t))

/-- Criteria on poses, readings and stamps. `shift` is a robustness
condition on what counts as a pose at an encounter. We can also use
it to build poses near a point. -/
structure Reader (stamp : Language) : Prop where
  minor {c W σ b x X} : stamp c W σ b x X → Minor W σ b (CartG c x) x X
  cash {c d W σ b x X Y} :
    stamp c W σ b x X → stamp d W σ b x Y → c.Distinct d →
      Cash W b (fun t => gram (CartG c x t) (X t) (Y t))
  cost {ρ : Type} {P : Weather ρ} {c : Skein} {W σ b w} : c.Funded w P W σ b → W ≤ b
  point {ρ : Type} {P : Weather ρ} {c : Skein} {W σ b w} :
    c.Funded w P W σ b → ∀ v x, Bright ((w v).chart.pad x) → c.Sees (W+2*σ) (fun _ => x)
  shift {ρ : Type} {P : Weather ρ} {c : Skein} {W σ b w} :
    c.Funded w P W σ b → ∀ v x, c.Sees (W+2*σ) x → touches (w ∘ v) x →
      ∀ y, Arc y → (∀ t ∈ delta, High b (y t - x t)) → c.Sees (W+2*σ) y
  read {ρ : Type} [Finite ρ] {P : Weather ρ} {c : Skein} {W σ b w} :
    c.Funded w P W σ b → ∀ v x, c.Sees (W+2*σ) x → touches (w ∘ v) x →
      Reading stamp c W σ b (w ∘ v) x

/-! ## Single probes -/

variable {stamp : Language} {P : Weather ρ} {w : (ρ → K) → Wing K}

abbrev meets (w : (ρ → K) → Wing K) (q : Probe ρ) : Prop :=
  ∃ i ∈ q.scale.dom, Bright ((w (q.visit i).1).chart.pad (q.visit i).2)

namespace Reader
variable (h : Reader stamp)
include h

theorem test (fw : c.Funded w P W σ b) {q} (hq : q ∈ P) (hm : meets w q) :
    ∃ a, q = ray a ∧ c.Sees (W+2*σ) (fun t => (a t).2) := by
  by_cases hq' : q ∈ iso (1000*b)
  · obtain ⟨a, ⟨ha, hv⟩, rfl⟩ := hq'
    obtain ⟨u, hu, bu⟩ := hm
    refine ⟨a, rfl, h.shift fw (fun _ => (a u).1) _ (h.point fw _ _ bu)
      ⟨u, hu, bu⟩ _ ha.snd (fun t ht => ?_)⟩
    have vt := mem_disc.mp (hv ht)
    have vu := mem_disc.mp (hv hu)
    exact (vt.sub_trans vu.sub_symm).snd.mono (by linarith only [fw.standard.nonneg])
  · exact fw.fair _ ⟨hq, hq'⟩ hm

theorem pose (fw : c.Funded w P W σ b) {a} (ha : ray a ∈ P) (hm : meets w (ray a)) :
    c.Sees (W+2*σ) (fun t => (a t).2) := by
  obtain ⟨_, e, hp⟩ := h.test fw ha hm
  cases e
  exact hp

variable [Finite ρ]

theorem reading_ray (fw : c.Funded w P W σ b) {a} (ha : ray a ∈ P)
    (hm : meets w (ray a)) :
    Reading stamp c W σ b (fun t => w (a t).1) (fun t => (a t).2) :=
  h.read fw _ _ (h.pose fw ha hm) hm

theorem reading_point (fw : c.Funded w P W σ b) {v x}
    (hx : Bright ((w v).chart.pad x)) :
    Reading stamp c W σ b (fun _ => w v) (fun _ => x) :=
  h.read fw _ _ (h.point fw _ _ hx) ⟨0, zero_mem_delta, hx⟩

theorem ready (fw : c.Funded w P W σ b) :
    Ready P W (fun v => ruling (w v)) := by
  intro q hq
  by_cases hm : meets w q
  · obtain ⟨a, rfl, _⟩ := h.test fw hq hm
    have hr := h.reading_ray fw hq hm
    obtain ⟨l, lit, rg, _⟩ := hr.sees
    exact ⟨.inr hr.quiet, fun _ => ⟨l, lit, rg⟩⟩
  · exact ⟨.inl (fun i hi hi' => hm ⟨i, hi, hi'⟩),
      fun ho => (hm ⟨_, (fw.valid q hq).root, ho⟩).elim⟩

end Reader

theorem dark_zero : ¬Bright 0 := fun h => (lt_irrefl _ h.pos)

variable {r : Gear}
  {cs : Bool → Skein} {s : (ρ → K) → Stave K} {m : (ρ → K) → Mast}
  {g : (ρ → K) → K4 → M4}

theorem dark_mark (hs : Bill cs P r W σ g s m) (v x) : ¬ Bright ((m v).mark x) := by
  rw [(hs.mast.legal v).untiled hs.untiled]
  exact dark_zero

theorem quiet_zero {s : Tabs.Scale} (hs : s.Legal) : s.Quiet 0 (fun _ => 0) := by
  refine ⟨hs.const _, fun _ _ => ?_, fun _ _ => ⟨1, zero_lt_one, fun _ _ => ?_⟩⟩
  · rw [sub_self]; exact .zero
  · rw [sub_self]; exact .zero

namespace Reader
variable (h : Reader stamp) [Finite ρ]
include h

theorem solo [Tabs.Theory] (hs : Bill cs P r W σ g s m) : Solo P r W g s m := by
  intro q hq
  by_cases hi : q ∈ iso (1000 * r.b)
  · exact solo_iso hs.quality hs.mast (h.cost (hs.funded false)) q hi
  have hl := (hs.funded false).valid q hq
  refine ⟨hs.nominal q ⟨hq, hi⟩, ?_, fun hx => (dark_mark hs _ _ hx).elim,
    fun hx => (dark_mark hs _ _ hx).elim, fun e => (h.ready (hs.funded e) q hq).pad, ?_⟩
  · simp only [fun v => (hs.mast.legal v).untiled hs.untiled, Pi.zero_apply]
    exact quiet_zero hl
  · intro e hb
    have hm : meets (fun v => (s v).wing e) q := ⟨_, hl.root, hb⟩
    obtain ⟨a, rfl, _⟩ := h.test (hs.funded e) hq hm
    obtain ⟨l, lit, _, _, snap⟩ := (h.reading_ray (hs.funded e) hq hm).sees
    exact ⟨l, lit, snap r _ fun _ => (hs.quality.legal _).wing e⟩

end Reader

/-! ## Stretch coupons -/

abbrev stretchAt (w : Wing K) (a : Coord K) := w.warp.stretch (w.warp.bend a)

/-- We can admit the stretch function composed with a scalar sensor.
For liftability just use that the scalar stretch has been admitted
(and cut off using pad). The issue then is the probes; it's enough
to calculate these on chosen lifts. -/
theorem Reader.coupon [Finite ρ] [Tabs.Theory] [ChartTheory]
    (h : Reader stamp) (fw : c.Funded w P W σ b) :
    c.Coupon (fun v => ruling (w v)) P W := by
  intro L hL u hu band n
  simp only [div_eq_mul_inv]
  let mark : State ρ → KC := fun z => flare (n+1) ((w z.1).chart.pad z.2)
  have hi := (h.ready fw).installed fw.standard fw.valid band
  have hm : Cue P mark := hi.pad (n+1)
  obtain ⟨f, hf, he⟩ := hi.stretch (n+1)
  change Cue P (f ()) at hf
  let F : State ρ → KC := fun z => mark z * u ((f () z).re * L⁻¹)
  have eq (v x a) (hb : Bright ((w v).chart.light a)) (hx : (w v).chart.pos a = x) :
      F (v, x) = mark (v, x) * u (stretchAt (w v) a * L⁻¹) := by
    unfold F
    by_cases hz : mark (v, x) = 0
    · rw [hz, zero_mul, zero_mul]
    subst x
    unfold mark at hz
    rw [(fw.standard.chart.legal v).pad_at hb.pos] at hz
    have : f () (v, (w v).chart.pos a) = (stretchAt (w v) a : KC) :=
      (he () v a hz).symm
    rw [this, KC.ofK_re]
  refine ⟨fun _ => F, ⟨?_, ?_⟩, ?_⟩
  · exact hm.lifts.mul (hu.lifts.comp
      (hf.lifts.re.mul (.const L⁻¹)) (Set.mapsTo_univ _ _))
  · intro q hq
    by_cases meet : meets w q
    · obtain ⟨a, rfl, _⟩ := h.test fw hq meet
      obtain ⟨l, lit, _, st, _⟩ := (h.reading_ray fw hq meet).sees
      change Arc (fun t => F (a t))
      have st' := st.mul (Steady.const hL)
      rw [add_neg_cancel] at st'
      refine ((hm.ray hq).mul ((hu.hol _) st'.arc
        (st'.quiet (by rw [zero_add])).2.1)).congr ?_
      exact fun t ht => (eq _ _ _ (lit t ht).1 (lit t ht).2).symm
    · have legal := fw.valid q hq
      have zero (i) (hmem : i ∈ q.scale.dom) : F (q.visit i) = 0 := by
        have : mark (q.visit i) = 0 := by
          by_contra hz
          exact meet ⟨i, hmem, visible_iff.mp ⟨_, hz⟩⟩
        unfold F
        rw [this, zero_mul]
      exact ⟨legal.congr (legal.const _) fun _ hi => congrArg KC.re (zero _ hi).symm,
        legal.congr (legal.const _) fun _ hi => congrArg KC.im (zero _ hi).symm⟩
  · intro _ v a ha
    change flare n ((w v).chart.light a) ≠ 0 at ha
    change _ = F (v, (w v).chart.pos a)
    have hb := visible_iff.mp ⟨_, ha⟩
    rw [eq v _ a hb rfl]
    unfold mark
    rw [(fw.standard.chart.legal v).pad_at (Bright.pos hb),
      flare_one (flare_nonzero ha).le, one_mul]

/-! ## Encounters with a later short pen -/

theorem speed_gram {w : Wing K} {z : K} {a : Coord K} {x : K4}
    {g : K4 → M4} {G : M4} (u : K4 → K4)
    (hx : w.hit z a = x) (he : g x = G) (hg : Healthy G) :
    w.speed u g z a = -gram G (G *ᵥ last w z a) (G *ᵥ u x) := by
  rw [gram_symm hg, gram_lower hg, dotProduct_comm]
  simp only [speed, hx, he]

private theorem gate_congr {f g : K → K} (h : arc.Gate f) (he : Set.EqOn f g delta) :
    arc.Gate g := by
  rcases h with h | h
  · exact .inl fun i hi => he hi ▸ h i hi
  · obtain ⟨ha, hv⟩ := arc_quiet.mp h
    exact .inr (arc_quiet.mpr ⟨ha.congr he, fun i hi => by
      rw [← he hi, ← he zero_mem_delta]
      exact hv i hi⟩)

/-- Point check or special probe. -/
def trial (P : Weather ρ) (b : ℝ) (v : K → ρ → K) (x : K → K4) : Prop :=
  (∃ a y, v = (fun _ => a) ∧ x = fun _ => y) ∨
    ray (fun t => (v t, x t)) ∈ P \ iso (1000*b)

theorem Reader.reading_trial [Finite ρ] (h : Reader stamp)
    (fw : c.Funded w P W σ b) {v x} (ht : trial P b v x)
    (hb : Bright ((w (v 0)).chart.pad (x 0))) :
    Reading stamp c W σ b (w ∘ v) x := by
  rcases ht with ⟨_, _, rfl, rfl⟩ | ht
  · exact h.reading_point fw hb
  · exact h.reading_ray fw ht.1 ⟨_, zero_mem_delta, hb⟩

/-- Earlier ruling service, to use against one later short wing. -/
def service (stamp : Language) (c : Skein) (w : (ρ → K) → Wing K)
    (P : Weather ρ) (W σ b : ℝ) (d : (ρ → K) → Ruling) : Prop :=
  ∀ ⦃v x⦄, trial P b v x → Reading stamp c W σ b (w ∘ v) x →
    Bright ((d (v 0)).chart.pad (x 0)) →
      ∀ X, stamp c W σ b x X →
        Cash W b (fun t => gram (CartG c x t) (X t)
          (CartG c x t *ᵥ (d (v t)).velocity (x t)))

theorem hit (hs : Bill cs P r W σ g s m) (v e z a) :
    ((s v).wing e).hit z a = ((s v).wing e).chart.pos a := by
  simp [Wing.hit, enter, (((hs.quality.legal v).wing e).plain hs.untiled).skew]

namespace Reader
variable (h : Reader stamp) [Finite ρ] {d : (ρ → K) → Ruling}
  (hs : Bill cs P r W σ g s m)
  (agree : ∀ e, (cs e).Agrees (fun v => (s v).wing e) g)
  (srv : ∀ e, service stamp (cs e) (fun v => (s v).wing e) P W σ r.b d)
include h hs agree

section
include srv

theorem speed_cash (e : Bool) (z : K) {v x} (ht : trial P r.b v x)
    (hb : Bright (((s (v 0)).wing e).chart.pad (x 0)))
    (hd : Bright ((d (v 0)).chart.pad (x 0))) {a}
    (lit : Lit arc x (fun t => ((s (v t)).wing e).chart) a) :
    Cash W r.b (fun t => ((s (v t)).wing e).speed (d (v t)).velocity (g (v t)) z (a t)) := by
  have rd := h.reading_trial (hs.funded e) ht hb
  have paid := srv e ht rd hd _ (rd.later z lit)
  have hw := (hs.funded e).width
  refine (paid.neg hw).congr hw fun t ht' => ?_
  have eq := (hit hs _ _ z _).trans (lit t ht').2
  have bt := rd.bright t ht'
  exact (speed_gram _ eq (agree e _ _ bt) ((hs.funded e).healthy _ _ bt)).symm

theorem cross_of_service (ready : Ready P W d) :
    Cross P r W g s m (fun v => (d v).chart) (fun v => (d v).velocity) := by
  apply cross_of_no_ride (hs.funded false).valid
  · intro e v a ha hd
    have hb := ((hs.quality.legal v).wing e).chart.pad_at ha.pos
    have paid := h.speed_cash hs agree srv e 0
      (.inl ⟨v, _, rfl, rfl⟩) (hb.symm ▸ ha) hd (a := fun _ => a)
      (fun _ _ => ⟨ha, rfl⟩)
    exact .inl (paid.low.mono (by linarith only [(hs.funded e).standard.nonneg]))
  · exact fun _ _ _ hb => (dark_mark hs _ _ hb).elim
  · intro q hq
    refine ⟨?_, fun hb => (dark_mark hs _ _ hb).elim⟩
    intro e z _ hb
    have hm : meets (fun v => (s v).wing e) q :=
      ⟨_, ((hs.funded e).valid q hq.1).root, hb⟩
    obtain ⟨a, rfl, _⟩ := h.test (hs.funded e) hq.1 hm
    have ht : trial P r.b (fun t => (a t).1) (fun t => (a t).2) := .inr hq
    obtain ⟨l, lit, _⟩ := (h.reading_trial (hs.funded e) ht hb).sees
    have eq (t) (ht' : t ∈ delta) :
        ((s (a t).1).wing e).hit z (l t) = (a t).2 :=
      (hit hs ..).trans (lit t ht').2
    refine ⟨l, lit, gate_congr (ready _ hq.1).pad ?_, fun hd => ?_⟩
    · exact fun t h => congrArg _ (eq t h).symm
    · exact (h.speed_cash hs agree srv e z ht hb ((eq _ zero_mem_delta) ▸ hd) lit).clear

end

theorem cross {c : Skein} (fund : c.Funded w P W σ r.b)
    (distinct : ∀ e, (cs e).Distinct c) :
    Cross P r W g s m (fun v => (w v).chart) (fun v => (ruling (w v)).velocity) := by
  refine h.cross_of_service hs agree ?_ (h.ready fund)
  intro e v x ht _ hd X hx
  have mark := (h.reading_trial fund ht hd).earlier
  have eq : CartG c x = CartG (cs e) x := by unfold CartG; rw [(distinct e).same]
  rw [eq] at mark
  exact h.cash hx mark (distinct e)

theorem cross_hem [ArcTheory] (ready : Ready P W d)
    (hem : ∀ e, ∃ occ, Occupies (fun v => (s v).wing e) occ ∧
      Hem P W σ r.b (cs e).b.gCart occ d) :
    Cross P r W g s m (fun v => (d v).chart) (fun v => (d v).velocity) := by
  refine h.cross_of_service hs agree ?_ ready
  intro e v x ht rd hd X hx
  obtain ⟨_, occ, k⟩ := hem e
  have here := fun t ht => occ _ _ (rd.bright t ht)
  refine ((h.minor hx).major (o := 0) ?_).weaken (by rw [add_zero])
  rcases ht with ⟨_, _, rfl, rfl⟩ | ht
  · exact (k.point (here _ zero_mem_delta) hd).smooth
  · exact k.smooth ht rd.moves here hd

end Reader

/-! ## Encounters with an earlier short pen

This time we also need to allow the slight shifts (from the wing
patch coordinates to the core coordinates), and to allow a sail.
-/

/-- Tiny displacement at any patch offset. -/
theorem tiny [ChartTheory] [Finite ρ] (hq : Stave.Quality r g s)
    {e : Bool} {v a} (hb : Bright (((s v).wing e).chart.light a)) (z : K) :
    High r.b (((s v).wing e).hit z a - ((s v).wing e).chart.pos a) := by
  have hv := (hq.legal v).valid
  have hr := hv.η_nonneg.trans hv.η_le
  have q := (hq.wing e).chart.chartVision hr hr
  have hp := ((hq.legal v).wing e).diagram.skew z a
  have ha : (v, ((s v).wing e).enter z a) ∈ disc (r.b+r.b) (v, a) := by
    rw [disc_prod]
    refine ⟨mem_disc_self .., ?_⟩
    rw [mem_disc, enter, add_sub_cancel_left]
    exact hp.high (by linarith only [hr, hv.lt_pitch])
  exact (mem_disc.mp (q.maps_embark le_rfl (visible_iff.mpr hb) ha)).snd

theorem price_unit_interval {a : K} (ha : a ∈ Set.Icc 0 1) : Price 0 a :=
  Price.one.of_abs_le (by rw [abs_of_nonneg ha.1, abs_one]; exact ha.2)

namespace Reader

variable (h : Reader stamp) [Finite ρ] [ArcTheory]
  {occ : Set (State ρ)} (fw : c.Funded w P W σ r.b)
  (agree : c.Agrees w g) (ho : Occupies w occ)
  (solo : Solo P r W g s m) (qual : Stave.Quality r g s)
  (lapel : Lapel P W σ r c.b.gCart occ s m)

theorem persists (fw : c.Funded w P W σ b) {v x y}
    (hb : Bright ((w v).chart.pad x)) (he : High b (y-x)) :
    Bright ((w v).chart.pad y) := by
  have pair : High b ((v, y)-(v, x)) :=
    high_prod_iff.mpr ⟨by change High b (v-v); rw [sub_self]; exact .zero, he⟩
  have near := (fw.standard.chart.pad.hol (v, x)).high_sub_disc
    (fun a _ => price_unit_interval ((fw.standard.chart.legal a.1).pad a.2))
    (mem_disc.mpr pair) (mem_disc_self ..) pair
  rw [zero_add, sub_self] at near
  exact hb.congr near

include h fw ho lapel

theorem sail_cash {v x} (ht : trial P r.b v x)
    (hb : Bright ((w (v 0)).chart.pad (x 0)))
    (hm : Bright ((m (v 0)).mark (x 0))) :
    Cash W (r.b - r.pitch)
      (fun t => (s (v t)).sail.speed (ruling (w (v t))).velocity (x t)) := by
  have rd := h.reading_trial fw ht hb
  have here := fun t ht => ho _ _ (rd.bright t ht)
  have major : SmoothMajor W σ r.b (-r.pitch) (CartG c x) x
      (fun t => (s (v t)).sail.freq (x t)) := by
    rcases ht with ⟨_, _, rfl, rfl⟩ | ht
    · exact (lapel.sail (here _ zero_mem_delta) hm).smooth
    · exact lapel.sail_smooth ht rd.moves here hm
  rw [sub_eq_add_neg]
  refine ((h.minor rd.earlier).major major).congr fw.width fun t ht => ?_
  have hg := fw.healthy _ _ (rd.bright t ht)
  exact (gram_symm hg _ _).trans (gram_lower hg _ _)

include agree

omit [Finite ρ] ho lapel in
theorem wing_cash (v : K → ρ → K) (y : K → K4) (a : K → Coord K)
    (e : Bool) (z : K) (he : ∀ t ∈ delta, ((s (v t)).wing e).hit z (a t) = y t)
    (rd : Reading stamp c W σ r.b (w ∘ v) y)
    (major : SmoothMajor W σ r.b 0 (CartG c y) y
      (fun t => CartG c y t *ᵥ last ((s (v t)).wing e) z (a t))) :
    Cash W r.b (fun t => ((s (v t)).wing e).speed
      (ruling (w (v t))).velocity (g (v t)) z (a t)) := by
  have paid := (h.minor rd.earlier).major major
  rw [add_zero] at paid
  refine (paid.neg fw.width).congr fw.width fun t ht => ?_
  have hb := rd.bright t ht
  have hg := fw.healthy _ _ hb
  exact (congrArg Neg.neg (gram_symm hg _ _)).trans
    (speed_gram _ (he t ht) (agree _ _ hb) hg).symm

include qual

theorem wing_point (v a e) (hb : Bright (((s v).wing e).chart.light a))
    (hd : Bright ((w v).chart.pad (((s v).wing e).chart.pos a))) :
    Low r.b (((s v).wing e).speed (ruling (w v)).velocity (g v) 0 a) := by
  have he : ((s v).wing e).hit 0 a = ((s v).wing e).chart.pos a := by
    rw [Wing.hit, (((qual.legal v).wing e).diagram.enter_zero a)]
  exact (h.wing_cash fw agree _ _ _ e 0 (fun _ _ => he)
    (h.reading_point fw hd) (lapel.wing e (ho _ _ hd) hb rfl).smooth).low

include solo
variable [ChartTheory]

theorem cross_lapel :
    Cross P r W g s m (fun v => (w v).chart) (fun v => (ruling (w v)).velocity) := by
  apply cross_of_no_ride fw.valid
  · intro e v a hb hd
    exact .inl ((h.wing_point fw agree ho qual lapel v a e hb hd).mono
      (by linarith only [fw.standard.nonneg]))
  · intro v x hb hm
    exact (h.sail_cash fw ho lapel (.inl ⟨v, x, rfl, rfl⟩) hb hm).low
  intro q hq
  by_cases meet : meets w q
  · -- The short wing is in sight. Thus we get a pose.
    obtain ⟨test, rfl, pose⟩ := h.test fw hq.1 meet
    let v := fun t => (test t).1
    let x := fun t => (test t).2
    have rd := h.read fw v x pose meet
    constructor
    · -- Pick the lifts supplied by the lapel; shift the pose to the offset.
      intro e z hz hb
      obtain ⟨a, lit, arc_y, major⟩ := lapel.wing_smooth (v := v) (x := x) hq rd.moves
        (fun t ht => ho _ _ (rd.bright t ht)) e hz hb
      let y := fun t => ((s (v t)).wing e).hit z (a t)
      have near (t) (ht : t ∈ delta) : High r.b (y t - x t) := by
        rw [← (lit t ht).2]
        exact tiny qual (lit t ht).1 z
      have see_y := h.shift fw v x pose meet y arc_y near
      have rd' := h.read fw v y see_y
        ⟨0, zero_mem_delta, persists fw (rd.bright 0 zero_mem_delta) (near 0 zero_mem_delta)⟩
      exact ⟨a, lit, .inr rd'.quiet, fun _ =>
        (h.wing_cash fw agree v y a e z (fun _ _ => rfl) rd'
          (major fun t ht => ho _ _ (rd'.bright t ht))).clear⟩
    · have ht : trial P r.b v x := .inr hq
      exact fun hb => .inr ⟨.inr rd.quiet, fun hd => (h.sail_cash fw ho lapel ht hd hb).clear⟩
  · -- Short pad is dim throughout, hence also at the tiny shifts.
    constructor
    · intro e z _ hb
      obtain ⟨a, lit, _⟩ := (solo q hq.1).see e hb
      have dark (i) (hi : i ∈ q.scale.dom) :
          ¬ Bright ((w (q.visit i).1).chart.pad (((s (q.visit i).1).wing e).hit z (a i))) :=
        fun bright => meet ⟨i, hi, persists fw bright (by
          have eq : _ = (q.visit i).2 := (lit i hi).2
          rw [← eq]
          exact (tiny qual (lit i hi).1 z).sub_symm)⟩
      exact ⟨a, lit, .inl dark, fun hb => (dark _ (fw.valid q hq.1).root hb).elim⟩
    · exact fun _ => .inl fun i hi hd => (meet ⟨i, hi, hd⟩).elim

end Reader

/-! ## Glass: a velocity reading suffices -/

open Pen.Glass

structure Lantern : Prop where
  pitch {c : Skein} : c.Spun → 0 ≤ c.pitch
  read {c : Skein} : c.Spun → ∀ ω, 0 ≤ ω → ω ≤ 3.5*c.pitch →
    ∀ w, (∀ t, c.Holds (w t)) → (∀ t, (w t).chart.Legal) →
    ∀ x, c.Sees ω x → touches w x →
      arc.Quiet 0 (fun t => (w t).chart.pad (x t)) ∧
      ∃ a, Lit arc x (fun t => (w t).chart) a ∧
        Steady ω (-(c.pitch/2)) (fun t => difZ (w t).chart.pos (a t) (0, 1))

namespace Lantern

theorem wind (h : Lantern) {s : K → Stave K} {e : Bool} {x : K → K4}
    {ω} (hp : c.Spun) (ho : 0 ≤ ω) (hw : ω ≤ 3.5*c.pitch)
    (hold : ∀ t, c.Holds ((s t).wing e)) (legal : ∀ t, ((s t).wing e).chart.Legal)
    (see : c.Sees ω x) (meet : touches (fun t => (s t).wing e) x) :
    arc.Quiet 0 (fun t => Gate (s t) (some e) (x t)) ∧
      ∀ τ (g : K → K4 → M4), Steady ω (-(c.pitch/2)) (fun t => Pen.Glass.V τ (g t) (s t) (some e) (x t)) := by
  obtain ⟨q, a, l, st⟩ := h.read hp ω ho hw _ hold legal _ see meet
  refine ⟨q, fun τ g => st.neg.congr fun t ht => ?_⟩
  beta_reduce

  rw [← (l t ht).2, V_pos (legal t) (l t ht).1.pos]

theorem tame_of_small_change {u : K → K} {p : ℝ}
    (h : ∀ t ∈ delta, High p (u t - u 0)) :
    Tame p u := by
  by_cases hl : Low p (u 0)
  · obtain ⟨d, hd⟩ := exists_exact hl.ne_zero
    have le := hd.1.le hl
    exact .inr ⟨d, fun t ht => by simpa using hd.add ((h t ht).mono le)⟩
  · exact .inl fun t ht => by simpa using ((h t ht).add (not_low_iff.mp hl)).price

theorem probe (h : Lantern) :
    ∀ {s : K → Stave K} {x p : K → K4}
    {e pitch : ℝ} {band : K} {c : Bool → Skein},
    (∀ t, (s t).sail.flag = 0) →
    (∀ j, (c j).Spun) → (∀ t j, (c j).Holds ((s t).wing j)) →
    (∀ t j, ((s t).wing j).chart.Legal) →
    (∀ j, (c j).pitch = pitch) →
    (∀ j, (∃ t ∈ delta, Bright (((s t).wing j).chart.pad (x t))) →
      (c j).Sees (3.5 * pitch) x) →
    ExactPrice (3 * pitch) band →
    Arc p → ExactPrice e (p 0) →
    (∀ t ∈ delta, High (e + 3.5 * pitch) (p t - p 0)) →
    ∀ τ g, Pen.Glass.Probe e τ g s (fun _ _ => band) x p := by
  intro s x p e r band coils empty spun hold legal pitch see hb ha hp hv τ g
  have hr : 0 ≤ 3.5*r := by
    rw [← pitch false]
    exact mul_nonneg (by norm_num) (h.pitch (spun false))
  have st : Steady (3.5*r) e p := .of_center hr ha hp.1 hv
  refine ⟨ha, fun t ht => ⟨st.price t ht, st.low hr hp.2 t ht⟩, ?_⟩
  rintro (_ | j)
  · exact .inl fun t _ => by simp [Gate, empty]
  by_cases hm : touches (fun t => (s t).wing j) x
  · obtain ⟨q, d⟩ := h.wind (spun j) hr (by rw [pitch]) (fun t => hold t j)
      (fun t => legal t j) (see j hm) hm
    have sd := st.dot (d τ g)
    rw [pitch] at sd
    exact .inr ⟨q.1, fun t _ => price_unit_interval ((legal t j).pad _),
      .const _, sd.arc, _, fun _ _ => hb,
      tame_of_small_change fun t ht => (sd.variation t ht).mono (by linarith only)⟩
  · refine .inl fun t ht => le_of_not_ge (fun he => hm ⟨t, ht, 1/8, by norm_num, ?_⟩)
    rw [map_div₀, map_one, map_ofNat]
    exact he

end Lantern
end Pair
end

namespace Pair
open ZoomCalc DSL Silo

/-- It suffices to supply readers and lanterns. -/
theorem reduce [Tabs.Theory] [ArcTheory] [ChartTheory]
    (readers : ∀ [Zoom], ∃ stamp, Reader stamp)
    (lanterns : ∀ [Zoom], Lantern) :
    Pair where
  ready fw := Exists.elim readers fun _ r => r.ready fw
  coupon fw := Exists.elim readers fun _ r => r.coupon fw
  solo hs := Exists.elim readers fun _ r => r.solo hs
  cross hs he := Exists.elim readers fun _ r => r.cross hs he
  cross_hem hs he := Exists.elim readers fun _ r => r.cross_hem hs he
  cross_lapel fw he ho hs hq hl := Exists.elim readers fun _ r => r.cross_lapel fw he ho hs hq hl
  glass_arc hp hold legal see meet := by
    have h := lanterns.wind hp le_rfl
      (mul_nonneg (by norm_num) (lanterns.pitch hp)) hold legal see meet
    exact ⟨h.1, fun τ g => (h.2 τ g).arc⟩
  glass_probe := lanterns.probe

end Pair

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo
