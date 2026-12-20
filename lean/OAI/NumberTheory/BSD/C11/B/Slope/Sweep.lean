module
public import OAI.NumberTheory.BSD.C11.B.Slope.Mesh
public import OAI.NumberTheory.BSD.C11.B.Slope.Slice
import OAI.NumberTheory.BSD.C10.Variation.SamplerCalc
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace OAI.NumberTheory.BSD.C11.Slope
open C10 QHerm DualVariation

/-! Lower bounds in the collapse limit -/

def Lower (a : ℝ) (f : Step → ℝ) : Prop :=
  ∃ g : Step → ℝ, Tendsto g steps (𝓝 a) ∧ ∀ᶠ p in steps, g p ≤ f p

namespace Lower

variable {a b : ℝ} {f g : Step → ℝ}

lemma of_tendsto (h : Tendsto f steps (𝓝 a)) : Lower a f :=
  ⟨f,h,.of_forall fun _ => le_rfl⟩

lemma mono (hf : Lower a f) (h : ∀ᶠ p in steps, f p ≤ g p) : Lower a g := by
  obtain ⟨_,t,e⟩ := hf
  exact ⟨_, t, (e.and h).mono fun _ hh => hh.1.trans hh.2⟩

lemma congr (hf : Lower a f) (h : ∀ p, f p = g p) : Lower a g :=
  funext h ▸ hf

lemma weaken (hf : Lower a f) (h : b ≤ a) : Lower b f := by
  obtain ⟨g,t,e⟩ := hf
  rw [show b = a - (a-b) by ring]
  exact ⟨_, t.sub_const (a-b), e.mono fun _ he =>
    (sub_le_self _ (sub_nonneg.mpr h)).trans he⟩

lemma add (hf : Lower a f) (hg : Lower b g) : Lower (a + b) (fun p => f p + g p) := by
  obtain ⟨_,tf,ef⟩ := hf
  obtain ⟨_,tg,eg⟩ := hg
  exact ⟨_,tf.add tg,(ef.and eg).mono fun _ h => add_le_add h.1 h.2⟩

lemma mul (hf : Lower a f) (hb : 0 ≤ b) : Lower (b*a) (fun p => b*f p) := by
  obtain ⟨_,t,e⟩ := hf
  exact ⟨_,t.const_mul b,e.mono fun _ h => mul_le_mul_of_nonneg_left h hb⟩

lemma sum {ι : Type*} [Fintype ι] {x : ι → ℝ} {F : ι → Step → ℝ}
    (h : ∀ i, Lower (x i) (F i)) : Lower (∑ i, x i) (fun p => ∑ i, F i p) := by
  choose g t e using h
  exact ⟨_, tendsto_finsetSum _ (fun i _ => t i),
    (eventually_all.mpr e).mono fun _ he => Finset.sum_le_sum fun i _ => he i⟩

lemma le (hf : Lower a f) (hg : Tendsto g steps (𝓝 b)) (h : ∀ᶠ p in steps, f p ≤ g p) :
    a ≤ b := by
  obtain ⟨_,t,e⟩ := hf.mono h
  exact le_of_tendsto_of_tendsto t hg e

end Lower

namespace Mesh

variable (m : Mesh)

abbrev Cell := Option (Fin m.n) × Bool

def lo (N : ℝ) (c : m.Cell) := if c.2 then m.near c.1 else -m.far N c.1
def hi (N : ℝ) (c : m.Cell) := if c.2 then m.far N c.1 else -m.near c.1
def z (c : m.Cell) := σ c.2 * m.score c.1

lemma sum_cell (f : m.Cell → ℝ) :
    ∑ c, f c = ∑ i, (f (i,true) + f (i,false)) := by simp [Fintype.sum_prod_type]

lemma telescope (N : ℝ) (f : Bool → ℝ → ℝ) :
    ∑ c, (f c.2 (m.lo N c) - f c.2 (m.hi N c)) =
      (f true 0 - f false 0) - (f true N - f false (-N)) := by
  have t := m.tele_far N (fun y => f true y - f false (-y))
  rw [neg_zero] at t
  rw [m.sum_cell, ← t]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [lo, hi, Bool.false_eq_true, ↓reduceIte]
  ring

lemma total_neg (N : ℝ) :
    ∑ c, (m.hi N c - m.lo N c) * η c.2 = N := by
  simpa [sub_mul, sub_eq_add_neg, add_mul, add_comm] using m.telescope N (fun s y => -y * η s)

lemma grid {N : ℝ} (h : m.radius < N) : Grid N (m.lo N) (m.hi N) where
  pos := lt_of_le_of_lt m.radius_nonneg h
  left := by
    have hN := m.radius_nonneg.trans h.le
    rintro ⟨i,_|_⟩
    · exact neg_le_neg (m.far_le h i)
    · exact (neg_nonpos.mpr hN).trans (m.near_nonneg i)
  right := by
    have hN := m.radius_nonneg.trans h.le
    rintro ⟨i,_|_⟩
    · exact (neg_nonpos.mpr (m.near_nonneg i)).trans hN
    · exact m.far_le h i
  lt := by
    rintro ⟨i,_|_⟩
    · exact neg_lt_neg (m.near_lt h i)
    · exact m.near_lt h i
  tele f := by simpa using m.telescope N (fun _ => f)

end Mesh

variable {ι : Type} [Fintype ι] {L : Type*} [RankLat L]
  {D : QDegree ι L} {W : QCol ι → ℝ → Penalty L → ℝ}
  {J : Type*} [Fintype J]

structure Charge (D : QDegree ι L) (J : Type*) where
  U : J → L
  b : J → ℝ
  reg : ∀ j, D.reg (U j)
  nn : ∀ j, 0 ≤ b j

namespace Charge
variable (Q : Charge D J)

def reward : Penalty L := Penalty.ofFamily Q.b Q.U

lemma reward_reg : ∀ S ∈ Q.reward, D.reg S := by
  intro S h
  obtain ⟨j,rfl⟩ := (Penalty.mem_ofFamily ..).mp h
  exact Q.reg j

lemma reward_sum (f : L → ℝ) :
    Q.reward.sum f = ∑ j, Q.b j * f (Q.U j) := by
  simp only [reward, Penalty.ofFamily_sum, max_eq_left (Q.nn _)]

def val (X : QHerm ι) (f : ℝ) (y : L) : ℝ :=
  ⟪D.d y, X⟫ + f * len y + ∑ j, Q.b j * len (y ⊓ Q.U j)

def Best (X : QHerm ι) (f : ℝ) (y : L) : Prop :=
  ∀ z, D.reg z → Q.val X f z ≤ Q.val X f y

end Charge

abbrev Collapse.atStep {x : QCol ι} (C : Collapse x) (p : Step) :
    Sampler (QCol ι × ℝ) := C.μ p.1

namespace Slice
variable (I : Slice D W) (m : Mesh) {a : ℝ} {X : QHerm ι} {x : QCol ι}
  (R : Ray a X x) (C : Collapse x) (Q : Charge D J) (f : Bool → ℝ)

def bid (c : m.Cell) : Bid ι L where
  v := R.v I.g (m.z c)
  f := f c.2
  reward := Q.reward
  cost := Q.val X (f c.2) (I.endpt c.2) - Q.val X (f c.2) I.A

lemma valid (h : ∀ s, Q.Best X (f s) (I.endpt s)) (c : m.Cell) (p : Step) :
    Valid a D X (C.atStep p) I.A (I.bid m R Q f c) where
  reg := Q.reward_reg
  bound y hy := by
    dsimp only [bid]
    simpa only [Charge.val, Q.reward_sum, inner_sub_left, mul_sub,
      Finset.sum_sub_distrib, add_sub_add_comm] using
      sub_le_sub (h c.2 y hy) (le_refl (Q.val X (f c.2) I.A))
  der := C.deriv _ _

def bill (p : Step) : ℝ :=
  (∑ c, term W a X (C.atStep p) p.2 I.A I.B (m.lo p.2 c) (m.hi p.2 c)
    (I.bid m R Q f c)) + p.2 * ⟪D.d I.B - D.d I.A, X⟫

def der (c : m.Cell) (p : Step) : ℝ :=
  let l := (C.atStep p).D (R.T I.g (m.z c))
  l (I.ex c.2 (m.lo p.2 c) p.2) - l (I.ex c.2 (m.hi p.2 c) p.2)

def rankPay (c : m.Cell) (p : Step) : ℝ :=
  f c.2 * (C.atStep p).mean (I.ex c.2 (m.lo p.2 c) p.2) -
    f c.2 * (C.atStep p).mean (I.ex c.2 (m.hi p.2 c) p.2)

def cutPay (U : L) (c : m.Cell) (p : Step) : ℝ :=
  (C.atStep p).mean (I.via c.2 (m.lo p.2 c) (m.hi p.2 c) (I.cut U) p.2) -
    (C.atStep p).mean (I.ex c.2 (m.hi p.2 c) p.2)

private lemma cost_eq (c : m.Cell) :
    (I.bid m R Q f c).cost = η c.2 * (⟪D.d I.B - D.d I.A, X⟫ +
      f c.2 * I.mass + ∑ j, Q.b j * I.span (I.cut (Q.U j))) := by
  dsimp only [bid]
  cases c.2
  · simp only [η_false, one_mul, Charge.val, span_cut, mul_sub,
      Finset.sum_sub_distrib, endpt, Bool.false_eq_true, ↓reduceIte, inner_sub_left, mass]
    ring
  · simp [endpt]

lemma bill_eq (p : Step) :
    I.bill m R C Q f p = (∑ c, I.der m R C c p) +
      (∑ j, Q.b j * ∑ c, I.cutPay m C (Q.U j) c p) +
      (∑ c, I.rankPay m C f c p) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have t := congrArg (· * ⟪D.d I.B - D.d I.A, X⟫) (m.total_neg p.2)
  rw [bill, ← t, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  let w := m.hi p.2 c - m.lo p.2 c
  have e :
      Q.reward.sum (fun U => (C.atStep p).mean
        (viaDelta W p.2 I.A I.B (m.lo p.2 c) (m.hi p.2 c) (I.cut U))) =
      (∑ j, Q.b j * I.cutPay m C (Q.U j) c p) +
        w * η c.2 * (∑ j, Q.b j * I.span (I.cut (Q.U j))) := by
    rw [Q.reward_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [I.viaDelta_eq c.2, SFunc.add, SFunc.sub, Sampler.mean_const, cutPay]
    unfold w
    ring
  rw [term, I.cost_eq]
  dsimp only [bid]
  rw [show clamp I.A I.B = I.cut from rfl]
  rw [e, I.delta_eq c.2, show drift a X (R.v I.g (m.z c)) = R.T I.g (m.z c) from rfl]
  simp only [SFunc.add, SFunc.sub, Sampler.mean_const, Sampler.D_const, der, rankPay, w]
  cash

/-! Rank payment limits -/

lemma mean_ex (s : Bool) (z : ℝ) :
    Tendsto (fun p => (C.atStep p).mean (I.ex s z p.2)) steps
      (𝓝 (I.curve s x z)) := by
  simpa only [sub_zero] using C.mean (I.ex_joint s z)

lemma rankPay_lim :
    Tendsto (fun p => ∑ c, I.rankPay m C f c p) steps
      (𝓝 (f true * I.curve true x 0 - f false * I.curve false x 0)) := by
  have t := ((I.mean_ex C true 0).const_mul (f true)).sub
    ((I.mean_ex C false 0).const_mul (f false))
  have e := ((C.mean (I.endpoint true)).const_mul (f true)).sub
    ((C.mean (I.endpoint false)).const_mul (f false))
  have h := t.sub e
  simp only [σ_true, σ_false, one_mul, neg_mul, mul_zero, sub_zero] at h
  exact h.congr (fun p => (m.telescope p.2
    (fun s z => f s * (C.atStep p).mean (I.ex s z p.2))).symm)

/-! Drift term. Sum by parts with derivative direction jumping at
the half-integral mesh knots. -/

def flux (p : Step) (b t : ℝ) : ℝ :=
  (C.atStep p).D (R.T I.g b) (I.ex true t p.2) -
    (C.atStep p).D (R.T I.g (-b)) (I.ex false (-t) p.2)

def jump (h t : ℝ) (p : Step) : ℝ :=
  I.flux R C p (t+h/2) t - I.flux R C p (t-h/2) t

lemma der_sum (p : Step) :
    ∑ c, I.der m R C c p =
      ((C.atStep p).D (R.T I.g 0) I.γ - I.flux R C p (m.score none) p.2) +
      ∑ i, I.jump R C m.h (m.right i) p := by
  have hz : I.flux R C p 0 0 = (C.atStep p).D (R.T I.g 0) I.γ := by
    rw [flux, neg_zero, ← SFunc.sub, I.ex_joint_zero]
  unfold jump
  rw [← hz, ← m.stokes, m.sum_cell]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [der, flux, Mesh.lo, Mesh.hi, Mesh.z, σ_true, σ_false, one_mul, neg_mul,
    Bool.false_eq_true, ↓reduceIte]
  ring

lemma flux_end (b : ℝ) :
    Tendsto (fun p => I.flux R C p b p.2) steps (𝓝 0) := by
  simpa only [σ_true, σ_false, one_mul, neg_mul, sub_zero] using!
    (C.D_zero (R.T I.g b) (I.endpoint true)).sub
    (C.D_zero (R.T I.g (-b)) (I.endpoint false))

private lemma jump_aux (h t : ℝ) (p : Step) {u : Plane ι → ℝ} (hu : Continuous u) :
    (C.atStep p).D (R.T I.g (t+h/2)) u - (C.atStep p).D (R.T I.g (t-h/2)) u =
      R.w * h * (C.atStep p).D (x,-2*t) u := by
  have d (v) : (C.atStep p).Derivable v := C.deriv _ _
  have e : R.T I.g (t+h/2) =
      (R.w * h) • (x,-2*t) + R.T I.g (t-h/2) := by
    rw [← sub_eq_iff_eq_add, R.T_sub]
    ring_nf
  rw [e, (d _).D_add (d _) hu, (d _).D_smul _ hu, add_sub_cancel_right]

private lemma sub_sub_sub_comm_add_aux (a b c d : ℝ) :
    (a-b)-(c-d) = (a-c)+(d-b) := by ring

lemma jump_eq (h t : ℝ) (p : Step) :
    I.jump R C h t p = R.w * h *
      ((C.atStep p).D (x,-2*t) (I.ex true t p.2) +
        (C.atStep p).D (x,-2*(-t)) (I.ex false (-t) p.2)) := by
  rw [mul_add, ← I.jump_aux R C h t p (I.ex_cont ..),
      ← I.jump_aux R C h (-t) p (I.ex_cont ..)]
  unfold jump flux
  rw [show -(t+h/2) = -t-h/2 by ring, show -(t-h/2) = -t+h/2 by ring]
  exact sub_sub_sub_comm_add_aux ..

variable {M : Type*} [RankLat M] {d : Degree M} {bar : L → M}

lemma jump_lim (r : I.Realizes x d bar) (h t : ℝ) :
    Tendsto (I.jump R C h t) steps
      (𝓝 (R.w * h * (2*d.call t + 2*d.put (-t)))) := by
  have rad (s : Bool) (z : ℝ) :
      Tendsto (fun p => (C.atStep p).D (x,-2*z) (I.ex s z p.2)) steps
        (𝓝 (2*I.curve s x z)) := by
    simpa only [sub_zero] using! C.D_radial (I.ex_joint s z) z _ (r.lipschitz s)
      (fun _ hr _ => I.curve_scale s x hr _)
  rw [← r.call, ← r.put]
  exact (((rad true t).add (rad false (-t))).const_mul _).congr
    (fun p => (I.jump_eq R C h t p).symm)

lemma der_lower (r : I.Realizes x d bar) :
    Lower (I.mass * R.K I.g + 2 * R.w * m.area d) (fun p => ∑ c, I.der m R C c p) := by
  have endL := (C.D_const I.γ_cont (R.strictSlope I.g I.mass)).sub
    (I.flux_end R C (m.score none))
  rw [sub_zero] at endL
  unfold Mesh.area Mesh.lower
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine ((Lower.of_tendsto endL).add (Lower.sum (fun i =>
    (Lower.of_tendsto (I.jump_lim R C r m.h (m.right i))).weaken ?_))).congr
    (fun p => (I.der_sum m R C p).symm)
  calc
    _ = R.w * m.width i * (2*d.call (m.right i) + 2*d.put (-m.right i)) := by ring
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (m.width_le i) R.w_pos.le)
        (add_nonneg (mul_nonneg (by norm_num) (d.call_nonneg _))
          (mul_nonneg (by norm_num) (d.put_nonneg _)))

/-! Cut rewards through central cells and tail. -/

lemma cut_tail (U : L) (hU : D.reg U) :
    Lower (-I.curve false x (-m.radius))
      (fun p => I.cutPay m C U (none,true) p + I.cutPay m C U (none,false) p) := by
  have e := (C.mean (I.endpoint true)).neg.add (I.mean_ex C false (-m.radius)).neg
  simp only [σ_true, one_mul, neg_zero, zero_add] at e
  refine (Lower.of_tendsto e).mono ?_
  filter_upwards [tendsto_N.eventually (eventually_gt_atTop m.radius)] with p hp
  have g := m.grid hp
  have r := I.cut_reg hU
  have h (c : m.Cell) :
      -(C.atStep p).mean (I.ex c.2 (m.hi p.2 c) p.2) ≤ I.cutPay m C U c p := by
    rw [cutPay, le_sub_iff_add_le, neg_add_cancel]
    rw [← (C.atStep p).mean_const 0]
    exact Sampler.mean_mono _ continuousOn_const (I.via_cont _ _ _ r _).continuousOn
      (fun w _ => I.via_nonneg _ r (I.le_cut U) (I.cut_le U) (g.left c) (g.lt c).le w)
  exact add_le_add (h (none,true)) (h (none,false))

lemma cut_lower (r : I.Realizes x d bar) {P : ℝ → M} (hP : ∀ t, d.Opt t (P t))
    (U : L) (hU : D.reg U) :
    Lower (m.overlap d P (bar U)) (fun p => ∑ c, I.cutPay m C U c p) := by
  have tail := I.cut_tail m C U hU
  rw [r.put] at tail
  have central (s : Bool) {l h : ℝ} (hl : l ≤ h) :
      Lower ((h-l) * (len (P h ⊓ bar U) - η s * len (bar U))) (fun p =>
        (C.atStep p).mean (I.via s l h (I.cut U) p.2) -
          (C.atStep p).mean (I.ex s h p.2)) :=
    (Lower.of_tendsto ((C.mean (I.via_joint s l h (I.cut_reg hU) (I.le_cut U))).sub
      (I.mean_ex C s h))).weaken (r.viaLower s hU hl (hP h))
  unfold Mesh.overlap Mesh.lower Mesh.upper
  simp_rw [m.sum_cell, Fintype.sum_option]
  rw [← Finset.sum_sub_distrib, sub_eq_neg_add]
  refine tail.add (Lower.sum fun i => ?_)
  refine ((central true (m.left_lt i).le).add
    (central false (neg_le_neg (m.left_lt i).le))).weaken ?_
  rw [η_true, η_false, Mesh.width]
  exact le_of_eq (by ring)

/-- Lower bound for the dual variation contribution plus
`N * ⟪D(B) - D(A), X⟫`. -/
lemma bill_lower (r : I.Realizes x d bar) {P : ℝ → M} (hP : ∀ t, d.Opt t (P t)) :
    Lower
      (I.mass * R.K I.g + 2 * R.w * m.area d +
        (∑ j, Q.b j * m.overlap d P (bar (Q.U j))) +
        (f true * d.call 0 - f false * d.put 0))
      (I.bill m R C Q f) := by
  have rank := I.rankPay_lim m C f
  rw [r.call, r.put] at rank
  exact (((I.der_lower m R C r).add (Lower.sum fun j =>
    (I.cut_lower m C r hP _ (Q.reg j)).mul (Q.nn j))).add
      (Lower.of_tendsto rank)).congr (fun p => (I.bill_eq m R C Q f p).symm)

end Slice

/-! Across the cut path. -/

variable {a : ℝ} {e : Biform ι} {X : QHerm ι} {x : QCol ι}

lemma boundary_joint (b : BoxField a D W) : Joint (boundary W) (fun _ => 0) := by
  intro w
  let f (v : Plane ι) := a * ‖v.1‖^2 + |v.2|
  have c : Continuous f := by unfold f; fun_prop
  obtain ⟨K,hK⟩ := exists_gt (f w)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_fst.eventually (eventually_ge_atTop K),
    tendsto_snd.eventually (c.continuousAt.tendsto.eventually (ge_mem_nhds hK))]
  rintro ⟨N,⟨y,t⟩⟩ hN hy
  have hl : a * ‖y‖^2 + |t| ≤ N := hy.trans hN
  obtain ⟨_,_,_,_,k⟩ := b.horizontal y
  have L := (b.bounded k).call (s := N-t) (by cash only [hl])
  have R := (b.bounded k).put (s := -(N+t)) (by cash only [hl])
  rw [k.call, neg_sub] at L
  rw [Degree.put_eq, k.call, k.d_top b.toBoxBase, k.total_eq, neg_neg] at R
  dsimp only [boundary]
  cash only [L, R]

lemma sweep (b : BoxField a D W) (du : DualVariation a D W e)
    (m : Mesh) (R : Ray a X x) (Q : Charge D J)
    {ι' : Type*} [Fintype ι'] (I : ι' → Slice D W)
    (tele : ∀ g : L → ℝ, ∑ i, (g (I i).B - g (I i).A) = g ⊤ - g ⊥)
    {f : ι' → Bool → ℝ} (hf : ∀ i s, Q.Best X (f i s) ((I i).endpt s))
    {z : ι' → ℝ} (hz : ∀ C : Collapse x, ∀ i, Lower (z i) ((I i).bill m R C Q (f i))) :
    e (rankOne x) X + ∑ i, z i ≤ 0 := by
  obtain ⟨C⟩ := Collapse.nonempty x
  have c : Continuous (fun w : Plane ι => e (rankOne w.1) X) :=
    (e.flip X).continuous_of_finiteDimensional.comp (by fun_prop)
  have h : Lower (e (rankOne x) X + ∑ i, z i) (fun p =>
      (C.atStep p).mean (fun w => e (rankOne w.1) X) +
      ∑ i, (I i).bill m R C Q (f i) p) :=
    (Lower.of_tendsto (C.mean_const c)).add (Lower.sum (hz C))
  have t : Tendsto (fun p => a * X.trace * (C.atStep p).mean (boundary W p.2))
      steps (𝓝 0) := by
    simpa only [mul_zero] using! (C.mean (boundary_joint b)).const_mul (a * X.trace)
  have hp : CutPath D (fun i => (I i).A) (fun i => (I i).B) :=
    ⟨fun i => (I i).hA, fun i => (I i).hB, fun i => (I i).le, tele⟩
  refine h.le t ?_
  filter_upwards [tendsto_N.eventually (eventually_gt_atTop m.radius)] with p hN
  unfold Slice.bill
  simp_rw [inner_sub_left]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, tele (fun y => ⟪D.d y, X⟫),
    b.top, D.d_bot, sub_self, mul_zero, add_zero]
  exact du.bound R.pd.nonneg _ hp (m.grid hN) _ (fun i c =>
    (I i).valid m R C Q (f i) (hf i) c p)

end OAI.NumberTheory.BSD.C11.Slope
