module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.BridgeTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.BoxStep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory

/-!
# Central time calculus

* Differentiation: use `Step` to thicken paths to moving neighborhoods;
  then approximate by difference quotients with fixed small step.
* Primitive: on a moving path, change variables by the rephasing step to
  stay on an analytic path at every point of integration. The integration
  constant matters; we identify the periodic primitive by its normalization
  (mean zero).
* Therefore the iterative solution for the transverse primitive
  inherits motion regularity. The iteration evaluates the constant mode
  by division (small divisor loss paid only once). Other modes are solved
  by repeated integration with gain.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false

-- group whole proof steps with the contract assumptions

set_option linter.unusedSectionVars false

noncomputable section

open ZoomCalc Echo Wave Echo.Box Function

variable [Request] [Design] [Block] [Loom] [StepTheory] [ArcTheory] [IntegrationTheory]

variable {P : Plan} {v k : ℝ} {X R : Type} [Reps X R] {F : Family X}

namespace Lute

theorem one_le_Jj : 1 ≤ Jj := by
  have : 1 ≤ c 80 := le_trans Request.pos ((Slot.lt_step _).le.trans
    (Design.spaced.start (by decide)))
  exact_mod_cast this

theorem slim (h : P.Valid k) {a : K} (ha : High (2*k) a) (t : K) :
    High 1.1 (a / P.s.L t) :=
  (ha.div (h.strip.low t)).mono (by linarith only [h.lower, one_le_Jj])

theorem regularZ {A T : Type} [Prices A] [Arcs A] [Reps A T] {u : K → A}
    (h : Bell P v u) (hP : P.Valid k) : RegularZ (2*k) u Set.univ where
  lifts := h.lifts.mono (Set.subset_univ _)
  hol t _ := (h.hol t).mono fun _ ha => (slim hP ha t).mono hP.tier.2

theorem sine {j} (hj : IntK j) : K.sin (K.pi * j) = 0 := by
  have : KC.phase (K.pi * j) ^ 2 = 1 := by
    rw [sq, ← KC.phase_add, ← two_mul, ← mul_assoc]
    exact hj.wave_eq_one
  rw [← KC.phase_im]
  rcases sq_eq_one_iff.mp this with e|e
  · rw [e, KC.one_im]
  · rw [e, KC.neg_im, KC.one_im, neg_zero]

theorem width (h : F.Valid) : Rings F (3 * Jj) (fun x => (F.plan x).s.L) where
  lifts := h.joint.L.mono fun _ h => h.1
  arc hp := (h.slide hp).arcL
  bell x hx := by
    have hs := (h.plan x hx).strip
    refine ⟨hs.price, hs.liftL, fun t => (hs.hol_width t).mono (fun _ ha => High.mono ha
      ((by norm_num : (0:ℝ) ≤ 0.9).trans (h.plan x hx).tier.1)), ?_⟩
    intro t j hj
    have hsine := sine hj
    have h := hs.lip (t + K.pi * j) t
    rw [add_sub_cancel_left, hsine, abs_zero, mul_zero] at h
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

variable {A T : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A T] [AddCommGroup T] [Module ℝ T] [RepsCart A T]

theorem step_high {f : K → K} (h : Step f) {x y : K} (hm : High v (x-y)) :
    High v (f x - f y) :=
  let ⟨_, hl, he⟩ := hm
  ⟨_, hl, h.price_sub he⟩

theorem arc_wide {u : X → K → A} (h : Rings F v u) (hF : F.Valid) {x f} (hf : F.paths x f)
    {p : ℝ} (hp : ∀ z ∈ delta, (F.plan (x z)).p ≤ p)
    {t : K} {b : K → K} (ha : Arc b)
    (hb : ∀ z ∈ delta, High p ((b z - f z t) / (F.plan (x 0)).s.L t)) :
    Arc (fun z => u (x z) (b z)) := by
  have h0 := hF.plan _ (hF.mapsTo hf zero_mem_delta)
  have hne := (h0.strip.pos t).ne'
  obtain ⟨q, hq⟩ := h0.strip.width.exactAt t
  have hc : 3 * Jj ≤ p+q := le_add_of_nonneg_of_le
    (le_trans (by norm_num : (0:ℝ) ≤ 0.9) (h0.tier.1.trans (hp _ zero_mem_delta)))
    ((h0.strip.price t).le hq.low)
  have him z (hz : z ∈ delta) : High (p+q) (b z - f z t) := by
    simpa only [div_mul_cancel₀ _ hne] using (hb z hz).mul_price hq.price
  let y z := invFun (f z) (b z)
  have hs := hF.slide hf
  have ay : Arc y := hs.step.walk.pop (fun z hz => (him z hz).mono hc) ha
  have hy z (hz : z ∈ delta) : High (p+q) (y z - t) := by
    simpa only [(hs.step.ok hz).inv_apply] using step_high (hs.step.ok hz).inv (him z hz)
  -- Pop so both arguments can move independently.
  refine (arc_diag (fun z zz => u (x z) (f z (y zz))) ?_ (fun _ _ => h.arc hf _)).congr
    (fun z hz => congrArg (u (x z)) ((hs.step.ok hz).apply_inv _))
  intro z hz
  have hL : ExactPrice q ((F.plan (x z)).s.L (f z t)) := by
    simpa only [zero_add, div_mul_cancel₀ _ hne] using (hs.width_exact hz t).mul hq
  have hstep := hs.step.ok hz
  refine (h.bell _ (hF.mapsTo hf hz)).hol (f z t)
    (hstep.walk.push (fun zz hzz => (hy zz hzz).mono hc) ay) ?_
  intro zz hzz
  have hr := (step_high hstep (hy zz hzz)).div hL.low
  rw [add_sub_cancel_right] at hr
  exact hr.mono (hp z hz)

theorem translate {u : X → K → A} (h : Rings F v u) (hF : F.Valid)
    {a : K} (ha : High (2*F.k) a) : Rings F v (fun x t => u x (t+a)) where
  lifts := h.lifts.comp (LiftsOn.id.fst.pair (LiftsOn.id.snd.add (.const a)))
    (fun _ hm => ⟨hm.1, Set.mem_univ _⟩)
  bell x hx :=
    { price := fun _ => h.price x hx _
      lifts := (h.bell x hx).lifts.comp (LiftsOn.id.add (.const a))
        (fun _ _ => Set.mem_univ _)
      hol := fun t _ hb hm => (h.bell x hx).hol t (hb.add (.const a))
        (fun _ hz => by
          change High _ ((_ + a - t) / _)
          rw [add_sub_right_comm, add_div]
          exact High.add (hm hz) ((slim (hF.plan x hx) ha t).mono (hF.plan x hx).tier.2))
      period := fun t j hj => by rw [add_right_comm, (h.bell x hx).period _ _ hj] }
  arc hp t := arc_wide h hF hp
    (fun _ hz => (hF.plan _ (hF.mapsTo hp hz)).tier.2)
    (((hF.slide hp).step.arc t).add (.const a)) (t := t)
    (fun _ _ => by
      rw [add_sub_cancel_left]
      exact slim (hF.plan _ (hF.mapsTo hp zero_mem_delta)) ha t)

theorem dif {u : X → K → A} (h : Rings F v u) (hF : F.Valid) :
    Rings F (v - 2*F.k) (fun x t => difZ (u x) t 1) := by
  let m := mon (2*F.k)
  have hm : ExactPrice (2*F.k) m := .mon _
  have hh x (hx : x ∈ F.dom) t : Hol (u x) (disc (2*F.k) t) :=
    (regularZ (h.bell x hx) (hF.plan x hx)).hol t (Set.mem_univ _)
  suffices h0 : Rings F v (fun x t => slopeZ (u x) t m 0) by
    have := (Rings.const hm.inv.price).smul h0
    rw [add_comm, ← sub_eq_add_neg] at this
    refine this.congr hF fun x hx t => ?_
    have hat : HolAt (u x) t := ⟨_, hh x hx t⟩
    rw [slopeZ_zero, hat.difZ_eq_smul, inv_smul_smul₀ (mon_pos _).ne']
  apply Rings.limit hF
  intro p
  obtain ⟨q, hq0, hqp⟩ : ∃ q : ℝ, 0 < q ∧ p ≤ q + v :=
    ⟨_, lt_of_lt_of_le one_pos (le_max_left _ (p-v)), sub_le_iff_le_add.mp (le_max_right ..)⟩
  have hz : mon q ∈ delta := (Price.mon _).high hq0
  have hz0 := (mon_pos q).ne'
  have ar x hx t := (hh x hx t).line hm.price
  have one x hx t := (ar x hx t).price_shift (fun _ _ => h.price x hx _)
  refine ⟨fun x t => slopeZ (u x) t m (mon q), ?_, ?_⟩
  · have s : High (2*F.k) (mon q • m) := ((Price.mon q).smul hm.price).high
      (lt_add_of_pos_left _ hq0)
    have e : Rings F (-q + v) (fun x t => slopeZ (u x) t m (mon q)) := by
      simp only [slopeZ_of_ne _ _ _ hz0]
      exact (Rings.const (ExactPrice.mon _).inv.price).smul ((translate h hF s).sub h)
    refine e.reprice fun x hx t => ?_
    rw [slopeZ_eq_shiftZ]
    exact one x hx t _ hz
  · intro x hx t
    dsimp only
    rw [slopeZ_eq_shiftZ, ← smul_shiftZ]
    exact ((Price.mon q).smul ((ar x hx t).shift.price_shift (one x hx t) _ hz)).mono hqp

/-! ## Periodic primitives -/

variable [GenericAPI.BoundTheory]
open Bell (mean part)

def prim (u : K → A) (t : K) : A := ∫ᶻ s in 0..t, u s

def oscill (u : K → A) (t : K) : A := u t - mean u

variable {u : K → A}

theorem part_eq : part u = oscill (prim (oscill u)) := rfl

theorem prim_sub (h : Lifts u) (a b : K) :
    prim u b - prim u a = ∫ᶻ s in a..b, u s :=
  (sub_eq_iff_eq_add'.mpr (boxZ_add_k (h.mono (Set.subset_univ _))).symm)

theorem prim_lifts (h : Lifts u) : Lifts (prim u) :=
  liftsOn_boxZ (.const _) .id (h.comp LiftsOn.id.snd (fun _ _ => Set.mem_univ _))

theorem price_prim (h : Lifts u) (hv : ∀ t, Price v (u t))
    {t} (ht : Price 0 t) : Price v (prim u t) := by
  rw [← zero_add v]
  exact price_integralZ_finite (by rw [boxZ_mass, Cart.content_k, sub_zero]; exact ht)
    (h.mono (Set.subset_univ _)) (fun _ _ => hv _)

theorem price_mean (h : Lifts u) (hv : ∀ t, Price v (u t)) : Price v (mean u) :=
  (ExactPrice.pi_const.inv.price.smul (price_prim h hv .pi_const)).mono
    (by rw [neg_zero, zero_add])

theorem prim_dif (h : Lifts u) (t) : HasDifZ (prim u) t 1 (u t) :=
  hasDifZ_primitive h (Set.subset_univ _) ⟨0, Set.subset_univ _⟩

theorem prim_step (h : Lifts u) {a : K} (ha : ∀ t, u (t+a) = u t) (t) :
    prim u (t+a) = prim u t + prim u a := by
  rw [← sub_eq_iff_eq_add, prim_sub h]
  have := boxZ_translate (a:=0) (b:=t) (t:=a) (h.mono (Set.subset_univ _))
  rw [zero_add, show (fun s => u (s+a)) = u from funext ha] at this
  exact this.symm

theorem prim_slot (h : Lifts u) (ha : ∀ t, u (t + K.pi) = u t) (a : K) :
    prim u (a + K.pi) - prim u a = prim u K.pi := by
  rw [prim_step h ha, add_sub_cancel_left]

theorem mean_translate (h : Lifts u) (ha : ∀ t, u (t + K.pi) = u t) (a : K) :
    mean (fun t => u (t + a)) = mean u := by
  unfold mean
  rw [boxZ_translate (h.mono (Set.subset_univ _)), zero_add, add_comm K.pi, ← prim_sub h,
    prim_slot h ha]
  rfl

def Repeats (u : K → A) := ∀ t j, IntK j → u (t + K.pi * j) = u t

theorem single (hr : Repeats u) (t : K) : u (t + K.pi) = u t := by
  simpa only [mul_one] using hr t 1 .one

theorem repeats_prim (h : Lifts u) (hr : Repeats u) (hm : mean u = 0) :
    Repeats (prim u) := by
  have hp : prim u K.pi = 0 := by
    change K.pi⁻¹ • prim u K.pi = 0 at hm
    exact (smul_eq_zero.mp hm).resolve_left (inv_ne_zero K.pi_ne_zero)
  have hone (t) : prim u (t + K.pi) = prim u t := by
    rw [prim_step h (single hr), hp, add_zero]
  intro t j hj
  -- Step error for translation by πj is constant in t;
  -- by single periodicity its mean vanishes.
  have sh := prim_step h (fun s => hr s j hj)
  have hs := mean_translate (prim_lifts h) hone (K.pi*j)
  rw [funext sh, Bell.mean_add, Bell.mean_const, add_eq_left] at hs
  rw [sh, hs, add_zero]

theorem hol_prim (h : Bell P v u) (t) :
    Hol (prim u) {s | High P.p ((s-t) / P.s.L t)} := by
  intro a ha hm
  have hs : Arc (fun z => ∫ᶻ s in t..a z, u s) := by
    refine arc_boxZ (.const _) ha (fun _ _ => h.lifts.mono (Set.subset_univ _)) ?_
    intro x hx
    have hx' : Price 0 x := by
      have hh : 0 ≤ x ∧ x ≤ 1 := mem_unitZ_set.mp hx ()
      exact Price.one.of_abs_le (by rw [abs_of_nonneg hh.1, abs_one]; exact hh.2)
    change Arc (fun z => u (t + (a z - t) * x))
    refine h.hol t ((Arc.const t).add ((ha.sub (.const _)).mul (.const x))) (fun z hz => ?_)
    change High _ ((t + _ - t)/_)
    rw [add_sub_cancel_left, mul_div_right_comm]
    exact (High.mul_price (hm hz) hx').mono (by rw [add_zero])
  refine (hs.add (.const (prim u t))).congr (fun z _ => ?_)
  dsimp only
  rw [← prim_sub h.lifts, sub_add_cancel]

theorem bell_prim (h : Bell P v u) (hm : mean u = 0) : Bell P v (prim u) where
  hol := hol_prim h
  lifts := prim_lifts h.lifts
  period := repeats_prim h.lifts h.period hm
  price t := by
    obtain ⟨j, hj, ht⟩ := IntK.exists_nearest (t / K.pi)
    have hp := Price.pi_const.mul (Price.one.of_abs_le
      (ht.trans (by rw [abs_one]; norm_num)))
    rw [zero_add, mul_sub, mul_div_cancel₀ t K.pi_ne_zero] at hp
    have he := repeats_prim h.lifts h.period hm (t-K.pi*j) j hj
    rw [sub_add_cancel] at he
    exact he.symm ▸ price_prim h.lifts h.price hp

theorem bell_oscill (h : Bell P v u) : Bell P v (oscill u) :=
  h.sub (.const (price_mean h.lifts h.price))

theorem bell_part (h : Bell P v u) : Bell P v (part u) :=
  bell_oscill (bell_prim (bell_oscill h)
    (by rw [Bell.mean_sub, Bell.mean_const, sub_self]))

theorem part_dif (h : Lifts u) (t) : HasDifZ (part u) t 1 (u t - mean u) := by
  have hu : Lifts (oscill u) := h.sub (.const _)
  rw [← sub_zero (_ - _)]
  exact (prim_dif hu t).sub (.const (mean (prim (oscill u))))

/-! ## Rephasing in time integrals -/

variable {f : K → K}

theorem deck (hf : Step f) t {j} (hj : IntK j) : f (t + K.pi*j) = f t + K.pi*j := by
  obtain ⟨_, _, h⟩ := hf.close (t + K.pi*j) t
  rw [add_sub_cancel_left, sine hj, zero_mul, add_zero] at h
  exact sub_eq_iff_eq_add'.mp h

theorem bell_step (hP : P.Valid k) (hf : Step f) : Bell P 0 (fun t => f t - t) where
  price := hf.loose
  lifts := hf.lifts.sub LiftsOn.id
  hol t _ ha hm := by
    refine ((hf.regularZ.hol t (Set.mem_univ _) ha ?_).sub ha)
    intro z hz
    have := High.mul_price (hm hz) (hP.strip.price t)
    rw [div_mul_cancel₀ _ (hP.strip.pos t).ne'] at this
    exact this.mono (le_add_of_nonneg_left ((by norm_num : (0:ℝ) ≤ 0.9).trans hP.tier.1))
  period t _ hj := by rw [deck hf _ hj, add_sub_add_right_eq_sub]

def pull (f : K → K) (u : K → A) (s : K) : A := difZ f s 1 • u (f s)

theorem step_dif (hf : Step f) s : HasDifZ f s 1 (difZ f s 1) :=
  (show HolAt f s from ⟨_, hf.regularZ.hol s (Set.mem_univ _)⟩).hasDifZ _

theorem step_lifts (hP : P.Valid k) (hf : Step f) : Lifts (fun t => difZ f t 1) := by
  have h := rings_singleton.mp (dif (rings_singleton.mpr (bell_step hP hf))
    (Family.valid_singleton.mpr hP))
  refine (h.lifts.add (.const 1)).congr fun t _ => ?_
  dsimp only
  rw [((step_dif hf t).sub HasDifZ.id).difZ, sub_add_cancel]

theorem pull_lifts (hP : P.Valid k) (hf : Step f) (hu : Lifts u) : Lifts (pull f u) :=
  (step_lifts hP hf).smul (hu.comp hf.lifts (fun _ _ => Set.mem_univ _))

theorem pull_interval (hP : P.Valid k) (hf : Step f) (hu : Bell P v u) (a b : K) :
    (∫ᶻ s in a..b, pull f u s) = prim u (f b) - prim u (f a) := by
  refine integralZ_eq_sub ((prim_lifts hu.lifts).comp (hf.lifts.mono (Set.subset_univ _))
      (fun _ _ => Set.mem_univ _))
    ((pull_lifts hP hf hu.lifts).mono (Set.subset_univ _)) (fun s _ => ?_)
  have hat : HolAt (prim u) (f s) :=
    ⟨2*k, (hol_prim hu _).mono (fun _ ha => (slim hP ha _).mono hP.tier.2)⟩
  have := hat.hasDifZ_comp (step_dif hf s)
  rw [hat.difZ_eq_smul, (prim_dif hu.lifts _).difZ] at this
  exact this

theorem mean_pull (hP : P.Valid k) (hf : Step f) (hu : Bell P v u) :
    mean (pull f u) = mean u := by
  have hd : f K.pi = f 0 + K.pi := by simpa using deck hf 0 IntK.one
  unfold Bell.mean
  rw [pull_interval hP hf hu, hd, prim_slot hu.lifts (single hu.period)]
  rfl

theorem part_pull (hP : P.Valid k) (hf : Step f) (hu : Bell P v u) (t : K) :
    mean (pull f (fun s => part u (f t) - part u s)) = part u (f t) := by
  have hp := bell_part hu
  rw [mean_pull hP hf ((Bell.const (hp.price _)).sub hp), Bell.mean_sub, Bell.mean_part,
    Bell.mean_const, sub_zero]

theorem part_diff (hP : P.Valid k) (hf : Step f) (hu : Bell P v u) (s t : K) :
    (∫ᶻ y in s..t, pull f (oscill u) y) = part u (f t) - part u (f s) := by
  rw [pull_interval hP hf (bell_oscill hu), part_eq]
  exact (sub_sub_sub_cancel_right ..).symm

variable {u : X → K → A}

theorem arc_pull (h : Rings F v u) (hF : F.Valid) {x f} (hf : F.paths x f) (a b : K) :
    Arc (fun z => ∫ᶻ y in a..b, pull (f z) (u (x z)) y) := by
  refine arc_integralZ_finite (fun y _ => ?_) (fun z hz => ?_)
  · exact ((hF.slide hf).step.walk.arc_dif y 1).smul (h.arc hf y)
  · have hx := hF.mapsTo hf hz
    exact (pull_lifts (hF.plan _ hx) ((hF.slide hf).step.ok hz) (h.bell _ hx).lifts).mono
      (Set.subset_univ _)

theorem rings_mean (h : Rings F v u) (hF : F.Valid) : F.Item v (fun x => mean (u x)) where
  price _ hx := price_mean (h.bell _ hx).lifts (h.price _ hx)
  lifts := LiftsOn.smul (.const _) (liftsOn_boxZ (.const _) (.const _)
    (h.lifts.mono (fun _ hx => ⟨hx.1, Set.mem_univ _⟩)))
  arc hp := ((Arc.const K.pi⁻¹).smul (arc_pull h hF hp 0 K.pi)).congr fun _ hz =>
    mean_pull (hF.plan _ (hF.mapsTo hp hz)) ((hF.slide hp).step.ok hz)
      (h.bell _ (hF.mapsTo hp hz))

abbrev Joint (F : Family X) (u : X → K → A) :=
  LiftsOn (uncurry u) (F.dom ×ˢ Set.univ)

theorem joint_oscill (h : Joint F u) : Joint F (fun x => oscill (u x)) :=
  h.sub (LiftsOn.smul (.const _) (liftsOn_boxZ (.const _) (.const _)
    (h.comp (LiftsOn.id.fst.fst.pair LiftsOn.id.snd) (fun _ hx => ⟨hx.1.1, Set.mem_univ _⟩))))

theorem joint_prim (h : Joint F u) : Joint F (fun x => prim (u x)) :=
  liftsOn_boxZ (.const _) LiftsOn.id.snd
    (h.comp (LiftsOn.id.fst.fst.pair LiftsOn.id.snd) (fun _ hx => ⟨hx.1.1, Set.mem_univ _⟩))

theorem rings_part (h : Rings F v u) (hF : F.Valid) : Rings F v (fun x => part (u x)) where
  bell _ hx := bell_part (h.bell _ hx)
  lifts := joint_oscill (joint_prim (joint_oscill h.lifts))
  arc {x f} hp t := by
    have hr : Rings F v (fun x => oscill (u x)) := h.sub (.item (rings_mean h hF))
    have hx := hF.mapsTo hp
    have hs := (hF.slide hp).step
    have a (s : K) : Arc (fun z => part (u (x z)) (f z t) - part (u (x z)) (f z s)) :=
      (arc_pull hr hF hp s t).congr (fun _ hz =>
        part_diff (hF.plan _ (hx hz)) (hs.ok hz) (h.bell _ (hx hz)) s t)
    suffices Arc (fun z => mean (pull (f z)
        (fun s => part (u (x z)) (f z t) - part (u (x z)) s))) from
      this.congr fun _ hz => part_pull (hF.plan _ (hx hz)) (hs.ok hz) (h.bell _ (hx hz)) t
    refine (Arc.const _).smul (arc_integralZ_finite (fun s _ => ?_) (fun z hz => ?_))
    · exact (hs.walk.arc_dif s 1).smul (a s)
    · exact (pull_lifts (hF.plan _ (hx hz)) (hs.ok hz)
        ((LiftsOn.const _).sub (bell_part (h.bell _ (hx hz))).lifts)).mono (Set.subset_univ _)

/-! ## Transverse primitive -/

def j : KV 2 →ₗ[K] KV 2 where
  toFun y := ![-y 1, y 0]
  map_add' a b := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' a b := by ext i; fin_cases i <;> simp

theorem jj (a) : j (j a) = -a := by
  ext i
  fin_cases i <;> simp [j]

theorem rings_j {w : X → K → KV 2} (hw : Rings F v w) :
    Rings F v (fun x t => j (w x t)) := by
  refine .pi fun i => ?_
  fin_cases i
  · exact (hw.apply 1).neg
  · exact hw.apply 0

def drive (ω : K) (w a : K → KV 2) (s : K) : KV 2 :=
  w s - ω • j (a s)

theorem pluck (ω : K) (w a : K → KV 2) :
    Bell.pluck ω w a =
      fun t => -(ω⁻¹ • j (mean w)) + part (drive ω w a) t :=
  rfl

theorem transverse (hF : F.Valid)
    {w : X → K → KV 2} (hw : Rings F v w)
    {ω : X → K} {d : ℝ} (ho : F.Item 1 ω) (hi : F.Item (-d) (fun x => (ω x)⁻¹))
    (hd : 0 ≤ d) :
    Rings F (v-d) (fun x => Bell.lute (ω x) (w x)) ∧
      ∀ x ∈ F.dom, let a := Bell.lute (ω x) (w x)
                   Bell.pluck (ω x) (w x) a = a := by
  refine Rings.picard (f := fun x => Bell.pluck (ω x) (w x)) hF ?_ ?_
  · intro u hu
    have b := ((Rings.item hi).smul (rings_j (.item (rings_mean hw hF)))).neg
    rw [add_comm, ← sub_eq_add_neg] at b
    exact b.add (rings_part ((hw.mono (sub_le_self _ hd)).sub
      (((Rings.item ho).smul (rings_j hu)).mono
        (le_add_of_nonneg_left zero_le_one))) hF)
  intro a b ha hb p hab
  have h := (Rings.item ho).smul (rings_j ((hb.sub ha).reprice
    (fun x hx t => (hab x hx t).sub_symm)))
  intro x hx t
  dsimp only
  rw [pluck, pluck, add_sub_add_left_eq_sub, ← Bell.part_sub, add_comm p]
  simpa only [drive, sub_sub_sub_cancel_left, map_sub, smul_sub] using
    (rings_part h hF).price x hx t

theorem pitch {ω : K} (hne : ω ≠ 0) {w a : K → KV 2} (hw : Lifts w) (ha : Lifts a)
    (he : Bell.pluck ω w a = a) (t : K) :
    difZ a t 1 + ω • j (a t) = w t := by
  rw [pluck] at he
  have hm : mean a = -(ω⁻¹ • j (mean w)) := by
    rw [← he, Bell.mean_add, Bell.mean_const, Bell.mean_part, add_zero]
  have hz : mean (drive ω w a) = 0 := by
    unfold drive
    rw [Bell.mean_sub, Bell.mean_smul, Bell.mean_map, hm, map_neg, map_smul, jj, smul_neg,
      smul_inv_smul₀ hne, neg_neg, sub_self]
  have hl : Lifts (drive ω w a) := hw.sub ((LiftsOn.const _).smul (ha.linear j))
  have hd := ((HasDifZ.const (-(ω⁻¹ • j (mean w)))).add (part_dif hl t)).difZ
  rw [he, hz, sub_zero, zero_add] at hd
  rw [hd, drive, sub_add_cancel]

theorem lute_spec {w : K → KV 2} (hw : Bell P v w) (hP : P.Valid k)
    {ω} (hne : ω ≠ 0) (ho : Price 1 ω) (t : K) :
    difZ (Bell.lute ω w) t 1 + ω • j (Bell.lute ω w t) = w t := by
  obtain ⟨d, hd⟩ := exists_exact hne
  obtain ⟨ha, he⟩ := transverse (Family.valid_singleton.mpr hP)
    (rings_singleton.mpr hw) (Family.item_singleton.mpr ho)
    (Family.item_singleton.mpr hd.inv.price) (zero_le_one.trans (ho.le hd.low))
  exact pitch hne hw.lifts (rings_singleton.mp ha).lifts (he () (Set.mem_univ _)) t

theorem rings_lute {w : X → K → KV 2} (hw : Rings F v w) (hF : F.Valid)
    {ω : X → K} {d} (ho : F.Item 1 ω) (hne : ∀ x ∈ F.dom, ω x ≠ 0)
    (hi : F.Item (-d) (fun x => (ω x)⁻¹)) :
    Rings F (v-d) (fun x => Bell.lute (ω x) (w x)) := by
  rcases Set.eq_empty_or_nonempty F.dom with he | ⟨x, hx⟩
  · exact Rings.zero.congr hF fun x hx => (Set.notMem_empty x (he ▸ hx)).elim
  have h := (ho.price x hx).mul (hi.price x hx)
  rw [mul_inv_cancel₀ (hne x hx)] at h
  have d1 : 1 ≤ d := sub_nonpos.mp (h.le ExactPrice.one.low)
  exact (transverse hF hw ho hi (zero_le_one.trans d1)).1

end Lute

public theorem makeBellTheory [GenericAPI.BoundTheory] : BellTheory where
  regularZ := Lute.regularZ
  width := Lute.width
  arc_wide := Lute.arc_wide
  dif := Lute.dif
  mean := Lute.rings_mean
  part := Lute.rings_part
  dif_part h _ t := (Lute.part_dif h.lifts t).difZ
  lute := Lute.rings_lute
  lute_spec := Lute.lute_spec

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.makeBellTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
