module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Outer.Capture

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyCalculus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyLinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyPath
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobIntTorusEmb

/-!
# Linear control in Outer

Three consequences of capture at a high level n:

* Launch from a smooth force, zero in the far past, and solve the
  perturbed equation within any stable budget paying level n−1 of the
  force.
* A priori, the same control applies without launch. Pass it down to
  finite regularity by fine smoothing (used for uniqueness of chains).
* It also applies in a fully negligibly perturbed background, and gives
  a weaker but exact a priori estimate there on all pasts (used for
  uniqueness and decay).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Outer

set_option autoImplicit false
noncomputable section
open scoped Accelerate FastAdditive SpaceMemo SpaceCache ContDiff

open Set Filter Topology ER Wave Slab Fourth

/-! ## Launch from zero -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Field zero before a launch time. -/
@[expose] public def Silent (c : ℝ) (u : Field E) :=
  ∀ x, x 0 < c → u x = 0

lemma before_nhds {x : X 4} {c : ℝ} (hx : x 0 < c) :
    ∀ᶠ y in 𝓝 x, y 0 < c :=
  (continuous_apply (0 : Fin 4)).continuousAt.eventually (gt_mem_nhds hx)

section

variable {ι : Type} [Fintype ι] {A : Ultra.Medium ι}

/-- If wave and data vanish, so does solution on the slab. -/
lemma wave_vanish (hA : Ultra.IsWave A) {a b s : ℝ} (hab : a < b) (hs : s ∈ Icc a b)
    {u : St (V ι)} (hz : ydata u s = 0)
    (hw : ∀ x, x 0 ∈ Icc a b → wave A u x = 0)
    {t : ℝ} (ht : t ∈ Icc a b) : ydata u t = 0 := by
  have hy : YHas 1 (ydata u t) :=
    ⟨Torus.has_of_smooth _ (Slab.slice t u).per (Slab.slice t u).smooth,
      Torus.has_of_smooth _ (Slab.slice t (SM.deriv 0 u)).per
        (Slab.slice t (SM.deriv 0 u)).smooth⟩
  obtain ⟨C, _, h⟩ := LinearEq.classical_energy ℝ A.val hab le_rfl
    (fun _ _ => CAt.lower A.smooth.contDiffAt le_top)
    (fun _ _ => (Slab.slice _ A).per) (fun _ _ => hA _)

  have he := h (u := u.val) (f := 0)
    (fun _ _ => CAt.lower u.smooth.contDiffAt le_top)
    (fun _ _ => (Slab.slice _ u).per)
    (fun _ hx => sub_eq_iff_eq_add'.mp (hw _ hx))
    (fun _ _ => (Torus.hnorm_zero _).le) _ hs _ ht
  rw [hz, ynorm_zero, zero_add, mul_zero] at he
  exact hy.ynorm_eq_zero.mp (le_antisymm he (ynorm_nonneg ..))

lemma wave_solve (hA : Ultra.IsWave A) {f : St (V ι)} {c : ℝ} (hf : Silent c f.val) :
    ∃ u : Field (V ι), ContDiff ℝ ∞ u ∧ Silent c u ∧ wave A u = f.val := by
  obtain ⟨u, hu, hp, he, hz, hz'⟩ := LinearEq.exists_smooth_global A.smooth
    (fun _ => (Slab.slice _ A).per) hA f.smooth (fun _ => (Slab.slice _ f).per)
    (d := 0) (v := 0) contDiff_const contDiff_const (fun _ _ => rfl) (fun _ _ => rfl) (c-1)
  have hw : wave A u = f.val := funext fun x => sub_eq_iff_eq_add'.mpr (he x)
  let w : St (V ι) := ⟨u, hu, fun x k => by
    rw [← X.cons_tail x, stepT, ← X.cons_add, add_zero]
    exact hp _ _ _⟩
  refine ⟨u, hu, fun x hx => ?_, hw⟩
  let b := max (x 0) (c-1)
  have hb : b < c := max_lt hx (sub_one_lt _)
  have ha : x 0 - 1 < b := (sub_one_lt _).trans_le (le_max_left ..)
  have he := wave_vanish hA ha ⟨by linarith only [hx], le_max_right ..⟩ (u := w)
    (Prod.ext hz hz') (fun y hy => (congrFun hw _).trans (hf _ (hy.2.trans_lt hb)))
    ⟨(sub_one_lt _).le, le_max_left ..⟩
  rw [← X.cons_tail x]
  exact congrFun (congrArg Prod.fst he) _

end

section

omit [NormedSpace ℝ E]

public lemma thread {α : Type} (P : ℕ → α → Prop) (R : ℕ → α → α → Prop) {x : α}
    (init : P 0 x) (step : ∀ i a, P i a → ∃ b, P (i+1) b ∧ R i a b) :
    ∃ u : ℕ → α, u 0 = x ∧ (∀ i, P i (u i)) ∧ ∀ i, R i (u i) (u (i+1)) := by
  have : Nonempty α := ⟨x⟩
  choose! next hn using step
  let u : ℕ → α := Nat.rec x next
  have hu (i) : P i (u i) := Nat.rec init (fun i h => (hn i (u i) h).1) i
  exact ⟨u, rfl, hu, fun i => (hn i _ (hu i)).2⟩

/-- Exhaust the time axis with solutions agreeing below the deadline. -/
lemma exhaust {c d : ℝ} (hd : 0 < d)
    (P : ℝ → Field E → Prop) (h0 : P c 0)
    (step : ∀ r u, P r u → ∃ v, P (r+d) v ∧ ∀ x, x 0 < r → v x = u x) :
    ∃ u : Field E, Silent c u ∧ ∀ t : ℝ, ∃ r > t, ∃ v,
      P r v ∧ ∀ x, x 0 < r → u x = v x := by
  let R (i : ℕ) := c + i*d
  have mono : Monotone R := fun _ _ le =>
    add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast le) hd.le)
  obtain ⟨v, hv, hv', hvv⟩ := thread (fun i => P (R i))
    (fun i u v => ∀ x, x 0 < R i → v x = u x) (x := 0) (by simpa [R])
    (fun i _ hp => by simpa [R, add_mul, add_assoc] using step (R i) _ hp)
  let u (x : X 4) := limUnder atTop (fun i => v i x)
  have he (i) (x : X 4) (hx : x 0 < R i) : u x = v i x := by
    refine (tendsto_nhds_of_eventually_eq ?_).limUnder_eq
    filter_upwards [eventually_ge_atTop i] with j le
    induction j, le using Nat.le_induction with
    | base => rfl
    | succ j le ih => exact (hvv j x (hx.trans_le (mono le))).trans ih
  refine ⟨u, fun x hx => by rw [he 0 x (by simpa [R]), hv]; rfl, fun t => ?_⟩
  obtain ⟨i, hi⟩ := exists_nat_gt ((t-c)/d)
  have h : t < R i := sub_lt_iff_lt_add'.mp ((div_lt_iff₀ hd).mp hi)
  exact ⟨_, h, _, hv' i, he i⟩

end

variable [Epoch] {e : Job}

section
variable [Cur] [Laws]
    {g : TenF} {A : Ultra.Medium e.I}

def lhs (A : Ultra.Medium e.I) (g : TenF) (u : e.Field) : e.Field :=
  wave A u + tail e g u

omit [Laws] in
lemma tail_same {r d : ℝ} (hm : Memory d)
    {u v : e.Field} (he : ∀ x, x 0 < r → u x = v x)
    (x : X 4) (hx : x 0 < r+d) : tail e g u x = tail e g v x := by
  refine hm (fun y _ _ hy => low_congr ?_) g
  exact (before_nhds (by linarith only [hy, hx] : y 0 < r)).mono he

omit [Laws] in
lemma correction {L : e.Field → St e.Val} (hL : WingAt 20 L) (hA : Ultra.IsWave A)
    {f : e.Field} (cf : COn ⊤ f (work 20)) {r : ℝ}
    (hz : ∀ x ∈ work 20, x 0 < r → f x = 0) :
    ∃ w : e.Field, ContDiff ℝ ∞ w ∧ Silent r w ∧ EqOn (wave A w) f (work 20) := by
  have h : Silent r (L f).val := by
    intro x hx
    rw [← X.cons_tail x, hL.slice cf (v := 0) (fun _ _ => contDiffAt_const) _
      (fun y hy => hz _ hy (by simpa)), hL.zero]
    rfl
  obtain ⟨w, cw, hw, eq⟩ := wave_solve hA h
  exact ⟨w, cw, hw, eq.symm ▸ hL.eqOn cf⟩

/-- Smooth solve, at representatives. Solve away the residual with the local wave;
the correction won't affect the tail until after the reading delay, so the solution
extends by that much. -/
lemma launched_medium {L : e.Field → St e.Val} (hL : WingAt 20 L) (hA : Ultra.IsWave A)
    (hg : ∀ x ∈ work 20, Spot ⊤ g x)
    {f : e.Field} (cf : COn ⊤ f (work 20)) {c : ℝ} (hf : Silent c f) :
    ∃ u : e.Field, ContDiff ℝ ∞ u ∧ Silent c u ∧ EqOn (lhs A g u) f (work 20) := by
  let P (r : ℝ) (u : e.Field) :=
    ContDiff ℝ ∞ u ∧ ∀ x ∈ work 20, x 0 < r → lhs A g u x = f x
  obtain ⟨d, hd, hm⟩ := has_memory
  have h0 : P c 0 := by
    refine ⟨contDiff_const, fun x _ hx => ?_⟩
    rw [lhs, tail_zero, add_zero, wave_zero, hf _ hx]
    rfl
  obtain ⟨u, hu, ex⟩ := exhaust hd P h0 (by
    intro r v hv
    have cs : COn ⊤ (lhs A g v - f) (work 20) :=
      fun x hx => ((wave_reg A.val A.smooth.contDiffAt hv.1.contDiffAt).add
        ((hg x hx).tail e v)).sub (cf x hx)
    obtain ⟨w, cw, hw, eq⟩ := correction hL hA cs
      (r := r) (fun x hx ht => sub_eq_zero.mpr (hv.2 x hx ht))
    have he (x) (hx : x 0 < r) : (v-w) x = v x := by
      rw [Pi.sub_apply, hw x hx, sub_zero]
    refine ⟨v-w, ⟨hv.1.sub cw, fun x hx ht => ?_⟩, he⟩
    rw [lhs, Pi.add_apply, tail_same hm he _ ht,
      wave_sub _ (CAt.lower hv.1.contDiffAt le_top) (CAt.lower cw.contDiffAt le_top),
      eq hx, Pi.sub_apply, lhs, Pi.add_apply]
    abel)
  refine ⟨u, contDiff_iff_contDiffAt.mpr fun x => ?_, hu, fun x hx => ?_⟩
  · obtain ⟨r, hr, v, hv, he⟩ := ex (x 0)
    exact hv.1.contDiffAt.congr_of_eventuallyEq ((before_nhds hr).mono he)
  · obtain ⟨r, hr, v, hv, he⟩ := ex (x 0)
    rw [← hv.2 x hx hr, lhs, Pi.add_apply,
      wave_congr _ ((before_nhds hr).mono he), tail_same hm he _ (by linarith only [hr, hd])]
    rfl

end

lemma silent_bound [Cur] {u : Field E} {c : ℝ} (cu : ContDiff ℝ ∞ u) (hu : Silent c u)
    (n : ℕ) (t : ℝ) : ∃ b : ℝ, Bound n b (pre t) u := by
  obtain ⟨b, hb⟩ := exists_jetBound_of_isCompact (n := n)
    (Cyl.slab_compact (isCompact_Icc (a := c) (b := t)))
    (fun _ _ => CAt.lower cu.contDiffAt le_top)
  refine ⟨max 0 b, fun w hw x hx => ?_⟩
  rcases lt_or_ge (x 0) c with h|h
  · have z : u =ᶠ[𝓝 x] 0 := (before_nhds h).mono hu
    rw [pds_congr _ z |>.trans (pds_zero w), norm_zero]
    exact le_max_left ..
  · have hx := hb x ⟨hx.1.1, h, hx.2⟩
    exact le_max_of_le_right (hx.pds w (m := 0) (by simpa)).norm_le

variable [Desk]
    {p q : Purse} {m n : ℕ} {G g : ℋ TenF} {u : ℋ e.Field} {a : ℋ (Field WP)} {t : ℋ ℝ}

lemma Hold.control_smooth (h : Hold G n) (hp : moderate * p = p)
    (ha : Fleck n a) (ca : Nice 20 ⊤ a) (cu : Nice 20 ⊤ u)
    (hu : Through t q n u)
    (hf : Through t p (n-1) (pert e G a u)) : Through t p n u :=
  Budget.rescale hp hu fun b hb hu =>
    h.capture ha ca (cu.scale b) hu
      (((hf.scale b).grow hb).congr (laws.mono fun _ => (pert_smul ..).symm))

variable [Ladder]

/-- Solve with zero past while retaining the force budget. -/
public lemma Hold.launch [Wings] (h : Hold G n) (hp : moderate * p = p)
    (ha : Fleck n a) (ca : Nice 20 ⊤ a)
    {f : ℋ e.Field} {c : ℋ ℝ} (cf : Nice 20 ⊤ f) (hz : Ev (Silent c f))
    (hf : Overall p (n-1) f) :
    ∃ u : ℋ e.Field, Nice 20 ⊤ u ∧ Ev (Silent c u) ∧
      Ev (EqOn (pert e G a u) f (work 20)) ∧ Overall p n u := by
  obtain ⟨A, hA, he⟩ := h.medium e ha ca
  obtain ⟨_, hL⟩ := Wings.got e.Val _ width20
  have ex : Ev (∃ u, ContDiff ℝ ∞ u ∧ Silent c u ∧ EqOn (pert e G a u) f (work 20)) := by
    evt [laws, hL.spec, hA, h.spot width20 ⊤, cf.ev, hz, he] with hl hL hA hg cf hz he
    obtain ⟨u, cu, hu, eq⟩ := launched_medium hL hA hg cf hz
    refine ⟨u, cu, hu, fun x hx => ?_⟩
    rw [← eq hx]
    simp only [pert, lhs, wave, Pi.add_apply, Pi.sub_apply, accelField, he hx]
  obtain ⟨u, cd, ex⟩ := Ev.exists_and.mp ex
  obtain ⟨hz, eq⟩ := Ev.and_iff.mp ex
  have cu : Nice 20 ⊤ u := cd.mono fun h _ _ => h.contDiffAt
  refine ⟨u, cu, hz, eq, .overall fun t => ?_⟩
  obtain ⟨b, hb⟩ := Ev.exists_iff.mp ((cd.and hz).mono fun g => silent_bound g.1 g.2 n t)
  exact h.control_smooth hp ha ca cu (.of_bound (cu.level n).ev hb)
    ((hf.through t).eqOn ((h.pert_reg width20 ca cu).level _).ev (eq.mono EqOn.symm))

/-! ## Smoothing with arbitrarily small tolerances

We work past-prefix by past-prefix, but can use the same smoothing
on all of them since both extension and blur can be chosen not to
sample later times.
-/

open Purse

section
omit [Ladder]
variable [FiniteDimensional ℝ E] {f : ℋ (Field E)}

lemma Nice.approx (cf : Nice 20 n f) {r : ℋ ℝ} (hr : Ev (0 < r)) (hm : m+3 ≤ n) :
    ∃ v : ℋ (Field E), Nice 20 ⊤ v ∧
      ∀ {t p}, Through t p n f → Through t (bid r * p) m (v-f) := by
  let w : ℋ (Field E) := (workH 20).extend f
  let v : ℋ (Field E) := K.blur .back r w
  have hs := Desk.rims.work_safe width20.level
  have cw : Ev (ContDiff ℝ n w) := by
    evt [hs.1, cf.ev] with hv cf
    exact contDiff_iff_contDiffAt.mpr fun _ => hv.extend_cAt (fun _ hx => cf _ hx.1)
  have cw' : Nice 20 n w := cw.mono fun h _ _ => h.contDiffAt
  have cv : Nice 20 ⊤ v :=
    (cw.and hr).mono fun h _ _ =>
      (K.blur_smooth BlurWindow.back_valid h.2 h.1.continuous).contDiffAt
  have hn : m ≤ n := by omega
  refine ⟨v, cv, fun {t p} hf => ?_⟩
  apply Budget.eqOn (u := v-w) _ ((cv.level m).sub (cf.weak hn)).ev
  · evt [hs.1] with hv
    exact fun x hx => congrArg (v x - ·) (hv.extend_eq f hx)
  obtain ⟨b, hb, hf⟩ := hf.principal
  refine Budget.of_pointwise ((cv.level m).sub (cw'.weak hn)).ev fun l hl x hx => ?_

  have hw (y : ℋ (X 4)) (hy : Ev (y ∈ BlurWindow.back.reach r x)) :
      K.g.Sym (l.length+1 : ℕ) w y (fun _ => 1) b := by
    refine hs.extend_sym (K.const_mag one_ne_zero).lo fun z hz => hf.symbol ?_ (by omega)
    apply pre_mem.mp
    evt [work_before (a := 20), hx.2, hr, hy, hz] with h hxt hr hy hz
    exact ⟨hz.1, (h _ _ hz).trans ((BlurWindow.back_reach hr.le hy).2.trans hxt)⟩
  have err := K.blurry_back.blur_error hr hw
  rw [mul_comm]
  refine Pays.trans (hb.mul bid_self) ((err.bound l (by simp)).congr_right ?_)
  evt [hr]
  rw [List.map_const', List.prod_replicate, inv_pow, mul_assoc,
    pow_succ', mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), mul_one]

end

omit [Ladder] in
lemma Fleck.approx (h : Fleck n a) {r : ℋ ℝ} (hr : Ev (r ∈ Ioc 0 1))
    (hm : m+3 ≤ n) :
    ∃ a' : ℋ (Field WP), Nice 20 ⊤ a' ∧ Fleck m a' ∧
      Overall (bid r) m (a'-a) := by
  obtain ⟨v, cv, hv⟩ := h.tiny.nice.approx (hr.mono fun h => h.1) hm
  let a' : ℋ (Field WP) := fun x => symTop (v x)
  have ca' : Nice 20 ⊤ a' := cv.clm _
  have hn : m ≤ n := by omega
  have hd : Overall (bid r * negligible) m (a'-a) := by
    refine .overall fun t => ((hv (h.tiny.through t)).clm symTop).eqOn
      ((ca'.level _).sub (h.tiny.nice.weak hn)).ev ?_
    evt [h.even] with he
    intro x hx
    simp only [Pi.sub_apply, map_sub, (he x hx).fixed]
    rfl
  have hr' : bid r ≤ 1 := bid_le.mpr (.less covers.one (hr.mono fun h => ⟨h.1.le, h.2⟩))
  exact ⟨a', ca', ⟨Ev.all (fun _ _ => symTop_even _),
    ((hd.grow (mul_le_of_le_one_left' hr')).add (h.tiny.lower hn)).congr
      (Ev.all (sub_add_cancel ..))⟩, hd.grow (mul_le_of_le_one_right' negligible_lt_one.le)⟩

/-! ## Capture at finite regularity -/

lemma Near.pert_tiny (h : Near 20 G) (ha : Fleck n a) (hn : 2 ≤ n)
    (hu : Through t negligible (n+1) u) :
    Through t negligible (n-1) (pert e G a u) := by
  refine Budget.add ?_ (.of_null (h.from_negligible (hu.lower (by omega))) _)
  have hA : Through t moderate n (augment (coefAt e G) a) :=
    (Budget.of_cap ((h.cost (Desk.coef e)).cap.restrict span_work) n).add
      (((ha.tiny.through t).clm (inject e.I)).grow negligible_le)
  refine Budget.sub (hu.higher [0, 0] (by simp; omega)) fun r hr => ?_
  exact ((hA r hr).accel (hu r hr) (by omega) (by omega) hn le_top).grow
    moderate_negligible.le

public lemma Near.pert_sub_ev (hg : Near 20 G) (a : ℋ (Field WP)) {v : ℋ e.Field}
    (cu : Nice 20 2 u) (cv : Nice 20 2 v) :
    Ev (EqOn (pert e G a (u-v)) (pert e G a u - pert e G a v) (work 20)) := by
  evt [laws, hg.spot_patch, cu.ev, cv.ev,
    (cu.lower (show 1 ≤ _ by decide)).patch width20,
    (cv.lower (show 1 ≤ _ by decide)).patch width20] with hl hs cu cv cu' cv'
  exact fun _ hx => pert_sub hs cu' cv' _ (cu _ hx) (cv _ hx)

lemma Hold.finite_capture (h : Hold G n) (ha : Fleck (n+4) a)
    (cu : Nice 20 (n+4 : ℕ) u) (hb : Through t p (n+4) u)
    (hu : Through t moderate n u) (hf : Through t negligible (n-1) (pert e G a u)) :
    Through t negligible n u := by
  have hn := h.high
  -- Smooth both tests at a radius tiny even in comparison with
  -- the (possibly huge) size of u at n+4.
  obtain ⟨r, hr, cap⟩ := tiny_radius p
  obtain ⟨v, cv, hv⟩ := cu.approx (hr.mono fun h => h.1) (m := n+1) le_rfl
  obtain ⟨a', ca', ha', hw⟩ := ha.approx hr (m := n) (by omega)
  have hd := (hv hb).grow cap
  have hs := hd.lower (Nat.le_succ n)
  have mv := ((hs.grow negligible_le).add hu).congr (Ev.all (sub_add_cancel ..))
  have hf' : Through t negligible (n-1) (pert e G a' u) :=
    (hf.sub (((hw.through t).top_action hb (by omega) (by omega) (by omega)).grow cap)).congr
      (Ev.all (pert_change ..).symm)
  have fh : Through t negligible (n-1) (pert e G a' v) := by
    have hg := h.near width20
    refine ((hg.pert_tiny ha' (by omega) hd).add hf').eqOn
      ((h.pert_reg width20 ca' cv).level _).ev ?_
    evt [hg.pert_sub_ev a' (cv.level 2) (cu.weak (show 2 ≤ n+4 by omega))] with he
    exact fun _ hx => (congrArg (· + _) (he hx)).trans (sub_add_cancel ..)
  have vn := h.capture ha' ca' cv mv fh
  exact (vn.sub hs).congr (Ev.all (sub_sub_cancel ..))

/-! ## Moving the estimate to backgrounds agreeing to all orders

Move the principal difference through the admissible principal
perturbation; only lower-order and FIR tail differences are absorbed
on level n−1.
-/

lemma Hold.capture_moved (h : Hold G n) (hd : (workV 20).Null (g-G))
    (ha : Fleck (n+4) a)
    (cu : Nice 20 (n+4 : ℕ) u) (hb : Through t p (n+4) u)
    (hu : Through t moderate n u) (hf : Through t negligible (n-1) (pert e g a u)) :
    Through t negligible n u := by
  have hn := h.high
  have h₀ := h.near width20
  have hg := h₀.change hd
  let D : ℋ (LinearEq e.I) := coefAt e g - coefAt e G
  have hD (t : ℋ ℝ) (k : ℕ) : Through t negligible k D :=
    .of_null ((hg.cost_null h₀ hd (Desk.coef e)).restrict span_work) k
  have ha' : Fleck (n+4) (a + fun x => (D x).p) := by
    refine ⟨?_, .overall fun t => (ha.tiny.through t).add ((hD t _).clm (.fst ..))⟩
    evt [ha.even, hg.even e, h₀.even e] with ha hg h₀
    exact fun _ hx => (ha _ hx).add ((hg _ hx).sub (h₀ _ hx))
  apply h.finite_capture ha' cu hb hu
  have hl := hu.low_jet (show n-1 < n by omega)
  obtain ⟨_, hl'⟩ := hl.low_exists (m := 0) (by omega)
  have ht := hg.change_tail_null h₀ hd width20.area_span hl'
  exact ((hf.add (((hD t _).bilinear hl (lowerL _) (by omega)).grow negligible_mul.le)).sub
    (.of_null ht _)).congr (Ev.all (move_pert ..).symm)

public lemma Near.pert_reg (hg : Near 20 g)
    (ha : Fleck n a) (cu : Nice 20 n u) (hm : m+2 ≤ n) :
    Nice 20 m (pert e g a u) := by
  unfold Nice
  evt [laws, hg.spot m, (ha.tiny.nice.weak (show m ≤ n by omega)).ev, cu.ev] with hl hs ca cu
  exact fun _ hx => (hs _ hx).pert (ca _ hx) ((cu _ hx).lower (by exact_mod_cast hm))

/-- A priori control for finite regularity tests with a bound on one prefix,
also after negligible background change. This form costs extra regularity
on the principal perturbation; used for uniqueness but not to construct the
Picard step. -/
public lemma Hold.control (h : Hold G n) (hd : (workV 20).Null (g-G))
    (ha : Fleck (n+4) a) (hp : moderate * p = p)
    (cu : Nice 20 (n+4 : ℕ) u) (hu : Through t q (n+4) u)
    (hf : Through t p (n-1) (pert e g a u)) : Through t p n u :=
  Budget.rescale hp (hu.lower (by omega)) fun b hb hv =>
    h.capture_moved hd ha (cu.scale b) (hu.scale b) hv
      (((hf.scale b).grow hb).congr (laws.mono fun _ => (pert_smul ..).symm))

/-! ## Exact-representative consequences -/

omit [Ladder] in
public lemma Budget.bound [FiniteDimensional ℝ E] {f : ℋ (Field E)} {b c : ℋ ℝ}
    (h : Through t (p * bid b) n f) (hc : ¬ p.covers c) (hm : m+2 ≤ n) :
    Ev (Bound m (|c| * |b|) (pre t) f) := by
  refine Ev.forall_words fun w hw => Ev.forall_imp.mpr fun x hx => ?_
  have g := (h.higher w (m := 2) (by omega)).eval le_rfl (pre_mem.mp hx)
  exact (g.norm.mul_le hc).mono fun h => (le_abs_self _).trans h

/-- Exact bound at level n, from capture at level n+2. -/
public lemma Hold.exactBound (h : Hold G (n+2)) (hd : (workV 20).Null (g-G)) :
    Ev (ExactBound n g) := by
  obtain ⟨c, hc⟩ := moderate.proper
  classical
  have : Fintype Job := ⟨{.red, .c}, by rintro (_|_) <;> simp⟩
  refine Ev.exists_and.mpr ⟨|c|, (ne_of_not_covers hc).mono (fun h => abs_pos.mpr h), ?_⟩
  refine Ev.forall_finite.mpr fun e => Ev.forall_iff.mpr fun t =>
    Ev.forall_imp.mpr fun u cu => Ev.imp_iff.mpr fun ex =>
      Ev.forall_imp.mpr fun a ha => Ev.imp_iff.mpr fun hf => ?_
  change Nice 20 (n+10 : ℕ) u at cu
  obtain ⟨M, hM⟩ := Ev.exists_iff.mp ex
  have hu := Budget.of_bound cu.ev hM
  have hg := (h.near width20).change hd
  have hz (m : ℕ) : Fleck m 0 :=
    ⟨Ev.all (fun _ _ _ _ => rfl), .zero⟩
  simp only [← pert_zero] at hf
  have hf' := Budget.of_bound (hg.pert_reg (hz _) cu (by omega)).ev hf
  have hv := h.control hd (hz _) moderate_soft (cu.weak (by omega))
    (hu.lower (by omega))
    ((hf'.lower (by omega)).grow bid_soft)
  evt [hv.bound hc le_rfl, ha] with hb ha
  rwa [abs_of_nonneg ha] at hb

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Outer
