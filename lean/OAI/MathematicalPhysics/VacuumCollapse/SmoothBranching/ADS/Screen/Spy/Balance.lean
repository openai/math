module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Spy.Grade
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Spy.Purse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.KinCov

/-!
# Analytic estimates and gauge invariance for the readout

We use the local analytic functions for the Einstein, kinematic
and observational measurements together with their naturality.
Only changes of coordinates preserving a face instant up to
translation are needed here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Spy

set_option autoImplicit false

@[expose] public section

noncomputable section
/-!
## Windows in a scroll

Pointwise on the inner region we know the solution looks like
the stationary pilot up to second-order corrections. The estimates
are also wide in time, which gives the polynomial approximation
needed for reading from just a time jet. We look at recentered data,
allowing the use of the same operators. Some of these observations
also take place after a leading-order gauge change.
-/

section
open ZoomCalc hiding wide
open AxK Ext SS Kiosk
open scoped Matrix FastAdd

section
variable [Zoom]

def later (t : K) (d : Page) : Page :=
  (fun x => d.1 (shiftT t x), fun T => d.2.1 (T+t), d.2.2)

variable [AxK.Theory] {x : KV 4} {T t : K} {w : ℝ}

theorem shift_ext (t : K) (hx : x ∈ extAF w) : shiftT t x ∈ extAF w := by
  rw [extAF, Set.mem_ofPred, srad_shiftT]; exact hx

theorem shift_disc (t : K) : Set.MapsTo (shiftT t) (disc w x) (disc w (shiftT t x)) := by
  intro y hy
  rw [mem_disc, shiftT_eq_add_smul, shiftT_eq_add_smul, add_sub_add_right_eq_sub]
  exact hy

theorem shift_reg (t : K) {U : Set (KV 4)} : RegularZ w (shiftT t) U := by
  rw [show shiftT t = fun x => x + t • dt by funext x; exact shiftT_eq_add_smul ..]
  exact .add .id' (.const _)

theorem shift_tray (t : K) (hx : x ∈ tray T) : shiftT t x ∈ tray (T+t) := by
  constructor
  · rw [Kin.cabin, Set.mem_ofPred, srad_shiftT]; exact hx.1
  · change Price _ (_ + t - _)
    rw [add_sub_add_right_eq_sub]
    exact hx.2

theorem shift_booth {g : Inn} (h : Booth w g (T+t)) :
    Booth w (fun x => g (shiftT t x)) T where
  reg := h.reg.comp (shift_reg t) (fun _ => shift_tray t) (fun _ _ => shift_disc t)
  symm _ hx := h.symm _ (shift_tray _ hx)
  close := by
    obtain ⟨v, hv, hp⟩ := h.close
    refine ⟨v, hv, fun x hx => ?_⟩
    simpa only [schwarz, sdir, srad_shiftT, ksp_shiftT] using hp _ (shift_tray t hx)

variable [GaussTheory]

theorem os_recenter {g : Inn} (hw : 0 < w)
    (h : Booth w (fun x => g (shiftT t x)) 0) :
    os w g t = os w (fun x => g (shiftT t x)) 0 := by
  have hg := shift_booth (T := t) (t := -t) (show Booth w (fun x => g (shiftT t x)) _ from
    by rw [add_neg_cancel]; exact h)
  simp only [← shiftT_add, add_neg_cancel, shiftT_zero] at hg
  have := (gaussLocal hw).shift_os (s := t) (g := g) (by simpa using hg) h (fun _ _ => rfl)
  rwa [zero_add, eq_comm] at this

end

open Cal (Jac)

section
variable [Zoom] {w q : ℝ} {d : Page} {p : Pilot} {t : K}

theorem later_smul (t c : K) (d : Page) : later t (c • d) = c • later t d := rfl

theorem field_later (hp : p.Good) {x : KV 4} (hx : x ∈ nook p.width) :
    field p (later t d) x = field p d (shiftT t x) := by
  simp only [field, Pi.add_apply, later, (hp.toric x hx.1).time t]

variable [AFTheory] [AxK.Theory]

theorem Paid.later (h : Paid w q d) (hw : 0 < w) (ht : High (-w) t) :
    Paid w q (later t d) :=
  let hg := (h.reg hw.le).comp (shift_reg t) (fun _ => shift_mem ht) (fun _ _ => shift_disc t)
  ⟨hg.liftsOn, hg.hol, fun _ hx => h.symm _ (shift_mem ht hx),
    fun _ hx => h.knob _ (hx.add ht), fun _ hx => h.price _ (shift_mem ht hx),
    fun _ hx => h.price_knob _ (hx.add ht), h.scalar⟩

theorem Soft.later {J : Tests} (h : Soft J p q d) (hw : 0 < p.width) (ht : High (-p.width) t)
    (he : ∀ x ∈ nook p.width, ∀ n d, Slight p.width d →
      report J p x n (later t d) = report J p (shiftT t x) n d) :
    Soft J p q (later t d) := by
  obtain ⟨r, hr⟩ := h.paid
  refine ⟨⟨_, hr.later hw ht⟩, fun x hx n => ?_⟩
  convert h.tested _ (shift_mem ht hx) n using 1
  refine difZ_congr_line (Filter.mem_of_superset (disc_mem_nhdsZ (-r)) ?_)
  intro c hc
  simpa only [Set.mem_ofPred, zero_add, later_smul] using he x hx n _ (hr.slight_line hc)

end

section
variable [Zoom] {f g : Vec} {x : KV 4}

open Filter in
theorem jac_congr (h : f =ᶠ[nhdsZ x] g) : Jac f x = Jac g x := by
  ext i j
  exact difZ_congr (h.mono fun _ hy => congrFun hy i) _

theorem reg_jac [AFTheory] {w : ℝ} (hw : 0 ≤ w) (hf : RegAF w f) : RegAF w (Jac f) :=
  let h (i) : RegAF w (fun x => f x i) :=
    ⟨hf.lifts.apply i, fun x hx _ a m => hf.hol x hx a m i⟩
  let h' (i j) : RegAF w (fun x => Jac f x i j) := (h i).dif hw _
  ⟨.matrix fun i j => (h' i j).lifts, fun x hx _ a m i j => (h' i j).hol x hx a m⟩

theorem nice_shift [AxK.Theory] (t : K) (x : KV 4) : Cal.niceV (shiftT t) x :=
  Cal.niceV_zoom.mpr ⟨_, (shift_reg (w := 0) t).hol _ (Set.mem_univ x)⟩

end

/-! ### Long windows -/

open Tests Scroll

variable [Request] [Design] [Block] {p : Pilot} {x : KV 4} {T : K}

theorem circuit_of_nook (hp : p.Worthy) (ht : High (-p.width) T) : T ∈ circuit :=
  ht.mono (by zprice [hp.width_hi])

theorem nook_sub (hp : p.Worthy) : nook p.width ⊆ path p :=
  fun _ hx => ⟨hx.1, hx.2.mono (by zprice [hp.width_hi])⟩

theorem circuit_disc : circuit = disc wide 0 := by
  ext; simp only [circuit, Set.mem_ofPred, mem_disc, sub_zero]

theorem circuit_add {t : K} (hs : T ∈ circuit) (ht : t ∈ circuit) : T+t ∈ circuit :=
  High.add hs ht

/-- Sample referred to time t. -/
def centered (s : Shelf p) (t : K) : Page :=
  ((fun x => s.val.g (shiftT t x)) - p.g, fun T => (s.val.a (T+t)).1, ftn^2)

theorem centered_field (s : Shelf p) (t : K) :
    field p (centered s t) = fun x => s.val.g (shiftT t x) :=
  add_sub_cancel ..

section
variable [AxK.Theory]

theorem shift_path (ht : T ∈ circuit) (hx : x ∈ path p) : shiftT T x ∈ path p := by
  refine ⟨shift_ext T hx.1, ?_⟩
  rw [shiftT_eq_add_smul]
  change High _ _
  zprice [(show High wide _ from ht), (show High wide _ from hx.2), price_dt]

omit [AxK.Theory] in
theorem time_path (s : Shelf p) (hx : x ∈ path p) :
    Hol (fun t => s.val.g (shiftT t x)) circuit :=
  let ht : x 0 ∈ circuit := High.apply hx.2 0
  fun _ ha hm => s.property.time x hx ((Arc.const (x 0)).add ha)
    (fun _ hy => circuit_add ht (hm hy))

variable [AFTheory]

theorem centered_paid (hp : p.Worthy) (s : Shelf p) (ht : T ∈ circuit) :
    Paid p.width small (centered s T) := by
  have m : Set.MapsTo (shiftT T) (nook p.width) (path p) :=
    fun _ hx => shift_path ht (nook_sub hp hx)
  have hw := (width_pos hp).le
  let hg := regularAF hw hp.reg
  have hs := shift_reg (U := nook p.width) (w := p.width) T
  refine ⟨(s.property.lifts.comp hs.liftsOn m).sub hg.liftsOn,
    fun x hx => Hol.sub ?_ (hg.hol x hx),
    fun _ hx => (s.property.symm _ (m hx)).sub (hp.symm _ hx.1),
    fun _ h => s.property.adjustment _ (circuit_add (circuit_of_nook hp h) ht),
    fun x hx => ?_, fun _ h => s.property.cost _ (circuit_add (circuit_of_nook hp h) ht),
    (show Price small (ftn^2) from by zprice [])⟩
  · exact (s.property.hol _ (m hx)).comp (hs.hol x hx)
      (fun _ hy => disc_sub hw (m hx).1 (shift_disc T hy))
  · change Price _ (s.val.g (shiftT T x) - p.g x)
    rw [← (hp.toric x hx.1).time T]
    refine s.property.inner _ (m hx) ?_
    rw [srad_shiftT]
    exact (srad_price hx.2.price).mono (by zprice [hp.width_hi])

theorem centered_sound (hp : p.Worthy) (s : Shelf p) (ht : T ∈ circuit) :
    Sound p.width (fun x => s.val.g (shiftT T x)) := by
  rw [← centered_field]
  exact Sound.field (width_pos hp) ⟨hp.toGood, le_rfl⟩
    ⟨small, by zprice [], centered_paid hp s ht⟩

theorem scroll_sound (hp : p.Worthy) (s : Shelf p) : Sound p.width s.val.g := by
  simpa only [shiftT_zero] using centered_sound hp s (T := 0) High.zero

variable [GaussTheory]

theorem os_wide (hp : p.Worthy) (s : Shelf p) (i n) :
    Hol (fun t => os p.width s.val.g t i n) circuit := by
  intro t ht hm
  have hw := width_pos hp
  have hb z (hz : z ∈ delta) := (centered_sound hp s (hm hz)).booth (T := 0) High.zero
  refine ((gaussLocal hw).arc_os hb (fun x hx => ?_) i n).congr (fun z hz => ?_)
  · exact time_path s (nook_sub hp (tray_sub hw High.zero hx)) ht hm
  · exact congrFun (congrFun (os_recenter hw (hb z hz)).symm i) n

variable [IntegrationTheory] [KAreaRender] [GenericTheory] [ArcTheory]

theorem scroll_long (J : Tests) (hp : p.Worthy) (s : Shelf p) : Long J s := by
  have hw := width_pos hp
  let F := fun d => hear J p.width (field p d) 0
  have hf : Windowed p.width (-2*p.width) F :=
    (sensor_hear J hp.toGood hw High.zero).win

  have hb t ht := (centered_sound hp s (T := t) ht).booth (T := 0) High.zero
  have he (t) (ht : t ∈ disc wide 0) :
      Price (2*life-100*lumen) (hear J p.width s.val.g t - F 0) := by
    rw [← circuit_disc] at ht
    have hfg : F (centered s t) = hear J p.width s.val.g t := by
      unfold F hear
      rw [centered_field, os_recenter hw (hb t ht)]
    rw [← hfg]
    let hd := centered_paid hp s ht
    simpa using ((hf.first hd (by zprice [])).mono
      (by zprice [hp.width_hi] : 2*life-100*lumen ≤ _)).add
      ((hf.price hd).mono (by zprice [hp.width_hi]))
  refine ⟨?_, fun t ht => ?_, fun t ht => (he t ht).sub_trans (he 0 mem_disc_self).sub_symm⟩
  · rw [← circuit_disc]
    intro t ht hm i j
    refine arc_integralZ_finite (fun n _ => (os_wide hp s i n ht hm).linear (pairMap _))
      (fun z hz => ?_)
    rw [kArea_set, os_recenter hw (hb _ (hm hz))]
    exact pair_lifts (J.ok j).reg.liftsOn (lifts_os hw (hb _ (hm hz)) i)
  · simpa using ((he t ht).mono (by zprice [] : -lumen ≤ _)).add
      (hf.initial.mono (by zprice [hp.width_hi]))
end

/-! ### Leading gauge change -/

theorem write_eq (s : Shelf p) (X : Vec) :
    writeOn s X = (gpull (via (-X)) s.val.g - p.g, fun t => (s.val.a t).1, ftn^2) := by
  simp only [writeOn]
  rw [show via (-X) = fun x => x - X x by funext x; rw [via, Pi.neg_apply, sub_eq_add_neg]]

theorem field_write (s : Shelf p) (X : Vec) :
    field p (writeOn s X) = gpull (via (-X)) s.val.g := by
  simp only [write_eq, field, add_sub_cancel]

theorem dial_write (s : Shelf p) (X : Vec) (ht : T ∈ circuit) :
    dial (writeOn s X) T = s.val.a T := by
  refine Prod.ext ?_ ?_
  · exact zero_add _
  · exact (add_zero _).trans (s.property.rates T ht).symm

section
variable [Cal.ZoomTheory]

theorem write_zero (s : Shelf p) :
    writeOn s 0 = (s.val.g - p.g, fun t => (s.val.a t).1, ftn^2) := by
  simp only [writeOn, Pi.zero_apply, sub_zero]
  congr 2; funext x
  simp [gpull, jac_id]

variable [AFTheory] [AxK.Theory]

theorem paid_zero (hp : p.Worthy) (s : Shelf p) :
    Paid p.width small (writeOn s 0) := by
  rw [write_zero]
  simpa only [centered, shiftT_zero, add_zero] using centered_paid hp s (T := 0) High.zero
end

variable {X : Vec}

section
variable [AFTheory] [AxK.Theory]

abbrev charge := 2*life - 200*lumen

theorem Bend.staff (h : Bend p X) (hp : p.Worthy) : Staff p.width charge X where
  reg := regularAF (width_pos hp).le h.ear.reg
  price _ hx := by
    obtain ⟨_, _, hs, hr⟩ := cost (width_pos hp).le hx
    exact (h.bound.val hx.1 hr).mono (by norm_num; zprice [hs, hp.width_hi])
  fixed := h.screen

theorem Bend.staff_neg (h : Bend p X) (hp : p.Worthy) : Staff p.width charge (-X) := by
  simpa using (h.staff hp).smul Price.one.neg

variable [ArcTheory] [ToolsTheory] [KCartDiff] [Cal.ZoomTheory]

theorem Bend.sound (h : Bend p X) (hp : p.Worthy) (s : Shelf p) :
    Sound p.width (field p (writeOn s X)) := by
  rw [field_write]
  exact (h.staff_neg hp).pull (scroll_sound hp s) (by zprice [hp.width_hi])

/-- The pilot change accounts for the leading effect of a bend on
any marked sample. -/
theorem Bend.effect (h : Bend p X) (hp : p.Worthy) (s : Shelf p) :
    Paid p.width (quota 2) (writeOn s X - writeOn s 0 + lie p X) := by
  let φ := via (-X)
  have hw := width_pos hp
  have hok : Okay p p.width := ⟨hp.toGood, le_rfl⟩
  have hq : p.width < charge := by zprice [hp.width_hi]
  have hg := scroll_sound hp s
  have hb := Sound.pilot hw hok
  have hx := h.staff_neg hp
  have hg' := hx.pull hg hq
  have hb' := hx.pull hb hq

  let g := s.val.g - p.g
  have hd : Paid p.width (quota 2) (gpull φ g - g, 0) := by
    rw [show gpull φ g = _ from gpull_sub _ _ _]
    refine paid_metric ((hg'.reg.sub hb'.reg).sub (hg.reg.sub hb.reg))
      (fun x h => ((hg'.symm x h).sub (hb'.symm x h)).sub
        ((hg.symm x h).sub (hb.symm x h))) ?_
    rw [← gpull_sub]
    intro x hm
    have hz := paid_zero hp s
    rw [write_zero] at hz
    have hi := disc_nook hw.le hm
    exact (gpull_diff (hz.hol x hm) (fun _ hy => hz.price _ (hi hy)) (hx.reg.hol x hm)
      (fun _ hy => hx.price _ (hi hy)) hq).mono (by rw [quota_two]; zprice [hp.width_hi])
  have hv : Paid p.width (quota 2) (veer p (-X) + lie p X) := by
    have ht := (h.staff hp).veer_paid hw hok Price.one.neg (by simpa using hq)
    have hle : quota 2 ≤ 2*(0+charge-p.width) := by rw [quota_two]; zprice [hp.width_hi]
    simpa using ht.mono hle
  convert hd.add hv using 1
  rw [write_zero, write_eq]
  dsimp only [veer, φ, g]
  rw [gpull_sub]
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.fst_sub]; abel
  · simp

end

/-! ### A narrower overlap, still reaching to outer scales

The cubic-growth gauges can be used unchanged here. When
estimating derivatives we'll use the annular disks.
-/

abbrev reach := life - 10^4*lumen

def wait : Set K := disc (-reach) 0

def room (p : Pilot) : Set (KV 4) :=
  {x ∈ extAF p.width | High (-reach) x}

theorem mem_wait : T ∈ wait ↔ High (-reach) T := by rw [wait, mem_disc, sub_zero]

theorem time_room (hx : x ∈ room p) : x 0 ∈ wait := mem_wait.mpr (hx.2.apply 0)

theorem reach_pos : 0 < reach := by zprice []

theorem wide_reach : wide < -reach := by zprice []

theorem wait_sub : wait ⊆ circuit := fun _ ht => (mem_wait.mp ht).mono wide_reach.le

theorem room_sub : room p ⊆ path p := fun _ hx => ⟨hx.1, hx.2.mono wide_reach.le⟩

theorem nook_room (hp : p.Worthy) : nook p.width ⊆ room p :=
  fun _ hx => ⟨hx.1, hx.2.mono (by zprice [hp.width_hi])⟩

variable [AxK.Theory]

theorem shift_room (ht : T ∈ wait) (hx : x ∈ room p) : shiftT T x ∈ room p := by
  refine ⟨shift_ext T hx.1, ?_⟩
  rw [shiftT_eq_add_smul]
  zprice [mem_wait.mp ht, hx.2, price_dt]

theorem parity_room (hx : x ∈ room p) : parity x ∈ room p := by
  constructor
  · rw [extAF, Set.mem_ofPred, srad_parity]
    exact hx.1
  rw [← parityM_mulVec]
  zprice [hx.2, price_parityM]

variable [AFTheory]

theorem room_cost (hp : p.Worthy) (hx : x ∈ room p) :
    ∃ s : ℝ, 0 ≤ s ∧ s < reach ∧ ExactPrice (-s) (srad x) := by
  obtain ⟨s, hs, h⟩ := exists_cost hp.width hx.1
  exact ⟨s, hs, by zprice [srad_high hx.2, h], h⟩

theorem disc_room (hp : p.Worthy) (hx : x ∈ room p) :
    discAF p.width x ⊆ room p := by
  intro y hy
  refine ⟨discAF_subset hp.width hx.1 hy, ?_⟩
  obtain ⟨s, hs, hq, hr⟩ := room_cost hp hx
  rw [discAF_eq hr, mem_disc] at hy
  rw [← sub_add_cancel y x]
  zprice [hy, hq, hx.2, hp.width]

theorem nhds_room (hp : p.Worthy) (hx : x ∈ room p) : room p ∈ nhdsZ x :=
  Filter.mem_of_superset (discAF_mem ..) (disc_room hp hx)

/-- Coordinate map into the original sample. -/
def send (X : Vec) := via (-X)

namespace Bend

theorem close (h : Bend p X) (hp : p.Worthy) (hx : x ∈ room p) :
    send X x ∈ discAF p.width x := by
  obtain ⟨s, _, hq, hr⟩ := room_cost hp hx
  rw [discAF_eq hr, mem_disc, send, via, Pi.neg_apply, add_sub_cancel_left]
  exact (h.bound.val hx.1 hr).neg.high (by norm_num; zprice [hq, hp.width_hi])

theorem maps (h : Bend p X) (hp : p.Worthy) : Set.MapsTo (send X) (room p) (room p) :=
  fun _ hx => disc_room hp hx (h.close hp hx)

theorem maps_disc (h : Bend p X) (hp : p.Worthy) (hx : x ∈ room p) :
    Set.MapsTo (send X) (discAF p.width x) (discAF p.width x) := by
  intro y hy
  have hc := h.close hp (disc_room hp hx hy)
  obtain ⟨s, _, _, hr⟩ := room_cost hp hx
  rw [discAF_eq (cost_discAF hr hp.width hy)] at hc
  rw [discAF_eq hr] at hy ⊢
  exact kBall_trans hc hy

omit [AFTheory] in
theorem shift (h : Bend p X) (hx : x ∈ extAF p.width) (t : K) :
    send X (shiftT t x) = shiftT t (send X x) := by
  simp only [send, via, Pi.neg_apply, h.ear.sta x hx t]
  simp only [shiftT_eq_add_smul]; abel

omit [AFTheory] in
theorem even_send (h : Bend p X) (hx : x ∈ extAF p.width) :
    send X (parity x) = parity (send X x) := by
  simp only [send, via, Pi.neg_apply, h.even x hx]
  simp only [← parityM_mulVec, Matrix.mulVec_add, Matrix.mulVec_neg]

omit [AFTheory] [AxK.Theory] in
theorem reg (h : Bend p X) : RegAF p.width (send X) :=
  ⟨.add .id h.ear.reg.lifts.neg, fun _ hx => Hol.add .id (h.ear.reg.hol _ hx).neg⟩

omit [AxK.Theory] in
theorem nice (h : Bend p X) (hx : x ∈ extAF p.width) : Cal.niceV (send X) x :=
  Cal.niceV_zoom.mpr (h.reg.holAt hx)

variable [Cal.ZoomTheory]

theorem shift_jac (h : Bend p X) (hp : p.Worthy) (hx : x ∈ extAF p.width) (t : K) :
    Jac (send X) (shiftT t x) = Jac (send X) x := by
  have e : Jac (fun y => send X (shiftT t y)) x = Jac (fun y => shiftT t (send X y)) x :=
    jac_congr (Filter.mem_of_superset (extAF_mem hp.width hx) (fun _ hy => h.shift hy t))
  rwa [Cal.Jac_comp (h.nice (shift_ext t hx)) (nice_shift t x),
       Cal.Jac_comp (nice_shift _ _) (h.nice hx),
       jac_shiftT, jac_shiftT, one_mul, mul_one] at e

theorem even_jac (h : Bend p X) (hp : p.Worthy) (hx : x ∈ room p) :
    Jac (send X) (parity x) = parityM * Jac (send X) x * parityM := by
  have e : Jac (fun y => send X (parity y)) x = Jac (fun y => parity (send X y)) x :=
    jac_congr (Filter.mem_of_superset (extAF_mem hp.width hx.1) (fun _ => h.even_send))
  have hn (x) : Cal.niceV parity x := Cal.niceV_zoom.mpr
    ⟨0, hol_parity.mono (Set.subset_univ _)⟩
  rw [Cal.Jac_comp (h.nice (parity_room hx).1) (hn _),
      Cal.Jac_comp (hn _) (h.nice hx.1), jac_parity, jac_parity] at e
  rw [← e, mul_assoc, parityM_mul_self, mul_one]

variable [ArcTheory]

omit [AxK.Theory] in
theorem jac_change (h : Bend p X) (hp : p.Worthy) (hx : x ∈ room p) {s : ℝ}
    (hr : ExactPrice (-s) (srad x)) :
    Price (2*life - 100*lumen - 2*s - p.width) (Jac (send X) x - 1) := by
  have hw := hp.width
  have hn : RegAF p.width (-X) := h.ear.reg.neg
  rw [send, jac_via (Cal.niceV_zoom.mpr (hn.holAt hx.1)), add_sub_cancel_left]
  have hd : ∀ y ∈ disc (p.width-s) x, Price (2*life - 100*lumen + -3*s) ((-X) y) := by
    rw [← discAF_eq hr]
    intro y hy
    simpa using (h.bound.val (discAF_subset hw hx.1 hy) (cost_discAF hr hw hy)).neg
  exact (jac_price (by rw [← discAF_eq hr]; exact hn.hol x hx.1) hd).mono (by linarith)

theorem jac_high (h : Bend p X) (hp : p.Worthy) (hx : x ∈ room p) :
    High 0 (Jac (send X) x - 1) :=
  let ⟨_, _, hq, hr⟩ := room_cost hp hx
  (h.jac_change hp hx hr).high (by zprice [hq, hp.width_hi])

theorem jac (h : Bend p X) (hp : p.Worthy) (hx : x ∈ room p) : Crisp (Jac (send X) x) :=
  Crisp.one.of_high (h.jac_high hp hx)

end Bend

variable [ArcTheory] [Cal.ZoomTheory] [ToolsTheory]

omit [AxK.Theory] [Cal.ZoomTheory] in
theorem scroll_crisp (hp : p.Worthy) (s : Shelf p) (hx : x ∈ path p) :
    Crisp (s.val.g x) :=
  (Sound.pilot_crisp ⟨hp.toGood, le_rfl⟩ hx.1).of_high (s.property.close x hx)

/-- Shape of the bent solution in the narrower overlap.
(Neck expansions will be studied separately.) -/
structure BoundBook (p : Pilot) (d : Page) : Prop where
  lifts : LiftsOn d.1 (room p)
  hol : ∀ x ∈ room p, Hol d.1 (discAF p.width x)
  time : ∀ x ∈ room p, Hol (fun t => d.1 (shiftT t x)) wait
  symm : ∀ x ∈ room p, (d.1 x).IsSymm
  even : ∀ x ∈ room p, EvenAt d.1 x
  crisp : ∀ x ∈ room p, Crisp (field p d x)
  inner : ∀ x ∈ nook p.width, ∀ t ∈ wait,
    Price (2*life - 500*lumen) (d.1 (shiftT t x))

namespace Bend

omit [ArcTheory] [ToolsTheory] in
theorem pull_shift (h : Bend p X) (hp : p.Worthy) (hx : x ∈ room p) (t : K) (g : Inn) :
    gpull (send X) g (shiftT t x) = gpull (send X) (fun y => g (shiftT t y)) x := by
  simp only [gpull, h.shift hx.1 t, h.shift_jac hp hx.1 t]

private theorem inner (h : Bend p X) (hp : p.Worthy) (s : Shelf p)
    (hx : x ∈ nook p.width) {t : K} (ht : t ∈ wait) :
    Price (2*life - 500*lumen) ((writeOn s X).1 (shiftT t x)) := by
  rw [write_eq]
  change Price _ (gpull (send X) _ _ - p.g _)
  rw [h.pull_shift hp (nook_room hp hx), (hp.toric x hx.1).time t]
  have hg := centered_sound hp s (wait_sub ht)
  have hw := disc_nook hp.width hx
  have hc := h.staff_neg hp
  have hm := gpull_diff (hg.hol hx) (fun _ hy => hg.price (hw hy))
    (hc.reg.hol x hx) (fun _ hy => hc.price _ (hw hy)) (by zprice [hp.width_hi])
  exact (hm.mono (by zprice [hp.width_hi])).sub_trans
    (((centered_paid hp s (wait_sub ht)).price x hx).mono (by zprice []))

omit [ArcTheory] [ToolsTheory] in
theorem pull_even (h : Bend p X) (hp : p.Worthy) (hx : x ∈ room p)
    {g : Inn} (hg : EvenAt g (send X x)) :
    EvenAt (gpull (send X) g) x := by
  unfold EvenAt gpull
  have e (M : KMat 4 4) : parityM * (parityM * M) = M := by
    rw [← mul_assoc, parityM_mul_self, one_mul]
  rw [h.even_send hx.1, h.even_jac hp hx, hg]
  simp only [Matrix.transpose_mul, transpose_parityM, mul_assoc, e]

theorem book (h : Bend p X) (hp : p.Worthy) (s : Shelf p) : BoundBook p (writeOn s X) := by
  have m : Set.MapsTo (send X) (room p) (path p) :=
    fun _ hx => room_sub (h.maps hp hx)
  have sub : room p ⊆ extAF p.width := fun _ hx => hx.1
  have j := reg_jac hp.width h.reg
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ hx _ ht => h.inner hp s hx ht⟩
  · rw [write_eq]
    have l := j.lifts.mono sub
    have lt : LiftsOn (fun x => (Jac (send X) x)ᵀ) (room p) := .matrix fun _ _ => l.entry _ _
    exact ((lt.matMul (s.property.lifts.comp (h.reg.lifts.mono sub) m)).matMul l).sub
      (hp.reg.lifts.mono sub)
  · intro x hx
    rw [write_eq]
    have v := j.hol _ hx.1
    have vt : Hol (fun x => (Jac (send X) x)ᵀ) (discAF p.width x) :=
      fun _ a b i j => (v a b).entry j i
    have g : Hol s.val.g (discAF p.width x) := s.property.hol _ (room_sub hx)
    exact ((vt.mul (g.comp (h.reg.hol x hx.1) (h.maps_disc hp hx))).mul v).sub (hp.reg.hol x hx.1)
  · intro x hx
    rw [write_eq]
    change Hol (fun t => gpull (send X) _ _ - p.g _) wait
    simp only [h.pull_shift hp hx]
    refine Hol.sub ?_ ((Hol.const (p.g x)).congr (fun t _ => ((hp.toric x hx.1).time t).symm))
    exact ((Hol.const _).mul ((time_path s (m hx)).mono wait_sub)).mul (.const _)

  · intro x hx
    rw [write_eq]
    exact (gpull_symm (s.property.symm _ (m hx))).sub (hp.symm x hx.1)
  · intro x hx
    rw [write_eq]
    change gpull (send X) _ (parity x) - p.g _ = parityM * (gpull (send X) _ x - p.g x) * _
    rw [h.pull_even hp hx (s.property.even _ (m hx)), hp.even x hx.1, mul_sub, sub_mul]
  · intro x hx
    rw [field_write]
    have c := scroll_crisp hp s (m hx)
    have b := h.jac hp hx
    change Crisp (gpull (send X) _ _)
    unfold gpull
    constructor
    · zprice [c.price, b.price]
    · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      simpa using (b.det.mul c.det).mul b.det

end Bend

end

open ZoomCalc hiding wide
open AxK Ext SS Kiosk
open scoped Matrix FastAdd

open Kin hiding field
open Cal

/-! ### Kinematic sensors -/

section

variable [Zoom] {p : Pilot} {w : ℝ} {T : K}

lemma dial_line (d : Page) (t T : K) : dial (t • d) T = stand + t • key d T := by
  simp [dial, key]

lemma dial_zero (T : K) : dial 0 T = stand := by simp [dial, key]

lemma lifts_ang : Lifts (fun n : KS2 => n.1) :=
  ⟨fun q => q.val, fun _ _ _ hx => hx.ksph_val⟩

lemma lifts_face (T : K) : Lifts (face T) := by
  refine .pi (fun i => ?_)
  cases i using Fin.cases with
  | zero => exact .const T
  | succ i => exact (.smul (.const (3:K)) (lifts_ang.apply i))

lemma jet_reg [KCartDiff] {g : Inn} {s} (h : RegularZ w g s) :
    RegularZ w (jet g) s :=
  h.pair (.pi fun i => .matrix fun j k => (h.entry j k).difZ_self (.const (Pi.single i 1)))

variable [ArcTheory] [AxK.Theory] [AFTheory] [ToolsTheory] {g : Inn}

theorem Sound.tender (h : Sound w g) (ht : High (-w) T) (n : KS2) :
    Tender n.val (g (face T n)) :=
  (Tender.schwarz T n).near (by rw [sub_self]; exact .zero)
    (h.high (face_mem h.width ht n))

theorem Sound.face_price (h : Sound w g) (ht : High (-w) T) (n : KS2) :
    Price (-w) (jet g (face T n)) := by
  have hx := face_mem h.width ht n
  refine ⟨(h.price hx).mono (by linarith [h.width]), fun i j k => ?_⟩
  have hh : Hol (fun y => g y j k) (disc w (face T n)) :=
    fun _ ha hm => (h.hol hx ha hm).entry j k
  simpa using! hh.price_difZ_disc (fun _ hy => (h.price
    (disc_nook h.width.le hx hy)).entry j k) mem_disc_self (price_basis i)

variable [ElemTheory]
variable (hw : 0 < w) (hp : Okay p w) (ht : High (-w) T)
include hw hp ht

theorem pair_bound {d : Page} (hd : Slight w d)
    (n : KS2) (c : Knob) (hc : Price 0 (c.point n)) :
    let u := put p (field p d) (dial d T) c T n
    u ∈ vault ∧ Price (-w) (purse u) := by
  have hg := Sound.pilot hw hp
  have hf := Sound.field hw hp hd
  intro u
  have hu : u ∈ vault := ⟨hg.tender .zero n, hf.tender ht n⟩
  refine ⟨hu, purse_price hu hw.le ⟨hg.face_price .zero n, hf.face_price ht n⟩ ⟨?_, hc⟩⟩
  obtain ⟨_, hr, hd⟩ := hd
  change Price 0 (0 + d.2.1 T n, ((1, 0):K × K)+0)
  rw [zero_add, add_zero]
  exact ⟨(hd.price_knob T ht n).mono hr.le, Price.one, Price.zero⟩

variable [ZoomTheory]

theorem pair_window (n : KS2) (c : Knob) (hc : Price 0 (c.point n)) :
    Windowed w (-w) (fun d => (gap p (field p d) (dial d T) T n,
      Kin.field p (field p d) (dial d T) c T n)) := by
  intro _ _ u hu
  simp only [← purse_face]
  refine ⟨purse_hol.comp ?_ (fun _ hx => (pair_bound hw hp ht (.combo hu hx) n c hc).1),
    fun _ hx => (pair_bound hw hp ht (.combo hu hx) n c hc).2⟩
  have h := combo_family hw hp (face_mem hw ht n) hu
  have g := h.ready (.disc ..)
  exact fun _ ha hm => ⟨.const _, ⟨.const _, combo_arc u ha,
    fun i j k => Poly.left (g.dm i j k) mem_disc_self ha hm⟩,
    ⟨.add (.const _) (combo_func_arc u ha n), .const (stand.2 + 0)⟩, .const _⟩

theorem sensor_gap (n : KS2) :
    Sensor w (-w)
      (fun d => gap p (field p d) (dial d T) T n)
      (fun d => clin p d.1 (key d T) T n) where
  win := by
    intro _ _ u hu
    have h := (pair_window hw hp ht n 0 ⟨.zero, .zero⟩).test hu
    exact ⟨h.1.fst, fun a ha => (h.2 a ha).fst⟩
  linear := by
    intro _ d _ _
    simp only [dial_line]
    exact dif_gap p p.g d.1 stand (key d T) T n

theorem sensor_field (n : KS2) (c : Knob) (hc : Price 0 (c.point n)) :
    Sensor w (-w)
      (fun d => Kin.field p (field p d) (dial d T) c T n)
      (fun d => dfield p p.g d.1 stand (key d T) c T n) where
  win := by
    intro _ _ u hu
    have h := (pair_window hw hp ht n c hc).test hu
    exact ⟨h.1.snd, fun a ha => (h.2 a ha).snd⟩
  linear := by
    intro _ d _ _
    simp only [dial_line]
    rfl

variable [KCartDiff]

theorem lifts_field {d} (hd : Slight w d) {c : Knob} (hc : Lifts c.1) :
    Lifts (Kin.field p (field p d) (dial d T) c T) := by
  have hg := Sound.pilot hw hp
  have hf := Sound.field hw hp hd
  have ha : Lifts (dial d T).1 := by
    obtain ⟨_, _, hd⟩ := hd
    exact .add (.const _) (hd.knob T ht).liftsOn
  have h : Lifts (put p (field p d) (dial d T) c T) :=
    lifts_ang.pair (.pair
      (((jet_reg hg.reg).liftsOn.comp (lifts_face 0)
        (fun _ _ => face_mem hw .zero _)).pair
      ((jet_reg hf.reg).liftsOn.comp (lifts_face T) (fun _ _ => face_mem hw ht _)))
      ((ha.pair (.const _)).pair (hc.pair (.const _))))
  exact (purse_lifts.comp h (fun n _ => ⟨hg.tender .zero n, hf.tender ht n⟩)).snd.congr
    fun n _ => congrArg Prod.snd (purse_face ..)

variable [GenericTheory] [IntegrationTheory] [KAreaRender]

theorem sensor_draft (n : KS2) :
    Sensor w (-w)
      (fun d => (draft p (field p d) (dial d T) T).point n)
      (fun d => (Kin.reply p d.1 (key d T) T).point n) :=
  (sensor_field hw hp ht n (1, 0, 0) ⟨.one, .zero, .zero⟩).pair <|
    (Sensor.area (fun m => sensor_field hw hp ht m (0, 1, 0) ⟨.zero, .one, .zero⟩)
      (fun _ hd => lifts_field hw hp ht hd (.const _))).pair
    (Sensor.area (fun m => sensor_field hw hp ht m (0, 0, 1) ⟨.zero, .zero, .one⟩)
      (fun _ hd => lifts_field hw hp ht hd (.const _)))

theorem sensor_msg (n : KS2) :
    Sensor w (-w)
      (fun d => (msg p (field p d) (dial d T) T).point n)
      (fun d => (Kin.reply p d.1 (key d T) T).point n) := by
  have h := (sensor_draft hw hp (T := 0) .zero n).win.initial
  rw [field_zero, dial_zero] at h
  exact (sensor_draft hw hp ht n).offset h

end

theorem audible [Zoom] [ArcTheory] [AxK.Theory] [AFTheory] [ToolsTheory]
  [ElemTheory] [Cal.ZoomTheory] [KCartDiff] [GenericTheory] [IntegrationTheory] [KAreaRender]
  [GaussTheory]
    (J : Tests) {p : Pilot} (hp : p.Good) (hw : 0 < p.width) : Audible J p := by
  intro x hx n
  have ht : High (-p.width) (x 0) := hx.2.apply 0
  have h : Okay p p.width := ⟨hp, le_rfl⟩
  exact ((sensor_bulk hw h hx).mono (by linarith)).pair <|
    ((sensor_gap hw h ht n).mono (by linarith)).pair <|
      ((sensor_msg hw h ht n).mono (by linarith)).pair
        ((sensor_hear J hp hw ht).mono (by linarith))

/-! ### Covariance -/

section

variable [Zoom] {T t : K} {p : Pilot} {g g' : Inn} {φ : Vec} {w : ℝ}

theorem einstein_zero [ZoomTheory] {x Λ} (hg : EE.Spot.IsMetricAt g x)
    (hv : EE.Spot.ricci g x = Λ • g x) : EE.Spot.einstein Λ g x = 0 :=
  (hg.isMetric.einstein_zero_iff (by simp) ..).mpr hv

variable [AxK.Theory] [AFTheory] [ToolsTheory] [ArcTheory]

theorem Sound.skin (h : Sound w g) (ht : High (-w) T) : SkinOK T g where
  smooth := (h.reg.mono (by rintro _ ⟨n, rfl⟩; exact face_mem h.width ht n)).smoothZ
  symm n := (h.metric (face_mem h.width ht n)).eventually_isSymm
  det n := (h.metric (face_mem h.width ht n)).det_ne
  timelike n := by
    rw [normSq_face]
    exact (h.tender ht n).pos

variable [CovTheory]

theorem pull_kin (hp : p.Good) (hg : Sound w g) (hT : High (-w) T) (ht : High (-w) t)
    (hr : RegularZ w φ (nook w))
    (hd : ∀ x ∈ nook w, 0 < (Jac φ x).det)
    (hf : ∀ s n, φ (face s n) = face (s+t) n)
    (he : Set.EqOn g' (gpull φ g) (nook w))
    {a : Knob} (ha : a.Nice) :
    gap p g' a T = gap p g a (T+t) ∧ msg p g' a T = msg p g a (T+t) := by
  let s : Screw := ⟨T, T+t, false, 0, 1, 0⟩
  have hn := face_mem hg.width hT
  have e (n) : move false 0 n = n :=
    Subtype.ext (congrArg ksp (rot_zero _))
  have turn : s.turn = id := funext e
  have knob : s.knob a = a := by rw [Screw.knob, turn]; simp [s]
  have dual (b : Knob) : s.dual b = b := by rw [Screw.dual, turn]; simp [s]
  have jac (x) : s.jac x = 1 := by
    simp [s, Screw.jac, Screw.angle, moveM, rotM_zero, kick, rate]
  have warp : Warp s φ := by
    refine ⟨(hr.mono (by rintro _ ⟨_, rfl⟩; exact hn _)).smoothZ, zero_lt_one,
      fun n => hd _ (hn n), fun z => z+t, fun _ => 0,
      ⟨0, .pair (.add .id' (.const _)) (.const _)⟩, ?_, ?_⟩
    · simp [s, frameAt, HolAt.id.difZ_add (.const t), difZ_id, difZ_const]
    · exact .of_forall fun z n => by rw [hf]; change _ = face _ (move false 0 _); rw [e]
  have warps : Warps s.T φ g g' :=
    fun n => Filter.mem_of_superset (nhds_nook hg.width.le (hn n)) (fun _ hy => he hy)
  have H := (atPilot hp.toShape).warp warp warps (hg.skin (hT.add ht)) ha
  simp only [knob, jac, turn, id_eq, Matrix.transpose_one, one_mul, mul_one, dual] at H
  exact ⟨funext H.1, H.2⟩

variable [ZoomTheory] [EE.Theory] [GaussTheory] {J : Tests} {d : Page} {x : KV 4} {q : ℝ}

theorem report_later (J : Tests) (hp : p.Good) (hw : 0 < p.width)
    (ht : High (-p.width) t) (hx : x ∈ nook p.width) (n) (hd : Slight p.width d) :
    report J p x n (later t d) = report J p (shiftT t x) n d := by
  have hx0 := hx.2.apply 0
  have hs := Sound.field hw ⟨hp, le_rfl⟩ hd
  obtain ⟨_, hr, hd⟩ := hd
  have hs' := Sound.field hw ⟨hp, le_rfl⟩ ⟨_, hr, hd.later hw ht⟩
  have he : Set.EqOn (field p (later t d)) (gpull (shiftT t) (field p d)) (nook p.width) :=
    fun _ hy => by rw [field_later hp hy, gpull, jac_shiftT, Matrix.transpose_one, one_mul, mul_one]
  have hφ : EE.Spot.IsChartAt (shiftT t) x :=
    ⟨nice_shift t x, by rw [jac_shiftT, Matrix.det_one]; exact one_ne_zero⟩
  have ha : (dial d (x 0 + t)).Nice :=
    (RegularZ.add (.const _) (hd.knob _ (hx0.add ht))).smoothZ
  obtain ⟨hg, hm⟩ := pull_kin hp hs hx0 ht (shift_reg _)
    (fun _ _ => by simp [jac_shiftT]) (fun _ _ => rfl) he ha
  have ho := (gaussLocal hw).shift_os (hs.booth (hx0.add ht)) (hs'.booth hx0)
    (fun _ hy => field_later hp (tray_sub hw hx0 hy))
  simp only [report, show dial (later t d) (x 0) = dial d (x 0 + t) from rfl,
    hg, hm]
  unfold hear
  rw [ho, pull_einstein _ hφ (hs.metric (shift_mem ht hx))
      (he.eventuallyEq_of_mem (nhds_nook hw.le hx)),
    jac_shiftT, EE.pull, Matrix.transpose_one, one_mul, mul_one]
  rfl

theorem Soft.shifted (h : Soft J p q d) (hp : p.Good) (hw : 0 < p.width)
    (ht : High (-p.width) t) : Soft J p q (Spy.later t d) :=
  h.later hw ht (fun _ hx n _ => report_later J hp hw ht hx n)

/-- Value of all the report slots for a bent solution. The dial and
quiet assumptions here are just for one time (`x 0`). -/
theorem report_bent [KCartDiff] (J : Tests) (hp : p.Good)
    (hx : x ∈ nook p.width)
    (hg : Sound p.width g)
    {X : Vec} (hX : Staff p.width q X) (hq : p.width < q)
    (he : field p d = gpull (via X) g)
    (hv : ∀ y ∈ nook p.width, EE.Spot.ricci g y = (-3*d.2.2) • g y)
    {a : Knob} (ha : a.Nice) (hd : dial d (x 0) = a)
    (hgap : gap p g a (x 0) = 0)
    (hm : msg p g a (x 0) = 0)
    (n : KS2) :
    report J p x n d = (0, 0, 0, hear J p.width g (x 0)) := by
  have hw := hg.width
  have ht := hx.2.apply 0
  have hy := hX.maps hw hq hx
  have hm' := hg.metric hy
  have hk := pull_kin hp hg ht High.zero hX.via_reg (fun _ => hX.pos hw hq)
    (fun s m => by simpa using hX.via_fixed s m) (g' := gpull _ _) (fun _ _ => rfl) ha
  rw [add_zero, hgap, hm] at hk
  simp only [report, he, hd, hk.1, hk.2, hX.hear_invariant hg ht hq]
  rw [pull_einstein _ (hX.chart hw hq hx) hm' (g' := gpull _ _) (by exact .rfl),
    einstein_zero hm' (hv _ hy), EE.pull, mul_zero, zero_mul]
  rfl

theorem report_veer [KCartDiff] (J : Tests) (hp : p.Good) (hw : 0 < p.width)
    (hx : x ∈ nook p.width) {X : Vec} (hX : Staff p.width q X) (hq : p.width < q)
    (n : KS2) :
    report J p x n (veer p X) = report J p x n 0 := by
  have hg := Sound.pilot hw ⟨hp, le_rfl⟩
  have hk := atPilot hp.toShape
  have hgap : gap p p.g stand (x 0) = 0 := funext (hk.gap_self _)
  have hv (y) (hy : y ∈ nook p.width) :
      EE.Spot.ricci p.g y = (-3*(0:K)) • p.g y := by rw [hp.ricci y hy.1, mul_zero, zero_smul]
  refine (report_bent J hp hx hg hX hq (veer_field ..) hv regularity.stand_nice
    (dial_zero _) hgap (hk.msg_self _) n).trans ?_
  simp only [report, field_zero, dial_zero, hgap, hk.msg_self]
  exact Prod.ext (einstein_zero (hg.metric hx) (hv x hx)).symm rfl

theorem Staff.soft [KCartDiff] (hp : p.Good) (hw : 0 < p.width)
    {X : Vec} (hX : Staff p.width q X) (a : Audible J p) (r : ℝ) :
    Soft J p r (lie p X) := by
  have hok : Okay p p.width := ⟨hp, le_rfl⟩
  refine ⟨⟨_, hX.lie_paid hw hok⟩, fun x hx n => ?_⟩
  rw [(a x hx n).win.invariant hw hok hX
    (fun hy hq => report_veer J hp hw hx hy hq n)]
  exact .zero

end

/-- The combined linearized disturbance at either stage is quiet in every
report slot throughout the inner region. -/
theorem Stage.balanced [Request] [Design] [Block]
    [ArcTheory] [AxK.Theory] [AFTheory] [ToolsTheory]
    [ElemTheory] [Cal.ZoomTheory] [KCartDiff] [GenericTheory] [IntegrationTheory] [KAreaRender]
    [GaussTheory] [Kin.CovTheory] [EE.Theory]
    {p : Pilot} {J : Tests} {k : ℤ} {σ : Type} [Fintype σ]
    {s : σ → Tests.Shelf p} {X : σ → Vec} {a : σ → K}
    (h : Stage J k s X a) (hp : p.Worthy) :
    Soft J p (quota k + -100*p.width) (record s X a) := by
  refine h.soft hp (audible J hp.toGood (width_pos hp))
    (fun i => scroll_long J hp (s i)) (fun i x hx n => ?_)
  have ht := circuit_of_nook hp (hx.2.apply 0)
  let hs := (s i).property
  exact report_bent J hp.toGood hx (scroll_sound hp (s i)) ((h.bend i).staff_neg hp)
    (by zprice [hp.width_hi]) (field_write ..)
    (fun _ hy => hs.vacuum _ (nook_sub hp hy)) ((hs.adjustment _ ht).smoothZ)
    (dial_write _ _ ht) (hs.gap _ ht) (hs.msg _ ht) n

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Spy
