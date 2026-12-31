module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave.Blink
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTabCount
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Mosaic: patching calendar tiles

Building the mosaic of the slot marker (see "Blink"). We wrap the angular tile,
normalize by the (safeguarded) denominator and check liftability and
regularity for the partition. For the latter it matters that the denominator
is locally a sum with small loss in valuation, by lane separation. We check
its holomorphy with spare width to control increments.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
section
open scoped DPrice

open ZoomCalc
open scoped Matrix

open Place T.Glide
open Aurora (Widths)

/-! ## One tile in one variable -/

public section
variable [Zoom]

theorem patch_nonneg (q : ℝ) (x) : 0 ≤ patch q x :=
  mul_nonneg (K.smoothTransition.nonneg _) (K.smoothTransition.nonneg _)

theorem price_patch (q : ℝ) (x) : Price 0 (patch q x) := by
  unfold patch
  simpa only [add_zero] using (Price.smoothTransition _).mul (Price.smoothTransition _)

theorem patch_support {q : ℝ} {x} (h : patch q x ≠ 0) : Price q x := by
  rw [patch, mul_ne_zero_iff] at h
  have hp : 0 < 2 + x / mon q :=
    lt_of_not_ge (fun h' => h.1 (K.smoothTransition.zero_of_nonpos h'))
  have hm : 0 < 2 - x / mon q :=
    lt_of_not_ge (fun h' => h.2 (K.smoothTransition.zero_of_nonpos h'))
  have hl : -2 < x / mon q := by linarith only [hp]
  have hr := sub_pos.mp hm
  rw [lt_div_iff₀ (mon_pos _), neg_mul] at hl
  rw [div_lt_iff₀ (mon_pos _)] at hr
  refine Price.of_abs_le (b := 2 * mon q) ?_ ((abs_lt.mpr ⟨hl,hr⟩).le.trans (le_abs_self _))
  simpa only [zero_add] using (show Price 0 (2:K) by dprice []).mul (Price.mon _)

theorem patch_one {q : ℝ} {x} (h : High q x) : patch q x = 1 := by
  have hz : High 0 (x / mon q) := sub_self q ▸ h.div (ExactPrice.mon q).low
  have hb := hz.abs_lt_mon
  rw [mon_zero, abs_lt] at hb
  rw [patch, K.smoothTransition.one_of_one_le, K.smoothTransition.one_of_one_le, mul_one] <;>
    linarith only [hb.1,hb.2]

theorem lifts_patch (q : ℝ) : Lifts (patch q) := by
  unfold patch; simp only [div_eq_mul_inv]
  exact ((LiftsOn.const _).add (.mul .id (.const _))).smoothTransition.mul
    ((LiftsOn.const _).sub (.mul .id (.const _))).smoothTransition

theorem hol_patch [ElemTheory] (q : ℝ) (x) : Hol (patch q) (disc q x) := by
  have hz {y} (hy : y ∈ disc q x) : High 0 (y * (mon q)⁻¹ - x * (mon q)⁻¹) := by
    simpa only [sub_self, sub_div, div_eq_mul_inv, sub_mul] using
      (mem_disc.mp hy).div (ExactPrice.mon q).low
  unfold patch
  simp only [div_eq_mul_inv]
  refine .mul ((hol_smoothTransition (2 + x * (mon q)⁻¹)).comp
    (.add (.const _) (.mul .id (.const _))) ?_)
    ((hol_smoothTransition (2 - x * (mon q)⁻¹)).comp
    (.sub (.const _) (.mul .id (.const _))) ?_)
  · intro y hy
    simpa only [mem_disc, add_sub_add_left_eq_sub] using hz hy
  · intro y hy
    simpa only [mem_disc, sub_sub_sub_cancel_left, neg_sub] using (hz hy).neg

end

section
open scoped XPay Ultra.Auction
variable [Request] [Design] [Forecast] [Zoom] {b : Book} {a : Atlas b}
open J
open scoped ZoomCalc.Tablet

/-- Localized sums. Inject the nonzero contributions into the lanes; liftability
is only needed for the integrand, not for its support. -/
theorem nearNeighbors [GenericTheory] (ha : Pane a)
    {B R : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Reps B R] [AddCommGroup R] [Module ℝ R] [RepsCart B R]
    {f : a.Cell → B} (hl : Lifts f) {q : ℝ} (hp : ∀ c, Price q (f c))
    (hs : ∀ c c', f c ≠ 0 → f c' ≠ 0 → a.Neighbors c c') :
    Price (q - b.postage) (integralZ (tabZ _) f) := by
  classical
  let j : Job b.page := .loom 0
  let idx (c : a.Cell) : Zed := ⟨a.lane c j, ha.venue.int c j⟩
  have hi : Lifts idx := Zed.lifts_val_iff.mp (ha.venue.read.lane.apply j)
  apply Price.close
  intro q' hq'
  let p := q' - q
  have plt : p < -b.postage := by unfold p; linarith only [hq']
  let n : Zed := ⟨(mon p).floor, .floor _⟩
  have hc (c) : idx c ∈ n.set := by
    rw [Zed.mem_set, ← Zed.val_le]
    apply (IntK.le_floor_iff (|idx c|.int)).mpr
    rw [Zed.val_abs]
    exact ((ha.venue.lane c j).high plt).abs_lt_mon.le
  let e (c) : n.set := ⟨idx c, hc c⟩
  have he : Lifts e := hi.subtype_mk hc
  have hnonneg : 0 ≤ n.val := (IntK.le_floor_iff .zero).mpr (mon_pos _).le
  have pn : Price p n.val := Price.of_mon (by rw [abs_of_nonneg hnonneg]; exact K.floor_le _)
  have pc : Price p (tabCard n.set) := by
    rw [Zed.card_set, max_eq_left (by positivity)]
    exact (pn.add pn).add (Price.one.mono (plt.le.trans (by xpay b.yr.pos [])))
  rw [show q' = p + q from (sub_add_cancel ..).symm, ← tabInt_fiberwise he hl]
  refine price_tabInt pc (LiftsOn.tabInt ?_) ?_
  · exact ((LiftsOn.id.snd.post he).eq LiftsOn.id.fst).if_then_else
      (LiftsOn.id.snd.post hl) (.const _)
  intro l
  by_cases h : ∃ c, e c = l ∧ f c ≠ 0
  · obtain ⟨c, rfl, hc⟩ := h
    rw [tabInt_single c, ite_eq_left rfl]
    · exact hp _
    · intro i hi
      split
      next he =>
        by_contra h
        have hneigh := hs i c h hc
        have heq := congrArg (fun j : n.set => j.val.val) he
        exact hi (ha.venue.unique_lane hneigh heq).1
      next => rfl
  · rw [tabInt_zero]
    · exact Price.zero
    · intro i; split
      next he => by_contra hi; exact h ⟨_,he,hi⟩
      next => rfl

/-! ## Wrapping the angular tile -/

attribute [local price_def] tileX tileY

namespace Pane
variable (h : Pane a)
include h

theorem ring_low : Low (0.01*b.d) (ringY b) := by
  have hp : ExactPrice 0 K.pi := .real Real.pi_pos.ne'
  unfold ringY
  have hl : Low 0 (2*K.pi) := by dprice [hp]
  simpa only [add_zero] using h.angle.mul hl

theorem ring_ne : ringY b ≠ 0 := h.ring_low.ne_zero

omit [Request] [Design] [Forecast] h in
theorem abs_small {x : K} (hx : High 0 x) : |x| < 1/4 := by
  simpa only [abs_of_pos (by norm_num : (0:K) < 1/4)] using
    hx.abs_lt (b := 1/4) (by dprice [])

def strip (b : Book) (x : K) := patch (tileY b) (ringY b * x)

theorem strip_small {x} (ne : strip b x ≠ 0) : High 0 x := by
  rw [← mul_div_cancel_left₀ x h.ring_ne]
  exact ((patch_support ne).div h.ring_low).high (by xpay b.yr.pos [])

theorem strip_bound : BoundSupportZ (strip b) :=
  ⟨0, fun _ ne => (h.strip_small ne).price⟩

omit h in
theorem strip_lift : Lifts (strip b) :=
  ((LiftsOn.const _).mul .id).post (lifts_patch _)

theorem drum_zero [IntegrationTheory] {x} (hx : |x / ringY b| ≤ 3/4) :
    drum b x = patch (tileY b) x := by
  rw [drum, periodizeZ_apply, gridZ_eq_single (cartInt_k.mpr .zero),
    add_zero, mul_div_cancel₀ _ h.ring_ne]
  intro y hy ne
  by_contra hn
  have hsmall := abs_lt.mp (abs_small (h.strip_small hn))
  rw [abs_le] at hx
  have hi := cartInt_k.mp hy
  rcases lt_or_gt_of_ne ne with l|r
  · linarith only [hi.add_one_le .zero l,hsmall.1,hx.2]
  · linarith only [IntK.zero.add_one_le hi r,hsmall.2,hx.1]

variable [FourierTheory]

theorem drum_lift : Lifts (drum b) := by
  unfold drum
  exact (LiftsOn.id.div (.const _) (fun _ _ => h.ring_ne)).post
    (lifts_periodizeZ strip_lift h.strip_bound)

theorem drum_add (x) {k} (hk : IntK k) :
    drum b (x + k * ringY b) = drum b x := by
  unfold drum
  rw [add_div, mul_div_cancel_right₀ _ h.ring_ne]
  exact periodicZ_periodizeZ strip_lift h.strip_bound _ _ (cartInt_k.mpr hk)

variable [IntegrationTheory]

theorem drum_mid {x k} (hk : IntK k) (small : |x / ringY b + k| ≤ 3/4) :
    drum b x = patch (tileY b) (x + k * ringY b) := by
  rw [← h.drum_add x hk]
  exact h.drum_zero (by rw [add_div, mul_div_cancel_right₀ _ h.ring_ne]; exact small)

omit h [FourierTheory] [IntegrationTheory] [Request] [Design] [Forecast] in
theorem mid (x : K) : |x + K.floor (-x+1/2)| ≤ 1/2 := by
  rw [abs_le]
  exact ⟨by linarith only [K.lt_floor_add_one (-x+1/2)], by linarith only [K.floor_le (-x+1/2)]⟩

theorem drum_hol [ElemTheory] (x) : Hol (drum b) (disc (tileY b) x) := by
  let k := K.floor (-(x / ringY b)+1/2)
  refine ((hol_patch (tileY b) (x + k * ringY b)).comp
    (.add .id (.const (k * ringY b))) ?_).congr ?_
  · intro y hy
    simpa only [mem_disc, add_sub_add_right_eq_sub] using hy
  · intro y hy
    symm
    apply h.drum_mid (.floor _)
    have hs : High 0 ((y-x) / ringY b) :=
      ((mem_disc.mp hy).div h.ring_low).mono (by xpay b.yr.pos [])
    have hm := (abs_add_le ((y-x)/ringY b) (x/ringY b+k)).trans
      ((add_le_add (abs_small hs).le (mid _)).trans (by norm_num : (1/4:K)+1/2≤3/4))
    rw [sub_div, ← add_assoc, sub_add_cancel] at hm
    exact hm

theorem drum_read (c : a.Cell) (p : KV 4) :
    drum b (p 3 - a.y c) = patch (tileY b) (a.pull c p 3 - a.y c) := by
  simp only [Atlas.pull, Pi.add_apply, Pi.single_eq_same]
  rw [add_sub_right_comm]
  apply h.drum_mid (.floor _)
  rw [← neg_sub (p 3) (a.y c), neg_div]
  exact (mid _).trans (by norm_num)

end Pane

def tooth (a : Atlas b) (g : Purpose b.page) (p : KV 4) (c : a.Cell) :=
  if a.purpose c = g then xpatch a c (p 2) * drum b (p 3 - a.y c) else 0

def face (a : Atlas b) (c : a.Cell) (p : KV 4) :=
  xpatch a c (p 2) * patch (tileY b) (p 3 - a.y c)

theorem face_price (c : a.Cell) (p) : Price 0 (face a c p) := by
  unfold face xpatch
  simpa only [add_zero] using (price_patch _ _).mul (price_patch _ _)

theorem face_focus {c : a.Cell} {p} (ne : face a c p ≠ 0) : Focus a c p := by
  rw [face, mul_ne_zero_iff] at ne
  exact ⟨patch_support ne.1, patch_support ne.2⟩

theorem close_neighbors {c d : a.Cell} {p} (hc : a.Close c p) (hd : a.Close d p) :
    a.Neighbors c d := by
  let k f := K.floor ((a.y f - p 3)/ringY b + 1/2)
  have py f (hf : a.Close f p) : Price b.d (p 3 + k f * ringY b - a.y f) := by
    simpa only [Atlas.pull, Pi.add_apply, Pi.single_eq_same] using! hf.2
  refine ⟨(k c - k d)*(2*K.pi), ?_, ?_⟩
  · rw [Turn, mul_div_cancel_right₀ _ (mul_ne_zero (by norm_num) K.pi_pos.ne')]
    exact IntK.sub (.floor _) (.floor _)
  · rw [show a.y c - (a.y d + b.ann.a*((k c-k d)*(2*K.pi))) =
        (p 3 + k d * ringY b - a.y d) - (p 3 + k c * ringY b - a.y c)
        from by unfold ringY; ring]
    exact (py d hd).sub (py c hc)

namespace Pane
variable (h : Pane a)
include h

theorem scale_pos : 0 < a.stretch * b.δ ^ 2 :=
  mul_pos h.venue.pos (pow_pos (show 0 < b.δ from mon_pos _) _)

theorem scale_price : Price (2*b.d) (a.stretch * b.δ ^ 2) := by
  simpa only [zero_add, Nat.cast_ofNat] using! h.venue.stretch.mul ((Price.mon b.d).pow 2)

theorem day_price {g r} (hr : a.Zone g r) : Price 0 r := by
  cases g with
  | cut => exact Price.of_abs_le Price.one (hr.trans (by norm_num))
  | loom _ => rw [hr.2]; exact Price.natCast _
  | star j =>
    obtain ⟨l,r'⟩ := hr
    have hu : r - j.val ≤ 2 := by
      split at r'
      next e =>
        rw [a.depth_eq] at r'
        rw [e]
        have hz := nonneg_of_mul_nonneg_left
          ((show 0 ≤ 0.125*b.δ^2 by positivity).trans r') h.scale_pos
        linarith only [hz]
      next => exact r'.trans (by norm_num)
    have hl : |r-j.val| ≤ 2 := abs_le.mpr ⟨le_trans (by norm_num) l,hu⟩
    rw [← sub_add_cancel r j.val]
    exact Price.add (Price.of_abs_le (by dprice []) (hl.trans (le_abs_self _))) (Price.natCast _)

theorem focus_window {c p} (hf : Focus a c p) : p ∈ Glass.window b.d (a.y c) := by
  have hr := h.day_price (h.venue.on_day c)
  have hx : Price (2*b.d) (a.depth (a.rho c)) := by
    rw [a.depth_eq]
    simpa only [zero_add] using
      (((Price.natCast _).add (show Price 0 (2:K) by dprice [])).sub hr).mul h.scale_price
  refine ⟨?_, hf.2.mono (by xpay b.yr.pos [])⟩
  rw [← sub_add_cancel (p 2) (a.depth (a.rho c))]
  exact (hf.1.mono (by xpay b.yr.pos [])).add hx

theorem x_cover {c : a.Cell} {p} (hc : Price b.mesh (a.rho c - a.day p)) :
    xpatch a c (p 2) = 1 := by
  apply patch_one
  rw [show p 2 - a.depth (a.rho c) = (a.rho c - a.day p) * (a.stretch * b.δ^2) from ?_]
  · exact (hc.mul h.scale_price).high (by xpay b.yr.pos [])
  rw [a.depth_eq, Atlas.day, FieldData.day, sub_sub_eq_add_sub,
    add_sub_right_comm (a.rho c),
    add_mul, div_mul_cancel₀ _ h.scale_pos.ne']
  ring

theorem x_lift {B R} [Reps B R] {x : B → K} {c : B → a.Cell}
    (hx : Lifts x) (hc : Lifts c) : Lifts (fun z => xpatch a (c z) (x z)) := by
  unfold xpatch
  simp only [Atlas.depth_eq]
  exact (hx.sub (((LiftsOn.const _).sub (hc.post h.venue.read.rho)).mul (.const _))).post
    (lifts_patch _)

variable [FourierTheory]

theorem tooth_lift {B R} [Reps B R] {g : B → Purpose b.page}
    {p : B → KV 4} {c : B → a.Cell} (hg : Lifts g) (hp : Lifts p) (hc : Lifts c) :
    Lifts (fun z => tooth a (g z) (p z) (c z)) :=
  ((hc.post h.venue.read.purpose).eq hg).if_then_else
    ((h.x_lift (hp.apply _) hc).mul
      (((hp.apply _).sub (hc.post h.venue.read.y)).post h.drum_lift)) (.const _)

theorem sum_lift [GenericTheory] {B R} [Reps B R] {g : B → Purpose b.page}
    {p : B → KV 4} (hg : Lifts g) (hp : Lifts p) :
    Lifts (fun z => dialSum a (g z) (p z)) :=
  LiftsOn.tabInt (h.tooth_lift (LiftsOn.id.fst.post hg) (LiftsOn.id.fst.post hp) LiftsOn.id.snd)

theorem sum_pull (g c p) : dialSum a g (a.pull c p) = dialSum a g p := by
  unfold dialSum
  simp only [Atlas.pull, Pi.add_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 3), add_zero]
  congr 1
  funext d
  rw [add_sub_right_comm, ← ringY, h.drum_add _ (.floor _)]

variable [IntegrationTheory]

theorem tooth_eq (g p c) :
    tooth a g p c = if a.purpose c = g then face a c (a.pull c p) else 0 := by
  rw [tooth,h.drum_read,face]
  simp only [Atlas.pull, Pi.add_apply, Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 3), add_zero]

theorem tooth_nonneg (g p c) : 0 ≤ tooth a g p c := by
  rw [h.tooth_eq]
  split
  · exact mul_nonneg (patch_nonneg ..) (patch_nonneg ..)
  · exact le_rfl

theorem tooth_price (g p c) : Price 0 (tooth a g p c) := by
  rw [h.tooth_eq]
  split
  · exact face_price ..
  · exact Price.zero

theorem tooth_close {g p c} (ne : tooth a g p c ≠ 0) : a.Close c p := by
  rw [h.tooth_eq] at ne
  split at ne
  · exact h.focus_window (face_focus ne)
  · exact (ne rfl).elim

theorem tooth_one {g : Purpose b.page} {p} (hz : a.Zone g (a.day p))
    (hy : b.dial.Ap b.ann 601 (p 3)) : ∃ c, tooth a g p c = 1 := by
  obtain ⟨c,e,hc,t,ht,hsmall⟩ := h.venue.cover hz hy
  use c
  let k := -(t / (2*K.pi))
  have he : Price (b.d + b.mesh) (p 3 - a.y c + k * ringY b) := by
    unfold k ringY
    rw [neg_mul, mul_comm b.ann.a, ← mul_assoc,
      div_mul_cancel₀ _ (mul_ne_zero (by norm_num) K.pi_pos.ne'),
      mul_comm t, ← sub_eq_add_neg, ← sub_add_eq_sub_sub]
    exact hsmall
  rw [tooth, ite_eq_left e, h.x_cover hc, one_mul, ← h.drum_add _ (show IntK k from IntK.neg ht),
    h.drum_zero]
  · exact patch_one (he.high (by xpay b.yr.pos []))
  · exact (abs_small ((he.div h.ring_low).high (by xpay b.yr.pos []))).le.trans (by norm_num)

variable [GenericTheory]

theorem sum_price (g p) : Price (-b.postage) (dialSum a g p) := by
  rw [← zero_sub]
  exact nearNeighbors h (h.tooth_lift (.const _) (.const _) .id) (h.tooth_price g p)
    (fun _ _ hc hd => close_neighbors (h.tooth_close hc) (h.tooth_close hd))

theorem sum_nonneg (g p) : 0 ≤ dialSum a g p :=
  tabInt_nonneg (h.tooth_lift (.const _) (.const _) .id) (h.tooth_nonneg g p)

theorem sum_cover {g : Purpose b.page} {p} (hz : a.Zone g (a.day p))
    (hy : b.dial.Ap b.ann 601 (p 3)) : 1 ≤ dialSum a g p := by
  obtain ⟨c,hc⟩ := h.tooth_one hz hy
  rw [← hc]
  exact le_tabInt (h.tooth_lift (.const _) (.const _) .id) (h.tooth_nonneg g p) c

end Pane

/-! ## Analytic regularity -/

section
variable [ElemTheory]

variable {s : Fin 4 → ℝ}

omit [Request] [Design] [Forecast] [ElemTheory] in
theorem align {q : ℝ} (i : Fin 4) (p : KV 4) (hq : q ≤ s i)
    {f : K → K} (hf : ∀ x, Hol f (disc q x)) (v : K) :
    Hol (fun z => f (z i - v)) (box s p) := by
  refine (hf (p i - v)).comp (.sub (Hol.id.apply i) (.const _)) ?_
  intro y hy
  rw [mem_disc, sub_sub_sub_cancel_right]
  exact (hy i).mono hq

theorem face_hol (hx : tileX b ≤ s 2) (hy : tileY b ≤ s 3) (c : a.Cell) (p) :
    Hol (face a c) (box s p) :=
  (align 2 p hx (hol_patch _) _).mul (align 3 p hy (hol_patch _) _)

variable [FourierTheory] [IntegrationTheory]

theorem Pane.tooth_hol (h : Pane a) (hx : tileX b ≤ s 2) (hy : tileY b ≤ s 3) (g c p) :
    Hol (fun z => tooth a g z c) (box s p) := by
  by_cases hc : a.purpose c = g
  · simp only [tooth, ite_eq_left hc]
    exact (align 2 p hx (hol_patch _) _).mul (align 3 p hy h.drum_hol _)
  · simp only [tooth, ite_eq_right hc]
    exact .const _

theorem Pane.sum_hol [GenericTheory] (h : Pane a)
    (hx : tileX b ≤ s 2) (hy : tileY b ≤ s 3) (g p) :
    Hol (dialSum a g) (box s p) :=
  fun _ hu d => arc_integralZ_finite (fun c _ => (h.tooth_hol hx hy g c p).arc hu d)
    (fun _ _ => h.tooth_lift (.const _) (.const _) .id)

end

omit [Request] [Design] [Forecast] in
theorem low_clamp {x : K} (hx : 0 ≤ x) : Low 0 (clamp x) := by
  refine (show Low 0 (1/2:K) by dprice []).of_abs_le ?_
  rw [abs_of_pos (by norm_num : (0:K) < 1/2)]
  refine le_trans ?_ (le_abs_self _)
  unfold clamp
  rcases le_total x (1/2) with hl|hr
  · rw [K.smoothTransition.one_of_one_le (by linarith only [hl])]
    linarith only [hx]
  · exact hr.trans (le_add_of_nonneg_right (K.smoothTransition.nonneg _))

omit [Request] [Design] [Forecast] in
theorem arc_clamp_inv [ElemTheory] [ArcTheory] {x : K → K}
    (hx : Arc x) (hn : 0 ≤ x 0) (hp : ∀ t ∈ delta, Price 0 (x t - x 0)) :
    Arc (fun t => (clamp (x t))⁻¹) := by
  refine Arc.inv_of_price_sub ?_ ?_ (low_clamp hn)
  · refine hx.add ((hol_smoothTransition (2 - 2*x 0)).arc
      (.sub (.const _) (.mul (.const _) hx)) ?_)
    intro t ht
    rw [mem_disc, sub_sub_sub_cancel_left, ← mul_sub]
    simpa only [zero_add, neg_sub] using
      (show Price 0 (2:K) by dprice []).mul_high (hx.high_sub_zero hp ht).neg
  · intro t ht
    rw [clamp,clamp,add_sub_add_comm]
    exact (hp t ht).add ((Price.smoothTransition _).sub (Price.smoothTransition _))

namespace Pane
variable [FourierTheory] [IntegrationTheory] [GenericTheory] (h : Pane a)
include h

theorem tile_hol [ElemTheory] [ArcTheory] (w : Widths) (le : b.blank ≤ w.x) (c p) :
    Hol (tile a c) (box (w.pocket b) p) := by
  let s i := w.pocket b i - b.postage
  have hs : tileX b ≤ s 2 := by
    change _ ≤ (2*b.d + w.x) - b.postage
    apply le_trans (b := (2*b.d + b.blank) - b.postage)
    · xpay b.yr.pos []
    · gcongr
  have ht : tileY b ≤ s 3 := by
    change _ ≤ (b.d + w.x) - b.postage
    apply le_trans (b := (b.d + b.blank) - b.postage)
    · xpay b.yr.pos []
    · gcongr
  have hp := h.sum_hol hs ht (a.purpose c) p
  intro u hu d
  have ds : Set.MapsTo u delta (box s p) := fun _ hz i =>
    (d hz i).mono (sub_le_self _ (by xpay b.yr.pos []))
  unfold tile
  simp only [div_eq_mul_inv]
  refine ((face_hol hs ht c p).arc hu ds).mul
    (arc_clamp_inv (hp.arc hu ds) (h.sum_nonneg ..) ?_)
  intro z hz
  rw [← neg_add_cancel b.postage]
  refine hp.price_sub_box (fun _ _ => h.sum_price ..) (ds hz) (ds zero_mem_delta) ?_
  intro i
  rw [show s i + b.postage = w.pocket b i from sub_add_cancel ..]
  simpa only [sub_sub_sub_cancel_right] using ((d hz i).sub (d zero_mem_delta i)).price

theorem tile_price (c p) : Price 0 (tile a c p) := by
  simpa only [sub_zero] using!
    (face_price c p).div (low_clamp (h.sum_nonneg (a.purpose c) p))

omit [IntegrationTheory] in
theorem den_lift :
    Lifts (fun z : a.Cell × KV 4 => clamp (dialSum a (a.purpose z.1) z.2)) := by
  have hsum := h.sum_lift (B := a.Cell × KV 4) (LiftsOn.id.fst.post h.venue.read.purpose)
    LiftsOn.id.snd
  exact hsum.add ((LiftsOn.const _).sub ((LiftsOn.const _).mul hsum)).smoothTransition

theorem tile_lift : Lifts (Function.uncurry (tile a)) :=
  ((h.x_lift (LiftsOn.id.snd.apply _) LiftsOn.id.fst).mul
      (((LiftsOn.id.snd.apply _).sub (LiftsOn.id.fst.post h.venue.read.y)).post
        (lifts_patch _))).div h.den_lift (fun _ _ => (low_clamp (h.sum_nonneg ..)).ne_zero)

omit [GenericTheory] in
theorem tile_pull (c p) :
    tile a c (a.pull c p) =
      tooth a (a.purpose c) p c / clamp (dialSum a (a.purpose c) p) := by
  rw [tile,h.tooth_eq,ite_eq_left rfl,h.sum_pull]
  rfl

theorem lift_pull : Lifts (fun z : a.Cell × KV 4 => tile a z.1 (a.pull z.1 z.2)) := by
  simp only [h.tile_pull]
  exact (h.tooth_lift (LiftsOn.id.fst.post h.venue.read.purpose) LiftsOn.id.snd LiftsOn.id.fst).div
    h.den_lift (fun _ _ => (low_clamp (h.sum_nonneg ..)).ne_zero)

theorem tile_cover {g : Purpose b.page} {p} (hz : a.Zone g (a.day p))
    (hy : b.dial.Ap b.ann 601 (p 3)) :
    (∫ᶻ c, (if a.purpose c = g then tile a c (a.pull c p) else 0) ∂tabZ _) = 1 := by
  have hs := h.sum_cover hz hy
  have hc : clamp (dialSum a g p) = dialSum a g p := by
    rw [clamp,K.smoothTransition.zero_of_nonpos (by linarith only [hs]),add_zero]
  calc
    _ = ∫ᶻ c, tooth a g p c * (dialSum a g p)⁻¹ ∂tabZ _ := by
      congr 1
      funext c
      split
      next hit => rw [h.tile_pull,hit,hc,div_eq_mul_inv]
      next miss => rw [tooth,ite_eq_right miss,zero_mul]
    _ = 1 := by
      rw [integralZ_mul_const]
      exact mul_inv_cancel₀ (lt_of_lt_of_le zero_lt_one hs).ne'

theorem mkMosaic [ElemTheory] [ArcTheory] : Mosaic a where
  window := h.focus_window
  focus := by
    intro c p ne
    apply face_focus
    intro hy
    exact ne (by rw [tile]; change face a c p / _ = 0; rw [hy, zero_div])
  slide c p t z := by simp [tile,dialSum,T.Glide.slide]
  price := h.tile_price
  lift := h.tile_lift
  liftPull := h.lift_pull
  hol := h.tile_hol
  cover := h.tile_cover
  near hl _ hp _ hs := nearNeighbors h hl hp (fun _ _ hc hd =>
    close_neighbors (hs _ hc) (hs _ hd))

end Pane
end

public theorem mosaicProvider [FourierTheory] [IntegrationTheory] [GenericTheory]
    [ElemTheory] [ArcTheory] : MosaicLaw where
  mosaic h := h.mkMosaic

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Engine.Microwave.mosaicProvider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave
