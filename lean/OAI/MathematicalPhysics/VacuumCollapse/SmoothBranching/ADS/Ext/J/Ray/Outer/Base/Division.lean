module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Outer.Base.Law

/-!
# Preliminary angular localization: division

Two successive smooth angular masks for the preliminary solve.
Each division uses a fixed averaging length in axial Penrose units.
There is a spectral return (the average) and a price error (from
using the true pilot drift instead of axial translation). The two
requirements for length are:
- short enough that the price error gains, using the sharp estimate on
  what remains after removing axial transport,
- long enough to erase harmonics in the targeted band.

Length, aperture and testing width are priced on the n-exponent scale:
write b for the angle threshold (the layer begins acting when
jet grows to size n^(2b)). Length is n^(-1+b/2); the price error gains
b/2; axial harmonics on the n band are erased. The second layer (b = 4)
handles axial harmonics on the constant band as well.

There is no degradation of analytic or spectral bookkeeping costs
even if the gain is very small.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Outer.Base

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped XPay

open ZoomCalc Set Filter T.Glide
open scoped Matrix
local notation "Jac" => T.Glide.jac
variable [Zoom] [Request] [Design] [Forecast]

section

/-! ### A smooth aperture marker -/

variable (s : Base)

def scan (b : ℝ) (z : Point) := mon (2*b) * s.jet z
def mask (b : ℝ) (z : Point) := K.smoothTransition ((s.scan b z)^2 - 1)

theorem mask_fee (b : ℝ) (z : Point) : Price 0 (s.mask b z) := .smoothTransition _

variable {s} {z x : Point} {b p : ℝ}

theorem mask_zero (h : High (-2*b) (s.jet z)) : s.mask b z = 0 := by
  have a : High 0 ((s.scan b z)^2) := by rw [scan]; zprice [h]
  exact K.smoothTransition.zero_of_nonpos
    (sub_nonpos.mpr (by zprice +sign [a]))

theorem mask_one (h : ¬ Price (-2*b) (s.jet z)) : s.mask b z = 1 := by
  apply K.smoothTransition.one_of_one_le
  rw [le_sub_iff_add_le, one_add_one_eq_two, scan]
  by_contra! k
  exact h (by zprice +sign [k])

theorem priced_iff (h : ExactPrice p (s.jet z)) :
    Price b (s.jet z) ↔ b ≤ p := by zprice [h]

theorem hot (h : ¬ High (-2*b) (s.jet z)) :
    ∃ p ≤ -2*b, ExactPrice p (s.jet z) := by
  obtain ⟨p, e⟩ := exists_exact (show s.jet z ≠ 0 from fun k => h (by rw [k]; exact .zero))
  exact ⟨p, le_of_not_gt (fun k => h (e.price.high k)), e⟩

variable [ArcTheory] [PlaneTheory]

theorem Band.jet_variable (hz : s.Band z) (h : p ≤ 0) (e : ExactPrice p (s.jet z))
    (hx : s.Window z x) : ExactPrice p (s.jet x) := by
  zprice [hz.jet_stable h e.price hx.close.price hx.shear.price, e]

theorem Band.cool (hz : s.Band z) (hb : 0 ≤ b)
    (h : High (-2*b) (s.jet z)) (hx : s.Window z x) :
    s.mask b x = 0 :=
  mask_zero (by zprice [hz.jet_stable (by linarith only [hb]) h.price hx.close.price hx.shear.price, h])

omit [PlaneTheory] in
theorem jet_flat (s : Base) : s.Flat s.jet where
  hol hz := hz.air.jet_hol.mono ((s.win_subset _).trans (disc_anti (by xpay s.wt [])))
  lifts := s.jet_lifts.mono (fun _ hz => Band.air hz)
  shift hz := hz.air.jet_shift
  conic hz hp _ := hz.air.jet_scale hp

variable [ElemTheory]

theorem mask_flat (hb : 0 ≤ b) : s.Flat (s.mask b) where
  lifts := ((((LiftsOn.const _).mul s.jet_flat.lifts).pow 2).sub (.const _)).smoothTransition
  shift hz hr hs := by rw [mask, scan, s.jet_flat.shift hz hr hs]; rfl
  conic hz hp hm := by rw [mask, scan, s.jet_flat.conic hz hp hm]; rfl
  hol {z} hz := by
    by_cases h : Price (-2*b) (s.jet z)
    · have g : Hol (s.scan b) (s.win z) := (Hol.const _).mul (s.jet_flat.hol hz)
      refine (hol_smoothTransition ((s.scan b z)^2-1)).comp ((g.pow _).sub (.const _)) ?_
      intro x (hx : s.Window z x)
      have d : High 0 (s.scan b x - s.scan b z) := by
        rw [scan, scan, ← mul_sub]
        zprice [hz.jet_stable (by linarith only [hb]) h hx.close.price hx.shear.price]
      have c : Price 0 (s.scan b z) := by rw [scan]; zprice [h]
      dsimp only
      rw [mem_disc, sub_sub_sub_cancel_right, sq_sub_sq]
      zprice [d, c]
    · obtain ⟨p, l, e⟩ := hot (fun g => h g.price)
      apply (Hol.const 1).congr
      intro x hx
      exact (mask_one (fun k => h ((priced_iff e).mpr
        ((priced_iff (hz.jet_variable (by linarith only [l, hb]) e hx)).mp k)))).symm

theorem divide_flat (hb : 0 ≤ b) :
    s.Flat (fun z => s.mask b z * (s.jet z)⁻¹) where
  hol {z} hz := by
    by_cases h : High (-2*b) (s.jet z)
    · exact (Hol.const 0).congr (fun _ hx => by rw [hz.cool hb h hx, zero_mul])
    · obtain ⟨p, l, e⟩ := hot h
      exact ((mask_flat hb).hol hz).mul ((s.jet_flat.hol hz).inv
        (fun _ => hz.jet_variable (by linarith only [hb, l]) e))
  shift hz hr hs := by rw [(mask_flat hb).shift hz hr hs, s.jet_flat.shift hz hr hs]
  conic hz hp hm := by rw [(mask_flat hb).conic hz hp hm, s.jet_flat.conic hz hp hm]
  lifts := by
    let a := mon (2*b)
    have g : LiftsOn (s.scan b) s.zone := (LiftsOn.const _).mul s.jet_flat.lifts
    have d : LiftsOn (fun z => (max 1 ((s.scan b z)^2))⁻¹) s.zone :=
      ((LiftsOn.const _).max (g.pow _)).inv (fun _ _ =>
        (zero_lt_one.trans_le (le_max_left _ _)).ne')
    refine ((mask_flat hb).lifts.mul (((LiftsOn.const a).mul g).mul d)).congr ?_
    intro z _
    dsimp only
    rcases le_total 1 ((s.scan b z)^2) with h|h
    · have ne : s.jet z ≠ 0 := by
        intro k; rw [scan, k, mul_zero, zero_pow (by decide)] at h; exact not_le_of_gt zero_lt_one h
      have ha := (mon_pos (2*b)).ne'
      rw [max_eq_right h, scan]
      dsimp only [a]
      field_simp
    · have k : s.mask b z = 0 := K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)
      rw [k, zero_mul, zero_mul]

omit [PlaneTheory] [ElemTheory] in
theorem tick_flat (s : Base) : s.Flat (fun z => s.tick z.1) where
  hol hz := (s.tick_rate'.hol _ hz.air).mono
    ((s.win_subset _).trans (disc_anti (by xpay s.wt [])))
  lifts := s.tick_rate'.lifts.mono (fun _ hz => Band.air hz)
  shift hz := hz.air.fog.tick_shift
  conic _ _ _ := rfl

omit [PlaneTheory] [ElemTheory] in
theorem Band.tick_cost (hz : s.Band z) :
    ∃ c, -s.h ≤ c ∧ c ≤ s.h ∧ ∀ x, s.Window z x → ExactPrice c (s.tick x.1) := by
  obtain ⟨c, e⟩ := exists_exact hz.air.fog.tick.pos.ne'
  have hc : -s.h ≤ c ∧ c ≤ s.h := by
    zprice [s.tick_rate.price hz.air.fog, hz.air.fog.tick.priceLow, e]
  refine ⟨c, hc.1, hc.2, fun x hx => ?_⟩
  have k : High s.h (s.tick x.1 - s.tick z.1) :=
    (s.tick_rate.price_diff hz.air.fog hx.close.fst.price (by xpay s.wt [])).high
      (by xpay s.wt [])
  zprice [k, e, hc.2]

end

/-! ### Translation averaging -/

section

variable {s : Base} {z : Point} {f : Graph} {i : ℕ} {p : ℝ}

omit [Request] [Design] [Forecast] in
theorem walk_deck (z : Point) (d : X4) (x) :
    walk x (z.1+d, z.2) = ((walk x z).1 + d, z.2) :=
  Prod.ext (add_right_comm _ _ _) rfl

variable (v : K × K)

def pr (f : Graph) (z : Point) := Kernel.prim (fun u => f (walk (u • v) z))
def av (f : Graph) (z : Point) := Kernel.avg (fun u => f (walk (u • v) z))

theorem Shape.lifts_wide (hf : s.Shape i f) :
    LiftsOn (fun x => f (walk ((x.2:K) • v) x.1)) (s.zone ×ˢ univ) :=
  hf.lifts.comp (f := fun x : Point × K => walk ((x.2:K) • v) x.1)
    ((LiftsOn.id.fst.fst.add (lifts_stepVec.comp
      (LiftsOn.id.snd.smul (.const _)) (mapsTo_univ ..))).pair LiftsOn.id.fst.snd)
    (fun _ hx => Band.walk_ok hx.1 _)

theorem Shape.lifts_slide (hf : s.Shape i f) (hz : s.Band z) :
    Lifts (fun u : K => f (walk (u • v) z)) :=
  (hf.lifts_wide v).comp (f := fun u => (z, u)) ((LiftsOn.const z).pair .id)
    (fun _ _ => ⟨hz, trivial⟩)

theorem Shape.lifts_sheet (hf : s.Shape i f) (hz : s.Band z) :
    LiftsOn (fun x : (K × K) × K => f (walk ((x.2:K) • v) (walk x.1 z))) (univ ×ˢ unitZ.set) :=
  (hf.lifts_wide v).comp (f := fun x : (K × K) × K => (walk x.1 z, x.2))
    ((((LiftsOn.const z.1).add (lifts_stepVec.comp LiftsOn.id.fst (mapsTo_univ ..))).pair
      (.const z.2)).pair LiftsOn.id.snd) (fun _ _ => ⟨hz.walk_ok _, trivial⟩)

theorem Shape.translate (hf : s.Shape i f) (hz : s.Band z) (x) :
    Hol (fun y => f (walk x y)) (s.win z) :=
  (hf.hol (hz.walk_ok x)).comp
    ((Hol.id.fst.add (.const _)).pair Hol.id.snd)
    (fun _ hy => Window.shift hz hy rfl rfl)

variable [ElemTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]
variable [ArcTheory] [GenericTheory] [FourierTheory]

theorem av_narrows {S : Freq → Prop}
    (h : s.t.Range S (fun x => f (walk x z))) :
    s.t.Range (fun l => S l ∧ Price 0 (pairZ l v))
      (fun x => av v f (walk x z)) := by
  simpa only [walk_add, av] using (h.filter s.freq_ne v)

omit [ArcTheory] in
theorem Sail.prim (hf : s.Sail i f) : s.Sail i (pr v f) where
  hol hz := fun _ ha hx => Kernel.arc_prim (fun _ _ => hf.translate hz _ ha hx)
    (fun _ ht => (hf.lifts_slide v (Window.ok (hx ht))).mono (subset_univ _))
  lifts := Kernel.lifts_prim ((hf.lifts_wide v).mono (fun _ hx => ⟨hx.1, trivial⟩))
  deck hz hd := Kernel.prim_congr (fun _ _ => by
    rw [walk_deck]; exact hf.deck (hz.walk_ok _) hd)
  range hz := Tempo.Range.prim (hf.lifts_sheet v hz) (fun _ _ => by
    simp only [← walk_add]
    exact (hf.range hz).shift s.freq_ne _)
  conic hz hp hm := by
    rw [pr, pr, ← Kernel.prim_const_mul]
    exact Kernel.prim_congr (fun _ _ => hf.conic (hz.walk_ok _) hp hm)

theorem Sail.avg (hf : s.Sail i f) : s.Sail i (av v f) where
  hol hz := fun _ ha hx => Kernel.arc_avg (fun _ _ => hf.translate hz _ ha hx)
    (fun _ ht => (hf.lifts_slide v (Window.ok (hx ht))).mono (subset_univ _))
  lifts := Kernel.lifts_avg ((hf.lifts_wide v).mono (fun _ hx => ⟨hx.1, trivial⟩))
  deck hz hd := Kernel.avg_congr (fun _ _ => by
    rw [walk_deck]; exact hf.deck (hz.walk_ok _) hd)
  range hz := (av_narrows v (hf.range hz)).mono (fun _ => And.left)
  conic hz hp hm := by
    rw [av, av, ← Kernel.avg_const_mul]
    exact Kernel.avg_congr (fun _ _ => hf.conic (hz.walk_ok _) hp hm)

omit [FourierTheory] in
theorem Ship.fees (hf : s.Ship i p f) : s.Fee p (pr v f) ∧ s.Fee p (av v f) :=
  ⟨fun _ hz => Kernel.price_prim ((hf.lifts_slide v hz).mono (subset_univ _))
     (fun _ _ => hf.fee (hz.walk_ok _)),
   fun _ hz => Kernel.price_avg ((hf.lifts_slide v hz).mono (subset_univ _))
     (fun _ _ => hf.fee (hz.walk_ok _))⟩

omit [GenericTheory] [FourierTheory] in
theorem Shape.slope (hf : s.Shape i f) (hz : s.Band z) :
    HasDifZ (fun t : K => pr v f (walk (t • v) z)) 0 1 (av v f z - f z) := by
  have h := Kernel.slope (hf.lifts_slide v hz)
  simp only [zero_smul, walk_zero, add_smul] at h
  exact h.congr ⟨0, fun _ _ => Kernel.prim_congr (fun _ _ => by rw [add_comm, walk_add])⟩

omit [GenericTheory] [FourierTheory] in
theorem Soft.tail (hf : s.Soft f) (hv : v.1 = 0) (hz : s.Band z) (k : ¬ s.Core z.1) :
    pr v f z = 0 ∧ av v f z = f z := by
  have e : (fun t : K => f (walk (t • v) z)) = fun _ => f z := by
    funext t
    rw [show t • v = (0, t • v.2) from Prod.ext (by simp [hv]) rfl]
    exact hf hz k _
  rw [pr, av, e, Kernel.prim_const, Kernel.avg_const]
  exact ⟨rfl, rfl⟩

end

/-- An averaging scale and a transition layer, in price units. -/
structure Layer (s : Base) where
  b : ℝ
  nn : 0 ≤ b
  le : b ≤ s.ny 4

namespace Layer
variable {s : Base} (l : s.Layer)

def len := mon (s.stride - l.b/2)
def step : K × K := (0, l.len * s.strideU)
def ratio (z : Point) := (s.mask l.b z * (s.jet z)⁻¹) * s.tick z.1
def bite (f : Graph) := s.mask l.b * (f - av l.step f)
def tow (f : Graph) := l.len • (l.ratio * pr l.step f)

variable {z : Point} {i : ℕ} {f : Graph} {p : ℝ}

theorem len_exact : ExactPrice (s.stride - l.b/2) l.len := .mon _

theorem step_freq (y : Freq) :
    pairZ y l.step = l.len * (s.frame.lab y).q := by
  rw [s.setup.frame_eq, pairZ_prod, pairZ_k, pairZ_k]
  change y.1 * 0 + y.2 * (l.len * s.strideU) = l.len * (s.strideU * y.2)
  ring

theorem step_vec : stepVec l.step = l.len • s.pole := by
  ext i; fin_cases i <;> simp [stepVec, step, pole]

theorem step_walk (z : Point) (t : K) :
    walk (t • l.step) z = z + t • l.len • s.axisDir := by
  rw [walk, stepVec_smul, l.step_vec]
  exact Prod.ext rfl (by simp [axisDir])

theorem step_dif (z : Point) :
    HasDifZ (fun t : K => walk (t • l.step) z) 0 1 (l.len • s.axisDir) := by
  intro q
  refine ⟨0, fun t _ ht => ?_⟩
  dsimp only
  rw [l.step_walk, l.step_walk, zero_smul, add_zero, add_sub_cancel_left, zero_add, smul_eq_mul,
    mul_one, inv_smul_smul₀ ht, sub_self]
  exact .zero

theorem ratio_mul (z : Point) : s.jet z * l.ratio z = s.tick z.1 * s.mask l.b z := by
  by_cases h : s.jet z = 0
  · rw [mask_zero (by rw [h]; exact High.zero), h, zero_mul, mul_zero]
  · rw [ratio, mul_comm (s.mask _ _), mul_assoc _ (s.mask _ _), ← mul_assoc,
      mul_inv_cancel₀ h, one_mul, mul_comm]

variable [ArcTheory] [PlaneTheory] [ElemTheory]

theorem ratio_flat : s.Flat l.ratio := (divide_flat l.nn).mul s.tick_flat

variable [TransferTheory] [FilterTheory] [IntegrationTheory] [GenericTheory] [FourierTheory]

theorem bite_local (hf : s.Ship i p f) : s.Local i p (l.bite f) :=
  ⟨(mask_flat l.nn).act (hf.toSail.sub (hf.avg _)),
   fun _ hz k => by rw [bite, Pi.mul_apply, Pi.sub_apply, (hf.soft.tail _ rfl hz k).2, sub_self, mul_zero],
   (Fee.mul (f := s.mask l.b) (fun _ _ => s.mask_fee _ _) (hf.fee.sub (hf.fees _).2)).mono
     (zero_add _).ge⟩

theorem tow_sail (hf : s.Sail i f) : s.Sail i (l.tow f) :=
  (l.ratio_flat.act (hf.prim _)).smul _

theorem velocity (hf : s.Sail i f) (hz : s.Band z) :
    difZ (l.tow f) z s.axisDir = l.ratio z * (av l.step f z - f z) := by
  let g := l.tow f
  have h := (l.tow_sail hf).atZ hz
  have d := (l.step_dif z).comp (g := g) (by rw [zero_smul, walk_zero]; exact h)
  change HasDifZ _ _ _ (difZ (l.tow f) (walk ((0 : K) • l.step) z) _) at d
  rw [zero_smul, walk_zero, h.difZ_dir_smul] at d
  have k := ((hf.slope l.step hz).const_smul (l.ratio z)).const_smul l.len
  exact mul_left_cancel₀ l.len_exact.ne_zero (d.uniq (k.congr ⟨0, fun t _ => by
    simp only [Set.mem_ofPred_eq, g]
    rw [tow, Pi.smul_apply, Pi.mul_apply, l.ratio_flat.walk_eq hz]
    rfl⟩))

theorem error_eq (hf : s.Sail i f) (hz : s.Band z) :
    s.tick z.1 * Plate.drift (pil s.spine) (l.tow f) z -
      s.jet z * difZ (l.tow f) z s.axisDir =
    s.tick z.1 * (s.D.D (l.tow f) + l.bite f) z := by
  rw [(l.tow_sail hf).drift_eq hz, l.velocity hf hz,
    ← mul_assoc (s.jet z), l.ratio_mul,
    ← neg_sub (f z), mul_neg, sub_neg_eq_add,
    mul_assoc (s.tick z.1), ← mul_add]
  rfl

omit [ElemTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] [GenericTheory] [FourierTheory] in
theorem room (hz : s.Band z) :
    ∃ q ≤ -2*l.b, Price q (s.jet z) ∧
      ∀ x, s.Window z x → Price (-q) (s.mask l.b x * (s.jet x)⁻¹) := by
  by_cases h : High (-2*l.b) (s.jet z)
  · exact ⟨_, le_rfl, h.price, fun _ hx => by rw [hz.cool l.nn h hx, zero_mul]; exact .zero⟩
  obtain ⟨q, hq, e⟩ := hot h
  exact ⟨q, hq, e.price, fun _ hx =>
    ((s.mask_fee _ _).mul (hz.jet_variable (by linarith only [hq, l.nn]) e hx).low.inv).mono
      (zero_add _).ge⟩

theorem gain (hf : s.Ship i p f) (hz : s.Band z) :
    Price p (l.tow f z) ∧ Price (p + l.b/2) ((s.D.D (l.tow f) + l.bite f) z) := by
  obtain ⟨q, hq, hj, room⟩ := l.room hz
  obtain ⟨c, hc, _, tk⟩ := hz.tick_cost
  have bound (x) (hx : s.Window z x) :
      Price (s.stride - l.b/2 + (-q+c+p)) (l.tow f x) :=
    l.len_exact.price.mul (((room x hx).mul (tk x hx).price).mul ((hf.fees _).1 hx.ok))
  refine ⟨(bound z hz.self).mono
    (by linarith only [hq, hc, l.nn, show s.h ≤ s.stride by xpay s.wt []]), ?_⟩
  have d := hz.sharp l.nn l.le hq hj ((l.tow_sail hf.toSail).hol hz) bound
  rw [l.error_eq hf.toSail hz] at d
  zprice [tk z hz.self, d]

theorem tow_local (hf : s.Ship i p f) : s.Local i p (l.tow f) :=
  ⟨l.tow_sail hf.toSail,
    fun _ hz k => by
      rw [tow, Pi.smul_apply, Pi.mul_apply, (hf.soft.tail _ rfl hz k).1, mul_zero, smul_zero],
    fun _ hz => (l.gain hf hz).1⟩

theorem step_local (hf : s.Ship i p f) :
    s.Local i (p+l.b/2) (s.D.D (l.tow f) + l.bite f) :=
  let a := l.tow_local hf
  let b := l.bite_local hf
  ⟨a.sail.D.add b.sail, a.dock.D.add b.dock, fun _ hz => (l.gain hf hz).2⟩

theorem step_range {S : Freq → Prop} (hz : s.Band z)
    (h : s.t.Range S (fun x => f (walk x z))) :
    s.t.Range (fun y => S y ∧ (Price (-2*l.b) (s.jet z) ∨ Price 0 (l.len * (s.frame.lab y).q)))
      (fun x => (f-l.bite f) (walk x z)) := by
  simp only [bite, Pi.sub_apply, Pi.mul_apply, (mask_flat l.nn).walk_eq hz]
  have k := av_narrows l.step h
  simp only [l.step_freq] at k
  by_cases hc : Price (-2*l.b) (s.jet z)
  · exact (h.sub ((h.sub (k.mono (fun _ => And.left))).const_mul _)).mono (fun _ hy => ⟨hy, .inl hc⟩)
  · simp only [mask_one hc, one_mul, sub_sub_cancel]
    exact k.mono (fun _ hy => ⟨hy.1, .inr hy.2⟩)

end Layer

variable (s : Base)

theorem step_pos : 0 < s.ny s.δ := by
  unfold Params.ny Params.fy
  exact mul_pos s.wt (mul_pos (by xpay s.wt []) s.loft.pos)

theorem step_le : s.ny s.δ ≤ s.ny 4 :=
  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (s.loft.le.trans (by norm_num)) (by xpay s.wt [])) s.wt.le

def first : s.Layer := ⟨_, s.step_pos.le, s.step_le⟩
def second : s.Layer := ⟨s.ny 4, s.step_pos.le.trans s.step_le, le_rfl⟩

variable {s}

theorem eligible {z y}
    (hs : s.Tags s.cap z y)
    (h : Price (-2*s.first.b) (s.jet z) ∨ Price 0 (s.first.len * (s.frame.lab y).q))
    (k : Price (-2*s.second.b) (s.jet z) ∨ Price 0 (s.second.len * (s.frame.lab y).q)) :
    s.Eligible z y := by
  refine ⟨hs, fun hw => ?_⟩
  rcases s.loft.band hs hw with hard|soft
  · have ne : ¬ Price 0 (s.frame.lab y).q := by
      ezprice [hard, s.wt]
    rw [Junction.reach, ite_eq_right ne]
    exact h.resolve_right (fun bad => by
      have a : s.stride - s.first.b/2 < s.bandN := by
        have : 0 < s.first.b := s.step_pos
        linarith only [this, show s.stride ≤ s.bandN by xpay s.wt []]
      zprice [hard, s.first.len_exact, a, bad])
  · rw [Junction.reach, ite_eq_left soft.price]
    exact k.resolve_right (fun bad => by
      have a : s.stride - s.second.b/2 < 0 := by
        change s.stride - s.ny 4 / 2 < 0; xpay s.wt []
      zprice [soft, s.second.len_exact, a, bad])

variable (s) [ArcTheory] [PlaneTheory] [ElemTheory]
variable [TransferTheory] [FilterTheory] [IntegrationTheory] [GenericTheory] [FourierTheory]

theorem patch : s.Patch (s.first.b / 2) := by
  intro i hi p f hf
  let a := s.first
  let b := s.second
  let r := f - a.bite f
  have hr : s.Ship i p r := hf.sub (a.bite_local hf).ship
  refine ⟨a.bite f + b.bite r, a.tow f + b.tow r,
    (a.bite_local hf).add (b.bite_local hr), (a.tow_local hf).add (b.tow_local hr), ?_, ?_⟩
  · rw [← sub_sub]
    intro z hz
    exact (b.step_range hz (a.step_range hz ((hf.toShape.mono hi).range hz))).mono
      (fun _ h => eligible h.1.1 h.1.2 h.2)
  · rw [s.D.D_add, add_add_add_comm]
    have h : s.first.b ≤ b.b := s.step_le
    exact (a.step_local hf).add ((b.step_local hr).mono (by linarith only [h]))

theorem works : s.Works :=
  s.patch.works (div_pos (show 0 < s.first.b from s.step_pos) (by norm_num))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Outer.Base
