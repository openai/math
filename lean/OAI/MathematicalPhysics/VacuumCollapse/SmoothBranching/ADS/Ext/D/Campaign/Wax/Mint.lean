module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Wax.Sweep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Aura
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Mix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Light
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Erase.Admission
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Starting gauge and enrollment for the sweep

Produces `Waxed`. We develop both the `Launch` credential and the
`Policy` credential for the two-operator sweep. Launch first.
We use an interpolation between:

* the anchor (GA) in the field through low and even negative depths,
* the mix, for which positive annular wages are supplied by `Tail.Aura`.

There is a positive-depth switch (well below where the sweep needs
to keep the mix fixed) and a negative-depth switch outside the field
so as to localize the interpolation to where the anchor is controlled.
Literal warm boxes near a switch in the field stay in the region where
both pieces are good and where the anchor and the mix are close; their
closeness extends to the interpolation and to admissible edits.

* `boot` for the interpolation.
* `Dawn` for input wages for the mix.
* `startup` for the credential.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Wax

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section

open T.Glide G Rotate Ultra ZoomCalc
open scoped Matrix

open Stage Silo Join

/-! ## The starting gauge -/

section startup
open scoped RealArith
variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [T.Glide.Early]
variable [AlmanacTables] [Script] [Zoom] [Desk] [Desk.Compact] [Scenario]

-- Common signature in this proof.

set_option linter.unusedSectionVars false

variable [Cast] [Hand] [J.Anchor.Oracle] [J.Trainer.Lease] [Warden.Entry]

variable {x y : K4} {v : K}

abbrev basin : Region := {x | Fuzzy |level x| (4 * dial.Hdiam)}

theorem basin_wide (z : x ∈ basin) (k : y ∈ disc win.width x) : y ∈ basin :=
  (show Fuzzy _ _ from z).perturb (p := Wfee) (by zprice [exactH])
    ((Door.high_level regular (k.mono (by fare))).of_abs_le (abs_abs_sub_abs_le_abs_sub ..))

theorem to_basin (z : x ∈ zone) : x ∈ basin := by rungs [z]

abbrev station := today.year.junction
abbrev gaCost := J.Anchor.outWidth station
abbrev reaches := J.Anchor.reach layout.ann gaCost

theorem basin_price (z : x ∈ basin) : Price Wfee (level x) := by
  have k : Price Wfee |level x| := Fuzzy.price z (abs_nonneg _) (by zprice [exactH])
  exact k.of_abs_le (abs_abs _).symm.le

theorem pier (z : x ∈ basin) : x ∈ reaches :=
  (basin_price z).high (by fare)

abbrev ga := J.Trainer.Lease.now

theorem charged : J.Anchor.Charged station layout.ann lamb ga := J.Trainer.Lease.now_charged

theorem ga_tied (z : x ∈ basin) (t θ) :
    ga (Prism.X t θ x) = Prism.M θ * ga x * (Prism.M θ)ᵀ := by
  have r : AxK.rot θ x ∈ basin := by
    rw [← turn_zero_eq]
    change Fuzzy |level _| _
    rwa [level_turn]
  rw [Prism.X, Prism.M, Iso.pos_az_eq, Iso.m_az, Iso.azMat_eq_rotM,
    (charged.toric _ (pier r)).time, (charged.toric _ (pier z)).axial]

set_option linter.unusedSectionVars true in
/-- Transport closeness to the GA anchor by turning. -/
public theorem turn_anchor (z : x ∈ zone) (a : Sky) {p : ℝ} {B : KM}
    (k : Price p (B - KC.cmat (J.Trainer.Lease.now (a.turn.pos x)))) :
    Price p (a.turn.unmat B - KC.cmat (J.Trainer.Lease.now x)) := by
  have h : ga (a.turn.pos x) = _ := ga_tied (to_basin z) (a 0) (a 1)
  have h' : KC.cmat (ga (a.turn.pos x)) = a.turn.mat (KC.cmat (ga x)) := by
    rw [h, KC.cmat_mul, KC.cmat_mul, KC.cmat_transpose]
    rfl
  have u := unmat_price a k
  rw [show J.Trainer.Lease.now = ga from rfl, h', Iso.unmat, mul_sub, sub_mul] at u
  change Price p (a.turn.unmat B - a.turn.unmat _) at u
  rwa [Iso.unmat_mat] at u

variable [NomNext] [NomNow] [MixBed] [TrayBed]
variable [ElemTheory] [RawTheory] [Safe] [Warden.Mix] [Warden.Next]
variable [Wx.SkyTheory] [Warden.RepairTheory] [T.Fill.Entry] [SmearTheory] [TurnTheory]

theorem basin_cart (v) (h : x ∈ basin) : ground v x = layout.ann.gCart x := by
  -- As hem_high, on a slightly larger zone.
  refine Warden.Next.near _ _ ?_
  change |level x| ≤ 10000 * (mon (-today.x) ^ 10)⁻¹
  have l : Low (10 * today.x) (10000 * (mon (-today.x) ^ 10)⁻¹) := by zprice []
  have := mon_pos (-today.x)
  exact (((basin_price h).high (by fare)).abs_lt l).le.trans
    (abs_of_pos (by positivity)).le

theorem basin_far (h : x ∈ basin) : Hall.radius x < 6 :=
  lt_of_le_of_lt (shoal_radius (by rungs [h])).2 (by norm_num)

theorem ga_hol (v) (z : x ∈ basin) {w} (h : gaCost ≤ w) :
    Hol (Function.uncurry (anchorBed ga)) (disc w (v, x)) :=
  (charged.rate.hol x (pier z)).comp Hol.id.snd fun _ k => (mem_disc.mp k).snd.mono h

theorem ga_box : boxed (anchorBed ga) where
  axial _ _ z := (charged.toric _ (pier (to_basin z.1))).axial
  wx v p hp := TurnTheory.warm_joint climate _ v hp.1
    (ga_hol _ (to_basin (show level (chart p) ∈ wf from pocket_level hp.1 ▸ hp.1)) (by fare))

abbrev salary := aheadDay.x * aheadDay.page.v 225

theorem ga_close (z : x ∈ basin) : Price salary (ga x - layout.ann.gCart x) :=
  (charged.close _ (pier z)).mono (by fare)

theorem pier_zone (z : x ∈ win.zone) : x ∈ reaches :=
  pier (to_basin (win_zone z))

theorem ga_sound : win.Sound (anchorBed ga) where
  wx := wx (boxed.framed ga_box)
  symm _ _ z := charged.symm _ (pier_zone z)
  lifts := charged.rate.lifts.comp LiftsOn.id.snd fun _ z => pier_zone z.2
  close _ _ z := (ga_close (to_basin (win_zone z))).mono (by fare)

theorem ga_vac (v) (z : x ∈ win.zone) : plain (anchorBed ga) v x = 0 := by
  change EE.Spot.density lamb _ ga x = 0
  unfold EE.Spot.density EE.density
  by_cases d : IsUnit (ga x).det
  · have k : EE.IsMetric (ga x) := ⟨charged.symm _ (pier_zone z), d⟩
    rw [(k.einstein_zero_iff (Fintype.card_fin _) ..).mpr (charged.vac x (pier_zone z)),
      EE.raise_zero, smul_zero]
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ d, EE.raise, mul_zero, smul_zero]

abbrev mix := MixBed.g

theorem mix_paid :
    Warden.Paid (today.x * c 99.95) layout today.time Scenario.venue (5 - today.X⁻¹) mix :=
  Warden.Mix.paid

theorem mix_deck : tied mix := gross_deck mix_paid.toGross

theorem mix_close (v x) : Price salary (mix v x - ground v x) := by
  rw [← sub_sub_sub_cancel_right (mix v x) (ground v x) (TrayBed.g v x)]
  have e : Price (3 * today.year.P 31) (mix v x - TrayBed.g v x) := Warden.Mix.price v x
  exact (e.mono (by fare)).sub (Warden.Next.pair _ _)

theorem mix_far (v) (h : 6 ≤ Hall.radius x) : mix v x = keta 4 := by
  have pos : 0 < today.X := mon_pos _
  rw [mix_paid.fake v x ((sub_le_self _ (inv_pos.mpr pos).le).trans (le_trans (by norm_num) h))]
  exact T.Fill.Entry.holds.mink x (le_trans (by norm_num) h)

/-! ## The interpolation -/

def wet := backside * (1 - tap (0.18e-6 * dial.W) (0.20e-6 * dial.W))

theorem curtain : Mask wet :=
  mask_back.mul (mask_pos (by rungs [])).compl

abbrev sunny : Region := {x | 0.17e-6 * dial.W ≤ level x}

abbrev dry : Region := {x | Fuzzy (1.7e-6 * dial.W) (level x) ∨
                                 Fuzzy (level x) (-2.9 * dial.Hdiam)}

theorem wet_zero (h : x ∈ dry) : wet x = 0 := by
  simp only [wet, Pi.mul_apply, Pi.sub_apply, Pi.one_apply]
  rcases h with h|h
  · rw [tap_one (by rungs []) (by rungs [h]), sub_self, mul_zero]
  · have k := Fuzzy.neg_iff.mp
      (show Fuzzy (- -level x) (- (2.9 * dial.Hdiam)) by simpa [neg_mul] using h)
    have e : backside x = 0 := tap_zero (neg_lt_neg (by rungs [])) (le_neg.mp (by rungs [k]))
    rw [e, zero_mul]

theorem wet_bound (h : wet x ≠ 0) : |level x| < 3 * dial.Hdiam := by
  rw [abs_lt]
  constructor
  · by_contra! k
    refine h (wet_zero (Or.inr (Fuzzy.of_le (k.trans ?_))))
    rw [neg_mul]; exact neg_le_neg (by rungs [])
  · by_contra! k
    exact h (wet_zero (Or.inl (by rungs [k])))

theorem wet_live (h : wet x ≠ 0) : x ∈ basin := by rungs [wet_bound h]

theorem wet_one (h : x ∈ zone) (k : level x ≤ 0.18e-6 * dial.W) : wet x = 1 := by
  simp only [wet, Pi.mul_apply, backside_one h, one_mul, Pi.sub_apply, Pi.one_apply]
  rw [tap_zero (by rungs []) k, sub_zero]

def boot : Bed := fun v x => mix v x - wet x • (mix v x - ga x)

theorem boot_symm (v x) : (boot v x).IsSymm := by
  refine (mix_paid.symm v x).sub ?_
  by_cases e : wet x = 0
  · rw [e, zero_smul]; exact Matrix.isSymm_zero
  · exact ((mix_paid.symm v x).sub (charged.symm _ (pier (wet_live e)))).smul _

theorem boot_mix (v) (h : x ∈ dry) : boot v x = mix v x := by
  rw [boot, wet_zero h, zero_smul, sub_zero]

theorem boot_tied : tied boot := by
  intro v v' t θ j x
  have e : wet (Prism.X t θ x) = wet x := curtain.steady ..
  simp only [boot, e, mix_deck j]
  by_cases k : wet x = 0
  · rw [k, zero_smul, zero_smul, sub_zero, sub_zero]
  · rw [ga_tied (wet_live k), mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul]

theorem boot_hol (v x) : Hol (Function.uncurry boot) (disc win.width (v, x)) := by
  have m := (mix_paid.width.mono (show _ ≤ win.width by fare)).hol (v, x)
  by_cases z : x ∈ basin
  · exact m.sub (((curtain.hol x).comp (U := disc win.width (v, x)) Hol.id.snd
      fun _ k => (mem_disc.mp k).snd).smul (m.sub (ga_hol v z (by fare))))
  · refine m.congr ?_
    rintro ⟨w, y⟩ k
    have e : wet y = 0 := by
      by_contra ne
      have h : High win.width (y - x) := (mem_disc.mp k).snd
      exact z (basin_wide (wet_live ne) (mem_disc.mpr (by simpa only [neg_sub] using h.neg)))
    rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, boot, e, zero_smul, sub_zero]

theorem boot_width : UniformZ win.width (Function.uncurry boot) where
  hol z := boot_hol z.1 z.2
  lifts := by
    have m := mix_paid.width.lifts
    refine m.sub ?_
    have e : Lifts level :=
      (LiftsOn.const layout.ann.a).mul (regular.pitch_lifts.sub (LiftsOn.const _))
    have d : Lifts (fun z : K × K4 => |level z.2|) :=
      (e.comp LiftsOn.id.snd (Set.mapsTo_univ _ _)).abs
    refine LiftsOn.glue₂ (.lt d (.const (4 * dial.Hdiam))) (.lt (.const (3 * dial.Hdiam)) d)
      (fun z _ => ?_) ?_ ?_
    · exact (lt_or_ge _ _).imp_right fun k => (show 3 * dial.Hdiam < _ by rungs []).trans_le k
    · exact (curtain.lifts.comp LiftsOn.id.snd (Set.mapsTo_univ _ _)).smul
        ((m.mono (Set.subset_univ _)).sub (charged.rate.lifts.comp LiftsOn.id.snd
         fun _ h => pier (Fuzzy.of_le h.2.le)))
    · refine (LiftsOn.const 0).congr (fun z h => ?_)
      have e : wet z.2 = 0 := by
        by_contra ne; exact (wet_bound ne).not_gt h.2
      rw [e, zero_smul]

theorem boot_ga (v) (z : x ∈ zone) (k : level x ≤ 0.18e-6 * dial.W) :
    boot v x = ga x := by rw [boot, wet_one z k, one_smul, sub_sub_cancel]

theorem not_sunny (k : x ∉ sunny) : level x ≤ 0.18e-6 * dial.W :=
  (lt_of_not_ge k).le.trans (by rungs [])

/-! ## At positive depth we use the entry waiver delivered by the tail construction. -/

structure Dawn : Prop where
  near (v : K) {x : K4} : x ∈ zone → x ∈ sunny → Price startPrice (mix v x - ga x)
  axial (v : K) {x : K4} : x ∈ zone →
    x ∈ sunny → ∀ θ, mix v (AxK.rot θ x) = AxK.rotM θ * mix v x * (AxK.rotM θ)ᵀ
  wx (v p) : p 2 ∈ wf → 0.17e-6 * dial.W ≤ p 2 → Hol (atBox mix) (skyBox v p)

namespace Dawn
variable (d : Dawn)
include d

theorem width_box : boxed boot where
  axial v x z θ := by
    have a := ga_box.axial v x z θ
    change ga _ = AxK.rotM θ * ga x * _ at a
    have k : wet (AxK.rot θ x) = wet x := by rw [← turn_zero_eq]; exact curtain.steady ..
    rw [boot, boot, k, a]
    by_cases h : x ∈ sunny
    · rw [d.axial v z.1 h, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul]
    · rw [wet_one z.1 (not_sunny h), one_smul, sub_sub_cancel, one_smul, sub_sub_cancel]
  wx v p z := by
    have b := ga_box.wx v p z
    by_cases h : 0.17e-6 * dial.W ≤ p 2
    · have m := d.wx v p z.1 h
      exact m.sub ((curtain.wx v p z.1).smul (m.sub b))
    · refine b.congr (fun q k => ?_)
      obtain ⟨e, l⟩ := wx_chart z.1 k
      exact (boot_ga _ e
        (by rungs [(Fuzzy.of_le (lt_of_not_ge h).le).perturb (by zprice [exactW]) l])).symm

omit d in
theorem close (v x) : Price salary (boot v x - ground v x) := by
  rw [boot, sub_right_comm]
  refine (mix_close v x).sub ?_
  by_cases e : wet x = 0
  · rw [e, zero_smul]; exact Price.zero
  · have h := ga_close (wet_live e)
    rw [← basin_cart v (wet_live e)] at h
    exact cut_price (curtain.price _) ((mix_close v x).sub_trans h.sub_symm)

theorem anchor (v x) (z : x ∈ zone) : Price startPrice (boot v x - ga x) := by
  by_cases h : x ∈ sunny
  · rw [boot, sub_right_comm]
    have e := d.near v z h
    exact e.sub (cut_price (curtain.price _) e)
  · rw [boot_ga v z (not_sunny h), sub_self]
    exact Price.zero

omit d in
theorem mink (v x) (h : 6 ≤ Hall.radius x) : boot v x = keta 4 := by
  have e : wet x = 0 := by
    by_contra ne; exact (basin_far (wet_live ne)).not_ge h
  rw [boot, e, zero_smul, sub_zero, mix_far v h]

theorem add {g : Bed} (f : sw.Fix g) : Trial ga (boot + g) :=
  let un : UniformZ win.width (Function.uncurry (boot + g)) := boot_width.add f.width
  let b := d.width_box.add (edit_box f)
  let c : ∀ v x, Price salary ((boot + g) v x - ground v x) := fun v x => by
    rw [Pi.add_apply, Pi.add_apply, add_sub_right_comm]
    exact (close v x).add ((f.price _ _).mono (by fare))
  { uniform := un
    uniform_turn := TurnTheory.uniform_turnBed (by fare) un (m := keta 4) fun v x h => by
      have e : g v x = 0 := by
        by_contra ne; exact (basin_far (to_basin (win_zone (edit_support f ne)))).not_ge h
      rw [Pi.add_apply, Pi.add_apply, e, add_zero, mink v x h]
    close := c
    symm v x := (boot_symm v x).add (f.symm _ _)
    beat := tied_iff.mp (boot_tied.add (edit_tied f))
    test := TurnTheory.test climate safe_full b
    boxed := b
    near v x z := by
      rw [Pi.add_apply, Pi.add_apply, add_sub_right_comm]
      exact ((d.anchor v x z).mono (by fare)).add (f.price _ _)
    soft v x z := by
      rw [← ground_cart v z]
      exact (c v x).mono (by fare)
    mix v x h := by
      have e : g v x = 0 := by
        by_contra ne
        obtain ⟨l, (u : ¬Fuzzy sw.t' (level x))⟩ := f.support _ _ ne
        rcases h with h|h
        · exact u (by rungs [h, walls])
        · exact l (h.trans_right (by
            rw [neg_mul]; exact (neg_nonpos.mpr (by rungs [])).trans (by rungs [walls])))
      rw [Pi.add_apply, Pi.add_apply, e, add_zero]
      exact boot_mix v (h.imp_left fun k => by rungs [k]) }

omit d in
theorem zero_fix : sw.Fix 0 where
  wx _ _ _ _ _ _ := Hol.const 0
  symm _ _ := Matrix.isSymm_zero
  deck := {period := fun _ _ _ _ _ _ => rfl
           axial := by intros; simp}
  width := ⟨LiftsOn.const 0, fun _ => Hol.const 0⟩
  price _ _ := Price.zero
  support _ _ ne := (ne rfl).elim

theorem launch (l : Price 0 lamb) : Launch ga boot where
  lam := l.mono (by fare)
  ga := ga_sound
  vac v _ h := ga_vac v h
  valid := by simpa only [add_zero] using d.add zero_fix
  add f := d.add f
  near := d.anchor
  mix v _ h := boot_mix v (Or.inl h)

end Dawn

abbrev dayWx : Fin 4 → ℝ := ![0.715 * Wfee, 0.715 * Wfee, 1.14 * Wfee, 0.727 * Wfee]

theorem day_le {r} (z : r ∈ wf) : dayWx ≤ ww r := by
  have h : Wfee ≤ Wx.kappa today r := climate.air.le_kappa z
  have k : 0.78 * Wfee ≤ Wx.warmRate today r := le_max_left ..
  have w : 0 ≤ Wfee := by fare
  have a :
      0.715 * Wfee ≤ 0.76 * Wfee ∧
      1.14 * Wfee ≤ Wx.warmRate today r + Wx.kappa today r / 2 ∧
      0.727 * Wfee ≤ Wx.warmRate today r := by
    norm_num only at k ⊢
    refine ⟨?_, ?_, ?_⟩ <;> rarith [w, k, h]
  intro i
  fin_cases i
  · exact a.1
  · exact a.1
  · exact a.2.1
  · exact a.2.2

theorem sky_sub (v p) (z : p 2 ∈ wf) :
    skyBox v p ⊆ disc (today.x * c 99.95) v ×ˢ box dayWx p :=
  fun _ e => ⟨e.1.mono (by fare), fun i => (e.2 i).mono (day_le z i)⟩

variable [Geo.Widget] [Relay.Press] [Relay.Loom] [T.Disk.Engine]
variable [Pen.Press] [Pen.Chief] [E.Size] [Maker] [RSky.Lamp] [TrayCoat] [MixPlate] [Tail.Aura]

theorem aura_range {r} (z : r ∈ wf) (l : 0.17e-6 * dial.W ≤ r) :
    0.16e-6 * aheadDay.dial.W ≤ r ∧ r ≤ 3 * aheadDay.dial.Hdiam := by
  rw [dial_days]
  rungs [l, z, le_abs_self r]

theorem dawn : Dawn where
  near v _ z l :=
    (show Price (today.f * today.page.v 233.48) _ from Tail.Aura.charge v _
      (aura_range z l).1 (aura_range z l).2).mono (by fare)
  axial v _ z l := Tail.Aura.axial v _ (aura_range z l).1 (aura_range z l).2
  wx v p z l := by
    let w := aheadDay.dialPrices.W
    have wx : Hol (atBox mix) (disc (today.x * c 99.95) v ×ˢ
        box ![0.715 * w, 0.715 * w, 1.14 * w, 0.727 * w] p) :=
      Tail.Aura.wx v p (climate.air.band z) (aura_range z l).1 (aura_range z l).2
    unfold w at wx
    rw [prices_days] at wx
    exact wx.mono (sky_sub v p z)

set_option linter.unusedSectionVars true in
theorem startup :
    ∃ g, Launch J.Trainer.Lease.now g :=
  ⟨_, dawn.launch Erase.EraRates.lambda⟩

end startup

/-! ## Enrollment

We work on beds (real coordinate expressions, with a parameter v).
Convert gauge to sky, invoke operators for the two responses,
convert them back to beds. We check all wages of `Policy`.

To recover axial symmetry using the warm widths we need a bound on each
response; this follows from bare approximation and a bound anywhere
on the bare expression on a patch of fixed cost (`e_fee`).
-/

section
variable [Zoom] [RawTheory] [Cal.ZoomTheory]

theorem e_fee {w} {Λ : KC} (l : Price (-w) Λ) (g : K → MF)
    (h : ∀ v x, Raw.Patch w (g v) x) :
    ∃ p, ∀ v x, Price p (Raw.E Λ (g v) x) := by
  have k := h 0 0
  let c : MF := fun _ => g 0 0
  have cp (x) : Raw.Patch w c x :=
    ⟨k.nonneg, Hol.const _, fun _ _ => k.price _ (by simp),
      fun _ _ => k.symm _ (by simp), k.pos, k.low⟩
  obtain ⟨q, r⟩ := exists_price (Raw.E Λ c 0)
  refine ⟨min (-w - 10000 * w) q, fun v x => via ((RawTheory.E_sub (h v x) (cp x) l
    ((h v x).price.sub (cp x).price)).mono (min_le_left ..)) ?_⟩
  have e : Raw.E Λ c x = Raw.E Λ c 0 := by
    unfold Raw.E EE.Spot.density c Raw.vol
    rw [EE.Spot.dm_const, EE.Spot.ddm_const, EE.Spot.dm_const, EE.Spot.ddm_const]
  rw [e]
  exact r.mono (min_le_right ..)

end

/-! ## From sky to a real bed -/

@[expose] public section
variable [Zoom]

def bed (F : Sky → MF) : Bed := fun v x i j => (F (.rest v) x i j).re

theorem bed_uniform {w} {F : Sky → MF} (u : UniformZ w (Function.uncurry F)) :
    UniformZ w (Function.uncurry (bed F)) where
  hol z := by
    have b : Hol (fun y : K × K4 => Sky.rest y.1) (disc w z) := by
      refine hol_pi_iff.mpr fun i => ?_
      unfold Sky.rest
      by_cases h : i = 2
      · simp only [h, ↓reduceIte]; exact Hol.id.fst
      · simp only [h, ↓reduceIte]; exact Hol.const _
    have k : Hol (fun y : K × K4 => F (.rest y.1) y.2) (disc w z) := by
      refine (u.hol (.rest z.1, z.2)).comp (b.pair Hol.id.snd) ?_
      intro y hy
      refine mem_disc.mpr (High.pair ?_ (mem_disc.mp hy).snd)
      refine high_pi_iff.mpr fun i => ?_
      simp only [Pi.sub_apply, Sky.rest]
      split
      · exact (mem_disc.mp hy).fst
      · rw [sub_self]; exact High.zero
    exact hol_matrix_iffZ.mpr fun i j _ a m => (hol_matrix_iffZ.mp k i j a m).re
  lifts := by
    have b : Lifts Sky.rest := by
      refine LiftsOn.pi fun i => ?_
      unfold Sky.rest
      by_cases h : i = 2
      · simp only [h, ↓reduceIte]; exact LiftsOn.id
      · simp only [h, ↓reduceIte]; exact LiftsOn.const _
    have k : Lifts (fun z : K × K4 => F (.rest z.1) z.2) :=
      u.lifts.comp ((b.comp LiftsOn.id.fst (Set.mapsTo_univ _ _)).pair LiftsOn.id.snd)
        (Set.mapsTo_univ _ _)
    exact LiftsOn.matrix (fun i j => ((k.apply i).apply j).re)

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [T.Glide.Early]
variable [AlmanacTables] [Script] [Desk] [Desk.Compact] [Scenario]

structure Tangible (F : Sky → MF) : Prop where
  real (v x i j) : star (F (.rest v) x i j) = F (.rest v) x i j
  symm (a x) : (F a x).IsSymm
  beat {r} : early r → ∀ a, F (r + a) = F a
  shift {r : Sky} : r 2 = 0 → ∀ a, F (r + a) = r.turn.pull (F a)

namespace Tangible

variable {F : Sky → MF} (c : Tangible F)
include c

theorem rest (v) : castSky (bed F) v = F (.rest v) := by
  funext x i j
  exact Map.real_of_eq_conj (c.real v x i j).symm

theorem turn : turnBed (bed F) = F := by
  funext a
  let b := Sky.rest (a 2)
  have r : (a - b) 2 = 0 := by simp [b]
  have k := c.shift r b
  have t : a.turn = (a - b).turn := by simp [Sky.turn, b]
  rw [sub_add_cancel, ← t] at k
  change a.turn.pull (castSky (bed F) (a 2)) = _
  rw [c.rest]
  exact k.symm

theorem deck : tied (bed F) := tied_iff.mpr (by rw [c.turn]; exact fun _ d e => c.beat e d)

theorem bed_symm (v x) : (bed F v x).IsSymm :=
  Matrix.IsSymm.ext fun i j => congrArg KC.re ((c.symm _ _).apply i j)

end Tangible
end

section enroll
variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [T.Glide.Early]
variable [AlmanacTables] [Script] [Zoom] [Desk] [Desk.Compact] [Scenario]

open Erase

-- Common signature for a run of the sweep.

set_option linter.unusedSectionVars false

variable [Cast] [Hand] [NomNext] [NomNow] [MixBed] [E.Size] [Office] [Radios]
variable [RSky.Lamp] [Geo.Widget] [Relay.Press] [Relay.Loom] [T.Disk.Engine]
variable [Pen.Press] [Pen.Chief] [Maker] [LastBed] [LastPlate] [Foyer.Seal] [Part] [Lease] [Permit]
variable [ArcTheory] [ElemTheory] [RawTheory] [Cal.ZoomTheory]
variable [Safe] [Warden.Entry] [Wx.SkyTheory] [Warden.RepairTheory] [SmearTheory] [TurnTheory]

theorem turn_rest (g : Bed) (v) : turnBed g (.rest v) = castSky g v := turnBed_rest _ _

variable {g : Bed} {F : Sky → MF}

theorem ready (t : warm g) (a) : Radios.main.Ready .full a (turnBed g a) :=
  eligible (warm_fit t) a

theorem paid (t : warm g) (v) : Radios.main.Ready .full (Sky.rest v) (castSky g v) := by
  rw [← turn_rest]
  exact ready t _

theorem fit_price (h : warm g) : ∃ p, ∀ v x, Price p (Raw.E lamb (castSky g v) x) := by
  let a (v) := Permit.decoded.answer (paid h v)
  exact e_fee (a 0).ok.lambda _ (fun v x => (a v).patch x)

structure CastOK (F : Sky → MF) : Prop extends Tangible F where
  width : ∃ w, UniformZ w (Function.uncurry F)
  test : Wx.Test layout.ann (Wx.warmOn today bottom) F

namespace CastOK

variable (c : CastOK F)
include c

theorem clear (h : warm g)
    (bare : ∀ v x, Price cushion (F (.rest v) x - Raw.E lamb (castSky g v) x)) :
    Clear (bed F) where
  framed := by
    obtain ⟨p, k⟩ := fit_price h
    have t := c.test
    rw [← c.turn] at t
    refine TurnTheory.box climate safe_bottom (r := min cushion p) (fun v x _ => ?_) t
    have m := via ((bare v x).mono (min_le_left cushion p)) ((k v x).mono (min_le_right ..))
    exact fun i j => (m i j).re
  tied := c.deck
  symm := c.bed_symm
  lifts := by
    obtain ⟨_, k⟩ := c.width
    exact (bed_uniform k).lifts

end CastOK

theorem serve_main (r : K → Token) (h : warm g)
    (c : CastOK F) (w : ∀ v, ∃ H, PaidFare (r v) v (turnBed g (.rest v)) (F (.rest v)) H) :
    Served (fun v => PaidFare (r v) v) g (bed F) where
  clear := c.clear h (fun v x => by
    obtain ⟨_, _, k, _⟩ := w v
    rw [turn_rest] at k
    exact k.bare.vac x)
  answers v := by rw [c.rest, ← turn_rest]; exact w v

abbrev side (g : Bed) (a : Sky) := Radios.setback a (turnBed g a)

theorem side_rest (v) : side g (.rest v) = sideF v (castSky g v) := by rw [side, turn_rest]; rfl

theorem serve_side (h : warm g) (c : CastOK (side g)) : Served sideLayer g (bed (side g)) where
  clear := c.clear h (fun v x => by rw [side_rest]; exact (Lease.side_bare (paid h v)).vac x)
  answers v := ⟨_, paid h v, by rw [c.rest, side_rest], rfl⟩

theorem warm_bottom (t : Wx.Test layout.ann (Wx.warm today) F) :
    Wx.Test layout.ann (Wx.warmOn today bottom) F := by
  exact t.mono (Wx.warmOn_mono (Set.subset_univ _))

theorem side_pull (h : warm g) {a b φ} (d : Dance plans a b φ) :
    side g a = φ.pull (side g b) :=
  ((pull_iff_match ..).mpr (Permit.side.symmetry (φ := ⟨φ, false⟩) d
    (ready h _) (ready h _) (fit_turn (warm_fit h) d)).1).symm

set_option backward.isDefEq.respectTransparency.types false in
theorem side_real (h : warm g) (v x i j) :
    star (side g (.rest v) x i j) = side g (.rest v) x i j := by
  let a := Sky.rest v
  have d : Dance plans a a Map.real.iso := ⟨0, (zero_add _).symm, .inr ⟨rfl, Sky.turn_zero.symm⟩⟩
  have k : FieldMatch .real Set.univ (turnBed g a) (turnBed g a) := by
    intro y _
    refine Matrix.ext fun i j => ?_
    simp [a]
  have m : FieldMatch .real Set.univ (side g a) (side g a) :=
    (Permit.side.symmetry d (ready h _) (ready h _) k).1
  rw [← m.real (Set.mem_univ x) i j]
  simp

theorem side_cast (h : warm g) : CastOK (side g) where
  real := side_real h
  symm a := Permit.side.symm (ready h a)
  width := ⟨_, (Permit.side.width _ (ready h) (joint (warm_fit h))).1⟩
  test := (Permit.side.warm _ (ready h) (joint (warm_fit h)) (warm_bottom h.test)).1
  beat {r} k a := by
    rw [← Iso.pull_ident (side g a)]
    exact side_pull h ⟨r, rfl, .inl ⟨k, rfl⟩⟩
  shift {r} k a := side_pull h ⟨r, rfl, .inr ⟨k, rfl⟩⟩

/-! ## Enrollment leads to the sealed gauge -/

variable {d : roof} {token : K → Token} {eff : Gauge → Gauge} {ham : Gauge → Wave}

theorem main_cast (k : DeskOK d token eff ham) (t : warm g) : CastOK (eff (turnBed g)) :=
  let w := k.warm_wind t
  { real _ := w.real _
    symm := w.symm
    beat := w.beat
    shift := w.shift
    width := ⟨_, w.width⟩
    test := warm_bottom (k.warm_mist t).test }

theorem enroll (k : DeskOK d token eff ham) :
    Policy token (fun g => bed (eff (turnBed g))) (fun g => bed (side g)) where
  main t := serve_main token t (main_cast k t) fun v => ⟨_, (k.warm_wind t).paid v⟩
  side t := serve_side t (side_cast t)

variable [TrayBed] [TrayCoat] [MixPlate] [J.Anchor.Oracle] [J.Trainer.Lease]
variable [Warden.Mix] [Warden.Next] [T.Fill.Entry] [Tail.Aura]

theorem result (k : DeskOK d token eff ham) :
    ∃ g, Sealed layout today aheadDay ground MixBed.g J.Trainer.Lease.now g
      (eff (turnBed g)) (side g) := by
  obtain ⟨_, l⟩ := startup
  obtain ⟨g, s⟩ := solve (enroll k) l
  rw [(main_cast k s.toWarm).turn, (side_cast s.toWarm).turn] at s
  exact ⟨g, s⟩

omit [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]
set_option linter.unusedSectionVars true

public theorem waxed [Network] [Geo.Camera] [E.Place.Socket] [Light] : Waxed where
  get i := result (Light.weather i)

end enroll

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Campaign.Wax.waxed

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Wax
