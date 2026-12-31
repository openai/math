module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Motif.Arithmetic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Motif.Frost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lock.Law
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLatticeEven
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PaletteAngle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineTruncSingle
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KTropic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMerge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Motif.Folds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Angle.Sample
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKPolar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Angle.Forge.Transmission
import Mathlib.Tactic.ScopedNS

/-!
# Frozen radiation

Reflecting synthesis, layout. Tools used for generating the program.

* Radiation estimates for actual or frozen mass.
* Ordinary angular channels (`FrostLaw`).
* Awarding fractional lengths to make a motif half isotropic.
* Labeling sectors (slots first). Computing burden from fixed slots;
  choosing a draft of remaining sector lengths.

Endpoint of the file is `draft`. It doesn't specify the final program:
we still have to make the geometry, including rounding, and check that
edge errors are small.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Motif.Workshop

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped ZoomCalc.KTropic ZoomCalc.ZMove.Side ZoomCalc.ZRead KArith

section
open ZoomCalc Angle Mem Lock WGeo

variable [Request] [Design] [Block]

section
variable [Loom]

section
open scoped ZoomCalc.KGrow
omit [Loom]

theorem pond_mem {σ : K} (h : |σ-1| ≤ Vapor.light / 10) : σ ∈ pond := by
  have w : Vapor.light ≤ 1 := by kgrow []
  exact ⟨by karith [w, (abs_le.mp h).1], by karith [w, (abs_le.mp h).2]⟩

theorem pond_pos {σ : K} (h : σ ∈ pond) : 0 < σ := by karith [h.1]

theorem road_mem {t : K} (h : t ∈ Set.Icc (0:K) 1) : t ∈ road :=
  ⟨by karith [h.1], by karith [h.2]⟩

theorem road_one : 1 ∈ road := road_mem ⟨zero_le_one, le_rfl⟩

structure Pass (p : Port) (t : K) : Prop where
  admit : p.Admits
  time : t ∈ road

end

theorem deck_housed {C : Canopy} {q : ℝ} (h : DeckOK C false q) : C.Housed false q :=
  ⟨h.tier, h.valid.firm ⟨by price [], le_rfl⟩ le_rfl, h.drop⟩

variable [Through] [Book] [WGeo.Prime] [Palette]

/-- Radiation at given mass and phase. -/
abbrev torch (p : Port) (t σ α : K) :=
  (Palette.go p t σ α).stem.toBud.ρ

abbrev vector (p : Port) (t σ α : K) : Trio :=
  let s := (Palette.go p t σ α).stem
  budTrio s.lam s.X

namespace Pass

variable [PaletteOK]
variable {p : Port} {t σ : K}

theorem run (h : Pass p t) (s : σ ∈ pond) (α) :
    (Palette.go p t σ α).Run WGeo.Prime.stem.W p σ α :=
  PaletteOK.run h.admit h.time s α

theorem perfect (h : Pass p t) (s : σ ∈ pond) (α) :
    (Palette.go p t σ α).stem.Perfect false auxTop :=
  (h.run s α).perfect (by zprice [h.admit.ell_inv, h.admit.ell_pos]) le_rfl

theorem plain [FitTheory] (h : Pass p t) (s : σ ∈ pond) (α) :
    (Palette.go p t σ α).stem.X.Plain :=
  let g := h.perfect s α
  (g.fits.X.cased (deck_housed g.deck)).plain

open SingleTheory

theorem good [SingleTheory] (h : Pass p t) (s : σ ∈ pond) (α) {q : ℝ}
    (l : Low q p.ell) (a : q ≤ auxTop) :
    (vector p t σ α).Good q := by
  have g := (h.run s α).perfect l a
  exact moments.fits (deck_housed g.deck) (fun z => (z g.lam).elim) g.fits.X

theorem pb (h : Pass p t) (s : σ ∈ pond) (α) :
    Price (-(c 32 : ℝ)) (Palette.go p t σ α).stem.toBud :=
  ((Dye.price_chart ..).mpr (h.run s α).price).2.2.1.1

variable [FitTheory] [SingleTheory]

theorem price (h : Pass p t) (s : σ ∈ pond) (α) :
    Price (-(c 33 : ℝ)) (torch p t σ α) := by
  have d := Bud.price_iff.mp (h.pb s α)
  have g := moments.price (h.plain s α) (by price []) d.1 d.2.2.2.2.2
  exact fun n => ((g n).1).mono (by price [])

theorem lip (h : Pass p t) (s : σ ∈ pond) {σ'} (s' : σ' ∈ pond)
    {r : ℝ} (v : Price r (σ - σ')) (α) :
    Price (r - c 34) (torch p t σ α - torch p t σ' α) := by
  have d := Bud.price_iff.mp (h.pb s α)
  have d' := Bud.price_iff.mp (h.pb s' α)
  have e := PaletteOK.lip (α := α) (α' := α) h.admit h.time h.time s s'
    (r := r) (by rw [sub_self, sub_self]; exact ⟨(Price.zero : Price r (0:K)), v,
      (Price.zero : Price r (0:K))⟩)
  have b := (Bud.price_iff (x := (Palette.go p t σ α).stem.toBud -
    (Palette.go p t σ' α).stem.toBud)).mp e.2.2.1.1
  have g := moments.price_sub (h.plain s α) (h.plain s' α) (by price [])
    d.1 d'.1 d.2.2.2.2.2 d'.2.2.2.2.2 b.1 b.2.2.2.2.2
  exact fun n => ((g n).1).mono (by price [])

theorem rotate (h : Pass p t) (s : σ ∈ pond) (α) :
    torch p t σ α = fun x => torch p t σ 0 (KS2.rotate (KS3.az α)⁻¹ x) := by
  let y := Palette.go p t σ 0
  have e := PaletteOK.turn h.admit h.time s 0 α
  rw [zero_add] at e
  unfold torch
  rw [e]
  exact congrArg Trio.first
    (moments.act (KS3.az α) (α • y.wind) y.stem.lam (h.plain s 0))

theorem folded [GridLaw] (h : Pass p t) (s : σ ∈ pond) {n} (i : IntK n) :
    fold (torch p t σ (turnStep*n)) = fold (torch p t σ 0) := by
  rw [h.rotate s]
  apply GridLaw.fold_turn _ i
  exact (h.good s 0 (by zprice [h.admit.ell_inv, h.admit.ell_pos]) le_rfl).first.lifts

end Pass

variable [PaletteOK] [FitTheory] [SingleTheory]

theorem lifts_torch {X R : Type} [Reps X R] {p : X → Port} {t σ α : X → K}
    {x : X → KS2} {U : Set X}
    (h : ∀ i ∈ U, Pass (p i) (t i)) (s : ∀ i ∈ U, σ i ∈ pond)
    (l : LiftsOn p U) (m : LiftsOn t U) (g : LiftsOn σ U) (a : LiftsOn α U) (b : LiftsOn x U) :
    LiftsOn (fun i => torch (p i) (t i) (σ i) (α i) (x i)) U := by
  have j := (PaletteOK.joint (fun i hi =>
    ⟨(h i hi).admit, (h i hi).time, s i hi⟩) l m g a).stem.bud
  have v := SingleTheory.moments.joint (fun i hi => (h i hi).plain (s i hi) _) j.lam j.X
  exact (LiftsOn.comp v (LiftsOn.id.pair b) fun _ hi => hi).fst

end

section
variable [Loom] [Vapor] [Palette] [Ice] [IceLaw]

theorem Pass.mass {p t} (h : Pass p t) : Ice.mass p t ∈ pond :=
  pond_mem (IceLaw.bound h.admit h.time)

theorem lifts_mass {X R : Type} [Reps X R] {p : X → Port} {t : X → K} {U : Set X}
    (h : ∀ i ∈ U, Pass (p i) (t i)) (l : LiftsOn p U) (m : LiftsOn t U) :
    LiftsOn (fun i => Ice.mass (p i) (t i)) U :=
  IceLaw.lifts.comp (l.pair m) fun i hi => ⟨(h i hi).admit, (h i hi).time⟩

variable [Through] [Book] [WGeo.Prime] [PaletteOK] [FitTheory] [SingleTheory]

theorem lifts_lit {X R : Type} [Reps X R] {p : X → Port} {t α : X → K}
    {x : X → KS2} {U : Set X}
    (h : ∀ i ∈ U, Pass (p i) (t i)) (l : LiftsOn p U) (m : LiftsOn t U)
    (a : LiftsOn α U) (b : LiftsOn x U) :
    LiftsOn (fun i => lit (p i) (t i) (α i) (x i)) U :=
  lifts_torch h (fun i hi => (h i hi).mass) l m (lifts_mass h l m) a b
end

theorem az_zero : KS3.az (0:K) = 1 :=
  by simpa using (Folds.az_add (0:K) 0).symm

theorem rot_formula (k a : K) :
    rot k a = KS3.az (spin a) * pitchFrame k := rfl

theorem rear (k a : K) (x : KS2) :
    KS2.rotate (pitchFrame k) (KS2.rotate (rot k a)⁻¹ x) =
      KS2.rotate (KS3.az (spin a))⁻¹ x := by
  rw [← Folds.rotate_mul, rot_formula, mul_inv_rev, mul_inv_cancel_left]

theorem lifts_frame : LiftsOn pitchFrame pitchZ.set := liftsOn_pitch_frame

attribute [local zread] Reads.ks2_rotate Reads.ks3_inv Reads.ks3_az

theorem lifts_rot : LiftsOn (fun p => rot p.1 p.2) (pitchZ.set ×ˢ Set.univ) := by
  simp only [rot_formula]
  zread [lifts_frame, lifts_spin]
  zside

theorem fold_integral [IntegrationTheory] [GenericTheory] {X R : Type} [Reps X R]
    {μ : MeasureZ X} [μ.Finite] {f : X → KS2 → K}
    (l : LiftsOn (fun p => f p.1 p.2) (μ.set ×ˢ Set.univ)) (x : KS2) :
    fold (fun u => ∫ᶻ t, f t u ∂μ) x = ∫ᶻ t, fold (f t) x ∂μ :=
  by
    unfold fold
    exact integralZ_swap_finite (by unfold Function.uncurry; zread [l, lifts_spin]; zside)

attribute [local zread] ZMerge.reads_sum

theorem fold_pure [IntegrationTheory] [GenericTheory] [Loom] [GridLaw]
    (C : Channel) {y : K → K → K} (x : KS2)
    (l : LiftsOn (fun p => C.core p.1 p.2) (pitchZ.set ×ˢ Set.univ))
    (m : NodeLifts y) (z : C.aux y = 0) :
    fold (C.send y) x =
      ∫ᶻ k, integralZ spinZ (y k) * fold (push k 0 (C.core k)) x ∂pitchZ := by
  unfold NodeLifts at m
  unfold Channel.send
  simp only [z, Pi.zero_apply, add_zero, nodeAvg]
  rw [fold_integral]
  · apply integralZ_congr; intro k hk; dsimp only
    rw [fold_integral]
    · rw [← integralZ_mul_const]
      apply integralZ_congr; intro a ha
      have f : push k a (C.core k) = fun u =>
          push k 0 (C.core k) (KS2.rotate (KS3.az (spin a))⁻¹ u) := by
        funext u
        simp only [push, rot_formula, show spin 0=0 by simp [spin], az_zero, one_mul,
          mul_inv_rev, Folds.rotate_mul]

      change fold (y k a • push k a (C.core k)) x = _
      have lifts : Lifts (push k 0 (C.core k)) := by
        unfold push; zread [l]; zside [hk]
      rw [fold_smul, f, GridLaw.fold_spin lifts (mem_spinZ.mp ha).1]
      rfl
    · unfold push; zread [l, m, lifts_rot] <;> zside [hk]
  · unfold push; zread [l, m, lifts_rot] <;> zside

/-! ## Ordinary channels -/

abbrev foundationSet := (chanZ (a₁/8)).set

theorem entry {m k} (hm : m ∈ foundationSet) (hk : k ∈ pitchZ.set) :
    Pass (port false m k) 1 :=
  ⟨port_foundation hm hk, road_one⟩

variable [Loom] [Palette] [Through] [Book] [WGeo.Prime] [PaletteOK]

theorem end_frame {p : Port} {k σ : K} (α)
    (h : p.Admits) (c : p.c = pitch k) (s : σ ∈ pond) :
    (Palette.go p 1 σ α).stem.can.frm = KS3.az α * pitchFrame k := by
  let y := Palette.go p 1 σ α
  have g := PaletteOK.run h road_one s α
  have r : 1-y.c^2 = y.s^2 := by karith [g.circle]
  have v : 0 ≤ y.s := by
    obtain ⟨a, b, -, z⟩ := PaletteOK.taper h road_one s α
    exact z.symm ▸ mul_nonneg (by ktropic [b]) (K.sqrt_nonneg _)
  unfold pitchFrame
  rw [← (PaletteOK.endpt h s α).trans c, r, K.sqrt_sq v]
  exact g.frm

variable [Vapor] [Ice] [IceLaw]
variable {m k : K}

theorem ordinary_colored (hm : m ∈ foundationSet) (hk : k ∈ pitchZ.set) :
    let p := port false m k
    (ordinaryChannel m).core k = (frozen p 1 0).colorRead (Ice.mass p 1) := by
  funext x
  unfold frozen Dye.colorRead Stem.bodyRead
  rw [end_frame (k := k) _ (entry hm hk).admit rfl (entry hm hk).mass, az_zero, one_mul]
  exact div_eq_inv_mul ..

variable [SingleTheory]

theorem ordinary_even (hm : m ∈ foundationSet) (hk : k ∈ pitchZ.set)
    {r : ℝ} (l : Low r (width m)) : EvenZ r ((ordinaryChannel m).core k) := by
  have g := entry hm hk
  let p := port false m k
  have one : Price 1 (width m) := g.admit.ell_price
  let t := min r auxTop
  have a : 0 < r := by zprice [l, one]
  have b : 0 < t := lt_min a (by price [])
  have low : Low t p.ell := by
    rcases min_choice r auxTop with u|u
    · rw [show t = r from u]; exact l
    · rw [show t = auxTop from u]
      have d : p.Admits := g.admit
      zprice [d.ell_pos, d.ell_inv]
  have e := SingleTheory.trios.act_good b (pitchFrame k)⁻¹
    (g.good g.mass 0 low (min_le_right ..))
  have v : EvenZ t (fun x => lit p 1 0 (KS2.rotate (pitchFrame k) x)) := by
    rw [← inv_inv (pitchFrame k)]
    exact e.first
  apply (show (Ice.mass p 1)⁻¹ • _ = (ordinaryChannel m).core k from ?_) ▸
    ((show EvenZ r _ from ⟨v.even, v.reg.weaken (min_le_left ..)⟩).smul _)
  funext x
  exact (div_eq_inv_mul ..).symm

theorem ordinary_valid [PaletteAngle] (hm : m ∈ foundationSet) :
    (ordinaryChannel m).Valid false (width m) where
  band _ hk _ l := (ordinary_even hm hk l).reg
  even k hk :=
    (ordinary_even hm hk (r := auxTop) (by
      change Low auxTop (port false m k).ell
      zprice [(entry hm hk).admit.ell_pos, (entry hm hk).admit.ell_inv])).even
  ord _ := by
    refine ⟨_, PaletteAngle.broad_good (entry hm zero_pitchZ).admit, fun k hk => ?_⟩
    rw [ordinary_colored hm hk]
    exact PaletteAngle.color (entry hm hk).admit (entry hm hk).mass
  sat_profile := by simp
  pos _ _ hk _ _ := pond_pos (entry hm hk).mass
  aux_linear _ _ _ _ _ := by change 0 = _ • (0:KS2 → K) + 0; rw [smul_zero, add_zero]
  aux_even _ _ _ := rfl
  aux_ord _ _ _ _ := ⟨0, 0, .zero _, .zero _, (add_zero _).symm⟩
  aux_sat := by simp

variable [FitTheory]

theorem ordinary_joint : Channel.Joint ordinaryChannel foundationSet where
  core := by
    simp only [ordinaryChannel]
    apply LiftsOn.div
    · apply lifts_lit (fun _ h => entry h.1 h.2.1)
      · zread [lifts_port false (a₁/8)]; zside
      · exact .const _
      · exact .const _
      · zread [lifts_frame]; zside
    · apply lifts_mass (fun _ h => entry h.1 h.2.1) _ (.const _)
      zread [lifts_port false (a₁/8)]; zside
    · exact fun _ h => (pond_pos (entry h.1 h.2.1).mass).ne'
  rate := by
    simp only [ordinaryChannel]
    apply lifts_mass (fun _ h => entry h.1 h.2.1) _ (.const _)
    zread [lifts_port false (a₁/8)]; zside
  aux _ _ _ _ _ _ _ := .const _

theorem frostLaw [GridLaw] [PaletteAngle] [IntegrationTheory] [GenericTheory] :
    FrostLaw where
  frame := end_frame
  push_az k f x h := by
    obtain ⟨z, hz, e⟩ := GridLaw.spin_az h
    simp only [push, rear, e, Folds.rot_period _ hz]
  ordinary_joint := ordinary_joint
  ordinary_valid := ordinary_valid
  ordinary_push a x hm hk := by
    dsimp only [push, ordinaryChannel]
    rw [rear]
    congr 1
    exact (congrFun ((entry hm hk).rotate (entry hm hk).mass (spin a)) x).symm
  fold_pure := fold_pure

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Motif.Workshop.frostLaw

section
open scoped ZoomCalc.ZMerge
open ZoomCalc Angle Mem Lock WGeo Arithmetic

variable [Request] [Design] [Block]

/-! ## Pricing the desired durations

Given the burden of fixed slots, assign lengths to further sectors
by angular inversion. Here we still ignore edge corrections and
rounding. Isotropy only needed folded (so we can take lengths based
on spin-averaged coefficients).
-/

abbrev lanes := chanZ (a₁/8)

private theorem baseW : weightBase = Forge.basePlan.W := by
  funext m; simp [weightBase, Forge.Plan.W, Forge.basePlan]

theorem lifts_weight : LiftsOn weightBase lanes.set :=
  baseW.symm ▸ Forge.basePlan.lifts_W

theorem weight_bounds {m} (h : m ∈ lanes.set) :
    0 < weightBase m ∧ weightBase m ≤ 1 ∧ Low (0.01*Jj) (weightBase m) := by
  obtain ⟨p, g⟩ := Forge.basePlan.loc h
  rw [baseW]
  exact ⟨Forge.basePlan.wp h, Forge.basePlan.W_le h,
    g.W_exact.low.mono (by
      have a := g.nonneg; have b := g.le
      simp only [Forge.basePlan] at b ⊢
      have d : max 0 (p-a₁/16) ≤ a₁/16 := max_le (by price []) (by price [b])
      price [a, b, mul_le_mul_of_nonneg_left d
        (show 0 ≤ Jj/(10*a₁) by price [])])⟩

theorem weight_zero : weightBase 0 = 1 := by
  have g : 0 ≤ last (a₁/16) := last_nonneg (by price [])
  unfold weightBase downWeight
  rw [max_eq_left (sub_nonpos.mpr g)]
  simp

variable [Loom] [Palette] [Ice]

def ration (m k : K) : K := Ice.mass (port false m k) 1

def baseCost (m : K) :=
  (ordinaryChannel m).tally (fun _ _ => weightBase m)

def baseTotal := integralZ lanes baseCost

/-- Remaining sites per unit of base cost. -/
def fluxSize := (half-reserved)/baseTotal

/-- Duration times pitch count. -/
def haul (y : K → K → K → K) (m k : K) :=
  fluxSize * (integralZ spinZ (y m k) / ration m k)

def folded (m k : K) (x : KS2) := fold (lit (port false m k) 1 0) x

attribute [local zread] ZMerge.reads_sum

theorem tally_eq (m) (y) :
    (ordinaryChannel m).tally y = ∫ᶻ k, integralZ spinZ (y k) / ration m k ∂pitchZ := by
  apply integralZ_congr; intro k _
  simp only [ordinaryChannel, ration, div_eq_mul_inv, integralZ_mul_const]

variable [Vapor] [IceLaw]
variable {m k : K}

theorem quota (hm : m ∈ lanes.set) (hk : k ∈ pitchZ.set) :
    ration m k ∈ pond :=
  (entry hm hk).mass

theorem lifts_quota :
    LiftsOn (fun p => ration p.1 p.2) (lanes.set ×ˢ pitchZ.set) :=
  lifts_mass (fun _ h => entry h.1 h.2) (lifts_port false _) (.const _)

variable [IntegrationTheory]

omit [Vapor] [IceLaw] in
theorem cost (m) :
    baseCost m = ∫ᶻ k, weightBase m / ration m k ∂pitchZ := by
  simp only [baseCost, tally_eq, integralZ_const, spinZ_mass, one_smul]

variable [GenericTheory]

theorem lifts_cost : LiftsOn baseCost lanes.set := by
  rw [show baseCost = _ from funext cost]
  zread [lifts_weight, lifts_quota]
  · zside
  · exact fun _ h _ g => (pond_pos (quota h g)).ne'

omit [Loom] [Palette] [Ice] [Vapor] [IceLaw] [IntegrationTheory] in
private theorem in_range {μ : MeasureZ K} [μ.Finite] (one : μ.mass = 1)
    {f : K → K} {a b : K} (l : LiftsOn f μ.set)
    (h : ∀ x ∈ μ.set, f x ∈ Set.Icc a b) :
    integralZ μ f ∈ Set.Icc a b := by
  have pos := one.ge.trans' zero_le_one
  have lo := integralZ_mono_finite pos (.const a) l fun _ hx => (h _ hx).1
  have hi := integralZ_mono_finite pos l (.const b) fun _ hx => (h _ hx).2
  rw [integralZ_const, one, one_smul] at lo hi
  exact ⟨lo, hi⟩

theorem cost_bounds (hm : m ∈ lanes.set) :
    baseCost m ∈ Set.Icc (weightBase m / 2) 2 := by
  rw [cost]
  apply in_range pitchZ_mass
  · zread [lifts_quota]
    · zside [hm]
    · exact fun _ hk => (pond_pos (quota hm hk)).ne'
  · intro k hk
    have w := weight_bounds hm
    have d := quota hm hk
    exact ⟨by ktropic [w.1, w.2.1, d.2, pond_pos d], by ktropic [w.1, w.2.1, d.1]⟩

theorem total_lower : 1/2 ≤ baseTotal := by
  have z : 0 ∈ lanes.set := zero_chanZ (by price [])
  rw [← weight_zero]
  exact (cost_bounds z).1.trans <|
    le_gridBoxZ lifts_cost (fun _ h => (_root_.half_pos (weight_bounds h).1).le.trans
      (cost_bounds h).1) z

theorem total_exact : ExactPrice 0 baseTotal := by
  have v : Price (0:ℝ) lanes.mass := by
    rw [lanes, chanZ_mass (by price [])]
    exact (last_add_one_exact (by price [])).price
  have g : Price (0+0) baseTotal := by
    refine price_integralZ_finite v lifts_cost fun m h => ?_
    have p : 0 < baseCost m := (_root_.half_pos (weight_bounds h).1).trans_le (cost_bounds h).1
    zprice +sign [p, (cost_bounds h).2]
  zprice +sign [g, total_lower]

theorem flux_pos : 0 < fluxSize :=
  div_pos (by karith [reserved_lt]) (by karith [total_lower])

theorem flux_exact : ExactPrice (-Jj+c 65) fluxSize := by
  unfold fluxSize
  zprice [half_exact, reserved_exact, total_exact]

theorem flux_sum : fluxSize * baseTotal = half-reserved :=
  div_mul_cancel₀ _ total_exact.ne_zero

/-- Award lengths to sector labels. -/
structure Award (f : KS2 → K) (u : K → K → K) : Prop where
  lifts : LiftsOn (fun p => u p.1 p.2) (lanes.set ×ˢ pitchZ.set)
  lower : ∀ m ∈ lanes.set, ∀ k ∈ pitchZ.set, mon (-0.98*Jj) ≤ u m k
  length : (∫ᶻ m, integralZ pitchZ (u m) ∂lanes) = half-reserved

  burden : ∃ b : K, ∀ x, Price (-Jj+c 65+Jj/200)
    (fold f x + (∫ᶻ m, (∫ᶻ k, u m k * folded m k x ∂pitchZ) ∂lanes) - b)

variable [GridLaw] [FrostLaw]

abbrev goal (f : KS2 → K) := (-fluxSize⁻¹) • f

variable {f : KS2 → K} {y : K → K → K → K}

theorem award_haul (lf : Lifts f) (h : Foundation ordinaryChannel (goal f) y) :
    Award f (haul y) := by
  have ly := h.lifts
  constructor
  · unfold haul
    zread [ly, lifts_quota]
    · zside
    · exact fun _ hk => (pond_pos (quota hk.1 hk.2)).ne'
  · intro m hm k hk
    have r := in_range spinZ_mass (f := y m k) (by zread [ly]; zside [hm, hk])
      (fun _ ha => h.size _ _ _ hm hk ha)
    have d := quota hm hk
    have w := weight_bounds hm
    have p := (_root_.half_pos w.1).trans_le r.1
    unfold haul
    zprice +sign [r.1, w.2.2, w.1, p, d.1, d.2, flux_pos, flux_exact]
  · unfold haul
    simp only [integralZ_const_mul]
    rw [← flux_sum]
    congr 1
    exact integralZ_congr fun m hm => (tally_eq m _).symm.trans (h.lock m hm)
  · obtain ⟨b, w⟩ := h.error

    have core := FrostLaw.ordinary_joint.core
    let M m := (ordinaryChannel m).send (y m)
    have lM : LiftsOn (fun p => M p.1 p.2) (lanes.set ×ˢ Set.univ) := by
      simp only [M, Channel.send, nodeAvg, push, show ∀ m, (ordinaryChannel m).aux (y m) = 0
        from fun _ => rfl, Pi.zero_apply, add_zero]
      zread [core, ly, lifts_rot, @Reads.ks2_rotate, @Reads.ks3_inv] <;> zside
    let e := emit (a₁/8) ordinaryChannel y
    have le : Lifts e := by
      change Lifts (fun x => ∫ᶻ m, M m x ∂lanes)
      zread [lM]; zside
    have g : Price (Jj/200) (fold (e - goal f - fun _ => b)) :=
      GridLaw.price_fold (by
        change Lifts (fun x => e x - -fluxSize⁻¹ * f x - b)
        zread [le, lf]) w
    refine ⟨fluxSize*b, fun x => ?_⟩
    have v : (∫ᶻ m, (∫ᶻ k, haul y m k * folded m k x ∂pitchZ) ∂lanes) =
        fluxSize * fold e x := by
      rw [show fold e x = _ from fold_integral lM x]
      zmerge lanes; intro m hm
      have lk : NodeLifts (y m) := by
        unfold NodeLifts; zread [ly]; zside [hm]
      dsimp only [M]
      rw [FrostLaw.fold_pure _ _ (by zread [core]; zside [hm]) lk rfl]

      zmerge pitchZ; intro k hk
      have push_eq : push k 0 ((ordinaryChannel m).core k) =
          (ration m k)⁻¹ • lit (port false m k) 1 0 := by
        funext u
        rw [FrostLaw.ordinary_push _ _ hm hk, show spin 0 = 0 by simp [spin]]
        exact div_eq_inv_mul ..
      rw [push_eq, fold_smul]
      simp only [Pi.smul_apply, smul_eq_mul, haul, folded, div_eq_mul_inv]
      karith
    rw [v]
    have const : fold (fun _ => b) x = b := by simp [fold, integralZ_const]
    have d := g x
    simp only [goal, fold_sub, fold_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, const] at d
    rw [show fold f x + fluxSize * fold e x - fluxSize * b =
      fluxSize * (fold e x - -fluxSize⁻¹ * fold f x - b) by
      rw [mul_sub, mul_sub, ← mul_assoc fluxSize (-fluxSize⁻¹),
        mul_neg, mul_inv_cancel₀ flux_pos.ne']; karith]
    zprice [d, flux_exact]

abbrev tier : ℝ := 1+a₁/32

theorem award [Synthesis] (g : EvenZ tier f) (v : Price (-Jj+c 65+100) f) :
    ∃ u, Award f u := by
  have t : EvenZ tier (goal f) := g.smul _
  have w : Price 100 (goal f) := by
    intro x; change Price _ (-fluxSize⁻¹ * f x); zprice [v x, flux_exact]
  obtain ⟨_, h⟩ := Synthesis.foundation _ _ FrostLaw.ordinary_joint
    (fun _ => FrostLaw.ordinary_valid) t.reg t.even w
  exact ⟨_, award_haul g.lifts h⟩

end

open ZoomCalc Angle Mem Lock WGeo Arithmetic

variable [Request] [Design] [Block]

/-! ## Labels for sectors in a half

Each label has an associated port. Initial range (slots) also has
assigned rooms. Remaining range is for the sector lengths obtained
from the angular solver.
-/

def rows : K := channelCount (a₁/8)
def labels : K := slotCount + rows

abbrev slotZ := rangeZ slotCount
abbrev rowZ := rangeZ rows
abbrev labelZ := rangeZ labels

/-- Unshifted sector index. -/
def raw (d : K) : K :=
  if d < slotCount then quot 4 d else d-slotCount

def channel (d : K) := quot pitchCount (raw d)
def node (d : K) := rem pitchCount (raw d)

def key (d : K) : Port :=
  if d < slotCount then port (satellite (channel d)) (channel d) (node d)
  else port false (channel d) (node d)

def judge (x : K) : Room :=
  if x ≤ 0 then .first else if x ≤ 1 then .second else if x ≤ 2 then .round else .pay

def district (d : K) : Option Room :=
  if d < slotCount then some (judge (rem 4 d)) else none

theorem slot_int : IntK slotCount := (intK_num _).mul (channelCount_int _)

theorem rows_int : IntK rows := channelCount_int _

theorem labels_int : IntK labels := slot_int.add rows_int

theorem slot_pos : 0 < slotCount :=
  (slot_digit .first (zero_chanZ (by price [])) zero_pitchZ).pos

theorem rows_pos : 0 < rows :=
  (channel_digit (zero_chanZ (e := a₁/8) (by price [])) zero_pitchZ).pos

theorem labels_pos : 0 < labels := add_pos slot_pos rows_pos

theorem labels_price : Price (-256) labels := by
  unfold labels slotCount rows
  zprice [channelCount_exact (e := a₁) (by price []),
    channelCount_exact (e := a₁/8) (by price [])]

variable {d x k m : K}

theorem slot_inc (hd : d ∈ slotZ.set) : d ∈ labelZ.set :=
  ((Digit.of_mem slot_int hd).mono labels_int (le_add_of_nonneg_right rows_pos.le)).mem

theorem row_inc (hd : d ∈ rowZ.set) : slotCount + d ∈ labelZ.set :=
  let g := Digit.of_mem rows_int hd
  Digit.mem ⟨labels_int, slot_int.add g.int, add_nonneg slot_pos.le g.nonneg,
    by unfold labels; karith [g.lt]⟩

theorem as_slot (hd : d ∈ labelZ.set) (s : d < slotCount) : d ∈ slotZ.set :=
  let g := Digit.of_mem labels_int hd
  Digit.mem ⟨slot_int, g.int, g.nonneg, s⟩

theorem as_row (hd : d ∈ labelZ.set) (s : ¬ d < slotCount) :
    d-slotCount ∈ rowZ.set :=
  let g := Digit.of_mem labels_int hd
  Digit.mem ⟨rows_int, g.int.sub slot_int, sub_nonneg.mpr (not_lt.mp s),
    by karith [(show d < slotCount + rows from g.lt)]⟩

theorem raw_int (hd : d ∈ labelZ.set) : IntK (raw d) := by
  unfold raw; split
  · exact quot_int ..
  · exact (Digit.of_mem labels_int hd).int.sub slot_int

theorem node_mem (hd : d ∈ labelZ.set) : node d ∈ pitchZ.set :=
  (rem_digit pitchCount_int pitchCount_pos (raw_int hd)).mem

theorem decode {e : ℝ} (hd : Digit (channelCount e) (raw d)) :
    channel d ∈ (chanZ e).set := by
  have g : Digit (last e+1) (channel d) :=
    quot_digit ((last_int _).add .one) pitchCount_pos hd
  exact mem_chanZ.mpr ⟨g.int, g.nonneg, by karith [g.succ]⟩

theorem slot_lt (hd : d ∈ slotZ.set) : d < slotCount :=
  (Digit.of_mem slot_int hd).lt

theorem channel_slot (hd : d ∈ slotZ.set) : channel d ∈ (chanZ a₁).set := by
  apply decode; rw [raw, ite_eq_left (slot_lt hd)]
  exact quot_digit (channelCount_int _) (by norm_num) (Digit.of_mem slot_int hd)

theorem channel_row (hd : d ∈ labelZ.set) (s : ¬ d < slotCount) :
    channel d ∈ lanes.set := by
  apply decode; rw [raw, ite_eq_right s]
  exact Digit.of_mem rows_int (as_row hd s)

theorem patch_slot : Patch labelZ.set (fun d => d < slotCount) :=
  Patch.lt .id (.const _) (fun _ h => (Digit.of_mem labels_int h).int) (fun _ _ => slot_int)

theorem lifts_raw : LiftsOn raw labelZ.set := by
  apply patch_slot.ite
  · exact (lifts_quot (intK_num _) (by norm_num)).mono
      fun _ h => (Digit.of_mem labels_int h.1).int
  · zread

theorem lifts_channel : LiftsOn channel labelZ.set :=
  (lifts_quot pitchCount_int pitchCount_pos).comp lifts_raw fun _ => raw_int

theorem lifts_node : LiftsOn node labelZ.set :=
  (lifts_rem pitchCount_int pitchCount_pos).comp lifts_raw fun _ => raw_int

theorem lifts_key : LiftsOn key labelZ.set := by
  apply patch_slot.ite
  · zread [lifts_repair_port a₁, lifts_channel, lifts_node]
    all_goals first | exact fun _ h => ⟨channel_slot (as_slot h.1 h.2), node_mem h.1⟩ | zside
  · zread [lifts_port false (a₁/8), lifts_channel, lifts_node]
    all_goals first | exact fun _ h => ⟨channel_row h.1 h.2, node_mem h.1⟩ | zside

theorem key_admits (hd : d ∈ labelZ.set) : (key d).Admits := by
  unfold key; split
  next s => exact port_repair (channel_slot (as_slot hd s)) (node_mem hd)
  next s => exact port_foundation (channel_row hd s) (node_mem hd)

theorem key_edge (hd : d ∈ labelZ.set) : mon 257 ≤ 1 - (key d).c := by
  unfold key
  split
  · cases satellite (channel d) <;> exact pitch_edge (node_mem hd)
  · exact pitch_edge (node_mem hd)

theorem judged (h : Digit 4 x) : roomCode (some (judge x)) = x := by
  unfold judge
  split
  next e => exact le_antisymm h.nonneg e
  next e =>
    split
    next v => change 1=x; karith [IntK.zero.add_one_le h.int (not_le.mp e), v]
    next v =>
      split
      next w => change 2=x; karith [IntK.one.add_one_le h.int (not_le.mp v), w]
      next w =>
        change 3=x
        have u : 2+1 ≤ x := (intK_num 2).add_one_le h.int (not_le.mp w)
        have v : x+1 ≤ 4 := h.succ
        karith [u, v]

theorem district_eq (hd : d ∈ slotZ.set) : roomCode (district d) = rem 4 d := by
  rw [district, ite_eq_left (slot_lt hd)]
  exact judged (rem_digit (intK_num _) (by norm_num) (Digit.of_mem slot_int hd).int)

theorem lifts_district : LiftsOn (fun d => roomCode (district d)) labelZ.set := by
  apply patch_slot.glue
  · exact ((lifts_rem (intK_num 4) (by norm_num)).mono
      fun _ h => (Digit.of_mem labels_int h.1).int).congr
        fun _ h => (district_eq (as_slot h.1 h.2)).symm
  · refine (LiftsOn.const (roomCode none)).congr fun _ h => ?_
    rw [district, ite_eq_right h.2]

theorem encode_slot (c) (hm : m ∈ (chanZ a₁).set) (hk : k ∈ pitchZ.set) :
    let d := slotNo m k c
    channel d = m ∧ node d = k ∧ district d = some c := by
  have hd := (slot_digit c hm hk).mem
  have e : raw (slotNo m k c) = channelNo m k := by
    rw [raw, ite_eq_left (slot_lt hd)]
    exact quot_join (channel_digit hm hk).int (code_digit c)
  simp only [channel, node, e]
  refine ⟨quot_join (chan_digit hm).int (pitch_digit hk),
    rem_join (chan_digit hm).int (pitch_digit hk), roomCode_injective ?_⟩
  rw [district_eq hd]
  exact rem_join (channel_digit hm hk).int (code_digit c)

theorem slot_of_district (hd : d ∈ labelZ.set) {c} (g : district d = some c) :
    d ∈ slotZ.set ∧ slotNo (channel d) (node d) c = d := by
  have v : d < slotCount := by
    by_contra s; simp [district, s] at g
  refine ⟨as_slot hd v, ?_⟩
  simp only [slotNo, channelNo, channel, node, quot_rem]
  rw [← g, district_eq (as_slot hd v), raw, ite_eq_left v, quot_rem]

theorem key_zero : key 0 = homePort := by
  have h := encode_slot .first (zero_chanZ (by price [])) zero_pitchZ
  rw [show slotNo 0 0 .first = 0 by simp [slotNo, channelNo, roomCode]] at h
  rw [key, ite_eq_left slot_pos, h.1, h.2.1, ordinary_zero]; rfl

theorem row_ge (hd : d ∈ rowZ.set) : ¬ slotCount+d < slotCount :=
  not_lt.mpr (le_add_of_nonneg_right (Digit.of_mem rows_int hd).nonneg)

theorem row_channel (hd : d ∈ rowZ.set) : channel (slotCount+d) ∈ lanes.set :=
  channel_row (row_inc hd) (row_ge hd)

theorem row_sum [IntegrationTheory] [GenericTheory] {f : K → K → K}
    (l : LiftsOn (fun p => f p.1 p.2) (lanes.set ×ˢ pitchZ.set)) :
    (∫ᶻ d, f (channel (slotCount+d)) (node (slotCount+d)) / pitchCount ∂rowZ)
      = ∫ᶻ m, integralZ pitchZ (f m) ∂lanes := by
  have cast : lanes = rangeZ (last (a₁/8)+1) := by simp [lanes, chanZ, rangeZ]
  unfold rowZ rows channelCount
  rw [digit_split pitchCount_int ((last_int _).add .one) pitchCount_pos, ← cast]
  · refine integralZ_congr fun m hm => ?_
    apply mul_left_cancel₀ pitchCount_pos.ne'
    rw [pitchGrid_mul, ← integralZ_const_mul]
    refine integralZ_congr fun k hk => ?_
    have d : pitchCount*m+k ∈ rowZ.set := (channel_digit hm hk).mem
    rw [mul_div_cancel₀ _ pitchCount_pos.ne']
    simp only [channel, node, raw, ite_eq_right (row_ge d)]
    rw [add_sub_cancel_left, quot_join (chan_digit hm).int (pitch_digit hk),
      rem_join (chan_digit hm).int (pitch_digit hk)]
  · zread [lifts_channel, lifts_node, l]
    · exact fun _ hd => row_inc hd
    · exact fun _ hd => row_inc hd
    · exact fun _ hd => ⟨row_channel hd, node_mem (row_inc hd)⟩
    · exact pitchCount_pos.ne'

/-! ## Fixed sectors and draft for the rest -/

variable [Loom]

def shortScale : K := mon (-0.96*Jj)
def rampScale (d : K) : K := if d < slotCount then leg else shortScale

theorem scale_pos : 0 < rampScale d := by
  unfold rampScale; split
  · exact leg_pos
  · exact mon_pos _

theorem lifts_scale : LiftsOn rampScale labelZ.set :=
  patch_slot.ite (.const _) (.const _)

def ramp (d n u : K) :=
  K.smoothTransition (min u (n-1-u) / rampScale d - 1)

theorem pass (hd : d ∈ labelZ.set) (n u) : Pass (key d) (ramp d n u) :=
  ⟨key_admits hd, road_mem ⟨K.smoothTransition.nonneg _, K.smoothTransition.le_one _⟩⟩

theorem lifts_ramp :
    LiftsOn (fun p => ramp p.1 p.2.1 p.2.2)
      (labelZ.set ×ˢ Set.univ ×ˢ Set.univ) := by
  unfold ramp; zread [lifts_scale]
  · zside
  · intros; exact scale_pos.ne'

variable [Palette] [Ice]

def tray (d n u : K) := lit (key d) (ramp d n u) 0
def fixedRate (d : K) (x : KS2) := ∫ᶻ u, tray d (10*leg) u x ∂runZ
def load (x : KS2) := ∫ᶻ d, fixedRate d x ∂slotZ
def endRate (d : K) := lit (key d) 1 0

/-- Layout plan on the fractional level. -/
structure Draft (len : K → K) : Prop where
  lifts : LiftsOn len rowZ.set
  lower : ∀ d ∈ rowZ.set, mon (-0.97*Jj) ≤ len d
  total : integralZ rowZ len = half-reserved
  due : ∃ b : K, ∀ x, Price (-Jj+c 65+Jj/200)
    (fold (fun z => load z + ∫ᶻ d, len d * endRate (slotCount+d) z ∂rowZ) x - b)

variable [IntegrationTheory] [GenericTheory]

omit [Loom] [Palette] [Ice] in
theorem evenSum {μ : MeasureZ K} [μ.Finite]
    {f : K → KS2 → K} {p q : ℝ} (w : Price p μ.mass)
    (l : LiftsOn (fun p => f p.1 p.2) (μ.set ×ˢ Set.univ))
    (g : ∀ t ∈ μ.set, EvenZ tier (f t) ∧ Price q (f t)) :
    let r x := ∫ᶻ t, f t x ∂μ
    EvenZ tier r ∧ Price (p+q) r := by
  refine ⟨⟨fun x => integralZ_congr fun _ h => (g _ h).1.even x,
    regularZ_integralZ_finite ?_ (fun _ h _ hy => (g _ hy).1.reg.hol _ h)⟩, fun x =>
    price_integralZ_finite w ?_ fun _ h => (g _ h).2 x⟩
  · unfold Function.uncurry; zread [l]; zside
  · zread [l]; zside

attribute [local zread] ZMerge.reads_sum

variable [Vapor] [IceLaw] [Through] [Book] [WGeo.Prime] [PaletteOK] [SingleTheory]

omit [IntegrationTheory] [GenericTheory] in
theorem tray_even (hd : d ∈ slotZ.set) (n u) :
    EvenZ tier (tray d n u) := by
  have g := pass (slot_inc hd) n u
  refine (g.good g.mass 0 ?_ (by price [])).first
  rw [key, ite_eq_left (slot_lt hd)]
  exact (slot_ell (channel_slot hd)).mono (by price [])

variable [FitTheory]

section
omit [IntegrationTheory] [GenericTheory]

theorem lifts_tray :
    LiftsOn (fun p => tray p.1 p.2.1 p.2.2.1 p.2.2.2)
      (labelZ.set ×ˢ Set.univ ×ˢ Set.univ ×ˢ Set.univ) := by
  apply lifts_lit (fun _ h => pass h.1 _ _)
  · zread [lifts_key]; zside
  · zread [lifts_ramp]; zside
  · exact .const _
  · zread

theorem lifts_end :
    LiftsOn (fun p => endRate p.1 p.2) (labelZ.set ×ˢ Set.univ) := by
  apply lifts_lit (fun _ h => ⟨key_admits h.1, road_one⟩) _ (.const _) (.const _)
  · zread
  · zread [lifts_key]; zside

theorem tray_price (hd : d ∈ labelZ.set) (n u) :
    Price (-(c 33 : ℝ)) (tray d n u) :=
  let g := pass hd n u
  g.price g.mass _

theorem end_price (hd : d ∈ labelZ.set) :
    Price (-(c 33 : ℝ)) (endRate d) :=
  let g : Pass _ 1 := ⟨key_admits hd, road_one⟩
  g.price g.mass _
end

theorem lifts_fixed :
    LiftsOn (fun p => fixedRate p.1 p.2) (labelZ.set ×ˢ Set.univ) := by
  unfold fixedRate; zread [lifts_tray]; zside

theorem loaded : EvenZ tier load ∧ Price (-Jj+c 65+100) load := by
  have wt : Price (-256) slotZ.mass := by
    rw [grid_mass_zero slot_int slot_pos.le]
    unfold slotCount
    zprice [channelCount_exact (e := a₁) (by price [])]
  have wr : Price (-Jj+c 65+c 62) runZ.mass := by
    rw [runZ_mass]; zprice [leg_exact]
  have g := evenSum wt (lifts_fixed.mono (fun _ h => ⟨slot_inc h.1, h.2⟩)) (fun d hd =>
    evenSum wr (by
      zread [lifts_tray]; zside [slot_inc hd]) (fun u _ =>
        ⟨tray_even hd (10*leg) u, tray_price (slot_inc hd) _ _⟩))
  exact ⟨g.1, g.2.mono (by price [])⟩

attribute [local zread] Reads.ks2_rotate Reads.ks3_inv Reads.ks3_az

theorem lifts_folded (x : KS2) :
    LiftsOn (fun p => folded p.1 p.2 x) (lanes.set ×ˢ pitchZ.set) := by
  have l : LiftsOn (fun p => lit (port false p.1 p.2.1) 1 0 p.2.2)
      (lanes.set ×ˢ pitchZ.set ×ˢ Set.univ) := by
    apply lifts_lit (fun _ h => entry h.1 h.2.1) _ (.const _) (.const _)
    · zread
    · zread [lifts_port false (a₁/8)]; zside
  unfold folded fold
  zread [l, lifts_spin]; zside

theorem draft [GridLaw] [FrostLaw] [Synthesis] : ∃ len, Draft len := by
  obtain ⟨u, h⟩ := award loaded.1 loaded.2
  let len d := u (channel (slotCount+d)) (node (slotCount+d)) / pitchCount
  have l : LiftsOn len rowZ.set := by
    unfold len; zread [h.lifts, lifts_channel, lifts_node]
    · exact fun _ hd => row_inc hd
    · exact fun _ hd => row_inc hd
    · exact fun _ hd => ⟨row_channel hd, node_mem (row_inc hd)⟩
    · exact pitchCount_pos.ne'
  refine ⟨len, l, fun d hd => ?_, (row_sum h.lifts).trans h.length, ?_⟩
  · unfold len
    zprice +sign [pitchCount_pos, pitchCount_exact,
      h.lower _ (row_channel hd) _ (node_mem (row_inc hd))]
  obtain ⟨b, v⟩ := h.burden
  refine ⟨b, fun x => ?_⟩

  let f d := len d • endRate (slotCount+d)
  change Price _ (fold (load + fun z => ∫ᶻ d, f d z ∂rowZ) x - b)
  have lf : LiftsOn (fun p => f p.1 p.2) (rowZ.set ×ˢ Set.univ) := by
    simp only [f, Pi.smul_apply, smul_eq_mul]
    zread [l, lifts_end]
    · zside
    · exact fun _ hd => ⟨row_inc hd.1, hd.2⟩
  rw [fold_add, Pi.add_apply, fold_integral lf]
  have eq : (∫ᶻ d, fold (f d) x ∂rowZ) =
      ∫ᶻ m, (∫ᶻ k, u m k * folded m k x ∂pitchZ) ∂lanes := by
    refine Eq.trans ?_ (row_sum (f := fun m k => u m k * folded m k x)
      (h.lifts.mul (lifts_folded x)))
    refine integralZ_congr fun d hd => ?_
    unfold f endRate
    rw [fold_smul, Pi.smul_apply, smul_eq_mul, key, ite_eq_right (row_ge hd)]
    exact div_mul_eq_mul_div ..
  rw [eq]; exact v x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Motif.Workshop
