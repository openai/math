module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKPolar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineFitTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackAPITubeAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIInstall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIMoment
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineDegreePair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCoreAnalysis
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.SiteBridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Proofs: fitting, actions and pairing

We combine the packet results into the subspace statements of
`FitTheory`. We then prove `Degree.PairTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
namespace FitKit
open ZoomCalc Pack

variable [Request] [Design] [Block]

/-! ## Geometry of matched canopies

Keep five powers of relative precision through the formulas for
ordinary and extended rows. -/

structure Duo (a : ℝ) (x x' : K) : Prop where
  first : Price a x
  gap : Price (a+5) (x - x')

namespace Duo

variable {a b : ℝ} {x y x' y' : K}

theorem high (h : Duo a x x') : High a (x-x') := h.gap.high (by price [])

theorem second (h : Duo a x x') : Price a x' := by
  simpa only [sub_sub_cancel] using h.first.sub h.high.price

theorem zero : Duo a 0 0 := ⟨.zero, by rw [sub_self]; exact .zero⟩

theorem neg (h : Duo a x x') : Duo a (-x) (-x') :=
  ⟨h.first.neg, by rw [neg_sub_neg]; exact h.gap.sub_symm⟩

theorem add (h : Duo a x x') (k : Duo a y y') : Duo a (x+y) (x'+y') :=
  ⟨h.first.add k.first, by rw [add_sub_add_comm]; exact h.gap.add k.gap⟩

theorem sum {ι : Type} [Fintype ι] {x x' : ι → K} (h : ∀ i, Duo a (x i) (x' i)) :
    Duo a (∑ i, x i) (∑ i, x' i) :=
  ⟨Price.sum (fun i _ => (h i).first),
    by rw [← Finset.sum_sub_distrib]; exact Price.sum fun i _ => (h i).gap⟩

theorem mul (h : Duo a x x') (k : Duo b y y') : Duo (a+b) (x*y) (x'*y') := by
  refine ⟨h.first.mul k.first, ?_⟩
  rw [show x*y-x'*y' = x*(y-y') + (x-x')*y' by ring]
  exact ((h.first.mul k.gap).mono (by price [])).add
    ((h.gap.mul k.second).mono (by price []))

theorem sq (h : Duo 0 x x') : Duo 0 (x^2) (x'^2) := by
  simpa only [zero_add, pow_two] using h.mul h

theorem div (h : Duo a x x') (k : Duo a y y') (low : Low a y) :
    Duo 0 (x/y) (x'/y') := by
  have hx : Price 0 (x/y) := by simpa only [sub_self] using h.first.div low
  have low' : Low a y' := by simpa only [sub_sub_cancel] using low.sub k.high
  refine ⟨hx, ?_⟩
  have e : x/y - x'/y' = ((x-x') - x/y*(y-y')) / y' := by
    field_simp [low.ne_zero, low'.ne_zero]
    ring
  rw [e]
  exact ((h.gap.sub ((hx.mul k.gap).mono (by price []))).div low').mono (by price [])

end Duo

variable [Loom]

section Match

variable {C D : Canopy} {primary ext : Bool} {p : ℝ} {w : Word} (h : C.Matched D)
include h

theorem match_fits (hb : C.Basic primary) (ht : Tier p) (hf : C.Fits p) : D.Fits p := by
  have active {i} (hi : D.flag i ≠ 0) : C.flag i ≠ 0 := h.flag.symm ▸ hi
  constructor
  · intro i hi
    have hg : Price 10 (C.f i 0 - D.f i 0) := h.freq _ (active hi) 0
    simpa only [sub_sub_cancel] using (hf.upper (active hi)).sub (hg.mono (by price [ht.1]))
  · intro i hi
    have hg : Price 10 (C.f i 0 - D.f i 0) := h.freq _ (active hi) 0
    zprice [hg, hf.lower (active hi), hb.f_pos (active hi) 0]

theorem match_uses {i} (hi : C.Uses w i) : D.Uses w i := by
  rwa [Canopy.Uses, ← h.flag]

theorem match_energy {a} (hb : C.Basic primary) (hw : C.Shot w)
    (hs : Price a (C.span w)) (ha : a ≤ -1.5) (φ : K) :
    Duo a (C.F w φ) (D.F w φ) ∧ Duo a (C.G w φ) (D.G w φ) := by
  have piece (i) : Duo a (w i * C.f i φ) (w i * D.f i φ) := by
    by_cases hn : w i = 0
    · rw [hn, zero_mul, zero_mul]; exact .zero
    have hi := (hw.uses hn).2.1
    refine ⟨?_, ?_⟩
    · have z := hs.of_abs_le ((C.piece_le_span w i).trans (le_abs_self _))
      simpa only [add_zero, mul_assoc, mul_div_cancel₀ _ (hb.f_pos hi 0).ne']
        using z.mul (hb.f_ratio hi φ).price
    · rw [← mul_sub]
      have hg : Price 10 (C.f i φ - D.f i φ) := h.freq _ hi φ
      exact ((hw.1.price i).mul hg).mono (by price [ha])
  refine ⟨Duo.sum piece, Duo.sum fun i => ?_⟩
  by_cases hn : w i = 0
  · simp only [hn, zero_mul]; exact .zero
  have hi := (hw.uses hn).2.1
  have himp : Duo 0 (C.impact i) (D.impact i) := by
    have r : Duo 0 (C.b i) (D.b i) :=
      ⟨(hb.b_price hi).price, (h.radius _ hi).mono (by price [])⟩
    rw [Canopy.impact, Canopy.impact, h.flag]
    split
    · rw [mul_neg_one, mul_neg_one]
      exact r.neg
    · rwa [mul_one, mul_one]
  rw [mul_right_comm (w i) (C.impact i), mul_right_comm (w i) (D.impact i)]
  simpa only [add_zero] using (piece i).mul himp

theorem match_positive (hc : C.Ready ext p) (hw : C.Positive w) : D.Positive w := by
  refine ⟨⟨hw.1.1, hw.1.2.imp (fun _ => match_uses h)⟩, ?_⟩
  obtain ⟨b, hb, _⟩ := hc.base
  obtain ⟨a, hs⟩ := exists_exact (hb.span_pos hw.1).ne'
  have hd := (match_energy h hb hw.1 hs.price
    (hs.price.le (hb.lower_span hc.fits hw.1)) 0).1
  zprice +sign [hd.gap, hb.exact_F hw.1 hs 0, hw.2]

theorem match_rows (hc : C.Ready ext p) (hd : D.Ready ext p) (hw : C.Positive w) (b) :
    RowNear p (C.row b w) (D.row b w) := by
  obtain ⟨_, bc, _⟩ := hc.base
  obtain ⟨_, bd, _⟩ := hd.base
  obtain ⟨a, hs⟩ := exists_exact (bc.span_pos hw.1).ne'
  obtain ⟨i, hi⟩ := hw.1.2
  have energy := match_energy h bc hw.1 hs.price (hs.price.le (bc.lower_span hc.fits hw.1))
  have le : -p ≤ a+5 := by price [(hc.fits.upper_span hw.1).le hs.low, hc.tier.2]
  have idi := match_uses h hi
  have t : Duo 0 (C.time w) (D.time w) :=
    ⟨bc.price_time hw.1, by
      rw [bc.time hi, bd.time idi]
      exact (h.time _ hi.2.1).mono (by price [])⟩
  have rad := bc.exact_rad hw.1
  have r : Duo 0 (C.rad w) (D.rad w) :=
    ⟨rad.price, by
      rw [bc.rad hi, bd.rad idi]
      exact (h.radius _ hi.2.1).mono (by price [])⟩
  have ratio : Duo 0 (C.extRatio w) (D.extRatio w) := by
    have impact := (energy 0).2.div (energy 0).1 (bc.exact_F hw.1 hs 0).low
    refine (t.sq.add impact.sq).div (t.sq.add r.sq) ?_
    have r2 : Low 0 (C.rad w ^ 2) := by simpa only [mul_zero] using rad.low.pow 2
    apply r2.of_abs_le
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans (le_abs_self _)
  have time : Duo 0 (C.row b w).τ (D.row b w).τ := by
    cases b
    · exact t
    · exact t.div ratio (bc.exact_ratio hw.1).low
  have freq (φ) : Duo a ((C.row b w).F φ) ((D.row b w).F φ) := by
    cases b
    · exact (energy φ).1
    · have hm := (energy φ).1.mul ratio
      rw [add_zero] at hm
      exact hm
  exact ⟨h.frame.mono (by price [hc.tier.2]),
    ((freq 0).first.mul time.gap).mono (by price [le]),
    fun φ => (freq φ).gap.mono le, fun φ => (energy φ).2.gap.mono le⟩

end Match

/-! ## The plain ambient space -/

theorem algebra : Sheaf.AlgebraLaws Sheaf.Plain where
  zero := ⟨LiftsOn.const _, fun h => (h rfl).elim, fun _ => .zero⟩
  add {x y} hx hy :=
    ⟨hx.lifts.add hy.lifts, fun {w} h => by
      by_cases hz : x w = 0
      · exact hy.short (by simpa only [Pi.add_apply, hz, zero_add] using h)
      · exact hx.short hz, fun w => (hx.band w).add (hy.band w)⟩
  scaleC {_} hx {_} ha :=
    ⟨LiftsOn.smul (ha.comp (.fst .id) (fun _ ht => ht)) hx.lifts,
      fun h => hx.short (fun e => h (by rw [e, smul_zero])),
      fun w => (hx.band w).smul _⟩

theorem bounded [IntegrationTheory] [GenericTheory] {x : Bank} (hx : Bank.Plain x) :
    ∃ a, Price a x := by
  -- Uniform price over the whole bank follows by compactness,
  -- since both word and profile supports lie in fixed boxes.
  let μ := boxZ (fun _ => -mon (-11) : Sp) (fun _ => mon (-11))
  have c := Site.compact.prod (readZ.compact_set.prod μ.compact_set)
  obtain ⟨a, ha⟩ := c.exists_price_image (hx.lifts.mono fun _ ht => int_readZ ht.2.1)
  refine ⟨a, fun i w z => ?_⟩
  by_cases hn : x i w z = 0
  · rw [hn]; exact .zero
  have hw := (hx.site i).short (fun e => hn (congrFun e z))
  refine ha (i, w, z) ⟨Set.mem_univ _, hw.mem_readZ, ?_⟩
  have pz := ((hx.site i).band w).band.support z hn
  exact fun j => Set.mem_uIcc.mpr <| Or.inl <|
    abs_le.mp ((pz j.1).high (by norm_num)).abs_lt_mon.le

theorem sheaf_solid [IntegrationTheory] [GenericTheory] [ArcTheory] : Solid Sheaf.Plain where
  zero := algebra.zero
  add := algebra.add
  smul := algebra.smul
  priced {x} hx :=
    let ⟨_, p⟩ := bounded (x := fun _ => x) ⟨hx.lifts.comp (.snd .id) (fun _ h => h), fun _ => hx⟩
    ⟨_, p 0⟩
  closed _ h :=
    ⟨LiftsOn.limit fun a =>
        let ⟨_, hy, hp⟩ := h a
        ⟨_, hy.lifts, fun _ _ => hp.sub_symm _ _⟩,
      fun {w} hn => by
        by_contra hw
        exact hn (eq_of_price fun a =>
          let ⟨y, hy, hp⟩ := h a
          have e : y w = 0 := by_contra fun g => hw (hy.short g)
          e ▸ hp w),
      fun _ => closed_radBand fun a => let ⟨_, hy, hp⟩ := h a; ⟨_, hy.band _, hp _⟩⟩

theorem bank_solid [IntegrationTheory] [GenericTheory] [ArcTheory] : Solid Bank.Plain where
  zero := ⟨LiftsOn.const _, fun _ => algebra.zero⟩
  add hx hy := ⟨hx.lifts.add hy.lifts, fun i => algebra.add (hx.site i) (hy.site i)⟩
  smul hx c := ⟨LiftsOn.smul (.const c) hx.lifts, fun i => algebra.smul (hx.site i) _⟩
  priced := bounded
  closed _ h :=
    ⟨LiftsOn.limit fun a =>
        let ⟨_, hy, hp⟩ := h a
        ⟨_, hy.lifts, fun _ _ => hp.sub_symm _ _ _⟩,
      fun _ => sheaf_solid.closed fun a => let ⟨_, hy, hp⟩ := h a; ⟨_, hy.site _, hp _⟩⟩

theorem single {C : Canopy} {p : ℝ} {w x} :
    C.Tube false p w x ↔ Tube p (C.row false w) x :=
  ⟨by rintro ⟨_, _, hx, hy, rfl⟩; exact hx.add hy,
    fun h => ⟨_, _, h, .zero, (add_zero _).symm⟩⟩

theorem core [IntegrationTheory] [GenericTheory] [ArcTheory] [TubeTheory] : Core where
  Canopy_Tube_zero := BlendTube.zero
  Canopy_Tube_add := BlendTube.add
  Canopy_Tube_smulC := BlendTube.smul
  Canopy_Tube_mono h := BlendTube.mono h
  Canopy_Tube_extend {C e p w x} h {e'} he := by
    cases e
    · exact ⟨_, _, single.mp h, .zero, (add_zero _).symm⟩
    · have : e' = true := le_antisymm le_top he
      rwa [this]
  Canopy_tube_single := single
  Canopy_Matched_fits := match_fits
  Canopy_Matched_positive := match_positive
  Canopy_Matched_rows := match_rows
  Canopy_Tube_transport {C D e p w x} hx hc hd hw hm := by
    have a := hc.rowPair hw
    have b := hd.rowPair (match_positive hm hc hw)
    have n := match_rows hm hc hd hw
    obtain ⟨_, _, h₁, h₂, rfl⟩ := hx
    refine ⟨_, _, ?_, ?_, rfl⟩
    · rwa [← tube_eq_of_near a.fst b.fst (n false)]
    · rwa [← tube_eq_of_near a.snd b.snd (n e)]
  Canopy_Tube_band hx hc hw := BlendTube.rad hx (hc.rowPair hw)
  band_zero := .zero
  Sheaf_plainAlgebra := algebra
  Sheaf_solid_plain := sheaf_solid
  Bank_solid_plain := bank_solid
  Canopy_Ready_solid hc hw :=
    let pair := hc.rowPair hw
    { zero := BlendTube.zero
      add := BlendTube.add
      smul := BlendTube.smulK
      priced := fun hx => (BlendTube.rad hx pair).band.exists_price
      closed := closed_blendTube pair }

/-! ## Passing packet symmetries and generators to sheaves

Handle all subspace rules at once. Each action comes as a linear
packet action times a label multiplier. In particular on the divided
spaces it respects uncharged truncation: we can apply the Tight argument
also on a canopy with satellite dropped.
-/

namespace Sh
open Sheaf

def send (M : Rad → Rad) (c : Word → KC) (x : Sheaf) : Sheaf :=
  fun w => c w • M (x w)

structure Action (M : Rad → Rad) (c : Word → KC) : Prop where
  lin : CLinOn SoftZ M
  flip {v} : SoftZ v → rflip (M v) = M (rflip v)
  rad {v} : RadBand 10 v → RadBand 10 (M v)
  lifts {x} : Plain x → Sheaf.Lifts (send M c x)

theorem soft {x} (hx : Plain x) (w) : SoftZ (x w) := ⟨_, (hx.band w).band⟩

section
variable {M : Rad → Rad} {c : Word → KC} {x : Sheaf} (h : Action M c)
include h

theorem Action.linear : LinearPackets Plain (send M c) where
  zero := by
    funext w
    change c w • M 0 = 0
    rw [h.lin.zero, smul_zero]
  add hx hy := by
    funext w
    rw [send, Pi.add_apply, h.lin.add (soft hx w) (soft hy w), smul_add]
    rfl
  smulC hx a := by
    funext w
    rw [send, Pi.smul_apply, h.lin.smul (soft hx w), smul_comm]
    rfl

theorem Action.src {w} (hw : send M c x w ≠ 0) : x w ≠ 0 :=
  fun e => hw (by rw [send, e, h.lin.zero, smul_zero])

theorem Action.plain (hx : Plain x) : Plain (send M c x) :=
  ⟨h.lifts hx, fun hw => hx.short (h.src hw), fun w => (h.rad (hx.band w)).smul _⟩

theorem Action.unsat : (send M c x).unsat = send M c x.unsat := by
  funext w
  rw [Sheaf.unsat, send, send, Sheaf.unsat]
  split
  · rfl
  · rw [h.lin.zero, smul_zero]

end

def frame (C : Canopy) (s : KS3) : Canopy := { C with frm := s }

-- Sufficient single-tube rule (ordinary or extended row allowed).

def Route (M : Rad → Rad) (C : Canopy) (s : KS3) : Prop :=
  ∀ {p b w}, Tier p → C.Positive w → RowGood p (C.row b w) →
    ∀ {v}, Tube p (C.row b w) v → Tube p ((frame C s).row b w) (M v)

variable {C : Canopy} {s : KS3} {e : Bool} {p : ℝ} {x : Sheaf}

section
variable [Core] [TubeTheory] {M : Rad → Rad} {c : Word → KC}
variable (h : Action M c)
include h

theorem Action.tight (hx : Tight C e p x) (hc : C.Ready e p) (hs : Route M C s) :
    Tight (frame C s) e p (send M c x) where
  shot hw := hx.shot (h.src hw)
  odd hw := hx.odd (h.src hw)
  flip w := congrArg (c w • ·)
    ((h.flip (soft (hx.plain hc) w)).trans (congrArg M (hx.flip w)))
  lifts := h.lifts (hx.plain hc)
  tube w := by
    by_cases hz : send M c x w = 0
    · rw [hz]; exact .zero
    have hw := hx.shot (h.src hz)
    have rows := hc.rowPair hw
    obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := hx.tube w
    apply Canopy.Tube.smulC
    refine ⟨_, _, hs hc.tier hw rows.fst h₁, hs hc.tier hw rows.snd h₂, ?_⟩
    rw [hv]
    exact h.lin.add ⟨_, (h₁.rad rows.fst).band⟩ ⟨_, (h₂.rad rows.snd).band⟩

theorem Action.fits (hx : Fits C e p x) (hc : C.Buffered e p)
    (hs : Route M C s) (hd : Route M C.drop s) :
    Fits (frame C s) e p (send M c x) := by
  have hc' : (frame C s).Buffered e p :=
    let ⟨_, hb, he⟩ := hc.base
    ⟨hc.tier, ⟨_, { hb with }, he⟩, { hc.full with }, { hc.low with }⟩
  rw [fits_iff hc', h.unsat]
  refine ⟨h.tight hx.unsat hc.drop hd, ?_⟩
  intro q hq ht hf
  have : C.Fits q := { hf with }
  exact h.tight ((hx.mono hq).tight this) (hc.wide ht this) hs

end

/-! ### The route checks -/

theorem time_route [InstallTheory] {u} : Route (rEnergy u) C C.frm :=
  fun _ _ hg _ hv => energy_laws.tube hg hv _

theorem turn_route [MomentTheory] {a} : Route (rang a) C C.frm :=
  fun _ _ hg _ hv => ang_laws.tube hg hv _

variable {r : KS3}

theorem spin_route [TubeTheory] : Route (rspin r) C (r * C.frm) :=
  fun _ _ hg _ hv => hv.rspin hg r

-- Axisymmetry of constant-frequency canopy.

theorem coax_row (h : C.Axle r) {w} (hw : C.Positive w) (b) :
    ∃ θ, (C.row b w).rotate r = (C.row b w).reframe θ := by
  obtain ⟨θ, hθ⟩ := h.coax
  have freq (i) (hi : w i ≠ 0) (φ : K) : C.f i φ = C.f i (φ+θ) := by
    have hh := h.const i (hw.1.uses hi).2.1
    exact (hh _).trans (hh _).symm
  refine ⟨θ, ?_⟩
  rw [RayRow.rotate, RayRow.reframe, Canopy.row]
  dsimp only
  rw [hθ]
  apply congrArg₂
  · funext φ
    have e : C.F w φ = C.F w (φ + θ) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : w i = 0
      · rw [hi, zero_mul, zero_mul]
      · rw [freq i hi φ]
    split
    · exact congrArg (· * _) e
    · exact e
  · funext φ
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : w i = 0
    · simp only [hi, zero_mul]
    · rw [freq i hi φ]

theorem coax_route [TubeTheory] (h : C.Axle r) : Route (rspin r) C C.frm := by
  intro p b w _ hw hg v hv
  obtain ⟨θ, hθ⟩ := coax_row h hw b
  have g := hv.rspin hg r
  rw [hθ, tube_reframe hg] at g
  exact g

theorem coax_drop (h : C.Axle r) : C.drop.Axle r :=
  ⟨h.coax, fun i hi => h.const i (Canopy.active_drop hi)⟩

omit [Loom] in
private theorem quat_sub (a b c : Fin 4 → K) :
    kmulQ (a-b) c = kmulQ a c - kmulQ b c := by
  have cross (a b c : Fin 3 → K) : cross3 (a-b) c = cross3 a c - cross3 b c := by
    apply ext3 <;> simp only [cross3, arr3_0, arr3_1, arr3_2, Pi.sub_apply] <;> ring
  have hi : imQ (a-b) = imQ a - imQ b := ext3 rfl rfl rfl
  rw [kmulQ, kmulQ, kmulQ, hi, show reQ (a-b) = reQ a - reQ b from rfl,
    sub_smul, smul_sub, sub_add_sub_comm, cross, sub_add_sub_comm, sub_mul, sub_dotProduct,
    sub_sub_sub_comm]
  funext j; fin_cases j <;> rfl

theorem near_route [TubeTheory] (h : Price 10 (r.1 - (1 : KS3).1)) :
    Route (rspin r) C C.frm := by
  intro p b w ht _ hg v hv
  suffices ∀ s : KS3, Price p (s.1 - (r * s).1) from hv.rspin_same hg (this _)
  intro s
  nth_rw 1 [← one_mul s]
  have iso (a) : krad (kmulQ a s.1) = krad a := by
    rw [← sq_eq_sq₀ (krad_nonneg _) (krad_nonneg _), krad_sq, krad_sq,
      dot_kmulQ, s.2, mul_one]
  rw [KS3.val_mul, KS3.val_mul, ← quat_sub, ← price_krad_iff, iso]
  exact price_krad_iff.mpr (h.sub_symm.mono (ht.2.trans (by norm_num)))

/-! ### Joint lifting -/

def tone (φ w : Word) := KC.I * ((φ ⬝ᵥ w : K) : KC)

section
variable {X R : Type} [Reps X R] {x : X → Sheaf} {U : Set X}

theorem dot_lift {φ w : X → Word} (hφ : LiftsOn φ U) (hw : LiftsOn w U) :
    LiftsOn (fun t => φ t ⬝ᵥ w t) U :=
  LiftsOn.sum (f := fun i t => φ t i * w t i) (fun i _ => (hφ.apply i).mul (hw.apply i))

theorem tone_lift {φ w : X → Word} (hφ : LiftsOn φ U) (hw : LiftsOn w U) :
    LiftsOn (fun t => tone (φ t) (w t)) U :=
  LiftsOn.mul (.const _) (dot_lift hφ hw).ofK

private abbrev base (U : Set X) : Set (X × Word) := {p | p.1 ∈ U ∧ IntWord p.2}

private theorem pull {Y S : Type} [Reps Y S] {f : X → Y} (h : LiftsOn f U) :
    LiftsOn (fun t => f t.1) (base U) :=
  h.comp (.fst .id) (fun _ h => h.1)

private theorem repack {F : X × Word → Rad} {c : X × Word → KC}
    (h : LiftPacket F (base U)) (hc : LiftsOn c (base U)) :
    Joint (fun t w => c (t, w) • F (t, w)) U := by
  have g : LiftPacket (fun i => c i • F i) (base U) :=
    LiftsOn.smul (hc.comp (.fst .id) (fun _ h => h)) h
  exact g.comp (.pair (.pair (.fst .id) (.fst (.snd .id))) (.snd (.snd .id))) (fun _ h => h)

theorem joint_act (hx : Joint x U)
    {r : X → KS3} {φ : X → Word} (hr : LiftsOn r U) (hφ : LiftsOn φ U) :
    Joint (fun t => act (r t) (φ t) (x t)) U :=
  repack (lifts_rspin (pull hr) hx.uncurryJ) (dot_lift (pull hφ) (.snd .id)).phase

theorem joint_actions [InstallTheory] [MomentTheory] (hx : Joint x U)
    (hp : ∀ t ∈ U, Plain (x t)) : ActionJoint x U :=
  have bands : ∀ t ∈ base U, Band 10 (Function.uncurry x t) :=
    fun _ ht => ((hp _ ht.1).band _).band
  ⟨fun hu => repack (energy_laws.lifts bands (pull hu) hx.uncurryJ) (.const _),
    fun ha => repack (ang_laws.lifts bands (pull ha) hx.uncurryJ) (.const _),
    fun hf => repack hx.uncurryJ (tone_lift (pull hf) (.snd .id))⟩

end

private theorem singleton_joint (hx : Plain x) :
    Joint (fun _ : K => x) Set.univ := hx.lifts.joint

section
variable [InstallTheory] [MomentTheory]

private theorem singleton_actions (hx : Plain x) :
    ActionJoint (fun _ : K => x) Set.univ :=
  joint_actions (singleton_joint hx) (fun _ _ => hx)

theorem time (u) : Action (rEnergy u) (fun _ => KC.I) where
  lin := energy_laws.lin _
  flip hv := (energy_laws.rflip hv u).symm
  rad hv := energy_laws.rad hv u
  lifts hx := ((singleton_actions hx).time (.const u)).liftsVal (Set.mem_univ 0)

theorem turn (a) : Action (rang a) (fun _ => -KC.I) where
  lin := ang_laws.lin _
  flip hv := (ang_laws.rflip hv a).symm
  rad hv := ang_laws.rad hv a
  lifts hx := ((singleton_actions hx).spin (.const a)).liftsVal (Set.mem_univ 0)

end

theorem spin [TubeTheory] (r : KS3) (φ : Word) :
    Action (rspin r) (fun w => KC.phase (φ ⬝ᵥ w)) where
  lin := ⟨rfl, fun _ _ _ _ => rfl⟩
  flip _ := rflip_rspin r _
  rad hv := (rspin_laws r).rad (by norm_num) hv
  lifts hx := (joint_act (singleton_joint hx) (.const r) (.const φ)).liftsVal (Set.mem_univ 0)

theorem freq {P} (h : AlgebraLaws P) (hx : P x) (φ) : P (rPhase φ x) :=
  h.scaleC hx (tone_lift (.const φ) .id)

theorem plain_act [TubeTheory] (hx : Plain x) (r φ) : Plain (act r φ x) :=
  (spin r φ).plain hx

/-! ### Prices -/

theorem dot_price {φ w : Word} (hφ : Price p φ) (hw : Short w) :
    Price p (φ ⬝ᵥ w) :=
  Price.sum fun i _ => ((hφ i).mul (hw.price i)).mono (by price [])

theorem price_act (hx : Price p x) (r φ) : Price p (act r φ x) := by
  intro w
  have y : Price p (rspin r (x w)) := fun _ => hx w _
  exact ((Price.phase (φ ⬝ᵥ w)).smul y).mono (by price [])

omit [Loom] in
theorem exp_near [KPolarAPI] (hp : 0 ≤ p) {z : Fin 3 → K} (hz : High p z) :
    High p ((KS3.exp z).1 - (1 : KS3).1) := by
  rw [← KS3.exp_zero]
  change KS3.exp z ∈ kBall p (KS3.exp 0)
  refine (KS3.tightZ_exp 0).mapsTo hp 0 ?_ ?_
  · change Price 0 ((0 : Fin 3 → K) - 0); rw [sub_self]; exact .zero
  · change High p (z - 0)
    rwa [sub_zero]

omit [Loom] in
theorem half {t : K} (ht : Price p t) : Price p (t/2) := by zprice [ht]

theorem prices [KPolarAPI] [TubeTheory] [MomentTheory] [InstallTheory]
    (hx : Plain x) (hp : Price p x) : ActionPrice p x where
  time hu w :=
    (Price.I.smul (energy_laws.price (hx.band w).band hu (hp w))).mono (by price [])
  timeDiff hu w := by
    have b := (hx.band w).band
    have d := (energy_laws.price_error b hu (hp w)).sub_trans
      (energy_laws.price_error b .zero (hp w)).sub_symm
    rw [Pi.sub_apply, rTime, rTime, ← smul_sub]
    exact (Price.I.smul d).mono (by price [])
  spin ha w :=
    (Price.I.neg.smul (ang_laws.price (hx.band w).band ha (hp w))).mono (by price [])
  freq hf w := by
    by_cases hz : x w = 0
    · rw [rPhase, hz, smul_zero]; exact .zero
    have pφ := (dot_price hf (hx.short hz)).ofK
    exact ((Price.I.mul pφ).smul (hp w)).mono (by price [])
  az {q θ} hq hθ w := by
    have close : High (q-1) ((KS3.az θ).1 - (1 : KS3).1) := by
      rw [← KS3.exp_az]
      have pa : Price 0 (arr3 (0:K) 0 1) := by
        intro i
        fin_cases i
        · exact .zero
        · exact .zero
        · exact .one
      exact exp_near (by price [hq]) (((half hθ).smul pa).high (by price []))
    have d := price_sub_rspin (hx.band w).band (hp w) close.price
    rw [rspin_one] at d
    rw [Pi.sub_apply, act, zero_dotProduct, KC.phase_zero, one_smul]
    exact d.mono (by price [])

/-! ### Arc laws -/

omit [Loom] in
theorem arc_weight {x : K → Rad} {a : K → KC} (ha : Arc a) (hx : Arc x) :
    Arc (fun t => a t • x t) := fun z => ha.smul' (hx z)

theorem arc_act {x : K → Sheaf} (hx : Arc x) (r φ) :
    Arc (fun t => act r φ (x t)) := by
  intro w
  have hy : Arc (fun t => rspin r (x t w)) := fun z => hx w _
  exact arc_weight (.const (KC.phase (φ ⬝ᵥ w))) hy

theorem dot_arc {φ : K → Word} (hφ : Arc φ) (w : Word) :
    Arc (fun t => φ t ⬝ᵥ w) :=
  Arc.sum (f := fun t i => φ t i * w i) fun i _ => (hφ i).mul (.const _)

theorem arcs [TubeTheory] [MomentTheory] [InstallTheory] [ElemTheory]
    {x : K → Sheaf} (hx : Arc x) (hp : ∀ t ∈ delta, Plain (x t)) :
    ActionArc x := by
  have bands (w t) (ht : t ∈ delta) : Band 10 (x t w) := ((hp t ht).band w).band
  refine ⟨fun hu w => arc_weight (.const _) (energy_laws.arc (bands w) hu (hx w)),
    fun ha w => arc_weight (.const _) (ang_laws.arc (bands w) ha (hx w)),
    fun hf w => arc_weight ((Arc.const KC.I).mul (dot_arc hf w).ofK) (hx w),
    ?_⟩
  intro r φ ar aφ dr dφ w
  by_cases hw : Short w
  · have hy := arc_rspin (r := r) (bands w) (fun t ht => (dr t ht).mono (by price [])) ar (hx w)
    refine arc_weight ((dot_arc aφ w).phase ?_) hy
    intro t ht
    rw [← sub_dotProduct]
    exact dot_price (dφ t ht).price hw
  · refine (Arc.const 0).congr ?_
    intro t ht
    have hz : x t w = 0 := by_contra fun h => hw ((hp t ht).short h)
    beta_reduce
    rw [act, hz]
    exact (smul_zero _).symm

/-! ### Rotation generators

For a uniform derivative over an entire sheaf or bank, we first
produce some derivative using local analyticity in the plain space.
Once existence is known we can identify it on each packet separately.
-/

section
omit [Loom]
variable [ArcTheory] [KPolarAPI]
variable {E : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Gauze E]
variable {F : Type} [AddCommGroup F] [Module K F] [Prices F] [PriceSMul K F] [Arcs F]

theorem motion_diff {P} (sol : Solid P) {f : KS3 → F → E} (hf : ∀ r z, P (f r z))
    (arc : ∀ {r : K → KS3} {z}, Arc (fun t => (r t).1) → Arc z →
      (∀ t ∈ delta, High 100 ((r t).1 - (r 0).1)) →
      (∀ t ∈ delta, High 0 (z t - z 0)) →
      Arc (fun t => f (r t) (z t)))
    (a : Fin 3 → K) (φ : F) (hp : ∃ p, Price p φ)
    (hφ : ∀ {g : K → K}, Arc g → Arc (fun t => g t • φ)) :
    ∃ y, HasDifZ (fun t : K => f (KS3.exp ((t/2) • a)) (t • φ)) 0 1 y := by
  obtain ⟨p, hp⟩ := hp
  obtain ⟨q, hq⟩ := exists_price a
  let b := max (101 - q) (1 - p)
  let d := mon b
  let g (t : K) := 0 + t • d
  let v (t) := (g t/2) • a
  have g0 : g 0 = 0 := by simp [g]
  have v0 : v 0 = 0 := by simp [v, g0]
  have pg (t) (ht : t ∈ delta) : Price b (g t) :=
    Price.zero.add (((mem_delta.mp ht).price.smul (.mon b)).mono (by price []))
  have hv (t) (ht : t ∈ delta) : High 100 (v t) :=
    ((half (pg t ht)).smul hq).high (by price [show 101 - q ≤ b from le_max_left ..])
  have ag : Arc g := (Arc.const 0).add (Arc.id.smul (.const d))
  have av : Arc v := by
    simp only [v, div_eq_mul_inv]
    exact (ag.mul (.const _)).smul (.const a)
  have hr : Arc (fun t => KS3.exp (v t)) := Arc.ks3_exp av (fun t ht => by
    rw [v0, sub_zero]
    exact (hv t ht).price.mono (by price []))
  let u (t : K) := f (KS3.exp ((t/2) • a)) (t • φ)
  have au : Arc (fun t => u (0 + t • d)) := by
    refine arc (z := fun t => g t • φ) (r := fun t => KS3.exp (v t)) hr (hφ ag) ?_ ?_
    · intro t ht
      rw [v0, KS3.exp_zero]
      exact exp_near (by price []) (hv t ht)
    · intro t ht
      rw [g0, zero_smul, sub_zero]
      exact ((pg t ht).smul hp).high (by price [show 1 - p ≤ b from le_max_right ..])
  have hd := sol.hasDifZ au (fun _ _ => hf _ _) zero_mem_delta
  have hd := ((hasDifZ_line_iff (f := u)).mp hd).dir_smul d⁻¹
  rw [smul_eq_mul, inv_mul_cancel₀ (mon_pos _).ne'] at hd
  exact ⟨_, hd⟩

end

variable [TubeTheory] [MomentTheory] [InstallTheory] [ElemTheory] [ArcTheory] [KPolarAPI] [Core]

theorem diff (hx : Plain x) (a : Fin 3 → K) (φ : Word) :
    HasDifZ (fun t : K => act (KS3.exp ((t/2) • a)) (t • φ) x) 0 1
      (rTurn a x + rPhase φ x) := by
  obtain ⟨y, hy⟩ := motion_diff solid_plain (plain_act hx)
    (arcs (.const x) (fun _ _ => hx)).motion a φ (exists_price φ)
    (fun hg => hg.smul (.const φ))
  suffices y = rTurn a x + rPhase φ x from this ▸ hy
  funext w z
  have dφ : HasDifZ (fun t : K => (t • φ) ⬝ᵥ w) 0 1 (φ ⬝ᵥ w) := by
    simp only [smul_dotProduct, smul_eq_mul]
    simpa only [one_mul, zero_mul, add_zero] using
      (HasDifZ.id (x := (0 : K)) (v := 1)).mul (.const (φ ⬝ᵥ w))
  have d := dφ.phase.smul' ((hasDifZ_rspin (soft hx w) a).apply z)
  simp only [zero_smul, zero_dotProduct, KC.phase_zero, one_mul, zero_div, KS3.exp_zero,
    rspin_one, one_smul] at d
  exact (((hy.apply w).apply z).difZ.symm.trans d.difZ).trans (add_comm _ _)

theorem rotation (hx : Plain x) : RotationLaws x where
  time r φ u := by
    funext w
    have s := (rspin_laws r).soft (soft hx w)
    rw [act, rTime, rTime, act, (rspin_linear r).map_smul, (energy_laws.lin u).smul s,
      energy_laws.rspin (soft hx w), smul_comm]
  spin r φ a := by
    funext w
    have s := (rspin_laws r).soft (soft hx w)
    rw [act, rTurn, rTurn, act, (rspin_linear r).map_smul, (ang_laws.lin _).smul s,
      ang_laws.rspin (soft hx w), smul_comm]
  freq r φ ψ := funext fun w => smul_comm (KC.phase (φ ⬝ᵥ w)) (tone ψ w) (rspin r (x w))
  hasDifZ_exp := diff hx
  hasDifZ_az φ := by simpa only [KS3.exp_az] using diff hx (arr3 0 0 1) φ

theorem sheaves : Sheaves where
  toCore := inferInstance
  Sheaf_act_id x := by
    funext w
    rw [act, zero_dotProduct, KC.phase_zero, one_smul, rspin_one]
  Sheaf_act_act r φ s ψ x := by
    funext w
    rw [act, act, act, (rspin_linear r).map_smul, smul_smul,
      add_dotProduct, KC.phase_add, rspin_mul]
  Sheaf_price_act := price_act
  Sheaf_arc_act := arc_act
  Sheaf_Joint_act := joint_act
  Sheaf_linear_rTurn a := (turn a).linear
  Sheaf_linear_rTime u := (time u).linear
  Sheaf_Plain_rotation := rotation
  Sheaf_Plain_actions hx := prices hx
  Sheaf_arc_actions := arcs
  Sheaf_Joint_actions := joint_actions
  Sheaf_Plain_retain hx :=
    ⟨fun u => (time u).plain hx, fun a => (turn a).plain hx,
      freq plainAlgebra hx, fun _ => plain_act hx _⟩
  Sheaf_Plain_act := plain_act
  Sheaf_Tight_retain hx hc :=
    ⟨fun u => (time u).tight hx hc time_route,
      fun a => (turn a).tight hx hc turn_route,
      freq tightAlgebra hx, fun hr φ => (spin _ φ).tight hx hc (near_route hr)⟩
  Sheaf_Tight_act hx hc r φ := (spin r φ).tight hx hc spin_route
  Sheaf_Fits_retain hx hc :=
    ⟨fun u => (time u).fits hx hc time_route time_route,
      fun a => (turn a).fits hx hc turn_route turn_route,
      freq fitsAlgebra hx,
      fun hr φ => (spin _ φ).fits hx hc (near_route hr) (near_route hr)⟩
  Sheaf_Fits_act hx hc r φ := (spin r φ).fits hx hc spin_route spin_route
  Sheaf_Tight_act_axle hx hc _ hr φ := (spin _ φ).tight hx hc (coax_route hr)
  Sheaf_Fits_act_axle hx hc _ hr φ :=
    (spin _ φ).fits hx hc (coax_route hr) (coax_route (coax_drop hr))
  Sheaf_act_one φ x := by
    funext w
    rw [act, rspin_one]

end Sh

/-! ## Acting on the entire bank

Except for uniform differentiability and joint lifting this is
purely sitewise. For differentiability we can reuse the analytic
argument (a phase parameter automatically has some uniform price).
For joint lifting the new ingredient in time evolution is inversion
of grid widths, set to zero at absent sites.
-/

namespace Bk
open Bank

theorem arc_covolume [ArcTheory] {g} (h : Grid.GapArc g) (i) :
    Arc (fun t => ((g t).u i)⁻¹) := by
  by_cases hz : (g 0).u i = 0
  · refine (Arc.const 0).congr fun t ht => ?_
    rw [(h.zero_iff ht i).mpr hz, inv_zero]
  obtain ⟨p, hp⟩ := exists_exact hz
  refine ((Grid.arc_iff.mp h.arc).2 i).inv ?_ hp.low
  intro t ht
  have d := (((h.rel_u ht i).mul hp.price).mono (show p ≤ 20+p by price [])).add hp.price
  rwa [div_mul_cancel₀ _ hz, sub_add_cancel] at d

theorem arc_scale {s : K → K} {x : K → Sheaf} (hs : Arc s) (hx : Arc x) :
    Arc (fun t => s t • x t) := fun w z => hs.smul (hx w z)

theorem arcs [Sheaves] [ArcTheory] {x : K → Bank}
    (hx : Arc x) (hp : ∀ t ∈ delta, Plain (x t)) :
    ActionArc x :=
  have sh (i) := Sheaf.arc_actions (hx i) (fun t ht => (hp t ht).site i)
  { time := fun h i => arc_scale (arc_covolume h i)
      ((sh i).time ((Grid.arc_iff.mp h.arc).2 i))
    divU := fun h i => arc_scale (arc_covolume h i) (hx i)
    spin := fun h i => (sh i).spin h
    freq := fun h i => (sh i).freq (h i)
    motion := fun ar aφ dr dφ i =>
      (sh i).motion ar (aφ i) dr (fun t ht => let ⟨_, h, g⟩ := dφ t ht; ⟨_, h, g i⟩) }

section Joint
variable {X R : Type} [Reps X R] {U : Set X} {x : X → Bank}

private abbrev base (U : Set X) : Set (X × Site) := Prod.fst ⁻¹' U

theorem joint_covolume {g : X → Grid} (h : Grid.Joint g U)
    {k} (hr : ∀ t ∈ U, (g t).Reg k) :
    LiftsOn (fun t => ((g t.1).u t.2)⁻¹) (base U) := by
  -- clamped reciprocal
  have l := (h.u.max (.const (mon (k+1)))).inv fun _ _ =>
    ((mon_pos _).trans_le (le_max_right _ _)).ne'
  refine ((h.u.mul l).mul l).congr ?_
  rintro ⟨t, i⟩ ht
  dsimp only
  by_cases hz : (g t).u i = 0
  · rw [hz, zero_mul, zero_mul, inv_zero]
  have low := ((hr t ht).lower i).inv (inv_ne_zero hz)
  rw [neg_neg, inv_inv] at low
  have bound := low.mon_lt_abs (lt_add_one k)
  rw [abs_of_nonneg ((hr t ht).nonneg i)] at bound
  rw [max_eq_left bound.le, mul_inv_cancel₀ hz, one_mul]

private theorem repack {f : X × Site → Sheaf}
    (h : Sheaf.Joint f (base U)) :
    Joint (fun t i => f (t, i)) U :=
  h.comp (.pair (.pair (.fst .id) (.fst (.snd .id))) (.snd (.snd .id))) (fun _ h => h)

variable [Sheaves]

theorem joint_act (hx : Joint x U) {r φ} (hr : LiftsOn r U) (hφ : LiftsOn φ U) :
    Joint (fun t => act (r t) (φ t) (x t)) U :=
  repack (hx.uncurryJ.act (hr.comp (.fst .id) (fun _ h => h)) ((Phase.liftsOn_iff _ _).mp hφ))

theorem joint_actions (hx : Joint x U) (hp : ∀ t ∈ U, Plain (x t)) :
    ActionJoint x U :=
  have sh := hx.uncurryJ.actions (fun t ht => (hp _ ht).site t.2)
  { time := fun h _ hr => repack ((sh.time h.u).smulJ (joint_covolume h hr))
    divU := fun h _ hr => repack (hx.uncurryJ.smulJ (joint_covolume h hr))
    spin := fun h => repack (sh.spin (h.comp (.fst .id) (fun _ h => h)))
    freq := fun h => repack (sh.freq ((Phase.liftsOn_iff _ _).mp h)) }

end Joint

variable {x : Bank} {g : Grid} {k p : ℝ}

private theorem singleton_joint (hx : Bank.Lifts x) :
    Joint (fun _ : K => x) Set.univ := hx.joint

private theorem singleton_grid (h : g.Reg k) :
    Grid.Joint (fun _ : K => g) Set.univ :=
  ⟨LiftsOn.comp h.lifts_q (.snd .id) (fun _ _ => Set.mem_univ _),
    LiftsOn.comp h.lifts_u (.snd .id) (fun _ _ => Set.mem_univ _)⟩

variable [Sheaves]

theorem lifts_act (hx : Bank.Lifts x) (r φ) : Bank.Lifts (act r φ x) :=
  (joint_act (singleton_joint hx) (.const r) (.const φ)).liftsVal (Set.mem_univ 0)

/-! ### Retention via the site predicates -/

structure Fiber (P : Sheaf → Prop) (v : Sheaf) : Prop where
  here : P v
  retain : Sheaf.Retention P v
  scale {w} : P w → ∀ a : K, P (a • w)

theorem retain {P : Bank → Prop} {Q : Site → Sheaf → Prop}
    (hx : Plain x) (h : ∀ i, Fiber (Q i) (x i))
    (mk : ∀ y, (∀ i, Q i (y i)) → Bank.Lifts y → P y) :
    Retention P x :=
  have near {r : KS3} (hr : Price 10 (r.1 - (1 : KS3).1)) (φ) : P (act r φ x) :=
    mk _ (fun i => (h i).retain.near hr (φ i)) (lifts_act hx.lifts r φ)
  have j := joint_actions (singleton_joint hx.lifts) (fun _ _ => hx)
  { time := fun {g} {_} hr =>
      mk _ (fun i => (h i).scale ((h i).retain.time (g.u i)) _)
        ((j.time (singleton_grid hr) (fun _ _ => hr)).liftsVal (Set.mem_univ 0))
    divU := fun hr =>
      mk _ (fun i => (h i).scale (h i).here _)
        ((j.divU (singleton_grid hr) (fun _ _ => hr)).liftsVal (Set.mem_univ 0))
    phase := fun φ => by
      rw [← act_one]
      exact near (by rw [sub_self]; exact .zero) φ
    spin := fun a => mk _ (fun i => (h i).retain.spin a)
      ((j.spin (.const a)).liftsVal (Set.mem_univ 0))
    freq := fun φ => mk _ (fun i => (h i).retain.freq (φ i))
      ((j.freq (.const φ)).liftsVal (Set.mem_univ 0))
    near := near }

theorem plain_fiber {v} (h : Sheaf.Plain v) : Fiber Sheaf.Plain v :=
  ⟨h, h.retain, Sheaf.Plain.smul⟩

theorem tight_fiber {v C e} (h : Sheaf.Tight C e p v) (hc : C.Ready e p) :
    Fiber (Sheaf.Tight C e p) v :=
  ⟨h, h.retain hc, Sheaf.Tight.smul⟩

theorem fits_fiber {v C e} (h : Sheaf.Fits C e p v) (hc : C.Buffered e p) :
    Fiber (Sheaf.Fits C e p) v :=
  ⟨h, h.retain hc, Sheaf.Fits.smul⟩

theorem absent_fiber : Fiber (fun v => v = 0) 0 :=
  ⟨rfl,
    ⟨fun u => (Sheaf.linear_rTime u).zero,
      fun a => (Sheaf.linear_rTurn a).zero,
      Sheaf.rPhase_zero, fun _ φ => Sheaf.act_zero _ φ⟩,
    fun h a => by rw [h, smul_zero]⟩

variable {plate : Tray} {e : Bool}

theorem match_retain (hx : MatchGrid g plate e p x) :
    Retention (MatchGrid g plate e p) x := by
  refine retain (Q := fun i => if g.u i = 0 then fun v => v = 0
    else Sheaf.Tight (plate i) (e && decide (i = 0)) p) hx.plain ?_ ?_
  · intro i
    split
    · rename_i hz
      rw [hx.absent i hz]
      exact absent_fiber
    · exact tight_fiber (hx.tight.site i) (hx.ready i ‹_›)
  intro y hy hl
  have absent i (hi : g.u i = 0) : y i = 0 := by
    simpa only [ite_eq_left hi] using hy i
  refine ⟨hx.tier, hx.valid, absent, fun i => ?_, hl⟩
  by_cases hz : g.u i = 0
  · rw [absent i hz]; exact .zero
  · simpa only [ite_eq_right hz] using hy i

theorem match_act (hx : MatchGrid g plate e p x) (r φ) :
    MatchGrid g (plate.rotate r) e p (act r φ x) := by
  have absent (i) (hi : g.u i = 0) : act r φ x i = 0 := by
    change Sheaf.act r (φ i) (x i) = 0
    rw [hx.absent i hi, Sheaf.act_zero]
  refine ⟨hx.tier, fun i hi => (hx.valid i hi).rotate r, absent, fun i => ?_,
    lifts_act hx.tight.lifts r φ⟩
  by_cases hz : g.u i = 0
  · rw [absent i hz]; exact .zero
  · exact (hx.tight.site i).act (hx.ready i hz) r (φ i)

theorem plain_act (hx : Plain x) (r φ) : Plain (act r φ x) :=
  ⟨lifts_act hx.lifts r φ, fun i => (hx.site i).act r (φ i)⟩

theorem prices (hx : Plain x) (hp : Price p x) : ActionPrice p x :=
  have sh (i) := (hx.site i).actions (hp i)
  { time := fun hr i =>
      ((hr.lower i).smul ((sh i).time ((hr.small i).mono (by price [])))).mono (by price [])
    divU := fun hr i => ((hr.lower i).smul (hp i)).mono (by price [])
    spin := fun ha i => (sh i).spin ha
    freq := fun hφ i => (sh i).freq (hφ i)
    az := fun hq hθ i => (sh i).az hq hθ }

theorem time_linear (g : Grid) : LinearPackets Plain (rTime g) where
  zero := by
    funext i
    rw [rTime, Pi.zero_apply, (Sheaf.linear_rTime _).zero, smul_zero]
  add hx hy := by
    funext i
    rw [rTime, Pi.add_apply, (Sheaf.linear_rTime _).add (hx.site i) (hy.site i), smul_add]
    rfl
  smulC hx a := by
    funext i
    rw [rTime, Pi.smul_apply, (Sheaf.linear_rTime _).smulC (hx.site i), smul_comm]
    rfl

variable [GenericTheory] [ArcTheory] [KPolarAPI]

theorem diff (hx : Plain x) (a : Fin 3 → K) (φ : Phase) :
    HasDifZ (fun t : K => act (KS3.exp ((t/2) • a)) (t • φ) x) 0 1
      (rTurn a x + rPhase φ x) := by
  obtain ⟨_, hp⟩ := Site.compact.exists_price_image φ.lifts
  obtain ⟨y, hy⟩ := Sh.motion_diff solid_plain (plain_act hx)
    (arcs (.const x) (fun _ _ => hx)).motion a φ ⟨_, fun i => hp i (Set.mem_univ i)⟩
    (fun hg i => hg.smul (.const (φ i)))
  suffices y = rTurn a x + rPhase φ x from this ▸ hy
  funext i
  exact (hy.apply i).difZ.symm.trans ((hx.site i).rotation.hasDifZ_exp a (φ i)).difZ

theorem rotation (hx : Plain x) : RotationLaws x where
  time r φ g := by
    funext i
    exact (Sheaf.act_smul r (φ i) _ _).trans (congrArg (_ • ·) ((hx.site i).rotation.time _ _ _))
  spin r φ a := funext fun i => (hx.site i).rotation.spin r (φ i) a
  freq r φ ψ := funext fun i => (hx.site i).rotation.freq r (φ i) (ψ i)
  hasDifZ_exp := diff hx
  hasDifZ_az φ := by simpa only [KS3.exp_az] using diff hx (arr3 0 0 1) φ

theorem banks : FitTheory where
  toSheaves := inferInstance
  Bank_act_id x := funext fun i => Sheaf.act_id (x i)
  Bank_act_act r φ s ψ x := funext fun i => Sheaf.act_act r (φ i) s (ψ i) (x i)
  Bank_price_act hp r φ i := Sheaf.price_act (hp i) r (φ i)
  Bank_arc_act hx r φ i := Sheaf.arc_act (hx i) r (φ i)
  Bank_Joint_act := joint_act
  Bank_linear_rTurn a :=
    let h := Sheaf.linear_rTurn a
    ⟨funext fun _ => h.zero,
      fun hx hy => funext fun i => h.add (hx.site i) (hy.site i),
      fun hx c => funext fun i => h.smulC (hx.site i) c⟩
  Bank_linear_rTime := time_linear
  Bank_Plain_rotation := rotation
  Bank_Plain_actions hx := prices hx
  Bank_arc_actions := arcs
  Bank_Joint_actions := joint_actions
  Bank_Plain_retain hx :=
    retain hx (fun i => plain_fiber (hx.site i)) (fun _ h l => ⟨l, h⟩)
  Bank_Plain_act := plain_act
  Bank_Tight_retain hx hc :=
    retain (hx.plain hc) (fun i => tight_fiber (hx.site i) (hc i)) (fun _ h l => ⟨h, l⟩)
  Bank_Tight_act hx hc r φ :=
    ⟨fun i => (hx.site i).act (hc i) r (φ i), lifts_act hx.lifts r φ⟩
  Bank_Fits_retain hx hc :=
    retain (hx.plain hc) (fun i => fits_fiber (hx.site i) (hc i)) (fun _ h l => ⟨h, l⟩)
  Bank_Fits_act hx hc r φ :=
    ⟨fun i => (hx.site i).act (hc i) r (φ i), lifts_act hx.lifts r φ⟩
  Bank_MatchGrid_retain := match_retain
  Bank_MatchGrid_act := match_act

end Bk

public section

theorem fitTheory
    [ArcTheory] [GenericTheory] [IntegrationTheory] [ElemTheory] [KPolarAPI]
    [TubeTheory] [MomentTheory] [InstallTheory] : FitTheory := by
  have := core
  have := Sh.sheaves
  exact Bk.banks

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.FitKit.fitTheory

end

end FitKit
end

/-!
# Analysis of the station pairing

Here we prove `Degree.PairTheory`. We show the claims for both tests
in tandem, from a common integrand over the words. We then combine
these results over the sites.
-/

namespace Degree.PairProof
open ZoomCalc Pack
open scoped ComplexConjugate

variable [Request] [Design] [Block] [Loom]

/-! ## Word weights -/

def cut (j : Option Clr) (d : ℕ) : ℕ :=
  match j with
  | none => d
  | some j => d - (if j = 0 then 1 else 0)

def projection (j : Option Clr) (w : Word) (z : KC) : K :=
  match j with
  | none => 2 * z.re
  | some j => 2 * w j * -z.im

def score (j : Option Clr) (lam : K) (x y : Sheaf) (w : Word) : K :=
  lam ^ cut j (satDeg w) * projection j w (kip2 (x w) (y w))

def test (j : Option Clr) (lam : K) (x y : Sheaf) : K :=
  ∫ᶻ w, score j lam x y w ∂gridZ

theorem tap (lam) (x y : Sheaf) (j) : phaseTap lam x y j = test (some j) lam x y :=
  phaseTap_eq ..

variable (j : Option Clr)

theorem liftsOn_pow :
    LiftsOn (fun p : K × Word => p.1 ^ cut j (satDeg p.2)) {p | IntWord p.2} :=
  ⟨fun x => x.1 ^ cut j (satDegRaw x.2), fun _ hw _ h =>
    reads_pow_ev h.fst ((satDeg_ev hw h.snd).mono fun e => congrArg _ e)⟩

theorem proj_add (w) (z z') :
    projection j w (z+z') = projection j w z + projection j w z' := by
  cases j <;> simp only [projection, KC.add_re, mul_add, KC.add_im, neg_add]

theorem proj_zero (w) : projection j w 0 = 0 := by
  cases j <;> simp only [projection, KC.zero_re, mul_zero, KC.zero_im, neg_zero]

theorem proj_neg (w) (z) : projection j w (-z) = -projection j w z :=
  eq_neg_of_add_eq_zero_left (by rw [← proj_add, neg_add_cancel, proj_zero])

theorem score_zero (lam) {x : Sheaf} (y : Sheaf) {w} (h : x w = 0) :
    score j lam x y w = 0 := by
  rw [score, h, kip2_zero_left, proj_zero, mul_zero]

theorem score_short (lam) {x : Sheaf} (hx : x.Plain) (y : Sheaf)
    (w) (h : score j lam x y w ≠ 0) : Short w :=
  hx.short (fun e => h (score_zero j lam y e))

variable [KIPTheory]

/-! ## Liftability and integrability -/

section
variable {P R : Type} [Reps P R] {U : Set P} {x y : P → Sheaf} {lam : P → K}
variable (hx : ∀ t ∈ U, (x t).Plain) (lx : Sheaf.Joint x U) (ly : Sheaf.Joint y U)

include hx lx ly

theorem liftsOn_word :
    LiftsOn (fun t : P × Word => kip2 (x t.1 t.2) (y t.1 t.2)) {t | t.1 ∈ U ∧ IntWord t.2} :=
  liftsOn_kip2 (lx.uncurryJ.mono fun _ h => h.1) (ly.uncurryJ.mono fun _ h => h.1)
    (fun _ h _ ne _ => ((hx _ h.1).band _).band.support _ ne)

theorem liftsOn_score (hl : LiftsOn lam U) :
    LiftsOn (fun t : P × Word => score j (lam t.1) (x t.1) (y t.1) t.2)
      {t | t.1 ∈ U ∧ IntWord t.2} := by
  have k := liftsOn_word hx lx ly
  have c : LiftsOn (fun t : P × Word => lam t.1) {t | t.1 ∈ U ∧ IntWord t.2} :=
    hl.comp LiftsOn.id.fst (fun _ h => h.1)
  unfold score
  refine ((liftsOn_pow j).comp
    (c.pair LiftsOn.id.snd) (fun _ h => h.2)).mul ?_
  cases j with
  | none => exact (LiftsOn.const _).mul k.re
  | some j => exact ((LiftsOn.const _).mul (LiftsOn.id.snd.apply j)).mul k.im.neg

theorem liftsOn_test [IntegrationTheory] [GenericTheory] (hl : LiftsOn lam U) :
    LiftsOn (fun t => test j (lam t) (x t) (y t)) U :=
  LiftsOn.integralZ ((liftsOn_score j hx lx ly hl).mono
    fun _ h => ⟨h.1, gridZ_word.mp h.2⟩)
    ⟨_, readZ.compact_set, fun _ h => h.1, fun _ ht _ _ ne =>
      (score_short j _ (hx _ ht) _ _ ne).mem_readZ⟩

end

theorem lifts_score (lam) {x y : Sheaf} (hx : x.Plain) (hy : y.Plain) :
    LiftsOn (score j lam x y) gridZ.set :=
  (liftsOn_score (P := K) (U := Set.univ) j (fun _ _ => hx) hx.lifts.joint hy.lifts.joint
    (LiftsOn.const lam)).comp (.pair (.const 0) .id) (fun _ h => ⟨trivial, gridZ_word.mp h⟩)

variable [IntegrationTheory]

theorem int_score (lam) {x y : Sheaf} (hx : x.Plain) (hy : y.Plain) :
    IntegrableZ (score j lam x y) gridZ :=
  (lifts_score j lam hx hy).integrable_gridZ
    ⟨0, fun _ _ ne => (score_short j lam hx y _ ne).price⟩

omit [KIPTheory] in
theorem int_word {x : Sheaf} (hx : x.Plain) (w) :
    IntegrableZ (x w) volumeZ :=
  let h := (hx.band w).band
  h.lifts.integrable_volumeZ ⟨_, h.support⟩

/-! ## Sizes and positivity -/

omit [Loom] [KIPTheory] [IntegrationTheory] in
theorem loss : (Nat.card (Cart.Index Sp) : ℝ) * 10 / 2 = 20 := by
  change (Nat.card (Σ _ : Fin 4, Unit) : ℝ) * 10 / 2 = 20
  norm_num [Nat.card_eq_fintype_card]

section
variable {x y : Sheaf} (hx : x.Plain) {p q : ℝ}

include hx

omit [IntegrationTheory] in
theorem price_norm (hp : Price p x) (w) : Price (p-20) (knorm2 (x w)) := by
  rw [← loss]
  exact (hx.band w).band.price_knorm2 (hp w)

theorem price_ip (hy : y.Plain) (hp : Price p x) (hq : Price q y) (w) :
    Price (p+q-40) (kip2 (x w) (y w)) := by
  rw [show p+q-40 = p-20+(q-20) by ring]
  exact (int_word hx w).price_kip2 (int_word hy w) (price_norm hx hp w) (price_norm hy hq w)

theorem price_score (hy : y.Plain) (hp : Price p x) (hq : Price q y)
    {lam : K} (hl : Price 0 lam) (w) :
    Price (p+q-40) (score j lam x y w) := by
  by_cases he : score j lam x y w = 0
  · rw [he]; exact .zero
  have hw := (score_short j lam hx y w he).price
  have hk := price_ip hx hy hp hq w
  have hm : Price (p+q-40) (projection j w (kip2 (x w) (y w))) := by
    cases j with
    | none => simpa only [zero_add, projection] using (Price.ofNat 2).mul hk.re
    | some j =>
      simpa only [zero_add, projection] using ((Price.ofNat 2).mul (hw j)).mul hk.im.neg
  simpa only [score, mul_zero, zero_add] using (hl.pow (cut j (satDeg w))).mul hm

theorem price_test (hy : y.Plain) (hp : Price p x) (hq : Price q y)
    {lam : K} (hl : Price 0 lam) :
    Price (p+q-40) (test j lam x y) := by
  simpa only [test, min_self, mul_zero, add_zero] using
    price_gridZ (lifts_score j lam hx hy) (fun w _ => price_score j hx hy hp hq hl w)
      (fun _ _ ne => (score_short j lam hx y _ ne).price)

theorem self (w) : score none 1 x x w = 2 * knorm2 (x w)^2 := by
  rw [score, projection, one_pow, one_mul, (int_word hx w).kip2_self, KC.ofK_re]

theorem self_nonneg (w) (_ : CartInt w) : 0 ≤ score none 1 x x w := by
  rw [self hx]; exact mul_nonneg (by norm_num) (sq_nonneg _)

theorem nonneg : 0 ≤ budPair 1 x x :=
  gridZ_nonneg (int_score none 1 hx hx) (self_nonneg hx)

theorem lower (w) : 2 * knorm2 (x w)^2 ≤ budPair 1 x x := by
  rw [← self hx]
  by_cases he : score none 1 x x w = 0
  · rw [he]; exact nonneg hx
  exact le_gridZ (int_score none 1 hx hx) (self_nonneg hx)
    (gridZ_word.mpr (score_short none 1 hx x w he).int)

theorem price_lower (h : Price p (budPair 1 x x)) :
    Price (p/2-20) x := by
  intro w
  have h2 : Price p (knorm2 (x w)^2) :=
    h.of_abs_le (by
      rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (nonneg hx)]
      refine le_trans ?_ (lower hx w)
      rw [two_mul]; exact le_add_of_nonneg_right (sq_nonneg _))
  rw [← loss]
  exact (hx.band w).band.price_of_price_knorm2
    (by simpa only [K.sqrt_sq (knorm2_nonneg _)] using h2.sqrt)

end

/-! ## Rotations -/

section
variable {x y : Sheaf} (hx : x.Plain) (hy : y.Plain)
omit [KIPTheory] [IntegrationTheory]
include hx hy

theorem act_test [TubeTheory] (lam r φ) :
    test j lam (x.act r φ) (y.act r φ) = test j lam x y :=
  integralZ_congr fun w _ => by
    unfold score Sheaf.act
    rw [kip2_smul_left, kip2_smul_right, ← mul_assoc,
      KC.conj_phase, ← KC.phase_add, neg_add_cancel, KC.phase_zero, one_mul,
      (rspin_laws r).kip (hx.band w).band.softZ (hy.band w).band.softZ]

theorem turn_kip [MomentTheory] (a w) :
    kip2 (x.rTurn a w) (y w) = -kip2 (x w) (y.rTurn a w) := by
  rw [Sheaf.rTurn, Sheaf.rTurn, kip2_smul_left, kip2_smul_right, map_neg, KC.conj_I, ← neg_mul,
    ang_laws.adj (hy.band w).band.softZ (hx.band w).band.softZ]

theorem turn_test [MomentTheory] (lam a) :
    test j lam (x.rTurn a) y = -test j lam x (y.rTurn a) := by
  unfold test
  rw [← integralZ_neg]
  exact integralZ_congr fun w _ => by rw [score, score, turn_kip hx hy, proj_neg, mul_neg]

end

/-! ## Analytic families -/

omit [IntegrationTheory] [KIPTheory] in
theorem dif_proj {f : K → KC} {t d} (h : HasDifZ f t 1 d) (w) :
    HasDifZ (fun s => projection j w (f s)) t 1 (projection j w d) := by
  cases j with
  | none => exact (h.linear KC.reₗ).const_smul 2
  | some j => exact (h.linear KC.imₗ).neg.const_smul (2 * w j)

section
variable {x y : K → Sheaf}
variable (hx : ∀ t ∈ delta, (x t).Plain) (hy : ∀ t ∈ delta, (y t).Plain)
variable (ax : Arc x) (ay : Arc y)
include hx hy ax ay

theorem arc_score {lam : K → K} (al : Arc lam) (w) :
    Arc (fun t => score j (lam t) (x t) (y t) w) := by
  have h := arc_kip2 (ax w) (ay w)
    (fun _ ht => int_word (hx _ ht) w) (fun _ ht => int_word (hy _ ht) w)
  unfold score
  refine (al.pow _).mul ?_
  cases j with
  | none => exact (Arc.const _).mul h.re
  | some j => exact (Arc.const _).mul h.im.neg

theorem arc_test {lam : K → K} (al : Arc lam) :
    Arc (fun t => test j (lam t) (x t) (y t)) :=
  arc_integralZ (fun w _ => arc_score j hx hy ax ay al w)
    (fun _ ht => int_score j _ (hx _ ht) (hy _ ht))

variable {t : K} (ht : t ∈ delta) {x' y' : Sheaf}
variable (dx : HasDifZ x t 1 x') (dy : HasDifZ y t 1 y')
include ht dx dy

theorem dif_word (w) :
    HasDifZ (fun s => kip2 (x s w) (y s w)) t 1
      (kip2 (x' w) (y t w) + kip2 (x t w) (y' w)) := by
  rw [← show _ = x' w from funext (fun a => ((dx.apply w).apply a).difZ),
    ← show _ = y' w from funext (fun a => ((dy.apply w).apply a).difZ)]
  exact hasDifZ_kip2_arc (ax w) (ay w)
    (fun _ hs => int_word (hx _ hs) w) (fun _ hs => int_word (hy _ hs) w) ht 1

theorem dif_score (lam w) :
    HasDifZ (fun s => score j lam (x s) (y s) w) t 1
      (score j lam x' (y t) w + score j lam (x t) y' w) := by
  unfold score
  rw [← mul_add, ← proj_add]
  exact (dif_proj j (dif_word hx hy ax ay ht dx dy w) w).const_smul _

theorem dif_test (lam) :
    HasDifZ (fun s => test j lam (x s) (y s)) t 1
      (test j lam x' (y t) + test j lam (x t) y') := by
  unfold test
  rw [← integralZ_add, ← integralZ_congr (fun w _ =>
    (dif_score j hx hy ax ay ht dx dy lam w).difZ)]
  exact hasDifZ_integralZ_arc _
    (fun w _ => arc_score j hx hy ax ay (.const lam) w)
    (fun _ hs => int_score j lam (hx _ hs) (hy _ hs)) ht

end

/-! ## Site sums -/

variable [GenericTheory]

theorem lifts_site {x y : Bank} {lam : Dose} (hx : x.Plain) (hy : y.Plain) (hl : Lifts lam) :
    Lifts (fun i => budPair (lam i) (x i) (y i)) :=
  liftsOn_test none (fun i _ => hx.site i) hx.lifts.bySite hy.lifts.bySite hl

variable [SiteTheory]

theorem liftsOn_cost {P R : Type} [Reps P R] {U} {x y : P → Bank} {lam : P → Dose}
    (hx : ∀ t ∈ U, (x t).Plain) (lx : Bank.Joint x U) (ly : Bank.Joint y U)
    (hl : LiftsOn (fun t : P × Site => lam t.1 t.2) {t | t.1 ∈ U}) :
    LiftsOn (fun t => Bank.costPair (lam t) (x t) (y t)) U :=
  liftsOn_siteZ (liftsOn_test none
    (fun _ ht => (hx _ ht).site _) lx.uncurryJ ly.uncurryJ hl)

theorem price_cost {x y : Bank} {lam : Dose} {p q}
    (hx : x.Plain) (hy : y.Plain) (hp : Price p x) (hq : Price q y)
    (hl : Lifts lam) (h : Price 0 lam) :
    Price (p+q-40-Jj) (Bank.costPair lam x y) :=
  price_siteZ (lifts_site hx hy hl) fun i =>
    price_test none (hx.site i) (hy.site i) (hp i) (hq i) (h i)

theorem lower_bank {x : Bank} (hx : x.Plain) (i) :
    budPair 1 (x i) (x i) ≤ Bank.pair x x := by
  rw [← Bank.costPair_one]
  exact le_siteZ (lifts_site hx hx (lam := 1) (.const _)) (fun i => nonneg (hx.site i)) i

section
variable {x y : K → Bank}
variable (hx : ∀ t ∈ delta, (x t).Plain) (hy : ∀ t ∈ delta, (y t).Plain)
variable (ax : Arc x) (ay : Arc y)
include hx hy ax ay

omit [SiteTheory] [GenericTheory] in
theorem arc_site {lam : K → Dose} (al : Arc lam) (i) :
    Arc (fun t => budPair (lam t i) (x t i) (y t i)) :=
  arc_test none (fun _ h => (hx _ h).site i) (fun _ h => (hy _ h).site i) (ax i) (ay i) (al i)

theorem arc_cost {lam : K → Dose} (hl : ∀ t ∈ delta, Lifts (lam t)) (al : Arc lam) :
    Arc (fun t => Bank.costPair (lam t) (x t) (y t)) :=
  arc_integralZ_finite (fun i _ => arc_site hx hy ax ay al i)
    (fun _ h => lifts_site (hx _ h) (hy _ h) (hl _ h))

theorem dif_cost [FitTheory] [ArcTheory]
    {lam : Dose} (hl : Lifts lam) {t} (ht : t ∈ delta) :
    HasDifZ (fun s => Bank.costPair lam (x s) (y s)) t 1
      (Bank.costPair lam (difZ x t 1) (y t) + Bank.costPair lam (x t) (difZ y t 1)) := by
  have hd i :
      HasDifZ (fun s => budPair (lam i) (x s i) (y s i)) t 1
        (budPair (lam i) (difZ x t 1 i) (y t i) + budPair (lam i) (x t i) (difZ y t 1 i)) :=
    dif_test none (fun _ h => (hx _ h).site i) (fun _ h => (hy _ h).site i) (ax i) (ay i) ht
      ((Bank.solid_plain.hasDifZ ax hx ht).apply i)
      ((Bank.solid_plain.hasDifZ ay hy ht).apply i)
      (lam i)
  unfold Bank.costPair
  rw [← integralZ_add, ← integralZ_congr (fun i _ => (hd i).difZ)]
  exact hasDifZ_integralZ_arc _
    (fun i _ => arc_site hx hy ax ay (.const lam) i)
    (fun _ h => (lifts_site (hx _ h) (hy _ h) hl).integrableZ _) ht

end

public section

theorem pairTheory [FitTheory] [ArcTheory] [MomentTheory] [TubeTheory] : PairTheory where
  liftsOn_word_kip2 hx _ := liftsOn_word hx
  integrableZ_budPair hx hy lam := int_score none lam hx hy
  liftsOn_budPair hx _ lx ly hl := liftsOn_test none hx lx ly hl
  price_budPair hx hy hp hq hl := price_test none hx hy hp hq hl
  arc_budPair hx hy ax ay al := arc_test none hx hy ax ay al
  hasDifZ_budPair hx hy ax ay lam _ ht :=
    dif_test none hx hy ax ay ht (Sheaf.solid_plain.hasDifZ ax hx ht)
      (Sheaf.solid_plain.hasDifZ ay hy ht) lam
  budPair_act hx hy := act_test none hx hy
  budPair_rTurn_left hx hy := turn_test none hx hy
  liftsOn_phaseTap hx _ lx ly hl j := by
    simp only [tap]
    exact liftsOn_test (some j) hx lx ly hl
  price_phaseTap hx hy hp hq hl j := by
    rw [tap]
    exact price_test (some j) hx hy hp hq hl
  arc_phaseTap hx hy ax ay al j := by
    simp only [tap]
    exact arc_test (some j) hx hy ax ay al
  hasDifZ_phaseTap hx hy ax ay lam j _ ht := by
    simp only [tap]
    exact dif_test (some j) hx hy ax ay ht (Sheaf.solid_plain.hasDifZ ax hx ht)
      (Sheaf.solid_plain.hasDifZ ay hy ht) lam
  phaseTap_act hx hy lam r φ j := by
    rw [tap, tap]
    exact act_test (some j) hx hy lam r φ
  phaseTap_rTurn_left hx hy lam a j := by
    rw [tap, tap]
    exact turn_test (some j) hx hy lam a
  lifts_site_budPair := lifts_site
  liftsOn_costPair hx _ := liftsOn_cost hx
  price_costPair := price_cost
  arc_costPair hx hy ax ay hl al := arc_cost hx hy ax ay hl al
  hasDifZ_costPair hx hy ax ay hl := dif_cost hx hy ax ay hl
  costPair_reindex hx hy hl he := integral_siteZ_reindex _ _ (lifts_site hx hy hl) he
  le_budPair := lower
  price_of_budPair hx h := price_lower hx h
  budPair_le_pair := lower_bank

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Degree.PairProof.pairTheory

end

end Degree.PairProof

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
