module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Amber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldWindow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorJSysRollCall
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.RunnerAccess
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysRawGhostFilm

/-!
# Loading in the raw solve

Contents: implementation of `AmberTheory`, including some more
facts for callers (about the actual ghost call). See `Amber`
for context (ADS `jbelt`, in particular localization for loading).

* Joint liftability, support and Floquet structure give boundedness
  of packed profiles.
* `comb`, `Ready.proper`: we can run with tape asserting both
  count balance and the loader's tape condition.
* `fine`, `law`, `bundled`, `spill`, `rotor`: run, check the
  invariants (`Packed`, etc. with the same sleeve parameters). Use rotation covariance to apply the tape conclusions
  to the field decoded at zero sky.
* `rotating`: joint liftability with a rotation parameter.
* `mirror`, `dye`: conjugation and ink scaling.
* `budget`, `salary`, `earns`, `lip`: check pay. This includes
  stability of the premium in Lip estimates. Compare through
  loading calls at two speeds by Lip at a **fixed input** together
  with linearity at a **fixed speed**.
* `makeAmberTheory`: put together.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc D

section
namespace Amber

open Ghost
open scoped Classical ZoomCalc.Tablet FastAdd ComplexConjugate

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {b : Book} {R : Drive s b} {c : Chamber} {r w : ℝ} {f : Data c b}

variable {d : Degree (Stamp c)}

/-! ## Boundedness of packed profiles -/

private theorem bounded [IntegrationTheory] [GenericTheory]
    (h : Bundle s c r w f) (hw : w ≤ s.lastBand) (hd : d.size ≤ cap c) :
    ∃ p, ∀ m, Price p (fun e => f e d m) := by
  have band : w ≤ s.fullWidth := hw.trans (by eprice [s.weight_pos])
  obtain ⟨q, hq⟩ := exists_lt (s.fy r)
  have angle : CompactZ (Set.Icc (0:K) (2*K.pi)) := by
    rw [← Set.uIcc_of_le (mul_pos zero_lt_two K.pi_pos).le, ← boxZ_set_k]
    exact MeasureZ.compact_set _
  have cp := (Ink.countZ b.Wave d.size).compact_set.prod (s.beats.compact_set.prod
    ((boxZ (-mon q) (mon q)).compact_set.prod angle))
  have side (e) : ∃ p, Price p (f e d) := by
    obtain ⟨p, hp⟩ := cp.exists_price_image
      ((LiftsOn.id.fst.pair (LiftsOn.id.snd.fst.pair (liftsOn_section
        (LiftsOn.id.snd.snd.fst.mul (.const s.α⁻¹)) LiftsOn.id.snd.snd.snd))).post
          (h.lifts e d hd))
    refine ⟨p, fun m i X => ?_⟩
    by_cases hn : f e d m i X = 0
    · rw [hn]
      exact .zero
    have hi : f e d m i ≠ 0 := fun hh => hn (congrFun hh X)
    have hm : Count b d m := h.count e d m hd (fun hh => hi (congrFun hh i))
    have spr := h.spray e d m hd
    have hx : s.α * X 2 ∈ (boxZ (-mon q) (mon q)).set := by
      rw [boxZ_set_k]
      exact Set.Icc_subset_uIcc (abs_le.mp (price_mon_all_iff.mp (spr.stored i X hn) q hq).le)
    refine (spr.cane i).flo.price_of_section X fun t ht => ?_
    have ha : s.α * X 2 * s.α⁻¹ = X 2 := by
      rw [mul_right_comm, mul_inv_cancel₀ (show s.α ≠ 0 from (mon_pos _).ne'), one_mul]
    rw [← ha]
    exact hp (m, i, s.α * X 2, t) ⟨Ink.mem_countZ.mpr hm.card_le,
      (spr.allowed i hi).mem_beats band, hx, ht⟩
  choose y hy using side
  obtain ⟨p, hp⟩ := Finite.exists_ge y
  exact ⟨p, fun m e => ((hy e).mono (hp e)).apply m⟩

/-! ## The test -/

/-- In addition to the plank, keep the correspondence between
degrees and inks needed in the raw solve. -/
def comb (R : Drive s b) (c : Chamber) (r w : ℝ) : Test c.silent Token b.Wave :=
  fun d m g => c.Plank s R.speed d.size r w m g ∧ (g ≠ 0 → Count b d m)

/-- Standing hypotheses on a load call. -/
structure Ready (R : Drive s b) (c : Chamber) (r w : ℝ) (f : Data c b) : Prop where
  warm : R.Warm c w
  tier : s.Tier 0 r w
  bundle : Bundle s c r w f
  currency : c.Currency s.toParams
  mint : c.silent.Mint c.z 0 ∅
  silent : c.silent.Silent
  seed : ∃ j, c.Seedling s R.G j
  harvest : c.Harvest s R.speed r w

theorem ready [LoaderTheory] (hw : R.Warm c w) (ht : s.Tier 0 r w)
    (hf : Bundle s c r w f) : Ready R c r w f := by
  obtain ⟨_, _, t⟩ := hw.ticket
  exact ⟨hw, ht, hf, t.currency, t.blank, t.silent, ⟨_, LoaderTheory.seedling t hw.loader⟩,
    LoaderTheory.harvest t hw.loader hw.book hw.speed ht⟩

namespace Ready

variable (h : Ready R c r w f)
include h

theorem arm (hd : d.size ≤ cap c) : d.size ≤ s.armCap :=
  hd.trans h.harvest.cap_silent

theorem well : Well c.silent :=
  ⟨h.mint.toWorks, h.mint.toRecordable, h.silent, fun hπ => h.mint.clear hπ⟩

theorem sync (a) : c.silent.Sync (D.still a) 0 a.turn := by
  simpa only [add_zero] using h.warm.loader.rotates' a 0

theorem proper [HullTheory] : Proper c.silent (comb R c r w) where
  stable {d m} _ _ := by
    by_cases hm : Count b d m
    · exact (h.harvest.stable _ _).congr fun _ =>
        ⟨fun e => ⟨e, fun _ => hm⟩, And.left⟩
    refine Hull.stable_eq_zero.congr fun _ => ⟨?_, fun g => of_not_not (mt g.2 hm)⟩
    rintro rfl
    exact ⟨(h.harvest.stable _ _).zero, fun ne => (ne rfl).elim⟩
  one := ⟨by rw [MI.size_zero]; exact h.harvest.one, fun _ => Count.zero⟩
  zero _ _ := ⟨(h.harvest.stable _ _).zero, fun ne => (ne rfl).elim⟩
  mul hd _ _ g j := by
    refine ⟨?_, fun ne => (g.2 (left_ne_zero_of_mul ne)).add (j.2 (right_ne_zero_of_mul ne))⟩
    rw [MI.size_add]
    exact h.harvest.mul (by rw [← MI.size_add]; exact h.arm hd) g.1 j.1
  signal e := by
    refine ⟨?_, fun _ => Count.zero⟩
    rw [MI.size_zero]
    exact h.harvest.cue (h.warm.loader.subcue e)
  echo e hd _ g := by
    refine ⟨h.harvest.move (h.arm hd) (h.warm.loader.submove e) g.1, fun ne => g.2 ?_⟩
    rintro rfl
    exact ne (((h.mint.clear mild_lens).2 _ e).map_zero g.1.good)
  translate := by
    obtain ⟨p, hp⟩ := h.harvest.translate
    refine ⟨p, fun hd _ g x hx => ⟨hp (h.arm hd) g.1 x hx, fun ne => g.2 ?_⟩⟩
    rintro rfl; exact ne rfl
  wave _ := ⟨h.harvest.one.mono (Nat.zero_le _) le_rfl le_rfl, fun _ => Count.stamp _⟩

/-! ## Qualifications -/

end Ready

def insert (R : Drive s b) (c : Chamber) (f : Data c b)
    (d : Degree (Stamp c)) (m : Ink b.Wave) : MF :=
  c.encode s R.speed m (fun e => f e d m)

theorem g (R : Drive s b) (c : Chamber) (f : Data c b) d m t a :
    (R.draw c f).g d m t a = a.turn.pull (R.wrap c f d m t) := rfl

theorem at_zero (R : Drive s b) (c : Chamber) (f : Data c b) d m t :
    (R.draw c f).g d m t 0 = R.wrap c f d m t := by
  rw [g, Sky.turn_zero, Rotate.Iso.pull_ident]

theorem positive (R : Drive s b) (c : Chamber) (f : Data c b)
    {d : Degree (Stamp c)} (nd : d ≠ 0) m t :
    R.wrap c f d m t =
      (if d = Degree.ofToken .venue ∧ m = 0 then c.extra s t else 0) +
      (if t then insert R c f d m else 0) := by
  rw [Drive.wrap, ite_eq_right (mt And.left nd), zero_add]; rfl

namespace Ready
variable (h : Ready R c r w f)
include h

theorem head m t :
    R.wrap c f 0 m t = if m = 0 then c.silent.venue 0 else 0 := by
  have z : (fun e => f e 0 m) = 0 := funext fun e => congrFun (h.bundle.zero e) m
  have n : (0 : Degree (Stamp c)) ≠ Degree.ofToken .venue := (MI.basis_ne_zero _).symm
  rw [Drive.wrap, ite_eq_right (mt And.left n), z, (c.encode_linear ..).map_zero]
  simp

theorem top m t a :
    (R.draw c f).g 0 m t a = if m = 0 then c.silent.venue (D.still a) else 0 := by
  rw [g, h.head]
  split
  · exact (h.sync a).venue.symm
  · exact (Chamber.pull_linear _).map_zero

theorem seeds (hd : d.size ≤ cap c) (m) :
    Chamber.Seeds s r w d.size m (fun e => f e d m) :=
  h.bundle.toPacked.seeds hd m

theorem no_data (hd : d.size ≤ cap c) {m} (e : ¬ Count b d m) :
    (fun k => f k d m) = 0 :=
  of_not_not (mt (h.bundle.count_family hd m) e)

theorem no_insert (hd : d.size ≤ cap c) {m} (e : ¬ Count b d m) :
    insert R c f d m = 0 := by
  rw [insert, h.no_data hd e, (c.encode_linear ..).map_zero]

theorem support (hd : d.size ≤ cap c) {m} (e : ¬ Count b d m) :
    (R.draw c f).g d m = 0 := by
  have hv : ¬(d = Degree.ofToken .venue ∧ m = 0) := by
    rintro ⟨rfl, rfl⟩
    exact e (Count.token _ (by simp))
  funext t a
  by_cases nd : d = 0
  · subst d
    rw [h.top, ite_eq_right (by rintro rfl; exact e .zero)]
    rfl
  rw [g, positive R c f nd, ite_eq_right hv, h.no_insert hd e, ite_self, zero_add,
    (Chamber.pull_linear _).map_zero]; rfl

theorem inserted (hd : d.size ≤ cap c) (m) :
    c.Inserted s R.speed r w d.size m (insert R c f d m) :=
  h.harvest.encode (h.arm hd) (h.seeds hd m)

theorem tested : Tested c.silent (comb R c r w) (R.draw c f).g := by
  intro d hd m i j
  refine ⟨?_, fun ne => of_not_not (fun e => ne (by rw [h.support hd e]; rfl))⟩
  have hs := h.harvest.stable d.size m
  by_cases nd : d = 0
  · subst d
    by_cases hm : m = 0
    · subst m
      simp only [h.top, ite_true, MI.size_zero]
      exact h.harvest.cue (h.warm.loader.subcue (h.mint.venue_cue i j))
    simp only [h.top, ite_eq_right hm]
    exact hs.zero
  simp only [g, positive R c f nd, iso_pull_add, Pi.add_apply, Matrix.add_apply]
  refine hs.add ?_ ((h.inserted hd m).bundle i j)
  by_cases hv : d = Degree.ofToken .venue ∧ m = 0
  · simp only [ite_eq_left hv]
    obtain ⟨rfl, rfl⟩ := hv
    rw [Degree.ofToken, MI.size_basis]
    exact h.harvest.extra i j
  · simp only [ite_eq_right hv, (Chamber.pull_linear _).map_zero]
    exact hs.zero

theorem sym (hd : d.size ≤ cap c) (m t) : SymF (R.wrap c f d m t) := by
  obtain ⟨_, sp⟩ := h.seed
  rw [Drive.wrap]
  refine SymF.add (SymF.add ?_ ?_) ?_
  · exact iteInduction (fun _ x => (h.mint.venue_background _ x).symmetric) (fun _ => .zero)
  · exact iteInduction (fun _ => sp.sym t) (fun _ => .zero)
  · exact iteInduction (fun _ => h.harvest.sym (h.seeds hd m)
      (fun e i => h.bundle.sym e _ m i hd)) (fun _ => .zero)

private theorem uniform [RawTheory] (hd : d.size ≤ cap c) (m t) :
    UniformZ c.silent.room (fun z : Sky × K4 => (R.draw c f).g d m t z.1 z.2) := by
  obtain ⟨_, sp⟩ := h.seed
  by_cases nd : d = 0
  · subst d
    simp only [h.top]
    split
    · exact h.mint.venue_joint mild_lens true
    · exact .zero
  simp only [g, positive R c f nd, iso_pull_add, Pi.add_apply]
  refine UniformZ.add' ?_ ?_
  · split
    · exact sp.uniform t
    · simp only [(Chamber.pull_linear _).map_zero]
      exact .zero
  split
  · exact (h.inserted hd m).wide.mono (by rw [h.mint.room]; exact c.gauge_le)
  · simp only [(Chamber.pull_linear _).map_zero]
    exact .zero

theorem lifts_insert (hd : d.size ≤ cap c) :
    Lifts (fun z : Ink b.Wave × K4 => insert R c f d z.1 z.2) :=
  h.harvest.lifts (h := fun m e => f e d m) (fun m => ⟨(h.seeds hd m).1,
      fun ne => ((h.seeds hd m).2 ne).trans (h.arm hd)⟩)
    (fun e => h.bundle.lifts e d hd)

end Ready

open scoped Matrix

omit [Request] [Design] [Forecast] in
theorem motion {A T : Type} [Reps A T] {U : Set A}
    {a b : A → K} {x : A → K4} (ha : LiftsOn a U) (hb : LiftsOn b U) (hx : LiftsOn x U) :
    LiftsOn (fun z => (Rotate.Iso.az (a z) (b z)).mc) U ∧
    LiftsOn (fun z => (Rotate.Iso.az (a z) (b z)).mcᵀ) U ∧
    LiftsOn (fun z => (Rotate.Iso.az (a z) (b z)).pos (x z)) U := by
  have rot : LiftsOn (fun z => Rotate.Iso.azMat (b z)) U := by
    refine .matrix fun i j => ?_
    simp only [Rotate.Iso.azMat, Matrix.of_apply]
    split
    exact .const _
    exact .const _
    exact hb.cos
    exact hb.cos
    exact hb.sin
    exact hb.sin.neg
    exact .const _
  refine ⟨.matrix ?_, .matrix ?_, (rot.mulVec hx).add ?_⟩
  · exact fun i j => (rot.entry i j).ofK
  · exact fun i j => (rot.entry j i).ofK
  · refine .pi fun i => ?_
    fin_cases i
    exact ha
    all_goals exact .const 0

namespace Ready
variable (h : Ready R c r w f)
include h

theorem lifts_turn (hd : d.size ≤ cap c) :
    Lifts (fun z : Ink b.Wave × Sky × K4 =>
      z.2.1.turn.pull (insert R c f d z.1) z.2.2) := by
  have sky : Lifts (fun z : Ink b.Wave × Sky × K4 => z.2.1) := .fst (.snd .id)
  obtain ⟨m, mt, pos⟩ := motion (sky.apply 0) (sky.apply 1) (.snd (.snd .id))
  exact (mt.mul ((LiftsOn.id.fst.pair pos).post (h.lifts_insert hd))).mul m

private theorem lifts [RawTheory] (hd : d.size ≤ cap c) (t) :
    Lifts (fun z : Ink b.Wave × Sky × K4 => (R.draw c f).g d z.1 t z.2.1 z.2.2) := by
  have split (m : Ink b.Wave) (a : Sky) (x : K4) :
      (R.draw c f).g d m t a x =
        if m = 0 then (R.draw c f).g d 0 t a x
        else if t then a.turn.pull (insert R c f d m) x else 0 := by
    by_cases hm : m = 0
    · subst m; simp
    rw [ite_eq_right hm, g, Drive.wrap, ite_eq_right (mt And.right hm), ite_eq_right (mt And.right hm),
        add_zero, zero_add]
    split
    · rfl
    · rw [(Chamber.pull_linear _).map_zero]; rfl
  conv => arg 1; ext z; rw [split]
  refine .if_then_else (.eq (.fst .id) (.const _))
    (LiftsOn.id.snd.post (h.uniform hd 0 t).lifts) ?_
  split
  · exact h.lifts_turn hd
  · exact .const _

theorem fine [IntegrationTheory] [GenericTheory] [RawTheory] :
    (R.draw c f).Fine where
  supp hd hm := h.support hd (fun hc => hm.not_ge hc.card_le)
  uniform := h.uniform
  lifts := h.lifts
  head t a := (h.top 0 t a).trans (ite_eq_left rfl)
  sym _ hd m t _ _ := unmat_sym _ (h.sym hd m t _)
  bounded {d} hd := by
    obtain ⟨p, hp⟩ := bounded h.bundle h.tier.last hd
    obtain ⟨_, sp⟩ := h.seed
    refine ⟨min (min (-c.silent.w) (c.z.x * c.z.menu.v 225)) (p - s.fy 10), fun m t a => ?_⟩
    rw [g, Drive.wrap]
    refine iso_pull_price _ (Price.add ((Price.add ?_ ?_).mono (min_le_left _ _)) ?_)
    · split
      · exact fun x => (h.mint.venue_background 0 x).price.mono (min_le_left _ _)
      exact .zero
    · exact iteInduction (fun _ => (sp.extra_price t).mono (min_le_right _ _)) (fun _ => .zero)
    · exact iteInduction (fun _ => (h.harvest.price (h.seeds hd m) (hp m)).mono
        (min_le_right _ _)) (fun _ => .zero)

/-! ## Call the ghost studio -/

variable {l : b.Wave → K}

omit h in
theorem stillness : Rot s b 0 :=
  ⟨fun m _ => m.word.dot_zero, .const _, .zero⟩

omit h in
theorem dry (hd : d.Dry) : c.silent.count c.silent.wave d = 0 := by
  refine Finset.sum_eq_zero ?_
  rintro (i|i) _
  · exact smul_zero _
  · rw [hd, zero_smul]

theorem spin (hl : Rot s b l) : Spin c.silent (Drive.spin l) where
  lifts := LiftsOn.id.ink_word.word_dot (f := fun _ => l) (LiftsOn.id.snd.post hl.lifts)
  add m n := by rw [Drive.spin, Ink.word_add, Word.add_dot]; rfl
  price m := by
    have le : s.ny (s.v 230.466) ≤ c.silent.room := by
      rw [h.mint.room, h.currency.future]
      eprice [s.weight_pos]
    refine Price.sum (fun i _ => ?_)
    beta_reduce
    rw [zsmul_eq_mul, ← zero_add (-c.silent.room)]
    exact (Price.intCast _).mul ((hl.price.apply i).mono (neg_le_neg le))

variable [RawTheory] [IntegrationTheory] [GenericTheory] [GhostTheory]

theorem law (hl : Rot s b l) : (R.draw c f).Law (Drive.spin l) :=
  GhostTheory.law h.well h.fine (h.spin hl)

theorem covariance (hl : Rot s b l) (hd : d.size ≤ cap c) m t a :
    (R.draw c f).corr d m t a = a.turn.pull (R.fuel c f d m t) ∧
    (R.draw c f).fee (Drive.spin l) d m t a =
      Chamber.vectorPull a.turn (R.oil c f l d m t) := by
  have sy : c.silent.Sync (D.still a) (D.still 0) a.turn := still_zero.symm ▸ h.sync a
  obtain ⟨p, q⟩ := (h.law hl).cov sy (fun _ _ _ _ => by rw [at_zero, g])
  exact ⟨p hd m t, q hd m t⟩

theorem dry_fuel (hd : d.size ≤ cap c) (z : d.Dry) m : R.fuel c f d m = 0 := by
  funext t
  rw [Drive.fuel, ((h.law stillness).no_wave hd (dry z)).1]
  rfl

theorem dry_oil (hl : Rot s b l) (hd : d.size ≤ cap c) (z : d.Dry) m :
    R.oil c f l d m = 0 := by
  funext t
  rw [Drive.oil, ((h.law hl).no_wave hd (dry z)).2]
  rfl

theorem fuel_joint (hd : d.size ≤ cap c) t :
    Lifts (fun z : Ink b.Wave × K4 => R.fuel c f d z.1 t z.2) :=
  (LiftsOn.id.fst.pair ((LiftsOn.const 0).pair LiftsOn.id.snd)).post
    ((h.law stillness).regular_corr.lifts hd t)

theorem oil_joint (hl : Rot s b l) (hd : d.size ≤ cap c) t :
    Lifts (fun z : Ink b.Wave × K4 => R.oil c f l d z.1 t z.2) :=
  (LiftsOn.id.fst.pair ((LiftsOn.const 0).pair LiftsOn.id.snd)).post
    ((h.law hl).regular_fee.lifts hd t)

theorem oil_varying (l : b.Wave → b.Wave → K) (hl : Lifts (Function.uncurry l))
    (rot : ∀ i, Rot s b (l i)) (hd : d.size ≤ cap c) t :
    Lifts (fun z : b.Wave × Ink b.Wave × K4 => R.oil c f (l z.1) d z.2.1 t z.2.2) := by
  have static : Joint c.silent (fun _ : b.Wave => (R.draw c f).g) := {
    bounded := fun hd => (h.fine.bounded hd).imp fun _ e _ => e
    lifts := fun hd t => LiftsOn.id.snd.post (h.fine.lifts hd t)
  }
  have spinL : Lifts (fun z : b.Wave × Ink b.Wave => Drive.spin (l z.1) z.2) :=
    LiftsOn.word_dot (M := fun z : b.Wave × Ink b.Wave => z.2.word) (f := fun z => l z.1)
      LiftsOn.id.snd.ink_word
      ((LiftsOn.id.fst.fst.pair LiftsOn.id.snd).post hl)
  exact (LiftsOn.id.fst.pair (LiftsOn.id.snd.fst.pair
    ((LiftsOn.const 0).pair LiftsOn.id.snd.snd))).post
      ((GhostTheory.joint h.well (fun _ => R.draw c f) (fun _ => h.fine) static
        (fun i => Drive.spin (l i)) (fun i => h.spin (rot i)) spinL).2.lifts hd t)

theorem lifts_fuel (hd : d.size ≤ cap c) m t : Lifts (R.fuel c f d m t) :=
  ((LiftsOn.const m).pair .id).post (h.fuel_joint hd t)

theorem lifts_oil (hl : Rot s b l) (hd : d.size ≤ cap c) m t :
    Lifts (R.oil c f l d m t) :=
  ((LiftsOn.const m).pair .id).post (h.oil_joint hl hd t)

variable [HullTheory]

theorem archive (hl : Rot s b l) :
    (R.draw c f).Archive (Drive.spin l) (comb R c r w) :=
  (h.law hl).archive h.proper h.tested

theorem bundled (hd : d.size ≤ cap c) (m) :
    c.Bundled s R.speed m d.size r w (R.fuel c f d m) := by
  intro i j
  simp only [← (h.covariance stillness hd _ _ _).1]
  exact ((h.archive stillness).corr hd m i j).1

theorem tied (hl : Rot s b l) (hd : d.size ≤ cap c) (m) :
    c.Tied s R.speed m d.size r w (R.oil c f l d m) := by
  intro i
  simp only [← (h.covariance hl hd _ _ _).2]
  exact ((h.archive hl).fee hd m i).1

theorem no_fuel (hd : d.size ≤ cap c) {m} (e : ¬ Count b d m) :
    R.fuel c f d m = 0 := by
  funext t x; refine Matrix.ext fun i j => ?_
  exact congrFun (congrFun (of_not_not (mt ((h.archive stillness).corr hd m i j).2 e)) t) (0, x)

theorem no_oil (hl : Rot s b l) (hd : d.size ≤ cap c) {m} (e : ¬ Count b d m) :
    R.oil c f l d m = 0 := by
  funext t x i
  exact congrFun (congrFun (of_not_not (mt ((h.archive hl).fee hd m i).2 e)) t) (0, x)

theorem stored : Stored s c (R.spill c f) where
  dry _ _ hd dx := by
    funext m
    rw [Drive.spill, h.dry_fuel hd dx, (c.decodeD_linear ..).map_zero]
    rfl
  quiet _ m i hd := h.harvest.decoderD.quiet (h.arm hd) (h.bundled hd m) i

theorem spill : Bundle s c r w (R.spill c f) where
  lifts e d hd := h.harvest.decoderD.lifts (g := R.fuel c f d)
    (fun m i j => (h.bundled hd m i j).mono (h.arm hd) le_rfl le_rfl)
    (h.fuel_joint hd) e
  spray e _ m hd := h.harvest.decoderD.decode (h.arm hd) (h.bundled hd m) e
  zero e := h.stored.dry e 0 (by simp) (fun _ => rfl)
  count _ _ _ hd ne := by
    by_contra hh
    rw [Drive.spill, h.no_fuel hd hh, (c.decodeD_linear ..).map_zero] at ne
    exact ne rfl
  sym e _ m i hd := h.harvest.decoderD.sym (h.bundled hd m)
    (fun t => (h.law stillness).sym_corr hd m t 0) e i

theorem holster (hl : Rot s b l) : Stored s c (R.rotor c f l) where
  dry _ _ hd dx := by
    funext m
    rw [Drive.rotor, h.dry_oil hl hd dx, (c.decodeB_linear ..).map_zero]
    rfl
  quiet _ m i hd := h.harvest.decoderB.quiet (h.arm hd) (h.tied hl hd m) i

theorem rotor (hl : Rot s b l) : Packed s c r w (R.rotor c f l) where
  lifts e d hd := h.harvest.decoderB.lifts (g := R.oil c f l d)
    (fun m i => (h.tied hl hd m i).mono (h.arm hd) le_rfl le_rfl)
    (h.oil_joint hl hd) e
  spray e _ m hd := h.harvest.decoderB.decode (h.arm hd) (h.tied hl hd m) e
  zero e := (h.holster hl).dry e 0 (by simp) (fun _ => rfl)
  count _ _ _ hd ne := by
    by_contra hh
    rw [Drive.rotor, h.no_oil hl hd hh, (c.decodeB_linear ..).map_zero] at ne
    exact ne rfl

end Ready

/-! ## Lifting with a rotation parameter

We also need this transfer, so here we descend to the decoding
formula. For a fixed rotation, liftability came for free with
the tape rules.
-/

namespace Vary
variable {A T : Type} [Reps A T] {U : Set A} {u : A → K4}

private theorem hew {G} (h : c.Proper s G) (lu : LiftsOn u U) (mem : Set.MapsTo u U s.U)
    (lp : LiftsOn (fun z => c.pen s (u z)) U)
    (e) (g : A → Bool → Ward.Vec) (lg : ∀ t, LiftsOn (fun z => g z t) U) :
    LiftsOn (fun z => c.hew s e (u z) (g z)) U := by
  have x : LiftsOn (fun z => s.overlapCoord (u z)) U :=
    (lu.apply 2).div ((lu.apply 3).post h.valid.frame.plane.ξ_reg.lifts)
      (fun _ _ => (h.valid.frame.plane.ξ_pos _).ne')
  have y : LiftsOn (fun z => s.χ (c.ann.level (c.pen s (u z)))) U := by
    simp only [Params.χ, div_eq_mul_inv]
    have dz : LiftsOn (fun z => c.ann.level (c.pen s (u z))) U :=
      .mul (.const _) ((lp.post h.regular.pitch_lifts).sub (.const _))
    exact (((dz.mul (.const _)).sub (.const _)).mul (.const _)).smoothTransition
  simp only [Chamber.hew]
  by_cases he : e = -1
  · exact ((x.neg.add (.const 3)).smoothTransition.smul ((lg true).sub (lg false))).congr
      fun z hz => by rw [ite_eq_left (mem hz), ite_eq_left he]; rfl
  exact (((x.add (.const 3)).smoothTransition.mul y).smul (lg true)).congr
    fun z hz => by rw [ite_eq_left (mem hz), ite_eq_right he]; rfl

private theorem pull [RoomTheory] {G} (h : c.Proper s G)
    (lu : LiftsOn u U) (mem : Set.MapsTo u U s.U)
    (e) (g : A → Bool → Ward.VF) (lg : ∀ t, LiftsOn
      (fun z : A × K4 => g z.1 t z.2) (U ×ˢ Set.univ))
    {a : A → K} (la : LiftsOn a U) :
    LiftsOn (fun z => c.hew s e (u z) (fun t => c.toPenB s (u z)
      (Chamber.vectorPull (Rotate.Iso.az (a z) 0) (g z t) (c.pen s (u z))))) U := by
  have lp := h.kit.pen_rate.lifts.comp lu mem
  refine hew h lu mem lp e _ fun t => ?_
  have ll : LiftsOn (fun z => (c.lower s (u z)).map (algebraMap K KC)) U :=
    .matrix fun i j => ((h.kit.lower_adapted.lifts.comp lu mem).entry i j).ofK
  obtain ⟨-, mt, pos⟩ := motion la (.const 0) lp
  have pu := mt.mulVec ((lg t).comp (LiftsOn.id.pair pos) (fun _ hz => ⟨hz, trivial⟩))
  exact ((LiftsOn.const (c.norm s)).mul (h.kit.tick_adapted.lifts.comp lu mem)).smul
    (ll.mulVec pu)

variable [RoomTheory] [FaintTheory] [GenericTheory] [IntegrationTheory]

private theorem decode (h : Ready R c r w f) (lu : LiftsOn u U)
    (mem : Set.MapsTo u U s.U) (e)
    (g : A → Bool → Ward.VF) (lg : ∀ t, LiftsOn
      (fun z : A × K4 => g z.1 t z.2) (U ×ˢ Set.univ))
    {m : A → Ink b.Wave} (lm : LiftsOn m U) {i : A → Beat} (li : LiftsOn i U) :
    LiftsOn (fun z => c.decodeB s R.speed (m z) (g z) e (i z) (u z)) U := by
  unfold Chamber.decodeB Chamber.pollen Stage.readBeat Clk.pick
  refine .if_then_else (li.post (FaintTheory.hearing h.warm.stage).guard_lifts)
    (.integralZ_finite ?_) (.const _)
  have band : w ≤ s.fullWidth := h.tier.last.trans (by eprice [s.weight_pos])
  let mot := FaintTheory.motion h.warm.stage h.warm.speed band
  have ct : LiftsOn (fun z => s.frame.t (u z)) U :=
    .add (.mul (.const _) (lu.apply 0)) (.mul (.const _) (lu.apply 3))
  have ch : Lifts b.charge :=
    LiftsOn.id.word_dot (f := fun _ => b.freq) (LiftsOn.id.snd.post h.warm.book.lifts_freq)
  have map : Set.MapsTo Prod.fst (U ×ˢ (unitZ.set : Set K)) U := fun _ hz => hz.1
  have mw := lm.ink_word.comp (.fst .id) map
  have la : LiftsOn (fun z => s.period * z.2) (U ×ˢ (unitZ.set : Set K)) := .mul (.const _) (.snd .id)
  have hs := s.lifts_sound (li.comp (.fst .id) map)
  have ph := (mw.pair ((ct.comp (.fst .id) map).add la)).post mot.lifts_phase
  obtain ⟨_, _, tk⟩ := h.warm.ticket
  exact (hs.mul la).neg.phase.smul ((((mw.post ch).fst.mul la).add ph).neg.phase.smul
    (pull tk.proper (lu.comp (.fst .id) map) (mem.comp map) e (fun z => g z.1)
      (fun t => (lg t).comp (.pair (.fst (.fst .id)) (.snd .id))
        (fun _ hz => ⟨map hz.1, hz.2⟩)) la))

private theorem join (h : Ready R c r w f) (e)
    (g : b.Wave → Ink b.Wave → Bool → Ward.VF)
    (lg : ∀ t, Lifts (fun z : b.Wave × Ink b.Wave × K4 => g z.1 z.2.1 t z.2.2))
    (out : b.Wave → Ink b.Wave → Beat → Ward.VF)
    (eqn : out = fun i m => c.decodeB s R.speed m (g i m) e)
    (sup : ∀ i m k, s.Misted r (out i m k)) :
    Lifts (fun z : b.Wave × Ink b.Wave × Beat × K4 => out z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  let q (z : (b.Wave × Ink b.Wave × Beat) × K4) :=
    out z.1.1 z.1.2.1 z.1.2.2 z.2
  have loc : LiftsOn q (Set.univ ×ˢ s.U) := by
    unfold q
    rw [eqn]
    have res := decode (m := fun z : (b.Wave × Ink b.Wave × Beat) × K4 => z.1.2.1)
      (u := Prod.snd) (i := fun z => z.1.2.2) (U := Set.univ ×ˢ s.U)
      h (.snd .id) (fun _ hz => hz.2) e (fun z => g z.1.1 z.1.2.1)
      (fun t => (LiftsOn.id.fst.fst.fst.pair
        (LiftsOn.id.fst.fst.snd.fst.pair LiftsOn.id.snd)).post (lg t))
      (.fst (.snd (.fst .id))) (.snd (.snd (.fst .id)))
    exact res
  obtain ⟨_, _, tk⟩ := h.warm.ticket
  have gap : s.shirt < s.fy r := by eprice [h.tier.lower, s.weight_pos]
  exact (tk.proper.kit.glue_pen loc gap (fun _ _ u => sup _ _ _ u)).comp
    (.pair (.pair (.fst .id) (.pair (.fst (.snd .id)) (.fst (.snd (.snd .id)))))
      (.snd (.snd (.snd .id)))) (fun _ _ => ⟨trivial, trivial⟩)

end Vary

namespace Ready

theorem rotating [RawTheory] [IntegrationTheory] [GenericTheory] [GhostTheory]
    [HullTheory] [RoomTheory] [FaintTheory] (h : Ready R c r w f)
    (l : b.Wave → b.Wave → K) (hl : Lifts (Function.uncurry l))
    (rot : ∀ i, Rot s b (l i)) (e d) (hd : d.size ≤ cap c) :
    Lifts (fun z : b.Wave × Ink b.Wave × Beat × K4 =>
      R.rotor c f (l z.1) e d z.2.1 z.2.2.1 z.2.2.2) :=
  Vary.join h e (fun i => R.oil c f (l i) d) (h.oil_varying l hl rot hd)
    (fun i => R.rotor c f (l i) e d) rfl
    (fun i m => ((h.rotor (rot i)).spray e d m hd).stored)

/-! ## Reflection and color -/

variable (h : Ready R c r w f)
include h

theorem silver_insert (hm : (Hue.mirror (b := b) c.silent.flipStamp).HoldsTo (cap c) f f)
    (hd : d.size ≤ cap c) (m) :
    bar (insert R c f d m) = insert R c f (c.silent.flip d) m.flip := by
  have conjugate : (fun e i => bar (f e d m (-i))) =
      (fun e => f e (c.silent.flip d) m.flip) := by
    funext e i X; refine Matrix.ext fun j k => ?_
    have E : f e (c.silent.flip d) m.flip (- -i) X j k = conj (f e d m (-i) X j k) :=
      hm e d hd m (-i) X j k
    rw [neg_neg] at E
    exact E.symm
  unfold insert
  rw [h.harvest.bar (h.arm hd) (h.seeds hd m), conjugate]

theorem silver_wrap (hm : (Hue.mirror (b := b) c.silent.flipStamp).HoldsTo (cap c) f f)
    (hd : d.size ≤ cap c) (m t) :
    bar (R.wrap c f d m t) = R.wrap c f (c.silent.flip d) m.flip t := by
  obtain ⟨_, sp⟩ := h.seed
  have me : m.flip = 0 ↔ m = 0 :=
    ⟨fun e => by rw [← Ink.flip_flip m, e, Ink.flip_zero], by rintro rfl; exact Ink.flip_zero⟩
  have de : c.silent.flip d = 0 ↔ d = 0 := by
    conv => lhs; rhs; rw [← c.silent.flip_zero]
    exact h.mint.flip_twice.injective.eq_iff
  have ve : c.silent.flip d = Degree.ofToken .venue ↔ d = Degree.ofToken .venue := by
    conv => lhs; rhs; rw [show (Degree.ofToken .venue : Degree (Stamp c)) =
      c.silent.flip (Degree.ofToken .venue) from (h.mint.flip_basis (.inl Token.venue)).symm]
    exact h.mint.flip_twice.injective.eq_iff
  simp only [Drive.wrap, bar_add, me, de, ve]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · split
    · funext X; exact Matrix.ext (h.mint.venue_real _ X)
    exact bar_zero
  · split
    · exact sp.bar t
    exact bar_zero
  split
  · exact h.silver_insert hm hd m
  exact bar_zero

theorem real_pair (hm : (Hue.mirror (b := b) c.silent.flipStamp).HoldsTo (cap c) f f) :
    RealPair c.silent (R.draw c f).g := by
  intro d hd m t a x i k
  rw [g, g, ← h.silver_wrap hm hd m t]
  exact congrArg (fun M => M i k) (map_conj_unmat _)

omit h in
theorem brush {f' : Data c b} (a : Atom b → KC)
    (hm : (Hue.dye a).HoldsTo (cap c) f f') :
    Filters c.silent (fun m => (m.map a).prod) (R.draw c f).g (R.draw c f').g := by
  intro d hd m
  have color : (fun e => f' e d m) = (m.map a).prod • (fun e => f e d m) := by
    funext e i X
    exact Matrix.ext (hm e d hd m i X)
  funext t j
  simp only [Pi.smul_apply, g, ← (Chamber.pull_linear _).map_smul]
  apply congrArg
  rw [Drive.wrap, color, Drive.wrap, (c.encode_linear ..).map_smul, smul_add]
  by_cases mm : m = 0
  · subst m; simp
  simp [mm, apply_ite ((m.map a).prod • ·)]

variable [RawTheory] [IntegrationTheory] [GenericTheory] [GhostTheory]

theorem mirror [HullTheory] (hm : (Hue.mirror (b := b) c.silent.flipStamp).HoldsTo (cap c) f f) :
    Plays s c (Hue.mirror (b := b) c.silent.flipStamp)
      (R.spill c f) (R.rotor c f) (R.spill c f) (R.rotor c f) where
  spill := by
    intro e d hd m i X j k
    have key : (fun t => bar (R.fuel c f d m t)) = R.fuel c f (c.silent.flip d) m.flip := by
      funext t x
      exact Matrix.ext ((h.law stillness).real_corr (h.real_pair hm) hd m t 0 x)
    have p := h.harvest.decoderD.bar (h.bundled hd m) e i
    rw [key] at p
    exact congrArg (fun g => g X j k) p.symm
  rotor l hl e d hd m i X j := by
    have odd (m) : Drive.spin l m.flip = -Drive.spin l m := by
      rw [Drive.spin, Ink.word_flip, Word.neg_dot]; rfl
    have key : (fun t => Chamber.vbar (R.oil c f l d m t)) =
        R.oil c f l (c.silent.flip d) m.flip := by
      funext t x k
      exact (h.law hl).real_fee (h.real_pair hm) odd hd m t 0 x k
    have p := h.harvest.decoderB.bar (h.tied hl hd m) e i
    rw [key] at p
    exact congrArg (fun g => g X j) p.symm

theorem dye {f' : Data c b} (h' : Ready R c r w f') (a : Atom b → KC) (la : Lifts a)
    (hm : (Hue.dye a).HoldsTo (cap c) f f') :
    Plays s c (.dye a) (R.spill c f) (R.rotor c f) (R.spill c f') (R.rotor c f') := by
  have mask : FilterMask (fun m => (m.map a).prod) :=
    ⟨LiftsOn.id.ms_prod (f := fun _ => a) (LiftsOn.id.snd.post la), by simp, by simp⟩
  constructor
  · intro e d hd m i X j k
    have key : R.fuel c f' d m = (m.map a).prod • R.fuel c f d m := by
      funext t
      exact congrFun (congrFun
        (((h.law stillness).filters h'.fine mask (brush a hm)).1 hd m) t) 0
    simp only [Hue.index, Hue.ink, Drive.spill]
    rw [key, (c.decodeD_linear ..).map_smul]; rfl
  · intro l hl e d hd m i X j
    have key : R.oil c f' l d m = (m.map a).prod • R.oil c f l d m := by
      funext t
      exact congrFun (congrFun (((h.law hl).filters h'.fine mask (brush a hm)).2 hd m) t) 0
    simp only [Hue.index, Hue.ink, Drive.rotor]
    rw [key, (c.decodeB_linear ..).map_smul]; rfl

end Ready

/-! ## Wages -/

omit [Zoom] [Request] [Design] [Forecast] in
private theorem sub_support {A : Type} [AddCommGroup A] {x y : A} {P : Prop}
    (hx : x ≠ 0 → P) (hy : y ≠ 0 → P) (h : x - y ≠ 0) : P := by
  by_cases e : x = 0
  · exact hy (fun e' => h (sub_eq_zero.mpr (e.trans e'.symm)))
  exact hx e

private theorem spray_sub {m} {x y : Beat → MF}
    (a : b.Spray s r w m x) (u : b.Spray s r w m y) :
    b.Spray s r w m (x-y) where
  lifts := a.lifts.sub u.lifts
  allowed i := sub_support (a.allowed i) (u.allowed i)
  stored i X := sub_support (a.stored i X) (u.stored i X)
  cane i :=
    let x := a.cane i
    let y := u.cane i
    {
      reg := x.reg.sub y.reg
      flo := x.flo.sub y.flo
      hard := fun e => Hard.sub (x.hard e) (y.hard e)
      soft := fun e _ _ p q t => (x.soft e _ _ p q t).sub (y.soft e _ _ p q t)
      sector := sub_support x.sector y.sector
    }

namespace Ready

variable {W : Wage b}

private theorem split_net (W : Wage b) (s : Stage) (c : Chamber) (d) (p) (m) :
    W.net s c d 0 + p + W.net s c 0 m = W.net s c d m + p := by
  rw [add_right_comm, ← W.net_add, add_zero, zero_add]

private theorem eta (c : Chamber) : 0 ≤ c.eta := by
  eprice [c.z.f_pos]

variable (h : Ready R c r w f)
include h

private theorem small_fee : c.silent.fee + s.fy 10 ≤ hotFee s / 8 := by
  rw [h.mint.fee, h.currency.future]
  eprice [s.weight_pos]

private theorem spare : s.fy 10 + 1000 * c.silent.w ≤ c.silent.fee := by
  rw [h.mint.w, h.mint.fee, h.currency.future]
  eprice [s.weight_pos]

private theorem premium : c.silent.Premium (fun d => W.net s c d 0) (20 * c.eta) := by
  intro i e
  beta_reduce
  rw [show MI.basis (Sum.inr i) = Degree.ofStamp i from rfl, W.net_stamp]
  have le : 2 * c.silent.fee ≤ hotFee s := by
    rw [h.mint.fee, h.currency.future]; eprice [s.weight_pos]
  suffices stamp c i + 20 * c.eta ≤ c.silent.cost i by linarith
  unfold stamp
  split
  next n =>
    apply le_trans _ (h.mint.txn_cost n)
    norm_num [Chamber.p, Year.p]
    eprice [c.z.f_pos]
  next n =>
    apply le_trans _ (h.mint.solo_cost ⟨e, n⟩)
    norm_num [Year.cheap, Year.p]
    eprice [c.z.f_pos]

private theorem budget : c.silent.Budget (fun d => W.net s c d 0) where
  add _ _ _ := by rw [← W.net_add, zero_add]
  wave e := (le_add_of_nonneg_right (by linarith [eta c])).trans (h.premium e)

private theorem salary (pay : Pay s c W (hotFee s / 8) f) :
    Salary c.silent (fun d => W.net s c d 0) (fun m => W.net s c 0 m) 0 (R.draw c f).g := by
  intro d hd nd m
  rw [split_net, add_zero]
  intro t a
  rw [g, positive R c f nd]
  refine iso_pull_price _ (Price.add ?_ ?_)
  · split
    next e =>
      obtain ⟨rfl, rfl⟩ := e
      rw [W.net_token, Wage.bill, show W.token s .venue = 0 from rfl, ite_eq_left rfl, zero_add]
      obtain ⟨_, sp⟩ := h.seed
      have le : c.silent.fee ≤ hotFee s := by
        rw [h.mint.fee, h.currency.future]
        eprice [s.weight_pos]
      exact (sp.extra_price t).mono ((by linarith : _ ≤ Studio.hot c.z).trans c.hot_le)
    exact .zero
  · split
    · exact (h.harvest.price (h.seeds hd m) (p := _ + _) (fun e => pay e d m hd)).mono
        (by linarith [h.small_fee])
    exact .zero

omit [Zoom] [Request] [Design] [Forecast] h in
private theorem via {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [Prices B] [PriceGroup B] {F G : A → B} {x y : A} {p q : ℝ}
    (diff : G (x-y) = G x - G y) (chg : Price p (F x - G x))
    (lip : Price p (G (x-y))) (le : q ≤ p) :
    Price q (F x - G y) := by
  rw [diff] at lip
  rw [← sub_add_sub_cancel (F x) (G x) (G y)]
  exact (chg.add lip).mono le

variable {R' : Drive s b} {f' : Data c b} {z : ℝ}
variable (pay : Pay s c W (hotFee s / 8) f)
include pay
set_option synthInstance.maxSize 1000

private theorem salary_diff (h' : Ready R' c r w f')
    (delta : Pay s c W (hotFee s / 8 + z) (f - f'))
    (near : ∀ m, m.card ≤ cap c → Chamber.PhaseNear s R.speed R'.speed m z) :
    Salary c.silent (fun d => W.net s c d 0) (fun m => W.net s c 0 m) z (fun d m t a =>
        (R.draw c f).g d m t a - (R'.draw c f').g d m t a) := by
  intro d hd nd m t a
  beta_reduce
  by_cases e : Count b d m
  case neg =>
    rw [h.support hd e, h'.support hd e, sub_self]
    exact .zero
  rw [g, g, ← iso_pull_sub, positive R c f nd, positive R' c f' nd, add_sub_add_left_eq_sub,
    split_net]
  apply iso_pull_price
  split
  · have first : Price (W.net s c d m + hotFee s / 8) (fun i => f i d m) :=
      fun i => pay i d m hd
    unfold insert
    refine via ((c.encode_linear ..).map_sub ..)
      (h.harvest.lip (h.seeds hd m) first (near m (e.card_le.trans hd))) ?_
      (by linarith [h.small_fee])
    refine h'.harvest.price (k := d.size)
      ⟨fun i => spray_sub (h.bundle.spray i _ _ hd) (h'.bundle.spray i _ _ hd),
       fun _ => e.card_le⟩ ?_
    rw [add_assoc]
    exact fun i => delta i d m hd
  · rw [sub_self]; exact .zero

variable [RawTheory] [IntegrationTheory] [GenericTheory] [GhostTheory]
variable {l : b.Wave → K}

private theorem receipt (hl : Rot s b l) :
    (R.draw c f).Receipt (Drive.spin l) (fun d => W.net s c d 0) (fun m => W.net s c 0 m) (20 * c.eta) :=
  (h.law hl).receipt h.budget
    (fun m n => by simpa only [zero_add] using W.net_add s c 0 0 m n)
    (h.salary pay) h.premium

variable {m : Ink b.Wave}

theorem fuel_pay (hd : d.size ≤ cap c) :
    Price (W.net s c d m + 10 * c.eta + s.fy 10) (R.fuel c f d m) := by
  by_cases nd : d = 0
  · subst d; rw [h.dry_fuel hd (fun _ => rfl)]; exact .zero
  have got := (h.receipt pay stillness).corr hd nd m
  rw [split_net] at got
  exact fun t => ((got.apply t).apply 0).mono
    (by linarith [eta c, h.spare, h.mint.fee_bound, h.mint.w_pos])

theorem oil_pay (hl : Rot s b l) (hd : d.size ≤ cap c) :
    Price (W.net s c d m + 10 * c.eta + s.fy 10) (R.oil c f l d m) := by
  by_cases nd : d = 0
  · subst d; rw [h.dry_oil hl hd (fun _ => rfl)]; exact .zero
  have got := (h.receipt pay hl).fee hd nd m
  rw [split_net] at got
  exact fun t => ((got.apply t).apply 0).mono (by linarith [eta c, h.spare])

theorem earns : Earns s c W (10*c.eta) (R.spill c f) (R.rotor c f) where
  spill := by
    intro e d m hd
    have p := h.harvest.decoderD.price (m := m) (h.lifts_fuel hd m) (h.fuel_pay pay hd)
    rw [add_sub_cancel_right] at p
    exact p.apply e
  rotor l hl := by
    intro e d m hd
    have p := h.harvest.decoderB.price (m := m) (h.lifts_oil hl hd m) (h.oil_pay pay hl hd)
    rw [add_sub_cancel_right] at p
    exact p.apply e

variable (h' : Ready R' c r w f') (pay' : Pay s c W (hotFee s / 8) f')
  (delta : Pay s c W (hotFee s / 8 + z) (f-f'))
  (near : ∀ m, m.card ≤ cap c → Chamber.PhaseNear s R.speed R'.speed m z)
include h' pay' delta near

private theorem joint_diff (hl : Rot s b l) (hd : d.size ≤ cap c) :
    Price (W.net s c d m + 10 * c.eta + s.fy 10 + z) (R.fuel c f d m - R'.fuel c f' d m) ∧
    Price (W.net s c d m + 10 * c.eta + s.fy 10 + z) (R.oil c f l d m - R'.oil c f' l d m) := by
  by_cases nd : d = 0
  · have dry : d.Dry := nd.symm ▸ (show (0 : Degree (Stamp c)).Dry from fun _ => rfl)
    rw [h.dry_fuel hd dry, h'.dry_fuel hd dry, h.dry_oil hl hd dry, h'.dry_oil hl hd dry,
      sub_self, sub_self]
    exact ⟨.zero, .zero⟩
  obtain ⟨a, b⟩ := (h.receipt pay hl).lip h'.fine (h'.salary pay') (h.salary_diff pay h' delta near)
  have pa := a hd nd m
  have pb := b hd nd m
  rw [split_net] at pa pb
  exact ⟨fun t => ((pa.apply t).apply 0).mono
    (by linarith [eta c, h.spare, h.mint.fee_bound, h.mint.w_pos]),
    fun t => ((pb.apply t).apply 0).mono (by linarith [eta c, h.spare])⟩

theorem lip [HullTheory] : Earns s c W (10*c.eta + z)
    (R.spill c f - R'.spill c f') (R.rotor c f - R'.rotor c f') where
  spill := by
    intro e d m hd
    suffices Price (W.net s c d m + (10*c.eta + z))
        (c.decodeD s R.speed m (R.fuel c f d m) -
         c.decodeD s R'.speed m (R'.fuel c f' d m)) from this.apply e
    by_cases ex : Count b d m
    · exact via ((c.decodeD_linear ..).map_sub ..)
        (h.harvest.decoderD.lip (h.bundled hd m) (h.fuel_pay pay hd)
          h'.warm.speed (near m (ex.card_le.trans hd)))
        (h'.harvest.decoderD.price
          (fun t => (h.lifts_fuel hd m t).sub (h'.lifts_fuel hd m t))
          (h.joint_diff pay h' pay' delta near stillness hd).1)
        (by linarith)
    · rw [h.no_fuel hd ex, h'.no_fuel hd ex, (c.decodeD_linear ..).map_zero,
        (c.decodeD_linear ..).map_zero, sub_self]
      exact .zero
  rotor l hl := by
    intro e d m hd
    suffices Price (W.net s c d m + (10*c.eta + z))
        (c.decodeB s R.speed m (R.oil c f l d m) -
         c.decodeB s R'.speed m (R'.oil c f' l d m)) from this.apply e
    by_cases ex : Count b d m
    · exact via ((c.decodeB_linear ..).map_sub ..)
        (h.harvest.decoderB.lip (h.tied hl hd m) (h.oil_pay pay hl hd)
          h'.warm.speed (near m (ex.card_le.trans hd)))
        (h'.harvest.decoderB.price
          (fun t => (h.lifts_oil hl hd m t).sub (h'.lifts_oil hl hd m t))
          (h.joint_diff pay h' pay' delta near hl hd).2)
        (by linarith)
    · rw [h.no_oil hl hd ex, h'.no_oil hl hd ex, (c.decodeB_linear ..).map_zero,
        (c.decodeB_linear ..).map_zero, sub_self]
      exact .zero

end Ready
end Amber
end

/-! ## Contract -/

theorem makeAmberTheory [Request] [Design] [Forecast] [LoaderTheory]
    [RawTheory] [IntegrationTheory] [GenericTheory] [GhostTheory]
    [HullTheory] [RoomTheory] [FaintTheory] :
    AmberTheory where
  clear warm tier bundle :=
    let h := Amber.ready warm tier bundle
    { spill := h.spill
      stored := h.stored
      rotor := fun _ hl => ⟨h.rotor hl, h.holster hl⟩
      lifts := h.rotating
      earns := fun p => h.earns p
      lip := fun hw b p q u v => h.lip p (Amber.ready hw tier b) q u v
      mirror := h.mirror
      dye := fun _ b => h.dye (Amber.ready warm tier b) _ }

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Pod.makeAmberTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod
