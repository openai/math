module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Cape
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Through scores in the activation scenery

The binder's merged footprint corresponds, at the heights we care about,
to taking the union. In disk lanes, from rank three, it even absorbs
the chordal score at these tests. Here are mechanisms for proving
the activation criteria for these scores, reducing to checks in each
sector.

We also do the simpler checks of rigid-motion symmetry, as needed for
the overall year credentials.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Tracks

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped KArith
open Ultra ZoomCalc D.Geo Rotate DSL Set

variable [Zoom]

/-! ## Disk -/

theorem radius_nonneg (x : K4) : 0 ≤ Hall.radius x :=
  K.sqrt_nonneg _

theorem radius_sq (x : K4) :
    Hall.radius x ^ 2 = x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  change K.sqrt (_ ⬝ᵥ _) ^ 2 = _
  rw [K.sq_sqrt, dotProduct, Fin.sum_univ_three]
  · simp only [sq]; rfl
  · exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem disk_formula (x : K4) :
    diskScore x = min 20 (max (-20) (20 * (17 - Hall.radius x ^ 2))) := by
  rw [radius_sq, ← sub_sub, ← sub_sub]
  rfl

theorem disk_az (t z : K) (x : K4) :
    diskScore ((Iso.az t z).pos x) = diskScore x := by
  rw [disk_formula, Iso.breeze_radius, ← disk_formula]

/-- Infinitesimal errors don't count on our standard-part tests. -/
theorem lap_of_high {x y : K} (h : High 0 (x-y)) : Lap 1 x y := by
  intro r hr
  have s : 0 ≤ K.real r := by simpa only [map_zero] using K.real_strictMono.monotone hr.le
  have g := h.abs_lt (ExactPrice.real hr.ne').low
  rw [abs_of_nonneg s] at g
  rw [abs_one, mul_one, add_comm]
  exact sub_le_iff_le_add.mp ((le_abs_self _).trans g.le)

theorem disk_deep {x : K4} (hx : Hall.radius x ≤ 4) :
    diskScore x = 20 := by
  rw [disk_formula]
  refine min_eq_left (le_max_of_le_right ?_)
  karith [pow_le_pow_left₀ (radius_nonneg _) hx 2]

theorem disk_far {x : K4} (hx : 4.5 ≤ Hall.radius x) :
    diskScore x = -20 := by
  rw [disk_formula, max_eq_left, min_eq_right (by norm_num)]
  karith [pow_le_pow_left₀ (by norm_num) hx 2]

theorem neg_twenty {h : ℝ} (hh : -10 ≤ h) : ¬ AtLeast (-20) h :=
  AtLeast.not_of_lt (by rw [map_neg, map_ofNat]) ((show (-20 : ℝ) < -10 by norm_num).trans_le hh)

/-- Stability even on the dropping edge. -/
theorem disk_stable {x y : K4} (hd : High 0 (y-x)) {h : ℝ} (hh : -10 ≤ h)
    (ha : AtLeast (diskScore x) h) :
    AtLeast (diskScore y) h := by
  have hx : Hall.radius x < 4.5 := by
    by_contra! he
    rw [disk_far he] at ha
    exact neg_twenty hh ha
  have sqs (i : Fin 3) : High 0 (y i.succ ^ 2 - x i.succ ^ 2) := by
    have hp := Breeze.price_of_radius (hx.le.trans (by norm_num)) i
    have hq : High 0 (y i.succ - x i.succ) := high_pi_iff.mp hd _
    have hp' := hp.add hq.price
    rw [add_sub_cancel] at hp'
    have he := (hp'.add hp).mul_high hq
    rwa [← sq_sub_sq, add_zero] at he
  have diff : High 0 (Hall.radius y ^ 2 - Hall.radius x ^ 2) := by
    rw [radius_sq, radius_sq, add_sub_add_comm, add_sub_add_comm (y 1 ^ 2)]
    exact ((sqs 0).add (sqs 1)).add (sqs 2)
  rw [disk_formula, AtLeast.min_iff, AtLeast.max_iff] at ha ⊢
  refine ⟨ha.1, ha.2.imp_right (fun g => g.trans (lap_of_high ?_))⟩
  rw [← mul_sub, sub_sub_sub_cancel_left]
  simpa only [zero_add] using (Price.ofNat 20).mul_high diff

/-! ## Score sheets -/

variable [Request] [Design] [Forecast] (b : Brochure)

/-- Chord sector. -/
def chord [Widget] : Sounding :=
  let f := Widget.flagsK b.print.hall b.print.year
  fun shell => match shell with
    | false => f.through
    | true => f.envelope

abbrev FoamFor [Widget] := Foam b.hall.ann b.slip.dial (chord b)

abbrev chordTest [Widget] := Reached (chord b)

variable [Relay.Loom]

def relay (j : ℤ) (v : K) :=
  (Relay.Loom.atlasK b.print (b.ledger v)).through j

/-- The solo contribution of the outer sector in a late-rank score.
Used only from rank three. -/
def shingle (j : ℤ) (v : K) (x : K4) :=
  if b.hall.lane = .main then relay b j v x else diskScore x

def brink (j : ℤ) (h : ℝ) (v : K) (x : K4) : Prop :=
  3 ≤ j ∧ AtLeast (shingle b j v x) h

variable [Widget]

/-- Defeq `b.through` (`false`) and `b.envelope` (`true`). -/
def score (shell : Bool) (j : ℤ) (v : K) (x : K4) :=
  mergeScore b.hall.lane j x (chord b shell j x) (relay b j v x)

/-- In a footprint. -/
abbrev Across (shell : Bool) (j : ℤ) (h : ℝ) (v : K) (x : K4) :=
  AtLeast (score b shell j v x) h

theorem base {j} (hj : j < 3) (shell v x) :
    score b shell j v x = chord b shell j x := ite_eq_left hj

theorem bottom (hf : FoamFor b) {j} (hj : j < 0) (shell v x) :
    score b shell j v x = -20 := by
  rw [base b (show j < 3 by omega), hf.bottom shell hj]

theorem period (hf : FoamFor b) {e : Spacing K} {j : ℤ}
    (hp : b.hall.lane = .main → 3 ≤ j → azPeriod e b.hall.mz (relay b j))
    (shell) :
    azPeriod e b.hall.mz (score b shell j) := by
  intro v v' t z ht hz x
  have h : chord b shell j ((Iso.az t z).pos x) = chord b shell j x := by
    rw [az_pos, hf.time, hf.rot]
  unfold score mergeScore
  rw [h, disk_az]
  split_ifs with hj hl
  · rfl
  · rw [hp hl (le_of_not_gt hj) v v' t z ht hz]
  · rfl

theorem lifts (hf : FoamFor b) {j : ℤ}
    (hp : b.hall.lane = .main → 3 ≤ j → Lifts (Function.uncurry (relay b j)))
    (shell) :
    Lifts (Function.uncurry (score b shell j)) := by
  have snd : Lifts (fun p : K × K4 => p.2) := LiftsOn.id.snd
  have h := snd.post (hf.lifts shell j)
  by_cases hj : j < 3
  · exact h.congr fun _ _ => (base b hj ..).symm
  change Lifts (fun x : K × K4 => score b shell j x.1 x.2)
  simp only [score, mergeScore, ite_eq_right hj]
  by_cases hl : b.hall.lane = .main
  · simp only [ite_eq_left hl]; exact h.max (hp hl (le_of_not_gt hj))
  · simp only [ite_eq_right hl]; exact snd.post diskScore_models.lifts

/-! ## Absorption and union -/

abbrev levels := Icc (-10 : ℝ) 10

omit [Relay.Loom] in
def Absorbs : Prop :=
  b.hall.lane ≠ .main → ∀ ⦃shell j h x⦄, h ∈ levels →
    chordTest b shell j h x → AtLeast (diskScore x) h

variable {b} {shell : Bool} {i j : ℤ} {h : ℝ} {v : K} {x : K4}

theorem fork (ha : Across b shell j h v x) :
    chordTest b shell j h x ∨ brink b j h v x := by
  unfold Across score mergeScore at ha
  split_ifs at ha with hj hl
  · exact .inl ha
  · refine (AtLeast.max_iff.mp ha).imp id (fun r => ⟨le_of_not_gt hj, ?_⟩)
    rwa [shingle, ite_eq_left hl]
  · exact .inr ⟨le_of_not_gt hj, by rwa [shingle, ite_eq_right hl]⟩

theorem chord_in (hb : Absorbs b) (hh : h ∈ levels)
    (ha : chordTest b shell j h x) :
    Across b shell j h v x := by
  unfold Across score mergeScore
  split_ifs with hj hl
  · exact ha
  · exact AtLeast.max_iff.mpr (.inl ha)
  · exact hb hl hh ha

theorem brink_in (ha : brink b j h v x) : Across b shell j h v x := by
  obtain ⟨hj,ha⟩ := ha
  unfold Across score mergeScore
  rw [ite_eq_right hj.not_gt]
  unfold shingle at ha
  split_ifs at *
  · exact AtLeast.max_iff.mpr (.inr ha)
  · exact ha

/-- In the main lane, compatibility of through sets can also be
derived from compatibility on the nose. -/
theorem mono_main (hf : FoamFor b) (hm : b.hall.lane = .main)
    (hij : i ≤ j) (hr : 3 ≤ i → relay b i v x ≤ relay b j v x) :
    score b shell i v x ≤ score b shell j v x := by
  have hc := hf.mono shell hij x
  unfold score mergeScore
  rw [ite_eq_left hm, ite_eq_left hm]
  split_ifs
  · exact hc
  · exact le_max_of_le_left hc
  · omega
  · exact max_le_max hc (hr (by omega))

/-! ## Cost of the envelope -/

theorem score_mem (hf : FoamFor b) (j v x) :
    score b true j v x ∈
      Icc (score b false j v x) (score b false j v x + K.real Act.berth) := by
  have hc : chord b true j x ≤ chord b false j x + K.real Act.berth := by
    rw [Act.berth, map_inv₀, map_pow, map_ofNat, ← one_div]
    exact hf.fee j x
  have hn : 0 ≤ K.real Act.berth := by
    rw [← map_zero K.real]
    apply K.real_strictMono.monotone
    unfold Act.berth; positivity
  unfold score mergeScore
  split_ifs
  · exact ⟨hf.sub j x, hc⟩
  · exact ⟨max_le_max (hf.sub ..) le_rfl,
      max_le (hc.trans (by gcongr; exact le_max_left ..))
        ((le_max_right ..).trans (le_add_of_nonneg_right hn))⟩
  · exact ⟨le_rfl, le_add_of_nonneg_right hn⟩

theorem enter (hf : FoamFor b) (ha : Across b false j h v x) :
    Across b true j h v x :=
  AtLeast.mono ha (score_mem hf ..).1

theorem leave (hf : FoamFor b) (ha : Across b true j h v x) :
    Across b false j (h - Act.berth) v x := by
  intro r hr
  have p := (ha _ (lt_sub_iff_add_lt.mp hr)).trans (score_mem hf ..).2
  rw [map_add] at p
  exact le_of_add_le_add_right p

/-! ## Joint terrain criterion

We separate the conditions of cumulative nesting and stability into
chord and relay tests. The relay-sector conditions only apply in
the main lane; in disk lanes there is an absorption condition.

Stability need only run within some set (relevant for tests on the
future year: a lower aperture gash is out of range).

Periods are taken from a reference year, to allow deriving
simultaneous results for both years.
-/

abbrev marks := Icc (-9 : ℝ) 10
abbrev steps := Icc (-1 : ℤ) 31

omit [Request] [Design] [Forecast] [Relay.Loom] [Widget] [Zoom] in
theorem marks_sub : marks ⊆ levels :=
  Icc_subset_Icc_left (by norm_num)

structure Land (y b : Brochure) (w : ℝ) (U : Set K4) : Prop where
  foam : FoamFor b
  absorbs : Absorbs b
  width : 0 ≤ w
  chordStable {x x'} : x ∈ U → x' ∈ U → x' ∈ disc w x →
    ∀ ⦃s j h⦄, j ∈ steps → h ∈ marks →
      chordTest b s j h x → chordTest b s j h x'
  mz : b.hall.mz = y.hall.mz
  regular : b.hall.lane = .main → ∀ j ∈ steps, 3 ≤ j →
    azPeriod y.slip.time b.hall.mz (relay b j) ∧ Lifts (Function.uncurry (relay b j))
  rise : b.hall.lane = .main →
    ∀ ⦃i j h v x⦄, 3 ≤ i → i ≤ j → j ≤ 31 → h ∈ marks →
      AtLeast (relay b i v x) h → AtLeast (relay b j v x) h
  relayStable : b.hall.lane = .main →
    ∀ ⦃x x' v v'⦄, x ∈ U → x' ∈ U → (v',x') ∈ disc w (v,x) →
    ∀ ⦃j h⦄, 3 ≤ j → j ≤ 31 → h ∈ marks →
      AtLeast (relay b j v x) h → Across b false j h v' x'

namespace Land
variable {y : Brochure} {w : ℝ} {U : Set K4} (g : Land y b w U)
include g

theorem mono (hij : i ≤ j) (hj : j ≤ 31) (hh : h ∈ marks)
    (ha : Across b shell i h v x) : Across b shell j h v x := by
  rcases fork ha with hx | ⟨hi,hx⟩
  · exact chord_in g.absorbs (marks_sub hh) (AtLeast.mono hx (g.foam.mono _ hij _))
  · refine brink_in ⟨hi.trans hij, ?_⟩
    unfold shingle at *
    split_ifs at * with hl
    · exact g.rise hl hi hij hj hh hx
    · exact hx

theorem stable {x' : K4} {v' : K} (hx : x ∈ U) (hx' : x' ∈ U)
    (hd : (v',x') ∈ disc w (v,x)) (hj : j ∈ steps) (hh : h ∈ marks)
    (ha : Across b shell j h v x) : Across b shell j h v' x' := by
  have dx : x' ∈ disc w x := by rw [disc_prod] at hd; exact hd.2
  rcases fork ha with hk | ⟨hi,hk⟩
  · exact chord_in g.absorbs (marks_sub hh) (g.chordStable hx hx' dx hj hh hk)
  unfold shingle at hk
  split_ifs at hk with hl
  · have r := g.relayStable hl hx hx' hd hi hj.2 hh hk
    cases shell
    · exact r
    · exact enter g.foam r
  · refine brink_in ⟨hi, ?_⟩
    rw [shingle, ite_eq_right hl]
    exact disk_stable ((mem_disc.mp dx).mono g.width) (marks_sub hh).1 hk

theorem terrain {I : Set ℝ} (hi : I ⊆ marks) {w' : ℝ} (hw : w ≤ w') (s : Bool) :
    Act.Terrain (lattice y) w' (score b s) I U where
  lifts j hj := Tracks.lifts b g.foam (fun hl h => (g.regular hl j hj h).2) _
  period := by
    intro j hj v v' t z hz x
    rw [Act.shift_pos]
    have az := period b g.foam (fun hl h => (g.regular hl j hj h).1) s
    rw [g.mz] at az
    exact az _ _ _ _ hz.round hz.axial x
  empty := by
    intro h hh v
    apply eq_empty_of_forall_notMem
    intro x
    change ¬ AtLeast _ _
    rw [bottom b g.foam (by decide : (-1 : ℤ) < 0)]
    exact neg_twenty (marks_sub (hi hh)).1
  mono _ hij hj hh _ _ := g.mono hij hj (hi hh)
  stable hj hh hx hx' hd := g.stable hx hx' (disc_anti hw hd) hj (hi hh)

end Land

omit [Request] [Design] [Forecast] [Relay.Loom] [Widget] [Zoom] in
theorem station_mark : Act.stations ⊆ marks :=
  fun _ hh => ⟨(by norm_num : (-9 : ℝ) ≤ 0.06).trans hh.1.le, hh.2.le.trans (by norm_num)⟩

omit [Request] [Design] [Forecast] [Relay.Loom] [Widget] [Zoom] in
theorem rank_step (k : Year.Rank) : (k.val : ℤ) ∈ steps := by
  have : k.val < 32 := k.isLt
  constructor <;> omega

variable [Block] [Relay.Press] [T.Disk.Engine] [Relay.Head] [Pen.Press]

theorem Land.mantle {w w' : ℝ} (g : Land b b w univ) (hw : w ≤ w')
    (z : Brochure) (p) :
    Act.Mantle (troupe b z p).toGeography w' where
  inner _ _ _ _ _ := enter g.foam
  outer _ _ _ _ _ := leave g.foam
  stable := by
    intro k h hh v x ha x' hd
    apply g.stable (mem_univ x) (mem_univ x') _ (rank_step k) (station_mark hh)
      (show Across b true _ _ v _ from ha)
    rw [disc_prod]
    exact ⟨mem_disc_self, disc_anti hw hd⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Tracks
