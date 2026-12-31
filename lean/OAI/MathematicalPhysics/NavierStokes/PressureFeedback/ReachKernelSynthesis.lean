module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Slot
public import OAI.Analysis.AsymptoticField.Glue
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Ports.Timing
public import OAI.Analysis.AsymptoticField.Thicken
public import OAI.Analysis.AsymptoticField.Step
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PlayDefinition
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Rolling up local pieces

A station and the legs before it (Paper III complete paths).

Choose a station gate, index `k`. On each launch path through that depth we
place the pieces: first that leg, then the part of each later leg from its
gate on, and finally the analogous part from the station. The itinerary
through the rest of the slot is internal to the station.

Here are the timeline, function stitching and suffix consensus lemmas.
Notably, equality of pieces just at each overlap collar suffices; there
is no requirement to relate them on the earlier intersections of their
time domains.

Then we put weights on the itinerary for emission accounting.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback

open Analysis.AsymptoticField Set LaunchDepth Cadence Ports
open scoped FastCol

variable [Scale] [p : Params]

/-! ## Track domains, restricted clocks -/

namespace LaunchDepth.Track
variable (c : LaunchDepth.Track) (i : ℕ)

theorem open_path : OpenRep (path c i) := openRep_thicken_Ici (Real.exp_pos _) _
theorem ord_path : (path c i).OrdConnected := ordConnected_thicken ordConnected_Ici

theorem open_suffixBand : OpenRep (suffixBand c i) :=
    openRep_thicken_Ici (Real.exp_pos _) _
theorem ord_suffixBand : (suffixBand c i).OrdConnected :=
    ordConnected_thicken ordConnected_Ici

theorem open_toGate : OpenRep (toGate c i) := openRep_thicken_Iic (Real.exp_pos _) _
theorem ord_toGate : (toGate c i).OrdConnected :=
    ordConnected_thicken ordConnected_Iic

theorem open_shortBand : OpenRep (shortBand c i) :=
    openRep_thicken_Icc (Real.exp_pos _) _ _
theorem ord_shortBand : (shortBand c i).OrdConnected :=
    ordConnected_thicken ordConnected_Icc

theorem open_joinBand : OpenRep (joinBand c i) :=
    openRep_thicken_Icc (Real.exp_pos _) _ _
theorem ord_joinBand : (joinBand c i).OrdConnected :=
    ordConnected_thicken ordConnected_Icc

theorem open_pairBand : OpenRep (pairBand c i) :=
    openRep_thicken_Icc (Real.exp_pos _) _ _
theorem ord_pairBand : (pairBand c i).OrdConnected :=
    ordConnected_thicken ordConnected_Icc

theorem open_screen : OpenRep (screen c i) :=
    hours_openRep.inter (open_path c i)
theorem ord_screen : (screen c i).OrdConnected :=
    hours_ord.inter (ord_path c i)

end LaunchDepth.Track

namespace Ports.Dial.OK

variable [HarmonicTransfer.FarApart] {c : Track} {d : Dial} {i : ℕ}
variable (hd : d.OK)
include hd

theorem same_collar {t s} (ht : t ∈ hours) (h : d.clock.same t s) :
    ‖s - t‖ < Cadence.collar :=
  (lt_of_le_of_lt h (hd.span_small ht)).trans (by tfast)

theorem pairBand (s : Seasons c) (hi : i < c.m) :
    (d.clock.restrict (Track.pairBand c i)).OK :=
  hd.clock.restrict (Track.open_pairBand c i) (s.pair hi) fun ht h =>
    mem_thicken_of_close ht (hd.same_collar (s.pair hi ht) h)

theorem screen (c : Track) (i : ℕ) :
    (d.clock.restrict (Track.screen c i)).OK :=
  hd.clock.restrict (Track.open_screen c i) inter_subset_left fun ht h =>
    ⟨hd.same_hours ht.1 h, mem_thicken_of_close ht.2 (hd.same_collar ht.1 h)⟩

end Ports.Dial.OK

/-! ## The itinerary -/

namespace SupplementaryPaths

/-- A schedule truncated at station k. -/
structure Roll where
  c : LaunchDepth.Track
  k : ℕ

namespace Roll

variable (r : Roll)

structure OK (W ε : ℝ) : Prop extends Timed r.c W ε where
  le : r.k ≤ r.c.m
  route : (Track.Routing r.c) W ε
  season : Seasons r.c

section
open BufferedCylinder

variable [Day] [Hall] [Encore] [Act] [GridOK] [Calendar] [Routes]

theorem ok₁ {i} (hi : i ≤ t1.m) : OK ⟨t1, i⟩ aperture scoreErr :=
  ⟨GridOK.timed₁, hi, Routes.routes₁, Calendar.one⟩

theorem ok₂ {i} (hi : i ≤ t2.m) : OK ⟨t2, i⟩ encoreW 1 :=
  ⟨GridOK.timed₂, hi, Routes.routes₂, Calendar.two⟩
end

/-- Domain of the piece beginning at i. -/
def piece (i : ℕ) : Set 𝓡 :=
  if i < r.k then (Track.pairBand r.c) i else (Track.screen r.c) i

/-- Times when path i uses piece j (`i ≤ j ≤ k`). -/
def patch (i j : ℕ) : Set 𝓡 :=
  if i = j then r.piece j else r.piece j ∩ (Track.suffixBand r.c) j

theorem open_piece (i) : OpenRep (r.piece i) := by
  unfold piece
  split
  · exact Track.open_pairBand r.c i
  exact Track.open_screen r.c i

theorem open_patch (i j) : OpenRep (r.patch i j) := by
  unfold patch
  split
  · exact r.open_piece _
  exact (r.open_piece _).inter (Track.open_suffixBand r.c _)

variable {r} {i j l : ℕ} {t : 𝓡}

theorem leg (h : i < r.k) : r.piece i = (Track.pairBand r.c) i := ite_eq_left h

theorem station (r : Roll) : r.piece r.k =
    (Track.screen r.c) r.k := ite_eq_right (lt_irrefl _)

theorem self (r : Roll) (i) : r.patch i i = r.piece i := ite_eq_left rfl

theorem patch_piece : r.patch i j ⊆ r.piece j := by
  unfold patch
  split
  · exact Subset.rfl
  exact inter_subset_left

theorem patch_suffix (h : i < j) : r.patch i j ⊆ (Track.suffixBand r.c) j := by
  rw [patch, ite_eq_right h.ne]
  exact inter_subset_right

theorem mem_patch (a : t ∈ r.piece j) (b : t ∈ (Track.suffixBand r.c) j) :
    t ∈ r.patch i j := by
  unfold patch; split
  · exact a
  exact ⟨a, b⟩

theorem piece_local {s : 𝓡} (a : t ∈ r.piece i) (b : s ∈ hours)
    (d : ‖s - t‖ < Cadence.collar) : s ∈ r.piece i := by
  by_cases hi : i < r.k
  · rw [leg hi] at a ⊢
    exact mem_thicken_of_close a d
  rw [piece, ite_eq_right hi] at a ⊢
  exact ⟨b, mem_thicken_of_close a.2 d⟩

theorem patch_local {s : 𝓡} (a : t ∈ r.patch i j) (b : s ∈ hours)
    (d : ‖s - t‖ < Cadence.collar) : s ∈ r.patch i j := by
  have k := piece_local (patch_piece a) b d
  by_cases hij : i = j
  · rwa [patch, ite_eq_left hij]
  rw [patch, ite_eq_right hij] at a ⊢
  exact ⟨k, mem_thicken_of_close a.2 d⟩

namespace OK

variable {W ε : ℝ} (h : r.OK W ε)
include h

theorem le_m (hi : i ≤ r.k) : i ≤ r.c.m := hi.trans h.le

theorem start_short (hi : i ≤ r.k) : r.c.start i ∈ (Track.shortBand r.c) i :=
  subset_thicken (Real.exp_pos _) (left_mem_Icc.mpr (h.laws.start_lt (h.le_m hi)).le)

theorem short_piece (hi : i ≤ r.k) : (Track.shortBand r.c) i ⊆ r.piece i := by
  by_cases hil : i < r.k
  · rw [leg hil, h.route.pair_union (hil.trans_le h.le)]
    exact subset_union_left
  rw [piece, ite_eq_right hil]
  intro t ht
  exact ⟨h.season.short (h.le_m hi) ht,
    ((h.route.short (h.le_m hi)) ▸ ht : t ∈
      (Track.path r.c) i ∩ (Track.toGate r.c) i).1⟩

theorem start_piece (hi : i ≤ r.k) : r.c.start i ∈ r.piece i :=
  h.short_piece hi (h.start_short hi)

theorem piece_screen : r.piece i ⊆ (Track.screen r.c) i := by
  unfold piece
  split
  · next hi =>
      intro t ht
      refine ⟨h.season.pair (hi.trans_le h.le) ht, ?_⟩
      rw [h.route.pair (hi.trans_le h.le)] at ht
      exact ht.1
  exact Subset.rfl

theorem enter (hij : i ≤ j) (hj : j ≤ r.k) :
    (Track.suffixBand r.c) j ⊆ (Track.path r.c) i := by
  rw [h.route.path (h.le_m (hij.trans hj))]
  exact (h.route.suffix_anti hij (h.le_m hj)).trans subset_union_right

theorem patch_screen (hij : i ≤ j) (hj : j ≤ r.k) :
    r.patch i j ⊆ (Track.screen r.c) i := by
  rcases hij.eq_or_lt with rfl | hij
  · exact patch_piece.trans h.piece_screen
  exact fun _ a => ⟨(h.piece_screen (patch_piece a)).1, h.enter hij.le hj (patch_suffix hij a)⟩

omit h in
/-- On a suffix, patches of a later path are patches of the first. -/
theorem next_patch (hjl : j ≤ l)
    (a : t ∈ (Track.suffixBand r.c) j) (b : t ∈ r.patch j l) :
    t ∈ r.patch i l :=
  mem_patch (patch_piece b) (hjl.eq_or_lt.elim (fun e => e ▸ a) (fun k => patch_suffix k b))

/-- Find a piece, prioritizing the earlier piece at overlaps. -/
theorem cover_first (hi : i ≤ r.k) (a : t ∈ (Track.screen r.c) i) :
    ∃ j, i ≤ j ∧ j ≤ r.k ∧ t ∈ r.patch i j ∧ (i < j → t ∉ (Track.toGate r.c) j) := by
  induction hi using Nat.decreasingInduction with
  | self =>
    exact ⟨_, le_rfl, le_rfl, by rwa [self, station], fun e => (lt_irrefl _ e).elim⟩
  | @of_succ i hi ih =>
    by_cases c : t ∈ (Track.toGate r.c) (i + 1)
    · refine ⟨_, le_rfl, Nat.le_of_succ_le hi, ?_, fun e => (lt_irrefl _ e).elim⟩
      rw [self, leg hi, h.route.pair (h.le_m hi)]
      exact ⟨a.2, c⟩
    have d := (h.route.split _ _).resolve_left c
    obtain ⟨j, u, v, w, e⟩ := ih ⟨a.1, h.enter le_rfl hi d⟩
    refine ⟨_, Nat.le_of_succ_le u, v, next_patch u d w, fun _ => ?_⟩
    exact u.eq_or_lt.elim (fun l => l ▸ c) e

theorem cover (hi : i ≤ r.k) (a : t ∈ (Track.screen r.c) i) :
    ∃ j, i ≤ j ∧ j ≤ r.k ∧ t ∈ r.patch i j := by
  obtain ⟨j, u, v, w, -⟩ := h.cover_first hi a
  exact ⟨j, u, v, w⟩

theorem cover_patch (hi : i ≤ r.k) :
    (Track.screen r.c) i ⊆ ⋃ j : Icc i r.k, r.patch i j := by
  intro t ht
  obtain ⟨j, a, b, c⟩ := h.cover hi ht
  exact mem_iUnion.mpr ⟨⟨j, a, b⟩, c⟩

/-- Distinct pieces on one path can only meet on an adjacent collar. -/
theorem cross (hij : i ≤ j) (hjl : j < l) (hl : l ≤ r.k)
    (a : t ∈ r.patch i j) (b : t ∈ r.patch i l) :
    j + 1 = l ∧ ‖t - r.c.gate l‖ < Cadence.collar := by
  have c := patch_piece a
  have d := patch_suffix (hij.trans_lt hjl) b
  rw [leg (hjl.trans_le hl), h.route.pair (hjl.trans_le (h.le_m hl))] at c
  rcases (Nat.succ_le_of_lt hjl).eq_or_lt with rfl | k
  · exact ⟨rfl, (h.route.gate_overlap _ _).mp ⟨c.2, d⟩⟩
  exact (Set.disjoint_left.mp (h.route.disjoint k (h.le_m hl)) c.2 d).elim

theorem collar_short (hi : i ≤ r.k) (ht : ‖t - r.c.gate i‖ < Cadence.collar) :
    t ∈ (Track.shortBand r.c) i :=
  ⟨_, right_mem_Icc.mpr (h.laws.start_lt (h.le_m hi)).le, ht⟩

theorem collar_leg (hi : i < r.k) (ht : ‖t - r.c.gate (i + 1)‖ < Cadence.collar) :
    t ∈ (Track.pairBand r.c) i :=
  ⟨_, right_mem_Icc.mpr ((h.laws.start_lt (h.le_m hi.le)).trans
    (h.laws.gate_lt (Nat.lt_succ_self i) (h.le_m hi))).le, ht⟩

theorem collar_patch (hi : i ≤ r.k) (ht : ‖t - r.c.gate i‖ < Cadence.collar) :
    t ∈ r.patch j i :=
  mem_patch (h.short_piece hi (h.collar_short hi ht)) ⟨_, le_rfl, ht⟩

theorem collar_left (hi : i < r.k) (ht : ‖t - r.c.gate (i + 1)‖ < Cadence.collar) :
    t ∈ r.patch j i :=
  mem_patch ((leg hi).symm.subset (h.collar_leg hi ht))
    ⟨_, (h.laws.gate_lt (Nat.lt_succ_self i) (h.le_m hi)).le, ht⟩

theorem play_patch (hij : i ≤ j) (hj : j ≤ r.k) (a : t ∈ r.patch i j) :
    (Track.play r.c i).Same (Track.play r.c j) t := by
  rcases hij.eq_or_lt with rfl | hi
  · exact .refl ..
  have m := patch_suffix hi a
  have l := h.le_m hj
  exact (h.route.play_suffix (hi.le.trans l) (h.route.suffix_anti hi.le l m)).trans
    (h.route.play_suffix l m).symm

end OK

/-! ## Joining -/

/-- First piece used at a given time; arbitrary value if uncovered. -/
def select (r : Roll) (i : ℕ) (t : 𝓡) :=
  sInf {j | i ≤ j ∧ j ≤ r.k ∧ t ∈ r.patch i j}

variable {X E : Type} {Ω : Set X} {W ε : ℝ}

/-- Use the selected pieces along each launch path. -/
def join (r : Roll) (y : ℕ → 𝓡 × X → E) (i : ℕ) (p : 𝓡 × X) :=
  y (r.select i p.1) p

/-- Agreement hypothesis for joining path i. -/
def MatchFrom (r : Roll) (Ω : Set X) (y : ℕ → 𝓡 × X → E) (i : ℕ) : Prop :=
  ∀ j, i ≤ j → j < r.k →
    ∀ t, ‖t - r.c.gate (j + 1)‖ < Cadence.collar → ∀ x ∈ Ω,
      y j (t, x) = y (j + 1) (t, x)

/-- Suffix synchrony on all paths. -/
def Sync (r : Roll) (Ω : Set X) (y : ℕ → 𝓡 × X → E) : Prop :=
  ∀ i j, i ≤ j → j ≤ r.k →
    EqOn (y i) (y j) ((hours ∩ (Track.suffixBand r.c) j) ×ˢ Ω)

variable {y : ℕ → 𝓡 × X → E}

theorem MatchFrom.mono (m : r.MatchFrom Ω y i) (hij : i ≤ j) :
    r.MatchFrom Ω y j :=
  fun l hjl => m l (hij.trans hjl)

theorem Sync.restrict (s : r.Sync Ω y) {k} (hk : k ≤ r.k) :
    Sync ⟨r.c, k⟩ Ω y :=
  fun i j hij hj => s i j hij (hj.trans hk)

namespace OK

variable (h : r.OK W ε)
include h

theorem patch_eq (s : r.Sync Ω y) (hij : i ≤ j) (hj : j ≤ r.k) :
    EqOn (y i) (y j) (r.patch i j ×ˢ Ω) := by
  rcases hij.eq_or_lt with rfl | hij
  · exact fun _ _ => rfl
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  exact s i j hij.le hj ⟨⟨(h.patch_screen hij.le hj ht).1, patch_suffix hij ht⟩, hx⟩

theorem select_spec (hi : i ≤ r.k) (a : t ∈ (Track.screen r.c) i) :
    i ≤ r.select i t ∧ r.select i t ≤ r.k ∧ t ∈ r.patch i (r.select i t) :=
  Nat.sInf_mem (h.cover hi a)

theorem join_patch (m : r.MatchFrom Ω y i) (hij : i ≤ j) (hj : j ≤ r.k) :
    EqOn (r.join y i) (y j) (r.patch i j ×ˢ Ω) := by
  rintro ⟨t, x⟩ ⟨a, hx⟩
  have b : r.select i t ≤ j := Nat.sInf_le ⟨hij, hj, a⟩
  change y (r.select i t) _ = _
  rcases b.eq_or_lt with rfl | b
  · exact rfl
  obtain ⟨hil, _, ht⟩ := h.select_spec (hij.trans hj) (h.patch_screen hij hj a)
  obtain ⟨rfl, hc⟩ := h.cross hil b hj ht a
  exact m _ hil (b.trans_le hj) t hc x hx

theorem join_piece (m : r.MatchFrom Ω y i) (hi : i ≤ r.k) :
    EqOn (r.join y i) (y i) (r.piece i ×ˢ Ω) := by
  rw [← self]
  exact h.join_patch m le_rfl hi

theorem join_suffix (m : r.MatchFrom Ω y i) (hij : i ≤ j) (hj : j ≤ r.k) :
    EqOn (r.join y i) (r.join y j) ((hours ∩ (Track.suffixBand r.c) j) ×ˢ Ω) := by
  rintro ⟨t, x⟩ ⟨⟨h₁, h₂⟩, hx⟩
  obtain ⟨l, a, b, c⟩ := h.cover hj (t := t) ⟨h₁, h.enter le_rfl hj h₂⟩
  exact (h.join_patch m (hij.trans a) b ⟨next_patch a h₂ c, hx⟩).trans
    (h.join_patch (m.mono hij) a b ⟨c, hx⟩).symm

theorem sync (m : r.MatchFrom Ω y 0) : r.Sync Ω (r.join y) :=
  fun i _ => h.join_suffix (m.mono (Nat.zero_le i))

variable {X₀ E₀ : ℕ → Type} [Model X X₀] [Model E E₀]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
variable [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]

theorem patch_glue (ho : OpenRep Ω) {f : 𝓡 × X → E} (hi : i ≤ r.k)
    (hf : ∀ j, i ≤ j → j ≤ r.k → RegularOn f (r.patch i j ×ˢ Ω)) :
    RegularOn f (Track.screen r.c i ×ˢ Ω) := by
  have g := regularOn_iUnion (fun j : Icc i r.k => (r.open_patch i j).prod ho)
    (fun j => hf j j.2.1 j.2.2)
  rw [← iUnion_prod_const] at g
  exact g.mono (prod_mono (h.cover_patch hi) Subset.rfl)

end OK
end Roll

/-!
## Emission weights

In long-path bookkeeping (Paper III), a readout over the whole
assembled solution must be priced incrementally, with one piece on
each leg and one piece on the comparison launch. Use a common smooth
partition, irrespective of which depth of launch makes the final
comparison. This also accounts for the shutter on the initial launch,
so the weights sum to the shutter rather than one.
-/

/-- Duration budget for switching on at a non-initial gate. Smaller
than the overlap collar. -/
def lag := cpowN (-p.S 209.7)

abbrev onset : 𝓡 := cpowN (-p.S 212)

/-- Cost allowance on a weight or blend of weights. -/
structure Mild (f : 𝓡 → 𝓡) : Prop where
  reg : Regular f
  jet (t) : JetBound {v | ‖v‖ ≤ ‖lag‖} f t 1

/-- Sequence of ramps for the launch paths. -/
abbrev Light := ℕ → 𝓡 → 𝓡

def strip (χ : Light) (i : ℕ) := χ i - χ (i + 1)

/-- Slow ramps. Initial shutter transitions early in the deployment;
later ramps transition shortly after their station gate. -/
structure Lighting (c : LaunchDepth.Track) (χ : Light) : Prop where
  mild (i) : Mild (χ i)

  deploy_after {t} : χ 0 t ≠ 0 → c.launch + lag < t
  deploy_by {t} : c.launch + onset ≤ t → χ 0 t = 1

  rise_after (i) {t} : χ (i + 1) t ≠ 0 → c.gate (i + 1) ≤ t
  rise_by (i) {t} : c.gate (i + 1) + lag ≤ t → χ (i + 1) t = 1

theorem Mild.sub {f g} (hf : Mild f) (hg : Mild g) : Mild (f - g) where
  reg := hf.reg.sub hg.reg
  jet t := ((hf.jet t).sub (hg.jet t)).mono (max_le le_rfl le_rfl)

theorem lag_pos : 0 < lag := cpowN_pos _

theorem norm_lag : ‖lag‖ = Real.exp (-p.S 209.7) := norm_cpowN _

private theorem mild_rise (x) : Mild (cramp x lag) :=
  ⟨cramp.reg x lag, fun _ => cramp.jetNorm le_rfl⟩

private theorem rise_after {x t} (h : cramp x lag t ≠ 0) : x < t :=
  not_le.mp fun k => h (cramp.left lag_pos k)

def light (c : LaunchDepth.Track) (f : 𝓡 → 𝓡) : Light
  | 0 => f
  | i + 1 => cramp (c.gate (i + 1)) lag

theorem lighting {c f} (hf : Mild f)
    (ha : ∀ t, f t ≠ 0 → c.launch + lag < t)
    (hb : ∀ t, c.launch + onset ≤ t → f t = 1) :
    Lighting c (light c f) where
  mild
    | 0 => hf
    | _ + 1 => mild_rise _
  deploy_after := ha _
  deploy_by := hb _
  rise_after _ _ h := (rise_after h).le
  rise_by _ _ h := cramp.right lag_pos h

section

open BufferedCylinder

variable [Day] [Hall]

def light₁ [Signal] := light t1 Signal.shutter

def light₂ [Encore] [Act] := light t2 (cramp (t2.launch + lag) lag)

end

variable [HarmonicTransfer.FarApart]

theorem lag_collar : ‖lag‖ < Cadence.collar := by
  rw [norm_lag, Cadence.collar]
  tfast

theorem double_lag : lag + lag < onset := by
  apply col_lt (cpowN_pos _).le
  apply lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max ..)
  rw [max_self, norm_lag, norm_cpowN]
  tfast

section

open BufferedCylinder
variable [Day] [Hall]

theorem lighting₂ [Encore] [Act] : Lighting t2 light₂ :=
  lighting (mild_rise _) (fun _ => rise_after) fun _ h =>
    cramp.right lag_pos (by rw [add_assoc]; exact (add_le_add le_rfl double_lag.le).trans h)

variable [Signal] [Appointment] [AppointmentOK] [SignalOK]

theorem lighting₁ : Lighting t1 light₁ := by
  apply lighting
  · refine ⟨SignalOK.shutter_regular, fun t => (SignalOK.shutter_jet t).mono_set ?_⟩
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right]
    refine le_trans hv ?_
    rw [norm_lag]
    tfast
  · intro t ht
    have h : lag < gap := by
      apply col_lt gap_pos.le
      rw [norm_lag, norm_gap]
      tfast
    change Day.launch + lag < t
    rw [← AppointmentOK.launch]
    exact not_le.mp fun k => ht (SignalOK.shutter_zero
      (k.trans <| add_le_add le_rfl h.le))
  · intro t ht
    apply SignalOK.shutter_one
    rw [AppointmentOK.launch]
    rwa [onset, cpowN_neg] at ht

end

theorem lag_fringe (x) : Fringe Cadence.collar (x + lag) x :=
  .ball (by simpa using lag_collar)

namespace Lighting

variable {c : LaunchDepth.Track} {W ε : ℝ} {i : ℕ} {t : 𝓡} {χ : Light}
    (h : Lighting c χ)

theorem gate_after (a : Timed c W ε) (hi : i ≤ c.m) :
    c.launch + onset < c.gate i := by
  rw [← lt_sub_iff_add_lt']
  apply col_lt (sub_pos.mpr (a.laws.launch_lt hi)).le
  rw [a.laws.norm_launch hi, a.speed, onset, norm_cpowN]
  tfast

include h

theorem full (a : Timed c W ε) (hi : i ≤ c.m) (k : c.gate i + lag ≤ t) :
    χ i t = 1 := by
  cases i with
  | zero =>
    exact h.deploy_by ((gate_after a hi).le.trans ((le_add_of_nonneg_right lag_pos.le).trans k))
  | succ i => exact h.rise_by i k

section

omit [HarmonicTransfer.FarApart]

theorem mild_strip (i) : Mild (strip χ i) :=
  (h.mild i).sub (h.mild (i + 1))

theorem open_stamp (a : c.Laws W ε) (hi : i ≤ c.m) (k : χ i t ≠ 0) :
    c.start i ≤ t ∧ (i ≠ 0 → c.gate i ≤ t) := by
  cases i with
  | zero =>
    rw [a.start_zero]
    exact ⟨(le_add_of_nonneg_right lag_pos.le).trans (h.deploy_after k).le,
      fun ne => (ne rfl).elim⟩
  | succ i =>
    have b := h.rise_after i k
    exact ⟨(a.start_lt hi).le.trans b, fun _ => b⟩

theorem path (a : c.Laws W ε) (hi : i ≤ c.m) (k : χ i t ≠ 0) :
    t ∈ (Track.path c) i :=
  subset_thicken (Real.exp_pos _) (h.open_stamp a hi k).1

end

/-- Anchored fully on any later suffix. -/
theorem full_suffix (a : Timed c W ε) {j} (hij : i < j) (hj : j ≤ c.m)
    (b : t ∈ (Track.suffixBand c) j) : χ i t = 1 := by
  apply h.full a (hij.trans_le hj).le
  have z : Fringe Cadence.collar (c.gate j) (t - lag) :=
    (fringe_Ici b).trans (by simpa using lag_fringe (t - lag))
  refine le_sub_iff_add_le.mp (z.lower (a.laws.gate_lt hij hj) ?_).le
  rw [a.laws.norm_gate hij hj, a.speed, Cadence.collar]
  tfast

/-- Light difference can accrue only between launch and the later gate (plus lag). -/
theorem window (a : Timed c W ε) {j} (hij : i < j) (hj : j ≤ c.m) (k : (χ i - χ j) t ≠ 0) :
    t ∈ Icc (c.start i) (c.gate j + lag) := by
  have hi := hij.le.trans hj
  have l := (a.laws.gate_lt hij hj).le
  constructor
  · by_cases e : χ i t = 0
    · have d : χ j t ≠ 0 := fun f => k (sub_eq_zero.mpr (e.trans f.symm))
      exact ((a.laws.start_lt hi).le.trans l).trans ((h.open_stamp a.laws hj d).2
        (Nat.ne_zero_of_lt hij))
    exact (h.open_stamp a.laws hi e).1
  · refine le_of_not_gt fun g => k (sub_eq_zero.mpr ?_)
    exact (h.full a hi ((add_le_add l le_rfl).trans g.le)).trans (h.full a hj g.le).symm

theorem pair (a : Timed c W ε) (hi : i < c.m) (k : strip χ i t ≠ 0) :
    t ∈ (Track.pairBand c) i := by
  obtain ⟨b, d⟩ := h.window a (Nat.lt_succ_self _) hi k
  have l := (a.laws.gate_lt (Nat.lt_succ_self _) hi).le
  exact (mem_thicken_Icc (Real.exp_pos _) ((a.laws.start_lt hi.le).le.trans l)).mpr
    ⟨.le b, (lag_fringe _).of_le d⟩

end Lighting

end SupplementaryPaths
end PressureFeedback

end

end OAI.MathematicalPhysics.NavierStokes
