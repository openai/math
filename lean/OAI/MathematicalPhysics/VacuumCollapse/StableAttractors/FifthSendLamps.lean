module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Fit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.SendGlyph

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamSafeOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClockAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic

/-!
# Inputs at print

Putting glyphs through flashes to feed the solver for the ideal
calculations. Also some elementary rules for other inputs (as
later used in the analysis of actual programs).

* A `bulb` is a normalized flash profile, i.e., the profile of one
  of the four slots (`beam`, `fast`). Use the `brushUnit` scale:
  K⁻¹ displacement factor, and furthermore suppress by 2100
  powers so that it fits the disk.
* `lamp` specializes to the actual `illuminate` choices (bias bump
  or the programmed fast glyph).
* Work with the solver's input disk `Fed`; `Floats` gives the extra support
  and motion hypotheses for a slide.
* `strand` and `dab` inject on one beam, the latter assigning sign.
  Thus `side` is the actual signed slot (on a test glyph); `lampSide`
  specializes to `illuminate` again.
  In particular `lampSide` with `brushPos` choice of signs is the
  `brushFeed` used for the ideal calculation (`brushPage`).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Accelerate FastAdditive

namespace Fifth.Send
open scoped Dominance EvRW Price
open Ep

section
variable [Epoch]

/-! ## Bulbs: normalized profile inputs -/

def bulb [Cur] (s : Spot) (v : Low) (n : ℤ) (i : BrushSlot) (J : Glyph) : Profile :=
  brushUnit • flash v (s.loom.beam i.1) i.2 n J

abbrev wick [Cur] (s : Spot) (i : BrushSlot) : Glyph := illuminate s i.1 i.2

abbrev lamp [Cur] (s : Spot) (v : Low) (n : ℤ) (i : BrushSlot) : Profile :=
  bulb s v n i (wick s i)

/-- Holds a spot, inputs and epoch in scope (`n` as phantom parameter). -/
structure Job (c : Tint) (s : ℋ Spot) (v : ℋ Low) (n : ℋ ℤ) : Prop where
  ready : Spot.Ready c s
  good : Low.Good v

/-- Ordinary disk for the bulb's glyph input. -/
abbrev Fuel (c : Tint) (i : BrushSlot) (J : ℋ Glyph) : Prop :=
  Glyph.Good c.x (if i.2 then -2000 else 0) J

omit [Epoch] in
theorem unit_mag : K.Mag (-2101) brushUnit := by
  unfold brushUnit
  dominance only

variable {s : ℋ Spot} {c : Tint} {v v' : ℋ Low} {n : ℋ ℤ}
variable {i : BrushSlot} {J J' : ℋ Glyph}

namespace Job

variable (h : Job c s v n)
include h

theorem beam (b : Bool) : Ev (s.loom.beam b ∈ fibres) :=
  h.ready.loom.mono fun h => beam_mem_fibres.mpr h

theorem uses (i : BrushSlot) :
    Ev (flashUses (s.loom.beam i.1) i.2 = true ↔ c = .act ∧ i = (true, false)) := by
  evt [h.ready.sender] with he
  have hc : c = Tint.act ↔ s.loom.sender = true := by rw [he]; cases c <;> decide
  rw [hc]
  rcases i with ⟨_|_, _|_⟩ <;> cases s.loom <;>
    simp [flashUses, Loom.beam, Fibre.doubled, Loom.sender]

theorem spout (hc : c = .act) :
    Ev ((s.loom.beam true).spout ∈ drives) := by
  evt [h.ready.sender, h.ready.loom] with he hm
  rw [hc] at he
  generalize s.loom = l at *
  cases l
  · cases he
  · exact late_mem_looms.mp hm

theorem drive_idle (hi : ¬ (c = .act ∧ i = (true, false))) (v : ℋ Low) (n : ℋ ℤ) :
    Ev (0 = flashDrive v (s.loom.beam i.1) i.2 n) :=
  (h.uses i).mono fun he => (ite_eq_right (he.not.mpr hi)).symm

theorem drive_eq (hc : c = .act) (v : ℋ Low) (n : ℋ ℤ) :
    Ev (v.drive (s.loom.beam true).spout n = flashDrive v (s.loom.beam true) false n) :=
  (h.uses (true, false)).mono fun he => (ite_eq_left (he.mpr ⟨hc, rfl⟩)).symm

variable [Ladder]

theorem drive (i : BrushSlot) :
    K.Rapid (c.shoulder - a) (if i.2 then 0 else -1000)
      (flashDrive v (s.loom.beam i.1) i.2 n) := by
  by_cases hi : c = .act ∧ i = (true, false)
  · rcases hi with ⟨rfl, rfl⟩
    refine ((h.good.drive _ (h.spout rfl) n).mono ?_ le_rfl).congr (h.drive_eq rfl _ _)
    simp only [Tint.shoulder, Tint.x, Tint.rf]
    price only
  exact Scale.Rapid.zero.congr (h.drive_idle hi _ _)

theorem lf : LFGood c.shoulder 1.008 v.lf :=
  h.good.lf.mono le_rfl (by price only [c.margin]) le_rfl

theorem wick_fuel (i : BrushSlot) : Fuel c i (wick s i) := by
  rcases i with ⟨b, _ | _⟩
  · exact bias_good.mono (by price only [c.margin]) le_rfl
  · exact (h.ready.lit b).good

private theorem data (hg : Fuel c i J) :
    FlashData c.x (if i.2 then 0 else -1000) (if i.2 then -2000 else 0)
      v.lf (flashDrive v (s.loom.beam i.1) i.2 n) J where
  lo := by price only [c.margin]
  hi := by unfold flashTop; price only [c.margin]
  lf := h.lf.mono le_rfl (by price only [c.margin]) le_rfl
  drive := (h.drive i).mono (by price only [c.margin]) le_rfl
  good := hg

variable [FlashKit]

omit [Ladder] in
private theorem law (i : BrushSlot) : FlashLaw (s.loom.beam i.1) i.2 n :=
  FlashKit.law (h.beam _) _ _

theorem rapid (hg : Fuel c i J) :
    K.Rapid (c.x - a) 80 (bulb s v n i J) := by
  refine (((h.law i).rapid (h.data hg)).smul unit_mag.bd).mono le_rfl ?_
  split <;> price

theorem lamp_rapid (i : BrushSlot) :
    K.Rapid (c.x - a) 80 (lamp s v n i) := h.rapid (h.wick_fuel i)

theorem add (hg : Fuel c i J) (hg' : Fuel c i J') :
    K.Similar (bulb s v n i (J + J')) (bulb s v n i J + bulb s v n i J') := by
  unfold bulb
  simp only [← smul_add]
  exact ((h.law i).add (h.data hg) hg').smul unit_mag.bd.modt

theorem smul (hg : Fuel c i J) {z : ℋ ℂ} (hz : K.Modt z) :
    K.Similar (bulb s v n i (z • J)) (z • bulb s v n i J) := by
  unfold bulb
  exact (((h.law i).smul (h.data hg) hz).smul unit_mag.bd.modt).congr
    (Ev.all rfl) (Ev.all (smul_comm ..))

theorem sync {τ : RefTime} (i : BrushSlot) (hv' : Low.Good v')
    (hn : τ.has (mark n)) (hf : τ.Agrees lfView v.lf v'.lf)
    (hd : c = .act → LowDrive.Sync τ v.drive v'.drive) :
    K.Similar (lamp s v n i) (lamp s v' (n + τ.epochs) i) := by
  let h' : Job c s v' (n + τ.epochs) := ⟨h.ready, hv'⟩
  refine ((h.law i).sync (h.data (h.wick_fuel i)) (h'.data (h.wick_fuel i)) hn hf ?_
    .refl).smul unit_mag.bd.modt
  intro hu
  have he := Ev.const_iff.mp (((h.uses i).and hu).mono fun h => h.1.mp h.2)
  rcases he with ⟨hc, rfl⟩
  exact (hd hc _ (h.spout hc) n hn).congr (h.drive_eq hc _ _) (h.drive_eq hc _ _)

omit [Ladder] in
private theorem cong {p p' b : ℝ} {lf lf' : ℋ LF} {d d' : ℋ Profile} (i : BrushSlot)
    (h₁ : FlashData c.x p b lf d J) (h₂ : FlashData c.x p' b lf' d' J')
    (hf : Ev (lf = lf')) (hd : K.Similar d d') (hj : K.Similar J J') :
    K.Similar (flashAux lf d (s.loom.beam i.1) i.2 n J)
      (flashAux lf' d' (s.loom.beam i.1) i.2 n J') := by
  have hfg : RefTime.here.Agrees lfView lf lf' :=
    RefTime.here_agrees.mpr fun _ _ =>
      Scale.Negl.zero.congr (hf.mono fun he => by rw [he, sub_self])
  exact ((h.law i).sync h₁ h₂ (RefTime.here_has _) hfg (fun _ => hd) hj).congr
    (Ev.all rfl) (by evt []; simp only [RefTime.here, add_zero])

theorem similar (hg : Fuel c i J) (hg' : Fuel c i J') (he : K.Similar J J') :
    K.Similar (bulb s v n i J) (bulb s v n i J') :=
  (h.cong i (h.data hg) (h.data hg') (Ev.all rfl) .refl he).smul unit_mag.bd.modt

omit [Ladder] [FlashKit] in
theorem idle (hi : i ≠ (true, false)) (hf : Ev (v.lf = v'.lf)) :
    Ev (lamp s v n i = lamp s v' n i) := by
  have d := h.drive_idle (mt And.right hi)
  evt [d v n, d v' n, hf] with hd hd' hf
  simp only [lamp, bulb, flash, ← hd, ← hd', hf]

local notation "port" => (true, false)

theorem drive_add {w : ℋ Low} (hc : c = .act)
    (hv' : Low.Good v') (hw : Low.Good w)
    (hf : Ev (w.lf = v.lf)) (hf' : Ev (w.lf = v'.lf))
    (hd : K.Similar (w.drive (s.loom.beam true).spout n)
      (v.drive (s.loom.beam true).spout n + v'.drive (s.loom.beam true).spout n)) :
    K.Similar (lamp s w n port) (lamp s v n port + lamp s v' n port) := by
  let h' : Job c s v' n := ⟨h.ready, hv'⟩
  let g : Job c s w n := ⟨h.ready, hw⟩
  have fuel := h.wick_fuel port
  have d := h.data fuel
  have d' := (h'.data fuel).drive
  unfold lamp bulb flash
  simp only [← smul_add]
  refine Scale.Similar.smul ?_ unit_mag.bd.modt
  evrw [h.drive_eq hc w n, h.drive_eq hc v n, h.drive_eq hc v' n] at hd
  refine (h.cong port (g.data fuel) { d with drive := d.drive.add d' } hf hd .refl).trans ?_
  refine ((h.law port).drive_add d d'
    ((h.uses port).mono fun he => he.mpr ⟨hc, rfl⟩)).congr (Ev.all rfl) ?_
  evt [hf, hf']
  rw [← hf, ← hf']

theorem drive_smul (hc : c = .act) (hv' : Low.Good v')
    (hf : Ev (v'.lf = v.lf)) {z : ℋ ℂ} (hz : K.Modt z)
    (hd : K.Similar (v'.drive (s.loom.beam true).spout n)
      (z • v.drive (s.loom.beam true).spout n)) :
    K.Similar (lamp s v' n port) (z • lamp s v n port) := by
  obtain ⟨_, hz⟩ := hz
  let h' : Job c s v' n := ⟨h.ready, hv'⟩
  have fuel := h.wick_fuel port
  have d := h.data fuel
  refine (Scale.Similar.smul ?_ unit_mag.bd.modt).congr (Ev.all rfl) (Ev.all (smul_comm ..))
  evrw [h.drive_eq hc v' n, h.drive_eq hc v n] at hd
  refine (h.cong port (h'.data fuel) { d with drive := d.drive.smul hz } hf hd .refl).trans ?_
  exact (h.law port).drive_smul d hz.modt
    ((h.uses port).mono fun he => he.mpr ⟨hc, rfl⟩)

omit h in
theorem plots (i : BrushSlot) {k : PlotKind} {v : ℋ (ℝ → Low)}
    (hs : ∀ t : ℋ ℝ, K.PlotDom k t → Job c s (v t) n) (hp : Low.Plots k v) :
    K.Plots k (fun t => lamp s (v t) n i) := by
  have h := hs 1 .one
  refine ((h.law i).plots (fun t ht => (hs t ht).data (h.wick_fuel i))
    hp.lf ?_ (Token.Target.plots_const (h.wick_fuel i) k)).smul (.const_bd unit_mag.bd)
  by_cases hi : c = .act ∧ i = port
  · rcases hi with ⟨hc, rfl⟩
    exact (hp.drive _ (h.spout hc) n).congr fun _ _ => h.drive_eq hc _ _
  exact Scale.Plots.zero.congr fun _ _ => h.drive_idle hi _ _

end Job

/-- Width-label footprint at the spot. -/
def Near (w : ℝ) (s : ℋ Spot) (b : Bool) (Y : ℋ (X 3)) : Prop :=
  K.Bd (-w) (H.val⁻¹ • Y - spotY s b)

variable {w w' : ℝ} {Y V : ℋ (X 3)} {b : Bool}

theorem Near.mono (h : Near w s b Y) (hw : w' ≤ w) : Near w' s b Y :=
  Scale.Bd.mono h (neg_le_neg hw)

theorem Near.plus {Z : ℋ (X 3)} (h : Near w s b Y) (hv : K.Bd (a-w) (Z-Y)) :
    Near w s b Z := by
  have hz : K.Bd (-w) (H.val⁻¹ • (Z-Y)) := by dominance only [hv]
  exact (hz.add h).congr (by evt []; rw [smul_sub, sub_add_sub_cancel])

namespace Job

variable [Ladder] [FlashKit] (h : Job c s v n)
include h

theorem support (hw : w ≤ 1.5*r) (hg : Fuel c i J)
    (hJ : Covers w (spotY s i.1) J) (hn : ¬ Near w s i.1 Y) :
    K.Negl (bulb s v n i J Y) := by
  have he := (h.law i).local_zero (h.data hg) Y (by
    intro y hy
    refine hJ _ (fun ha => hn ?_)
    exact ((hy.mono (by price only [hw])).neg.add ha).congr (by evt []; abel))
  change K.Negl (brushUnit • flashAux _ _ _ _ _ _ _)
  dominance only [unit_mag, he]

private theorem move {g : ℋ (ℝ → Glyph)}
    (hg : ∀ t : ℋ ℝ, K.Bd 0 t → Fuel c i (g t))
    (hv : K.Fine (c.shoulder - a) V)
    (hp : K.Plots .arc (fun t y => g t (y + t • H.val⁻¹ • V))) :
    K.Plot .arc (fun t => bulb s v n i (g t) (Y + t • V)) := by
  refine (Scale.Plot.const_bd unit_mag.bd).smul
    ((h.law i).move (by unfold flashTop; price only [c.margin])
      h.lf (h.drive i)
      (fun t ht => Token.Target.mono (hg t ht)
        (by unfold flashTop; price only [c.margin]) le_rfl)
      hv ?_ Y)
  exact hp.congr (fun _ _ => by evt []; funext y; rw [smul_comm])

theorem bias_move (b : Bool) (hv : K.Fine (c.shoulder - a) V) :
    K.Plot .arc (fun t => lamp s v n (b, false) (Y + t • V)) :=
  h.move (fun _ _ => h.wick_fuel (b, false)) hv
    (bias_good.shift (by dominance only [hv, c.margin]))

/-- Motion when using a spinning test glyph. Outside the narrow
tube there is no angular constraint, by locality; inside we require
the matching speed in the fast direction. -/
theorem fast_move {δ : ℋ ℝ} {g : ℋ (ℝ → Glyph)}
    (hg : Spin c s b δ g) (hv : K.Fine (c.shoulder - a) V)
    (hd : Near (1.5*r) s b Y → Ev (s.fastDir b ⬝ᵥ (H.val⁻¹ • V) = δ)) :
    K.Plot .arc (fun t => bulb s v n (b, true) (g t) (Y + t • V)) := by
  by_cases hn : Near (1.5*r) s b Y
  · exact h.move (fun t ht => (hg.at_t _ ht).good) hv
      (hg.spark _ (by dominance only [hv]) (hd hn))
  refine Scale.Plot.zero.congr_negl fun t ht => ?_
  have ht' : K.Bd 0 t := ht
  have hv' : K.Bd (a-1.5*r) (Y-(Y+t • V)) := by
    simp only [sub_add_cancel_left]
    dominance only [hv, c.margin, ht']
  have hb := hg.at_t _ ht
  simpa only [zero_sub] using
    (h.support (i := (b, true)) le_rfl hb.good hb.covers
      (fun he => hn (he.plus hv'))).neg

end Job
end

section

/-! ## Input algebra -/

def strand (s : Spot) (b : Bool) (u : HTrace) : Feed :=
  Pi.single (s.loom.beam b).gate u

theorem strand_add (s : Spot) (b : Bool) (u v : HTrace) :
    strand s b (u+v) = strand s b u + strand s b v := Pi.single_add ..

theorem strand_smul {𝕜 : Type} [Monoid 𝕜] [DistribMulAction 𝕜 ℂ]
    (s : Spot) (b : Bool) (u : HTrace) (z : 𝕜) :
    strand s b (z • u) = z • strand s b u := Pi.single_smul ..

variable [Epoch]

variable {x k : ℝ} {m : PlotKind} {ι : Type} {S : ℋ (Finset Addr)}
variable {s : ℋ Spot} {b : Bool} {h h' : ℋ HTrace}

omit [Epoch] in
theorem strand_cases (s : ℋ Spot) (b : Bool) (i : ℋ Addr) :
    Ev (∀ h, strand s b h i = h) ∨ Ev (∀ h, strand s b h i = 0) := by
  by_cases he : Ev (i = (s.loom.beam b).gate)
  · left; evt [he]; intro h; rw [he, strand, Pi.single_eq_same]
  · right
    evt [Ev.not_iff.mpr he] with hn
    intro h
    exact Pi.single_eq_of_ne hn _

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fed.strand (hh : Safe (x-a) k h) : Fed S x k (strand s b h) := by
  intro i _
  rcases strand_cases s b i with he|he
  · exact hh.congr (he.mono fun he => (he _).symm)
  · exact Safe.zero.congr (he.mono fun he => (he _).symm)

omit [Epoch] in
theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FedPlots.strand {t : ℋ (ℝ → HTrace)} (hh : K.TrPlots m t) :
    FedPlots S m (fun r => strand s b (t r)) := by
  intro i _
  rcases strand_cases s b i with he|he
  · exact hh.congr fun _ _ => he.mono fun he => (he _).symm
  · exact Scale.TrPlots.zero.congr fun _ _ => he.mono fun he => (he _).symm

omit [Epoch] in
theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FedEq.strand (hh : K.TrSimilar h h') :
    FedEq S (strand s b h) (strand s b h') := by
  intro i _
  rcases strand_cases s b i with he|he
  · exact hh.congr (he.mono fun he => (he _).symm) (he.mono fun he => (he _).symm)
  · exact .of_eq (he.mono fun he => (he _).trans (he _).symm)

/-! ## Motion of inputs -/

/-- Extra input hypothesis to go with `Fed` for sliding on a shot.
Here `n` indexes the harmonic. `support`: only present on specified
beams, in the wide tube. `motion`: plots on translating, with
velocity cost (in physical units) strictly above y; only required
subject to the speed constraint for each active fast beam in a
possibly narrower tube. -/
structure Floats (s : ℋ Spot) (y w : ℝ) (onBeam fast : Bool → Prop)
    (d : Bool → ℋ ℝ) (u : ℋ (ℝ → Feed)) : Prop where
  support (j : ℋ Addr) (n : ℋ ℤ) (Y : ℋ (X 3)) (t : ℋ ℝ) (_ : K.Bd 0 t)
      (_ : ¬ K.Negl (u t j n Y)) :
    ∃ b, onBeam b ∧ Ev (j = (s.loom.beam b).gate) ∧ Near (r/2) s b Y
  motion (b : Bool) (n : ℋ ℤ) (Y V : ℋ (X 3))
      (_ : K.Fine (y-a) V)
      (_ : fast b → Near w s b Y → Ev (s.fastDir b ⬝ᵥ (H.val⁻¹ • V) = d b)) :
    K.Plot .arc (fun t => u t (s.loom.beam b).gate n (Y + t • V))

variable {c : Tint} {y w : ℝ} {onBeam fast : Bool → Prop} {d : Bool → ℋ ℝ}
variable {A B : ℋ (ℝ → Feed)}

namespace Floats

theorem zero : Floats s y w onBeam fast d 0 where
  support _ _ _ _ _ hn := (hn .zero).elim
  motion _ _ _ _ _ _ := .zero

theorem add (h : Floats s y w onBeam fast d A) (h' : Floats s y w onBeam fast d B) :
    Floats s y w onBeam fast d (fun t => A t + B t) where
  support j n Y t ht hn := by
    by_cases ha : K.Negl (A t j n Y)
    · exact h'.support _ _ _ _ ht fun hb => hn (ha.add hb)
    exact h.support _ _ _ _ ht ha
  motion _ _ _ _ hv he := (h.motion _ _ _ _ hv he).add (h'.motion _ _ _ _ hv he)

theorem smul (h : Floats s y w onBeam fast d A) {z : ℋ ℝ} (hz : K.Bd 0 z) :
    Floats s y w onBeam fast d (fun t => z • A t) where
  support j n Y t ht hn := by
    refine h.support j n Y t ht (fun ha => hn ?_)
    simp only [Pi.smul_apply]
    dominance only [ha, hz]
  motion _ _ _ _ hv he := (Scale.Plot.const_bd hz).smul (h.motion _ _ _ _ hv he)

theorem sum (r : Finset ι) {A : ℋ (ι → ℝ → Feed)}
    (h : ∀ i ∈ r, Floats s y w onBeam fast d (A i)) :
    Floats s y w onBeam fast d (fun t => ∑ i ∈ r, A i t) := by
  simpa only [Finset.sum_fn (α := ℝ)] using
    seq_sum_induction (f := A) (Floats s y w onBeam fast d) add zero h

theorem strand {T : ℋ (ℝ → HTrace)} (hon : onBeam b)
    (hp : ∀ (n : ℋ ℤ) (Y : ℋ (X 3)) (t : ℋ ℝ), K.Bd 0 t →
      ¬ Near (r/2) s b Y → K.Negl (T t n Y))
    (hm : ∀ (n : ℋ ℤ) (Y V : ℋ (X 3)), K.Fine (y-a) V →
      (fast b → Near w s b Y → Ev (s.fastDir b ⬝ᵥ (H.val⁻¹ • V) = d b)) →
      K.Plot .arc (fun t => T t n (Y + t • V))) :
    Floats s y w onBeam fast d (fun t => strand s b (T t)) where
  support j n Y t ht hn := by
    by_cases he : Ev (j = (s.loom.beam b).gate)
    · refine ⟨b, hon, he, ?_⟩
      by_contra hy
      apply hn
      exact (hp n Y _ ht hy).congr (by evt [he]; rw [Send.strand, he, Pi.single_eq_same])
    exact (hn (Scale.Negl.zero.congr (by
      evt [Ev.not_iff.mpr he] with h
      rw [Send.strand, Pi.single_eq_of_ne h]
      rfl))).elim
  motion i n Y V hv he := by
    by_cases hi : i = b
    · subst i
      simpa only [Send.strand, Pi.single_eq_same] using hm n Y V hv he
    refine Scale.Plot.zero.congr (fun _ _ => ?_)
    evt []
    rw [Send.strand, Pi.single_eq_of_ne (Fibre.gate_injective.ne (s.loom.beam_injective.ne hi))]
    rfl

theorem slide [Ladder] (h : Floats s y w onBeam fast d A)
    (hy : c.shoulder ≤ y ∧ y ≤ c.x) (hw : r/2 ≤ w ∧ w ≤ 2*r)
    (htwo : (∀ b, onBeam b) → c.x - y ≤ l)
    (hfast : ∀ b, fast b → onBeam b) (hd : ∀ b, fast b → K.Fine y (d b))
    {C : ℋ Cell} (hok : Ev C.Ok) (hpr : Ev (C.vertex = .print s.loom.sender))
    (hs : Spot.Ready c s) {f : ℋ LF} (hf : LFGood y 1.001 f)
    (ha : ∀ t : ℋ ℝ, K.Bd 0 t → Fed C.root.inputs c.x 30 (A t)) :
    Slide C s c.x y w onBeam fast d f A where
  range := by price only [hy, c.margin]
  narrow := hw
  two := htwo
  fast_on := hfast
  cost := hd
  ok := hok
  place := hpr
  ready := ⟨c, hs⟩
  lf := hf
  fed := ha
  source := by
    intro _ _ _ _ _ ht hn
    obtain ⟨b, hb, he, hy⟩ := h.support _ _ _ _ ht hn
    exact ⟨b, hb, he, by rw [neg_div]; exact hy⟩
  motion _ _ := h.motion _

end Floats
end

/-! ## Signed slots -/

def tone (p : Bool) : ℤ := if p then 1 else -1

def hue (p : Bool) (z : ℂ) : ℂ := if p then z else star z

theorem hue_norm (p : Bool) (z : ℂ) : ‖hue p z‖ = ‖z‖ := by cases p <;> simp [hue]

theorem bd_hue (p : Bool) {z : ℋ ℂ} {k : ℝ} (hz : K.Bd k z) : K.Bd k (hue p z) :=
  hz.mono_left (Ev.all (hue_norm ..).le)

theorem hue_real (p : Bool) (x : ℝ) : hue p x = x := by cases p <;> simp [hue]

theorem hue_mul (p : Bool) (z w : ℂ) : hue p (z*w) = hue p z * hue p w := by
  cases p <;> simp [hue]

/-- Injection of a signed profile at one beam. -/
def dab (s : Spot) (b p : Bool) (u : Profile) : Feed :=
  strand s b (signedPulse p u)

/-- Pointwise expression also used to charge. -/
theorem pulse_expr (p : Bool) (u : Profile) (j : ℤ) :
    signedPulse p u j = if j = tone p then if p then u else star u else 0 := by
  cases p
  · simp only [signedPulse, tone, HTrace.flip, pulse, Bool.false_eq_true, ↓reduceIte,
      neg_eq_iff_eq_neg]
    split <;> simp
  · rfl

section
variable (s : Spot) (b p : Bool) (u v : Profile)

theorem dab_add : dab s b p (u+v) = dab s b p u + dab s b p v := by
  unfold dab
  rw [← strand_add]
  congr 1
  funext j
  simp only [Pi.add_apply, pulse_expr]
  split_ifs <;> simp

theorem dab_smul (z : ℂ) : dab s b p (z • u) = hue p z • dab s b p u := by
  unfold dab
  rw [← strand_smul]
  congr 1
  funext j
  simp only [Pi.smul_apply, pulse_expr, hue]
  split_ifs <;> simp

theorem strand_fundamental :
    strand s b (fundamental u) = dab s b true u + dab s b false u :=
  strand_add ..

theorem dab_flip (i : Addr) : (dab s b p u i).flip = dab s b (!p) u i := by
  unfold dab strand
  by_cases h : i = (s.loom.beam b).gate
  · rw [h, Pi.single_eq_same, Pi.single_eq_same]
    cases p
    · exact HTrace.flip_flip _
    · rfl
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, HTrace.flip_zero]

end

variable {s : ℋ Spot} {b p : Bool} {S : ℋ (Finset Addr)}

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FedEq.dab {u v : ℋ Profile} (hu : K.Similar u v) :
    FedEq S (dab s b p u) (dab s b p v) := by
  refine .strand ?_
  cases p
  · exact (hu.pulse _).flip
  · exact hu.pulse _

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FedPlots.dab {m : PlotKind} {u : ℋ (ℝ → Profile)} (hu : K.Plots m u) :
    FedPlots S m (fun t => dab s b p (u t)) := by
  refine .strand ?_
  cases p
  · exact (hu.pulse _).flip
  · exact hu.pulse _

variable [Epoch] {x k : ℝ}

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fed.dab {u : ℋ Profile} (hu : K.Rapid (x-a) k u) :
    Fed S x k (dab s b p u) := by
  refine .strand ?_
  cases p
  · exact (safe_pulse .one hu).flip
  · exact safe_pulse .one hu

variable {c : Tint} {y w : ℝ} {onBeam fast : Bool → Prop} {d : Bool → ℋ ℝ}

theorem Floats.dab {u : ℋ (ℝ → Profile)} (hon : onBeam b)
    (hp : ∀ (Y : ℋ (X 3)) (t : ℋ ℝ), K.Bd 0 t →
      ¬ Near (r/2) s b Y → K.Negl (u t Y))
    (hm : ∀ Y V : ℋ (X 3), K.Fine (y-a) V →
      (fast b → Near w s b Y → Ev (s.fastDir b ⬝ᵥ (H.val⁻¹ • V) = d b)) →
      K.Plot .arc (fun t => u t (Y + t • V))) :
    Floats s y w onBeam fast d (fun t => dab s b p (u t)) := by
  refine .strand hon ?_ ?_
  · intro n Y t ht hn k
    refine (hp _ _ ht hn k).mono_left ?_
    evt []
    rw [pulse_expr]
    split_ifs
    · exact le_rfl
    · exact (norm_star _).le
    · simp
  · intro n Y V hv hd
    simp only [pulse_expr]
    by_cases he : Ev (n = tone p)
    · evrw [he]
      cases p
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact (hm _ _ hv hd).star
      · simpa only [↓reduceIte] using hm _ _ hv hd
    · refine Scale.Plot.zero.congr fun _ _ => ?_
      evt [Ev.not_iff.mpr he] with hn
      rw [ite_eq_right hn]; rfl

/-- Signed computing slot as a function of its glyph. -/
abbrev side [Cur] (s : Spot) (v : Low) (n : ℤ) (i : BrushSlot) (p : Bool) (J : Glyph) : Feed :=
  dab s i.1 p (bulb s v n i J)

abbrev lampSide [Cur] (s : Spot) (v : Low) (n : ℤ) (i : BrushSlot) (p : Bool) : Feed :=
  side s v n i p (wick s i)

namespace Job

variable [Ladder] [FlashKit] {v : ℋ Low} {n : ℋ ℤ} (h : Job c s v n)
variable {i : BrushSlot} {J J' : ℋ Glyph}
include h

theorem side_stock (hg : Fuel c i J) (p : Bool) : Fed S c.x 80 (side s v n i p J) :=
  .dab (h.rapid hg)

theorem lamp_stock (i : BrushSlot) (p : Bool) : Fed S c.x 80 (lampSide s v n i p) :=
  .dab (h.lamp_rapid i)

theorem side_add (hg : Fuel c i J) (hg' : Fuel c i J') (p : Bool) :
    FedEq S (side s v n i p (J+J')) (side s v n i p J + side s v n i p J') := by
  simp only [side, ← dab_add]
  exact .dab (h.add hg hg')

theorem side_smul (hg : Fuel c i J) {z : ℋ ℂ} (hz : K.Modt z) (p : Bool) :
    FedEq S (side s v n i p (z • J)) (hue p z • side s v n i p J) := by
  simp only [side, ← dab_smul]
  exact .dab (h.smul hg hz)

theorem bias_float (b p : Bool) :
    Floats s c.joint (1.5*r) (fun _ => True) fast d
      (fun _ => lampSide s v n (b, false) p) :=
  .dab trivial
    (fun Y _ _ hn => h.support (by price) (h.wick_fuel _) bias_covers
      (fun hy => hn (hy.mono (by price))))
    (fun _ _ hv _ => h.bias_move b (hv.mono (by price only [c.margin])))

theorem fast_float {J : ℋ (ℝ → Glyph)} (hb : fast b)
    (hg : Spin c s b (d b) J) (p : Bool) :
    Floats s c.joint (1.5*r) (fun _ => True) fast d
      (fun t => side s v n (b, true) p (J t)) :=
  .dab trivial
    (fun Y t ht hn => h.support le_rfl (hg.at_t t ht).good (hg.at_t t ht).covers
      (fun hy => hn (hy.mono (by price))))
    (fun _ _ hv hd => h.fast_move hg (hv.mono (by price only [c.margin])) (hd hb))

end Job
end Fifth.Send

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
