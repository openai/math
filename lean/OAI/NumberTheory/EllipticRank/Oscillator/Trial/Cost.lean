module
public import OAI.NumberTheory.EllipticRank.Oscillator.Trial.Dials
public import OAI.NumberTheory.EllipticRank.Oscillator.Trial.Bows
public import OAI.NumberTheory.EllipticRank.Oscillator.Trial.Slant

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}

namespace Console

open Bands Hearth Arena.Pt

private theorem independent_books :
    hIndep (codon E) (letterbook E) := by
  standardize
  exact (Indep.fst_snd.pull
    (Uniform.equiv (Equiv.prodAssoc _ _ _).symm)).of (Factors.refl _)
      (fun _ _ e => congrArg Prod.fst e)

private def witnessTrack (E : EC.Env) (f : Fuel) :=
  joint (codon E) (passive 1 (skipFuel f))

private theorem tunesBackdrop {f : Fuel} (p : f.OK) (b) :
    Tunes (backdrop E b f) (witnessTrack E f) :=
  ⟨playBackdrop p b,
    ((hears_beacon E (frame b)).of (joint_left ..)).joint
      (fun _ _ => by rw [reads_val]; exact (delta_keyed _).of (joint_right ..))⟩

private theorem wideTrack {f : Fuel} (p : f.OK) : WideArrow (witnessTrack E f) := by
  unfold witnessTrack; brief [skipFuel_terse p]

private theorem twoHalves (f : Fuel) :
    hSame (letterbook E) (joint (passive 1 (skipFuel f)) (engaged 1 (skipFuel f))) := by
  rw [show letterbook E = allLetters 1 by standardize; rfl]
  refine same_chain (engaged_pair_sep 1 (skipFuel f)).symm ?_
  rw [hSame_iff,hFactors_iff,hFactors_iff]
  simp only [Bands.joint_iff]
  exact ⟨fun _ _ e => e.symm,fun _ _ e => e.symm⟩

private theorem independent_parts (E : EC.Env) (f : Fuel) :
    hIndep (codon E) (joint (passive 1 (skipFuel f)) (engaged 1 (skipFuel f))) :=
  independent_books.of (.refl _) ((hSame_iff ..).mp (twoHalves f)).2

private theorem independent_track (E : EC.Env) (f : Fuel) :
    hIndep (engaged 1 (skipFuel f)) (witnessTrack E f) :=
  (indep_assoc (independent_parts E f) (engaged_indep _ _).symm).symm

variable [Oven V]

/-- Absorb passive letters into backdrop; seed corresponds
approximately to backdrop playback plus beam on engaged. -/
private theorem twoTones (c : Console E V) {f : Fuel} (p : f.OK) (b) :
    ((c.urn c.enamelwork).seed b).Near sampleS
      (c.rise (backdrop E b f) + c.beam (engaged 1 (skipFuel f))) := by
  have t := skipFuel_terse p
  have w := playable_beacon E (F:=frame b) (by brief)
  have h := hears_beacon E (frame b)
  have a := (c.layer (by brief) (by brief) (by brief)
    (independent_parts E f) (engaged_indep _ _).symm (c.warm_word w h)).1
  rw [c.urn_seed,c.beam_same (twoHalves f),a]
  exact Near.add (c.word_plus
    ((independent_parts E f).of (.refl _) (joint_left ..)) (by brief) (by brief)
    w (passive_tuneful p) h).symm (Near.refl _)

/-- Apply motion and cost with backdrop anchor, plus whisper. -/
theorem costed (c : Console E V) : (c.urn c.enamelwork).Costed where
  whisper := c.trial_whisper
  cost {f} ok a b := by
    have z := (c.score_tally a ok.swing).cost (wideTrack ok) (independent_track E f)
      (tunesBackdrop ok b)
    have cap : sampleS.Mod (f.debit E) := by trop [Fuel.debit_nominal E f ok]
    let P := c.rise (trialKeys a (skipFuel f) b 1)
    let X := c.rise (backdrop E b f) + c.beam (engaged 1 (skipFuel f))
    change (P.d X).val ^ 2 ≤ _ at z
    have eq := (Near.refl P).d_sq (twoTones c ok b).symm (by change sampleS.Mod (P.d X).val; trop)
    rw [c.trial_recipe ok]
    change P.d _ ^ 2 ≤ _
    change sampleS.Tiny ((P.d X ^ 2 - P.d ((c.urn c.enamelwork).seed b) ^ 2).val) at eq
    rtrop only [eq,z,cap]
  swing {f g} h a b := by
    have uses (r) : (skipFuel f).Uses r ↔ (skipFuel g).Uses r := by simpa using h.uses r
    have eq : backdrop E b f = backdrop E b g := by
      unfold backdrop; rw [passive_eq 1 uses]
    rw [c.trial_recipe h.left,c.trial_recipe h.right]
    have t := (c.score_tally a h).motion
      (f.sigma_nonneg g) (by trop [f.sigma_nonneg g,h.sigma_bound])
      (wideTrack h.left) (independent_track E f) (tunesBackdrop h.left b)
      (P:=c.rise (trialKeys a (skipFuel f) b 1)) (Q:=c.rise (trialKeys a (skipFuel g) b 1))
      (Near.refl _) (by rw [eq]; exact Near.refl _)
    exact ⟨sub_le_iff_le_add'.mp (abs_le.mp t.d).2,
      fun z => sub_le_iff_le_add'.mp (abs_le.mp (t.tail z)).2⟩
