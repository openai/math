module
public import OAI.NumberTheory.EllipticRank.Oscillator.Clay.Knob
public import OAI.NumberTheory.RankCircuits.Flags.Iso

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

open Igneous.Radio

section Cubes

variable {A : Arena topS} {V : A.Obj}

/-- Node indices j, grouped by level k down from root.
The low k bits give a path from the root, low bit first.
j < 2^k; children j and j+2^k. -/
structure Binary (d : ℕˢ) (t : ℕˢ → ℕˢ → V.Pt) : Prop where
  legal : Legal t
  step {k j} : k < d → j < 2^k →
    t k j = (t (k+1) j).seg (t (k+1) (j + 2^k)) (1/2)

/-- x obtained by depth-d midpoint evaluation fed leaves f. -/
def Fired (d : ℕˢ) (f : ℕˢ → V.Pt) (x : V.Pt) : Prop :=
  ∃ t, Binary d t ∧ t 0 0 = x ∧ ∀ j, j < 2^d → t d j = f j

end Cubes

variable {A : Arena topS} (E : EC.Env) (V : A.Obj)

@[internal] def touched {I : Obj.{0}} (p : HPerm I) : ℝˢ :=
  ★(Nat.card {x // p x ≠ x} / (Nat.card I : ℝ))

@[trop_unfold] def cueBox : topS.R := topS.res (Q 980)

/-- Lower seam for the Ramp construction.

Signed Gaussian field (`air`) with enough relabelings (`action`).
Recipes indexed by the ear give geometric points (`coat`, `chip`).
None of the actual actor-placement or Arch claims are in this seam;
they go directly to the upper interface. -/
structure Horn where
  action : HPerm (Ear E) →* V.Aut
  legal_action : Legal (fun p => action p)

  air : Temp E → V.Pt
  legal_air : Legal air
  mute : air (silence E) = 0

  d_air {v w} (mv : Audible v) (mw : Audible w) :
    (air v).d (air w) = topS.res (volume v w)
  tail_air {v w} (mv : Audible v) (mw : Audible w) (a) :
    (air v).tail (air w) a = Normal.rtail (topS.res (volume v w)) a
  spin (p) {v} (mv : Audible v) :
    action (XTR.relay (XTR.sew p)) (air v) = air (XTR.spin p v)
  keep_red (s) (g : HPerm (Blob E)) (b : Broad g) (k : XTR.Preserves g s) :
    action (XTR.relay g) (air (red s)) = air (red s)
  keep_blue (s) (g : HPerm (Blob E)) (b : Broad g) (k : XTR.Preserves g (XTR.oppSet s)) :
    action (XTR.relay g) (air (blue s)) = air (blue s)
  click {p} (tiny : topS.Tiny (touched p)) (v) :
    action p (air v) = air v

  chip : SongChip E → V.Pt
  legal_chip : Legal chip
  box_chip (s) : (chip s).box cueBox
  hit_chip (k) (soft : Soft (select k)) :
    chip (hit k) = air (select k)
  blank_chip : chip (opack fun _ => blank E) = 0
  act_chip (p s) : action p (chip s) = chip (hpush p s)

  coat : Sheet E → V.Pt
  legal_coat : Legal coat
  cook (s) : ∃ t : ℕˢ → V.Pt, Legal t ∧ t 0 = 0 ∧ t breaths = coat s ∧
    ∀ i, i < breaths → Fired full (fun j => t i + chip (stripe s i j)) (t (i+1))

attribute [legal] Horn.legal_action Horn.legal_air Horn.legal_chip Horn.legal_coat

variable {E V}

/-- Read a full Ink recipe: a coat (beat history) plus one more chip. -/
def Horn.voice (h : Horn E V) (f : OnEar E (Ink E)) : V.Pt :=
  h.coat (opack fun ω => ifst (f ω)) + h.chip (opack fun ω => isnd (f ω))

@[legal] theorem Horn.legal_voice (h : Horn E V) : Legal h.voice := by unfold voice; legal
