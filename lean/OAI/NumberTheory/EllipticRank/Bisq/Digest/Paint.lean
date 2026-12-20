module
public import OAI.NumberTheory.EllipticRank.Bisq.Digest.Smelt

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
set_option synthInstance.maxSize 4096

variable {z : Archive}
open Igneous.Radio Ramp
open scoped Rack

variable [z.Ukulele] [z.Paver] [z.PaverOK]
variable {E : EC.Env}

namespace Smelt
variable (s : Smelt z)

open scoped Kilnbits

def binder : Medoid (Bin z.E) s.pad (glazeCoat z.E) := Classical.choice (medoid ..)

/-- Stiffen sheets to literal binned recoding. Preserves coat when used
on suitably invariant inputs. For chips see `refill`. -/
def rebake : Sheet z.E ⟶ᵢ Sheet z.E :=
  opack fun c => char s.binder.pick (opack fun _ => c)

theorem rebake_eval (c) :
    s.rebake c = char s.binder.pick (opack fun _ => c) := by
  unfold rebake; standardize; rfl

theorem rebake_bin {p} (b : Binned p) (c i) :
    s.rebake c (hitEar p i) = s.rebake c i := by
  rw [rebake_eval]
  exact s.char_bin _ _ _ b (fun _ _ _ => by standardize; rfl) i

theorem rebake_coat (c)
    (h : ∀ g, s.horn.twist (Bin.recode g) (s.horn.coat c) = s.horn.coat c) :
    s.horn.coat (s.rebake c) = s.horn.coat c := by
  rw [rebake_eval,← s.coat,← s.coat c]
  apply char_dab
  intro g
  rw [coat,coat,show (opack fun _ => c) g = c by standardize; rfl,h]

theorem rebake_beacon (b) :
    s.horn.coat (s.rebake (s.pot.beacon b)) = s.pot.mt b :=
  s.rebake_coat _ fun g =>
    s.glossy.sings.mt b (Bin.codon_rule g) (by brief [Bin.terse g])

theorem rebake_mask (m b) :
    s.horn.coat (s.rebake (s.pot.mask m b)) = s.pot.shade m b :=
  s.rebake_coat _ fun g =>
    s.glossy.sings.shade m b (fun w => by
      have eq := Bin.codon_rule g w
      standardize with eq
      classical
      exact congrArg (fun x => (x.1, fun j => if m j then 0 else x.2 j)) eq)
      (by brief [Bin.terse g])

def nib : Medoid (Bin z.E) s.pad (glazeChip z.E) := Classical.choice (medoid ..)

variable {B C : NSA.Obj.{0}}

abbrev Mix (E : EC.Env) := Strokesheet E ⟶ᵢ SongChip E

@[internal] def rebus (g : Bin E) (X : Packet E ⟶ᵢ B) : Packet E ⟶ᵢ B :=
  opack fun w => X ((Bin.recode g)⁻¹ w)

theorem rebus_terse (g : Bin E) {X : Packet E ⟶ᵢ B} (x : ThinArrow X) :
    ThinArrow (rebus g X) := by
  unfold rebus
  have h := Bin.terse g
  generalize Bin.recode g = p at *
  brief

theorem rebus_sends (g : Bin E) (X : Packet E ⟶ᵢ B) :
    Sends (Bin.recode g) X (rebus g X) := by standardize; simp

@[internal] def recopy (g : Bin E) (k : Strokesheet E) : Strokesheet E :=
  ★[p := Bin.recode g](fun w => k (p.symm w.1,p.symm w.2))

def refill (m : Mix z.E) : Mix z.E :=
  opack fun k => char s.nib.pick (opack fun g => m (recopy g k))

variable (m : Mix z.E) {X : Packet z.E ⟶ᵢ B} {Y : Packet z.E ⟶ᵢ C}

theorem refill_eval (X : Packet z.E ⟶ᵢ B) :
    s.refill m (strokesheet X) =
      char s.nib.pick (opack fun g => m (strokesheet (rebus g X))) := by
  unfold refill
  standardize; rfl

theorem refill_bin {p} (b : Binned p) (h : Sends p X Y) (i) :
    s.refill m (strokesheet Y) (hitEar p i) =
      s.refill m (strokesheet X) i := by
  rw [refill_eval,refill_eval]
  refine s.char_bin _ _ _ b ?_ i
  intro g g' e
  standardize with e h
  dsimp only
  apply congrArg m
  funext i; apply propext
  rw [e,← h]
  simp

theorem refill_chip
    (h : ∀ g, s.horn.twist (Bin.recode g) (s.horn.chip (m (strokesheet (rebus g X)))) =
        s.horn.chip (m (strokesheet X))) :
    s.horn.chip (s.refill m (strokesheet X)) = s.horn.chip (m (strokesheet X)) := by
  rw [refill_eval,← s.chip,← s.chip (m _)]
  apply char_dab
  intro g
  rw [chip,chip]
  rw [show (opack fun g => m (strokesheet (rebus g X))) g =
      m (strokesheet (rebus g X)) by standardize; rfl,h]

theorem refill_light (x : ThinArrow X) :
    s.horn.chip (s.refill s.pot.light (strokesheet X)) = s.pot.ray X :=
  s.refill_chip _ fun g =>
    (s.glossy.sings.rays (rebus_sends g X) (by brief [Bin.terse g]) x (rebus_terse g x)).1

theorem refill_dark (x : ThinArrow X) :
    s.horn.chip (s.refill s.pot.dark (strokesheet X)) = s.pot.back X :=
  s.refill_chip _ fun g =>
    (s.glossy.sings.rays (rebus_sends g X) (by brief [Bin.terse g]) x (rebus_terse g x)).2
