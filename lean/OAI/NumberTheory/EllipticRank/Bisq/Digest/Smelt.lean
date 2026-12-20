module
public import OAI.NumberTheory.EllipticRank.Bisq.Plate
public import OAI.NumberTheory.EllipticRank.Bisq.Sizes
public import OAI.NumberTheory.EllipticRank.Bisq.Digest.Bin
public import OAI.NumberTheory.EllipticRank.Oscillator.Clay.Glost
public import OAI.NumberTheory.EllipticRank.Bisq.Digest.Medoid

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

/-- Pot with the Glost guarantees plus fuel for upper smelting. -/
structure Smelt (z : Archive) [z.Ukulele] [z.Paver] [z.PaverOK] extends Plate z where
  pot : Pot horn
  glossy : pot.Glossy

@[internal] def fuse (c : Sheet E) (a : SongChip E) : OnEar E (Ramp.Ink E) :=
  ★(fun i => (c i, a i))

@[internal] def glazeChip (E : EC.Env) : Chip E ⟶ᵢ Ramp.Ink E :=
  ★[w := wash E](fun a => (w,a))

@[internal] def glazeCoat (E : EC.Env) : Coat E ⟶ᵢ Ramp.Ink E :=
  ★[w := blank E](fun c => (c,w))

variable {I : NSA.Obj.{0}}

@[internal] def bend (p : HPerm (Packet E)) (v : OnEar E I) : OnEar E I :=
  opack fun i => v (hitEar p i)

@[simp] theorem bend_eval (p : HPerm (Packet E)) (v : OnEar E I) (i) :
    bend p v i = v (hitEar p i) := by standardize; rfl

namespace Smelt
variable (s : Smelt z)

theorem dab_fuse (c a) :
    s.pad.dab (fuse c a) = s.horn.coat c + s.horn.chip a := by
  rw [s.dab,Horn.voice]
  congr 2 <;> standardize <;> rfl

theorem chip (a) : s.pad.dab (dress (glazeChip z.E) a) = s.horn.chip a := by
  rw [show dress _ _ = fuse (opack fun _ => wash z.E) a by standardize; rfl,
    dab_fuse,s.wiped,Arena.Pt.zero_add_pt]

theorem coat (c) : s.pad.dab (dress (glazeCoat z.E) c) = s.horn.coat c := by
  rw [show dress _ _ = fuse c (opack fun _ => blank z.E) by standardize; rfl,
    dab_fuse,s.horn.blank_chip,Arena.Pt.add_zero_pt]

theorem twist (p v) :
    s.pad.dab (bend p v) = s.horn.twist p (s.pad.dab v) := by
  rw [Horn.twist,s.act]
  have act : action z (hitEar p) (s.pad.dab (bend p v)) = s.pad.dab v :=
    Spot.act _ _ _ fun i => by rw [Pad.ear,Pad.ear,bend_eval]
  rw [← act]
  simp

variable {f : I ⟶ᵢ Ramp.Ink z.E}

/-- Aggregate pointwise over a neighborhood of recoded charts,
after pulling back along the corresponding recodings. -/
@[internal] def char (m : (Bin E ⟶ᵢ I) ⟶ᵢ I)
    (v : Bin E ⟶ᵢ OnEar E I) : OnEar E I :=
  opack fun i => m (opack fun g => v g (hitEar (Bin.recode g) i))

theorem char_bin (m : Medoid (Bin z.E) s.pad f) (v w : Bin z.E ⟶ᵢ OnEar z.E I)
    {p} (b : Binned p)
    (h : ∀ g g', Bin.recode g' = Bin.recode g * p → v g' = w g) (i) :
    char m.pick w (hitEar p i) = char m.pick v i := by
  obtain ⟨r,hr⟩ := Bin.reindex b
  have eq (t : Bin z.E ⟶ᵢ OnEar z.E I) j :
      char m.pick t j = m.pick (opack fun g => t g (hitEar (Bin.recode g) j)) := by
    standardize; rfl
  rw [eq,eq]
  refine (m.perm _ _ r ?_).symm
  intro g
  have key := h g _ (hr g)
  have op : hitEar (Bin.recode (r g)) i = hitEar (Bin.recode g) (hitEar p i) := by
    rw [hr,hitEar_mul]
    standardize; rfl
  standardize with key op
  dsimp only
  rw [key,op]

theorem char_dab (m : Medoid (Bin z.E) s.pad f)
    (v : Bin z.E ⟶ᵢ OnEar z.E I) (w)
    (h : ∀ g, s.horn.twist (Bin.recode g) (s.pad.dab (dress f (v g))) =
      s.pad.dab (dress f w)) :
    s.pad.dab (dress f (char m.pick v)) = s.pad.dab (dress f w) := by
  let a := opack fun g => bend (Bin.recode g) (v g)
  rw [show char m.pick v = opack (fun i => m.pick (opack fun g => a g i)) by standardize; rfl]
  refine m.constant a w fun g => ?_
  rw [show dress f (a g) = bend (Bin.recode g) (dress f (v g)) by standardize; rfl,
      twist,h]

end Smelt

attribute [class] Smelt
