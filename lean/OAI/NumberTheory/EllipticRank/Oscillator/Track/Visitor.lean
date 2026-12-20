module
public import OAI.NumberTheory.EllipticRank.Oscillator.Track.String
public import OAI.NumberTheory.EllipticRank.Oscillator.Track.Strip
public import OAI.NumberTheory.EllipticRank.Oscillator.Gaze.Hush
public import OAI.NumberTheory.EllipticRank.Oscillator.Concert.Program

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp.Track

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}

/-- Horizontal invitation indexing (mute, rear identity, singles and pairs of voices). -/
@[internal] def GuestBook : Obj :=
  ★[Pin:=Pin, Pass:=Pass](Bool ⊕ Pin × Pass ⊕ Pin × Pass × Pin × Pass)

instance : Stove.Compact GuestBook where
  finite := by standardize; infer_instance
  size := by
    have e : (hcard GuestBook:ℝˢ) =
        2 + (hcard Pin * (hcard Pass:ℝˢ) +
          hcard Pin * (hcard Pass * (hcard Pin * (hcard Pass:ℝˢ)))) := by
      standardize; simp
    trop [card_pin, card_pass]

@[internal] def billings : GuestBook ⟶ᵢ Keys E :=
  ★[z := mute (E:=E), r := rear (E:=E) (uni 1),
    v := opack fun i => opack (voice (E:=E) i), b := opack fun x => opack (jointKeys (E:=E) x)](
    Sum.elim (cond · z r) (Sum.elim (fun (i,p) => v i p)
      (fun (i,p,j,q) => b (v i p) (v j q))))

/-- On the horizontal invitation list. -/
@[internal] def Booked (k : Keys E) :=
  ∃ i, billings i = k

theorem booked_mute : Booked (mute (E:=E)) := by standardize; exact ⟨.inl true,rfl⟩
theorem booked_rear : Booked (rear (E:=E) (uni 1)) := by standardize; exact ⟨.inl false,rfl⟩
theorem booked_voice (i p) : Booked (voice (E:=E) i p) := by
  standardize; exact ⟨.inr (.inl (i,p)),rfl⟩

theorem booked_two (i p j q) : Booked (voice (E:=E) i p ⋈ voice j q) := by
  standardize; exact ⟨.inr (.inr (i,p,j,q)),rfl⟩

theorem Booked.play {k : Keys E} (b : Booked k) : Playable k := by
  have forms : k = mute ∨ k = rear (uni 1) ∨
      (∃ i p, k = voice i p) ∨ ∃ i p j q, k = voice i p ⋈ voice j q := by
    obtain ⟨x,rfl⟩ := b
    standardize
    rcases x with (_|_)|(⟨i,p⟩|⟨i,p,j,q⟩)
    · right; left; rfl
    · left; rfl
    · right; right; left; exact ⟨i,p,rfl⟩
    · right; right; right; exact ⟨i,p,j,q,rfl⟩
  rcases forms with rfl|rfl|⟨_,_,rfl⟩|⟨_,_,_,_,rfl⟩
  · exact playable_mute
  · exact (rear_ok (by brief)).fit
  · exact (voice_ok ..).fit
  · exact ((voice_ok ..).joint (voice_ok ..)).fit

/-- Console programmed on these invitations (at `tickDepth`). -/
def Book (c : Console E V) : Prop :=
  c.Program fun d k => d = tickDepth ∧ Booked k

theorem book [Oven V] [Stove.Forge V] (q : Quarry E V) :
    ∃ c, Console.toQuarry c = q ∧ Book c := by
  let d : GuestBook ⟶ᵢ ℕˢ := ★[t := tickDepth](fun _ => t)
  have e i : d i = tickDepth := by standardize; rfl
  exact q.program d billings
    (fun i => by rw [e]; exact Booked.play ⟨_,rfl⟩)
    (by rintro _ _ ⟨rfl,i,rfl⟩; exact ⟨_,e i,rfl⟩)
