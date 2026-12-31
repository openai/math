module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Origin.Pose

/-!
# The URI fleck at one slot
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

namespace Origin

open Anchor _root_.Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

variable {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}

variable {I : Type}

variable (o : Origin l a) (f : Pose l)

/-- The pose cuts the same slot for CM receipts, year pledges and URI ink. -/
def fleck (x : ℕ) (v : I → Venue l (fun _ => a)) : Fleck v x :=
  ⟨o.blot f, fun i => some (o.center f ((v i).tag x))⟩

/-- Uniform tag synchrony on the pose slot. -/
def Locked (U : UFrame I) (x : ℕ) (v : I → Venue l (fun _ => a)) : Prop :=
  ∀ᶠ i in U.f, TagSynch o.ρ (Cradle.residual S p) ((v i).tag x)

variable {o f} {U : UFrame I} {x z : ℕ} {v : I → Venue l (fun _ => a)}

lemma Valid.first_light (hf : o.Valid f) (k : o.Locked U x v) :
    (o.fleck f x v).FirstLight U o.root where
  reads := hf.reads
  near := by
    obtain ⟨δ,hδ,n⟩ := hf.near
    exact ⟨δ,hδ,k.mono fun _ hi => ⟨_,rfl,n _ hi⟩⟩

lemma Valid.nears (hf : o.Valid f) (k : o.Locked U x v) :
    (o.banner x z).Nears U (o.fleck f x v).center :=
  (hf.first_light k).near

lemma port_left (g : Pose l) :
    (o.banner x z).left (port f g) (o.fleck f x v).center = o.fleck f x v :=
  rfl

variable {Ω : Plaque S} {g : Pose l}

lemma Offer.center_eq (h : o.Offer Ω f g) (z : S.Timbre p) :
    o.center f z = o.center g z := by
  unfold center
  rw [h.seat, h.aux]

lemma Offer.move_center (h : o.Offer Ω f g) {z z' : S.Timbre p} (e : z = z') :
    Banner.move e (some (o.center f z)) = some (o.center g z') := by
  subst z'
  exact congrArg some (h.center_eq _)

lemma Offer.right_center (h : o.Offer Ω f g) (i : I)
    (e : (o.banner x z).Same (v i)) :
    ((o.banner x z).right (port f g) (o.fleck f x v).center).center i =
      (o.fleck g z v).center i := by
  change (o.banner x z).centerZ (v i) _ = _
  erw [Banner.centerZ, dite_eq_left e]
  exact h.move_center e

lemma Offer.right_blot (h : o.Offer Ω f g) :
    (port f g).right o.w = o.blot g := by
  unfold port
  rw [h.seat]

lemma Offer.reads (h : o.Offer Ω f g) :
    (o.banner x z).Reads (port f g) :=
  ⟨h.left.reads, show ((port f g).right o.w).Reads o.root from
    h.right_blot.symm ▸ h.right.reads⟩

end Origin

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
