module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Booth
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.QOldTits
public import OAI.NumberTheory.Langlands.SectorAPI

/-!
# Make a valid booth
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Filter
open scoped Ac PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]

open Node
variable [Full B.R] [VerticalSystem] [HaveSun]
variable {E : Finset Nat.Primes} {d : Press B}

variable [B.Regular] [LMS.JTheory.{0}]

theorem Press.Good.booth {S} (h : d.Good E S)
    {L : LabelCat B.R.Bs (d.raw E).stack} [L.Law] {W : World (d.raw E) L}
    (hw : W.Good) :
    ∃ c : Contract d E W, c.booth.Valid S := by
  choose e he using fun p : E => liftOldTits (v := B.prime p.val) (F := B.R.bs.inclR)
    (W.tits p) (W.old p)
  obtain ⟨req, ray, bud⟩ := hw.budget _ h.menu
  have good (s) (x : (d.raw E).Path s) (c) :
      ∃ X, (d.menu S E).cap s x c →
        req.cap s X c ∧ ∀ p t, 0 ≤ t →
          W.solar p (dilate t (X p)) = W.take p s (fun j => x p j.n j.ω j.m t) := by
    by_cases k : (d.menu S E).cap s x c
    · obtain ⟨X,a⟩ := ray k
      exact ⟨X,fun _ => a⟩
    · exact ⟨fun _ => 0, fun a => (k a).elim⟩
  choose f hf using good
  refine ⟨⟨e,req,f⟩,h,hw,?_,(fun k => (hf _ _ _ k).1),(fun k => (hf _ _ _ k).2)⟩
  exact {
    weight := fun p => B.weight_prime p
    coprime := fun _ _ k => B.coprime_prime (Subtype.val_injective.ne k)
    cone := fun p => inferInstanceAs (W.M p).Cone
    agrees := fun p => he p _
    budget := bud e (fun p => he p _)
  }

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
