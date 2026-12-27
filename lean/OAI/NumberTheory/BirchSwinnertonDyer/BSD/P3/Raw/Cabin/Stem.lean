module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Coat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.PlotsRect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Grants

/-!
# Presenting the seed

Album on the plain rectangle. Reads restrictions to the arithmetic
sheet ribbon.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin
open P4 Pin

variable {C : Context} (b : Cabin C)

abbrev seedBox (D : Sheet C) := b.W.rectBox (b.W.rectPole () D.box)

lemma plays_seedBox (D : Sheet C) :
    b.Plays (b.seedBox D) 1 (b.cover D) where
  word := rfl
  cuts := rfl
  twist := by
    change (LegTwist.rectangle _).eval () = _
    rw [LegTwist.eval_rectangle]
    rfl

variable {b} {D : Sheet C} {a : Spokes}

namespace Room
variable (h : b.Room D)

include h in
lemma seed_plots :
    b.W.PlotsRect (b.W.rectPole () D.box) (fun _ => D.box) :=
  WX.Covers.plots ⟨inferInstanceAs (Subsingleton Unit), h⟩ D.plain

include h in
lemma sees_seedBox : (b.seedBox D).Sees () D.lampDress :=
  Dress.Valid.sees (W := b.W) (i := ()) _ D.valid_lampDress
    ⟨inferInstanceAs (Subsingleton Unit), h⟩ (h.seed_plots.addr ())

variable (p : Nat.Primes)

@[instance_reducible] def albumW :
    Album b.W () p (b.beatW p D) D.lamp where
  box := b.seedBox D
  solid := b.W.station.slotNil (ModelPlan.Valid.one b.W.b b.W.allows)
  view := h.sees_seedBox.see
  address := (b.plays_seedBox D).addressW

lemma cladW : Album.Clad D.lampDress (h.albumW p) where
  sees := h.sees_seedBox
  eq := rfl

abbrev tapeW (n : ℕ) := (h.albumW p).tape n

end Room

namespace Covers
variable (h : b.Covers D a) (p : Nat.Primes) (n : ℕ)

lemma recites_seed (v l) :
    (h.room.tapeW p n).Recites (h.tapeB 1 p n v 0 l)
      ((channel C p n).map
        (D.lampDress.res (((D.ribbon a).wire C).dressB v 0 l))) :=
  (h.room.cladW p).recites_res (h.cladB 1 p v 0 l)
    (inferInstanceAs (Subsingleton Unit))
    ((D.grants h.valid).refines_B v l) n

end Covers
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin
