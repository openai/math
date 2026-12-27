module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Track
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Recite

/-!
# Presented dress

A dressed album has its Raw attached to a dress; thus cell refinement
lifts to box refinement in the cabin, and recites restriction.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Pin.Album

variable {C : Context} {W : WX C} {i : W.α} {p : Nat.Primes}
variable {a b : Beat W.I p} {X Y : Dress C}

structure Clad (X : Dress C) (r : Album W i p a X.raw) : Prop where
  sees : r.box.Sees i X
  eq : r.view = sees.see

variable {r : Album W i p a X.raw} {q : Album W i p b Y.raw}

lemma Clad.recites_res (h : Clad X r) (k : Clad Y q)
    (one : Subsingleton W.α) (s : X.cell.Refines Y.cell) (n : ℕ) :
    (r.tape n).Recites (q.tape n) ((channel C p n).map (X.res Y)) := by
  have t := h.sees.of_refines k.sees one s
  apply r.recites_refines q n t
  rw [h.eq, k.eq]
  exact h.sees.send_res k.sees t

end BSD.P4.Pin.Album

namespace BSD.P3.Raw.Cabin.Covers
open P4 Pin
variable {C : Context} {b : Cabin C} {D : Sheet C} {a : Spokes}
variable (h : b.Covers D a) (w : Wrd Unit) (p : Nat.Primes)

lemma cladE {c} (hc : D.ClearTop a w c) :
    Album.Clad (((D.tune a w).wire C).dressE c) (h.albumE w p hc) where
  sees := (h.lays w).records.seesE (b.cap0 c) () hc
  eq := rfl

lemma cladB (v k l) :
    Album.Clad (((D.tune a w).wire C).dressB v k l) (h.albumB w p v k l) where
  sees := ((h.lays w).bandFilm (b.plc0 v) (b.dp0 k) (b.dp0 l) ()).sees
  eq := (h.lays w).markIntegral_single (k := b.dp0 k) (b.plc0 v) (b.dp0 l) ()

end BSD.P3.Raw.Cabin.Covers

end OAI.NumberTheory.BirchSwinnertonDyer
