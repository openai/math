module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Mirror
import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Tailored
import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Seam
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire

/-!
# Making neighbors

Spend a reservation after seeing finitely many sides of the opposite slot.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

open PIT Cuisine Tide Supply Emission Projector _root_.Filter
open scoped Ac
variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I J : Type}
variable {x : Lot K I} {y : Lot K J} {b : x.U.Branch y.U}
variable {P : Projector x y b}
variable {ι : Type*} [Finite ι]

lemma near (g : Gilt P) (u : P.Band) (covers : Spans x)
    (p q : Batch x.M.N) (Y : ι → Sides x.v.lamp q) :
    ∃ p', ∃ s : Shadow u p p', ∀ (X : Sides x.v.lamp p) (j : ι), ∀ᶠ i in x.U.f,
      (x.v.map (s.go.wr q) i).push (rect _ p q X (Y j) i) =
        rect _ s.core q (spur s X) (Y j) i ∧
      (x.v.map (s.go.wl q) i).push (rect _ q p (Y j) X i) =
        rect _ q s.core (Y j) (spur s X) i := by
  choose r bank hr using fun i => reserve (fun j => Y j i)
  obtain ⟨p',s,h⟩ := tailored u covers p r bank
  refine ⟨p',s,fun X j => ?_⟩
  filter_upwards [g.1, s.fst, s.snd, h] with i gl hf hb hs
  let m := x.v.mask i
  have hy := @hr i gl.bright j
  constructor
  · exact box_wr x.M i gl.bright (s.go.val i m) (b := s.back.val i m)
      (hf m) (hb m) (hs m) (X i) (Y j i) hy
  · exact box_wl x.M i gl.bright (s.go.val i m) (b := s.back.val i m)
      (hf m) (hb m) (hs m) (X i) (Y j i) hy


lemma neighbors (g : Gilt P) (u : P.Band) (covers : Spans x)
    (p q : Batch x.M.N) (X : ι → Sides x.v.lamp p) (Y : ι → Sides x.v.lamp q) :
    ∃ p' q', ∃ (s : Shadow u p p') (t : Shadow u q q'),
      ∀ i j, Neighborly s t (X i) (Y j) := by
  obtain ⟨p',s,hs⟩ := near g u covers p q Y
  obtain ⟨q',t,ht⟩ := near g u covers q s.core (fun i => spur s (X i))
  refine ⟨p',q',s,t,fun i j => ?_⟩
  filter_upwards [hs (X i) j, ht (Y j) i] with k hk h
  change (x.v.map ((s.go.wr q).seq (t.go.wl s.core)) k).push _ = _
  rw [x.v.map_seq, Mor.seq_push, hk.1, h.2]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
