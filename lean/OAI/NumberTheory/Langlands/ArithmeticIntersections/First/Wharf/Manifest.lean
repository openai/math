module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Wharf.Shelf
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.EntropyGeoMetric

/-! # Manifest: band kernel and surjectivity in actual local categories

Any Solution transported to Shelf arithmetic columns. Emitter variance
means that a surjection with kernel reduction is stated as a monomorphism
with image reduction. This is a corollary of the Shelf dictionary but we
prove it explicitly too. Use any axes count etc; `Accurate` identifies
all the subobjects.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Wharf

open EN Band
open scoped Ac

variable {o : OrdFrame} {F : GField} {n : FinPlace F → ℝ}
    {W : World o.kit (FinPlace F)} {M : Cameras W} {ι : Views F}
    {b : Bin F} {m : o.Axes} {w : o.Width} {x : State W.gen (vecLab F m w).lab}
    {R : AR n} {s : R.Stationary} {feed : AF o.plan.rows R.C} {B : Shelf W R feed}

theorem manifest (h : B.Valid s) (q : Solution ι M b m w x) :
    ∃ z : Sb (R.gen (feed (tape F m w))), B.face (wire F m w) z = x ∧
      (len R.G).sb z = m.ρ * b.μ ∧ -R.d _ z = ↑(Band.price b m w) ∧
    ∀ (p : Nat.Primes) (v : AbovePrime F p) (H : ℝ), 0 < H →
      ∀ (U : o.Width), Precision b p H U →
      let v' := v.1
      let readout := ((R.win v').map (feed.map (rad F m U w 0))).seg 0 H
      ∃ d, B.page v' 0 H (wire F m U) d = digit ι M b m p v H U ∧
        (d.incl ≫ₐ readout).Monic ∧ (d.incl ≫ₐ readout).range = R.sp v' z 0 H := by
  obtain ⟨z,hz⟩ := (h.face.range (wire F m w)).ge q.cut
  refine ⟨z,hz,?_,?_,?_⟩
  · simpa [← hz,h.face.size] using q.codim
  · exact (h.height _ z).symm.trans (hz ▸ q.cost)
  intro p v H hH U hU v' r
  have g := h.page v' 0 H
  rw [max_eq_right hH.le] at g
  have e := q.congruences p v H hH U hU
  obtain ⟨d,hd⟩ := (g.range (wire F m U)).ge e.sub
  have hs : B.page v' 0 H (wire F m w) (R.sp v' z 0 H) = reduce W x v.1 H := by
    simpa [hz] using (h.sp (wire F m w) v' 0 H z).symm
  have hr : (d.incl ≫ₐ r).range = R.sp v' z 0 H := by
    rw [Mor.range_seq,Sb.range_incl]
    apply eq_of_forall_ge_iff
    intro y
    have he := e.kernel ((g.range (wire F m w)).le (Set.mem_range_self y))
    rw [Congruent, ← hd, ← hs] at he
    unfold r
    rw [rad_zero]
    exact ((g.emit _ _ _ ..).symm.trans he).trans (g.emits ..)
  refine ⟨d,hd, (len_faithful _).monic_of_rk ?_, hr⟩
  unfold Length.rk
  rw [hr]
  simpa [← hs,← hd,g.size] using! e.length.trans e.size.symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Wharf
