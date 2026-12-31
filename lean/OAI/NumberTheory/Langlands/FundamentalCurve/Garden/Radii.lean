module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Garden.Gala
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.Bars

/-! # Tape maps intertwine radices -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Garden

open ArithmeticIntersections Arith ED
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable {l : t.Label G} {m : PrimeMotion P G}
variable {w : ℝ}

private lemma faithful (s : Staples l m) (hw : 0 ≤ w)
    (B : Box L) (le : w ≤ B.mass) :
    (l.eval w B.profile).Monic := by
  have e := s.ms.1.maximal hw {B} (by simp)
  simp [max_eq_right (sub_nonpos.mpr le)] at e
  have v := s.prices.slots.valid
  rw [← v.ev_boxMap B (v.ok_box B w) le_rfl hw]
  refine Mor.Monic.seq ?_ (v.boxMap_iso B w).monic
  refine ((t.T w).monic_map_iff (t.S B w) _).mp ?_
  apply (len_faithful _).monic_of_rk
  change (len _).sb (t.evG B w).ker = 0 at e
  simpa [e] using (len _).ker_add_rk (t.evG B w)

variable [Division] {d : Type} [Fintype d]

lemma radii (s : Staples l m)
    {F : Parade P L G d} (h : F.Badge l m)
    (a : ∀ W, Staples (F W).label m) {u : ℝ} {p} (hp : p ∈ t.uses) (le : u ≤ w) :
    (F.T u).Natural (F.T w) (F.domain u)
      (fun W => (F W).tape.radT p _ _) := by
  intro W V hw hv f
  have step (X) := add_le_add_left le (F.shift X)
  have pos := (lt_of_lt_of_le hv (step V))
  let B : Box L := ⟨⟨0,L,s.tape.pos,by simp⟩,_,div_pos pos s.tape.pos⟩
  have ok := s.prices.slots.valid.ok_box B 0
  have ev (X) (hx : X ∈ F.domain u) :=
    (a X).prices.slots.valid.eval_rad ((h.obj X).uses.symm ▸ hp)
      ((a X).prices.slots.valid.ok_box B _) (le_of_lt hx) (step X)
  apply (faithful (a V) pos.le B (by simp [B, Box.mass, FBand.len,s.tape.pos.ne'])).cancel.mp
  erw [Mor.seq_assoc, ← ev V hv, ← Mor.seq_assoc,
    ← (h.map f).eval hw hv ok, Mor.seq_assoc, ← (h.map f).rad hp le ok,
    ← Mor.seq_assoc, ev W hw, Mor.seq_assoc,
    (h.map f).eval (lt_of_lt_of_le hw (step W)) pos ok, Mor.seq_assoc]
  rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Garden
