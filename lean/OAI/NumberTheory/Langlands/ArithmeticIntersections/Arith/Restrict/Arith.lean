module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict.Tensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict.Reflection
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionPart
import OAI.NumberTheory.Langlands.AFExact

/-!
# The restricted arithmetic and the inclusion map
-/

@[expose] public section

noncomputable section

open Set Function Filter Cardinal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict

open scoped Ac
open Token

variable {R : Arith} {D : Set R.Token}

/-- Covers and torsion/bundle decompositions. -/
def Pieces (D : Set R.Token) : Prop :=
  ∀ X, Token.obj .c X ∈ D →
    (∃ (A : R.C) (p : Mor A X), Token.arr .c p ∈ D ∧ IsBundle A ∧ p.Epic) ∧
    (∃ (T B : R.C) (i : Mor T X) (q : Mor X B),
      Token.arr .c i ∈ D ∧ Token.arr .c q ∈ D ∧ ShortExactA i q ∧
      IsZeroA (R.η T) ∧ IsBundle B)

theorem pieces (R : Arith) : ∀ᶠ D in test R, Pieces D := by
  apply test_of
  · unfold Pieces; ec_reflect
  intro D m X hx
  obtain ⟨i, e⟩ := (m.stationary_obj.mp hx).exists
  rw [← e]
  let f := m.f i
  obtain ⟨A, p, h, hp⟩ := R.cover' X
  have : IsBundle A := ⟨h⟩
  refine ⟨⟨_, _, m.arr i .c p, f.isBundle, f.exactC.map_epic hp⟩,
    ⟨_, _, _, _, m.arr i .c (R.tors X).incl, m.arr i .c (R.tors X).proj,
      f.exactC (R.tors X).short, ?_, f.isBundle⟩⟩
  exact (f.g.map_isZero IsTorsion.zero).of_iso (f.fiber.app _)


namespace Setup
variable (p : Setup D)

private theorem faithful' (s) : (p.inc (s := s)).Faithful := fun _ _ => p.faithful

theorem exactη : p.η.toAF.Exact :=
  .of_seq (((p.exact _).seq R.exact).of_iso p.cell) (p.faithful' _)

theorem tors_iff (X : p.cat .c) : IsZeroA (p.η X) ↔ IsZeroA (R.η (p.inc X)) :=
  ⟨fun h => (p.inc.map_isZero h).of_iso (p.cell.app X),
    fun h => (p.faithful' _).of_map_isZero (h.of_iso (p.cell.app X).symm)⟩

private theorem detects {X : p.cat .c} (h : IsBundle (p.inc X)) :
    DetectInto p.η.toAF X := by
  intro A f e
  apply p.faithful
  rw [AF.map_zero]
  apply h.detectInto
  apply (p.cell.app X).hom_isIso.cancel_right.mp
  simpa [e] using p.cell.natural f

private theorem parts (pc : Pieces D) (X : p.cat .c) :
    ∃ (T B : p.cat .c) (i : Mor T X) (q : Mor X B), ShortExactA i q ∧
      IsZeroA (p.η T) ∧ IsBundle (p.inc B) := by
  obtain ⟨T, B, i, q, h, k, ⟨a, b, c⟩, z, v⟩ := (pc _ X.2).2
  exact ⟨⟨T, (p.closed.ends _ h).1⟩, ⟨B, (p.closed.ends _ k).2⟩, p.ofMem i h, p.ofMem q k,
    ⟨a, b, c⟩, (p.tors_iff _).mpr z, v⟩

private theorem bundle (pc : Pieces D) {X : p.cat .c}
    (h : DetectInto p.η.toAF X) : IsBundle (p.inc X) := by
  obtain ⟨T, B, i, q, w, z, v⟩ := p.parts pc X
  have hm : q.Monic := by
    rw [Mor.monic_iff_ker, ← w.exact.range, h (z.eq_from (p.η.map i)), Mor.range_zero]
  exact IsBundle.of_monic ((p.exact _).map_monic hm)

private def compare {s} (X : p.cat s) :
    AI (p.inc.seq (tLeft (p.inc X))) ((tLeft X).seq p.inc) where
  app Y := (p.monoidal s).mul X Y
  natural f := by simpa using! (p.monoidal s).mul_nat (aid X) f

private theorem leftExact {s} (X : p.cat s)
    (h : (tLeft (p.inc X)).Exact) : (tLeft X).Exact :=
  .of_seq (((p.exact _).seq h).of_iso (p.compare X)) (p.faithful' _)

private theorem tors (pc : Pieces D) (X : p.cat .c) :
    ∃ U : Sb X, IsZeroA (p.η U.obj) ∧ ∀ V : Sb X, IsZeroA (p.η V.obj) → V ≤ U := by
  obtain ⟨T, B, i, q, w, z, v⟩ := p.parts pc X
  refine ⟨i.range, z.of_iso (p.η.iso
    (i.range.incl_monic.iso w.monic i.range.range_incl)), fun V h => ?_⟩
  rw [w.exact.range, Mor.le_ker_iff]
  exact p.detects v (h.eq_from _)


@[instance_reducible]
def arith (pc : Pieces D) : Arith where
  C := p.cat .c
  G := p.cat .g
  ηT := p.η
  exact := p.exactη
  rightExact_left X := by
    exact .of_seq
      (((p.exact _).rightExact.seq (R.rightExact_left _)).of_iso (p.compare X)) (p.faithful' _)
  exact_leftG X := by exact p.leftExact X (R.exact_leftG _)
  deg X := R.deg (p.inc X)
  rank X := R.rank (p.inc X)
  rank_exact := fun _ _ _ _ _ h => R.rank_exact (p.exact _ h)
  rank_pos := fun _ h => by exact R.rank_pos (mt (p.faithful' _).of_map_isZero h)
  rank_unit := by exact (R.rank_iso (p.monoidal .g).unit.symm).trans R.rank_unit
  rank_tensor X Y := by
    exact (R.rank_iso ((p.monoidal .g).mul X Y).symm).trans (R.rank_tensor ..)
  deg_exact := fun _ _ _ _ _ h => R.deg_exact (p.exact _ h)
  tors_max' := by exact p.tors pc
  cover' X := by
    obtain ⟨A, f, h, b, e⟩ := (pc _ X.2).1
    exact ⟨⟨A, (p.closed.ends _ h).1⟩, p.ofMem f h, p.detects b, e⟩
  unit_bundle' := by exact p.detects (IsBundle.of_iso (p.monoidal .c).unit.symm)
  deg_pos' X h k := by exact R.deg_pos' _ ((p.tors_iff X).mp h) (mt (p.faithful' _).of_map_isZero k)
  exact_left' X h := by exact p.leftExact X (R.exact_left' _ (p.bundle pc h).detectInto)
  bundle_tensor' X Y h k := by
    have := p.bundle pc h
    have := p.bundle pc k
    exact p.detects (IsBundle.of_iso ((p.monoidal .c).mul X Y).symm)
  deg_tensor' X Y h := by
    refine (R.deg_iso ((p.monoidal .c).mul X Y).symm).trans
      ((R.deg_tensor' _ _ (p.bundle pc h).detectInto).trans ?_)
    erw [R.rank_iso (p.cell.app X), R.rank_iso (p.cell.app Y)]
    rfl

def map (pc : Pieces D) : Map (p.arith pc) R where
  c := p.inc
  g := p.inc
  fiber := p.cell
  exactC := p.exact _
  exactG := p.exact _
  isBundle := fun {_} h => by exact p.bundle pc h.detectInto
  tc := p.monoidal _
  tg := p.monoidal _
  fiber_mul := p.cell_mul
  fiber_unit := p.cell_unit
  rank_eq _ := rfl
  deg_eq _ := rfl

end Setup
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict
