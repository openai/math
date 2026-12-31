module

public import OAI.NumberTheory.Langlands.SatArrow
public import OAI.NumberTheory.Langlands.AcProjectors

/-!
# Factorized matrix strictness

Abstract fiber diagram underlying the two-pencil calculation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Mix

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith}

-- k is ordinary kernel of f;g. p is left event, q right event.
-- c is the complement-of-right test, in the middle.
structure Circuit (O S M T : R.Bundle) where
  k : Mor O.obj S.obj
  f : Mor S.obj M.obj
  g : Mor M.obj T.obj
  p : Mor S.obj S.obj
  q : Mor S.obj S.obj
  c : Mor M.obj M.obj
  t : Mor T.obj T.obj
  e : Mor O.obj O.obj

namespace Circuit

variable {O S M T : R.Bundle} (D : Circuit O S M T)

structure Laws : Prop where
  km : D.k.SatMono
  kernel : (D.f ≫ₐ D.g).ker = D.k.range
  fm : D.f.SatMono
  strict : IsBundle (D.f ≫ₐ D.g).range.quot
  left : D.p.Idem
  right : D.q.Idem
  last : D.t.Idem
  comm : D.p ≫ₐ D.q = D.q ≫ₐ D.p
  test : D.f ≫ₐ D.c = (aid _ - D.q) ≫ₐ D.f
  event : D.k ≫ₐ D.p ≫ₐ D.q = D.e ≫ₐ D.k
  through : (D.f ≫ₐ D.g) ≫ₐ D.t = (D.p ≫ₐ D.q) ≫ₐ D.f ≫ₐ D.g

end Circuit

open Mor

variable {X Y : R.C}

theorem idem_closed [IsBundle X] {p : Mor X X} (h : p.Idem) : IsBundle p.range.quot := by
  rw [← h.ker_compl]
  exact R.isBundle_quot_ker _

theorem inf_closed {U V : Sb X} (h : IsBundle U.quot) (k : IsBundle V.quot) :
    IsBundle (U ⊓ V).quot := by
  rw [isBundle_quot_iff] at *
  intro W hw
  exact le_inf (h W (hw.trans (R.η.sub_mono inf_le_left)))
    (k W (hw.trans (R.η.sub_mono inf_le_right)))

theorem idem_range {f : Mor X Y} {p : Mor X X} {q : Mor Y Y}
    (hq : q.Idem) (h : f ≫ₐ q = p ≫ₐ f) :
    (p ≫ₐ f).range = f.range ⊓ q.range := by
  rw [← h, range_seq, hq.push_eq]
  rw [sends_iff_push, ← range_seq, h, range_seq]
  exact push_le_range ..

namespace Circuit

variable {O S M T : R.Bundle} (D : Circuit O S M T)

abbrev a := D.p ≫ₐ D.f

def first : M.Cut := (S.map M D.a).range

def second : M.Cut := D.first ⊓ (M.map M D.c).ker

def cut : M.Cut := D.second ⊓ (M.map T D.g).ker

namespace Laws

variable {D} (h : D.Laws)

include h

theorem pq : (D.p ≫ₐ D.q).Idem := h.left.seq h.right h.comm

theorem origin : D.e.Idem := by
  apply h.km.monic.cancel.mp
  rw [seq_assoc, ← h.event, ← seq_assoc, ← h.event, seq_assoc, h.pq.eq]

theorem first_closed : IsBundle D.a.range.quot := by
  rw [a, range_seq]
  exact h.fm.push _ (idem_closed h.left)

theorem first_sat : M.IsSat D.first D.a.range :=
  ⟨S.fiber_range M _, h.first_closed⟩

theorem first_strict : IsBundle (D.c.push (M.sat D.first)).quot := by
  rw [h.first_sat.sat_eq, ← range_seq, a, seq_assoc, h.test, ← seq_assoc, range_seq]
  exact h.fm.push _ (idem_closed <| h.left.seq h.right.compl (by rw [sub_seq, seq_sub, aid_seq, seq_aid, h.comm]))

theorem second_range :
    D.a.range ⊓ D.c.ker = ((D.p ≫ₐ D.q) ≫ₐ D.f).range := by
  rw [a, range_seq, ← push_inf_pull, ← ker_seq, h.test, ker_seq,
    h.fm.monic.ker, pull_bot, h.right.ker_compl, range_seq, h.left.range_seq h.right h.comm]

theorem second_sat : M.IsSat D.second ((D.p ≫ₐ D.q) ≫ₐ D.f).range := by
  constructor
  · rw [← h.second_range, M.fiber_inf, h.first_sat.1, M.fiber_ker M]
    rfl
  · rw [range_seq]
    exact h.fm.push _ (idem_closed h.pq)

theorem second_strict : IsBundle (D.g.push (M.sat D.second)).quot := by
  rw [h.second_sat.sat_eq, ← range_seq, seq_assoc, idem_range h.last h.through]
  exact inf_closed h.strict (idem_closed h.last)

theorem cut_eq : D.cut = (O.map M (D.k ≫ₐ D.f)).push (O.fiber D.e.range) := by
  rw [cut, ← h.second_sat.1, ← M.fiber_ker T, ← M.fiber_inf, ← O.fiber_push,
    range_seq, ← push_inf_pull, ← ker_seq, h.kernel, inf_comm, ← idem_range h.pq h.event,
    range_seq, seq_push]

theorem rank : R.rank D.cut.obj = R.rk D.e.range.obj := by
  rw [h.cut_eq, ← O.rank_fiber]
  exact (len _).sb_push_monic ((O.monic_map_iff M _).mpr (h.km.seq h.fm).monic) _

theorem degree : M.d D.cut = R.deg D.e.range.obj := by
  rw [h.cut_eq, O.d_push_sat M (h.km.seq h.fm)]
  exact Bundle.IsSat.d_eq ⟨rfl, idem_closed h.origin⟩

end Laws
end Circuit
end OAI.NumberTheory.Langlands.ED.Mix
