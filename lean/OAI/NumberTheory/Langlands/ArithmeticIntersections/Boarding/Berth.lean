module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Boarding.Ray
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TMap.Reshape.Window

/-!
# Retention of crossings
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Boarding

open scoped Ac
open Arith

variable {R : Arith}

open Filter
noncomputable section

section

variable {C D : Ac} [Abel D] {X Y Z : C} {X' Y' Z' : D} {F : AF C D}
  {i : IsoA (F X) X'} {j : IsoA (F Y) Y'} {k : IsoA (F Z) Z'}
  {f : Mor X Y} {f' : Mor X' Y'} {g : Mor Y Z} {g' : Mor Y' Z'}

theorem left_leg (d : F.Carries j k g g') (mon : g'.Monic)
    (both : F.Carries i k (f ≫ₐ g) (f' ≫ₐ g')) : F.Carries i j f f' := by
  apply mon.cancel.mp
  rw [Mor.seq_assoc, ← d.comm, ← Mor.seq_assoc, ← F.map_seq, both.comm,
    Mor.seq_assoc]

theorem right_leg (c : F.Carries i j f f') (epi : f'.Epic)
    (both : F.Carries i k (f ≫ₐ g) (f' ≫ₐ g')) : F.Carries j k g g' := by
  rw [AF.Carries, ← j.inv_isIso.cancel_left, ← epi.cancel, IsoA.inv_hom_seq,
    ← Mor.seq_assoc, c.inv_comm, Mor.seq_assoc, ← Mor.seq_assoc (F.map f),
    ← F.map_seq, both.comm, IsoA.inv_hom_seq]

end

variable {S : Arith} {T : ℝ → R.Bundle} {T' : ℝ → S.Bundle}

/-- Widthwise comparison for source bundles (width ≥ 0). -/
abbrev Frontage (m : TMap R S) (T : ℝ → R.Bundle) (T' : ℝ → S.Bundle) :=
  (w : ℝ) → 0 ≤ w → IsoA (m.c (T w).obj) (T' w).obj

variable {m : TMap R S} {i : Frontage m T T'}

structure Port.Berth (i : Frontage m T T') (X : Port T) (X' : Port T') where
  iso (w : ℝ) : IsoA (m.c (X.X w).obj) (X'.X w).obj
  ev {w} (h : 0 ≤ w) : m.c.Carries (i w h) (iso w) (X.ev w) (X'.ev w)
  rad (p) {u w} : u ≤ w → m.c.Carries (iso u) (iso w) (X.rad p u w) (X'.rad p u w)

structure Ray.Berth (i : Frontage m T T') (X : Ray T) (X' : Ray T') where
  iso (w : ℝ) : IsoA (m.c (X.X w).obj) (X'.X w).obj
  ev {w} (h : 0 ≤ w) : m.c.Carries (iso w) (i w h) (X.ev w) (X'.ev w)
  rad (p) {u w} : u ≤ w → m.c.Carries (iso w) (iso u) (X.rad p u w) (X'.rad p u w)

variable {ρ} {ν : R.Place} {ν' : S.Place} (r : m.Reshape ρ ν ν')
  {a b a' b' : ℝ} (ha : ρ a a') (hb : ρ b b') (le : a' ≤ b') {q : Nat.Primes}

include le

namespace Port

theorem berth_cross {X Y : Port T} {X' Y' : Port T'}
    (j : Berth i X X') (k : Berth i Y Y')
    (hx : X'.Clear ν' q) (hy : Y'.Clear ν' q) {c d}
    (hc : X.Crosses Y ν a b c) (hd : X'.Crosses Y' ν' a' b' d)
    (u) : m.c.Carries (r.reduceCmp ha hb (j.iso u)) (r.reduceCmp ha hb (k.iso u)) (c u) (d u) := by
  obtain ⟨w,e,hw,h⟩ :=
    ((hx.broad le).and ((eventually_ge_atTop 0).and (eventually_ge_atTop u))).exists
  apply left_leg (r.carries_reduce ha hb (k.rad q h)) (hy.away le h).monic
  rw [← hc.rad q h, ← hd.rad q h]
  apply (r.carries_reduce ha hb (j.rad q h)).seq
  apply right_leg (r.carries_reduce ha hb (j.ev hw)) e
  rw [hc.ev hw, hd.ev hw]
  exact r.carries_reduce ha hb (k.ev hw)

end Port

namespace Ray

theorem berth_cross {X Y : Ray T} {X' Y' : Ray T'}
    (j : Berth i X X') (k : Berth i Y Y')
    {f} (hx : X'.lane.Good ν' f q) (hy : Y'.lane.Good ν' f q) {c d}
    (hc : X.lane.Crosses Y.lane ν a b c) (hd : X'.lane.Crosses Y'.lane ν' a' b' d)
    (u) : m.c.Carries (r.reduceCmp ha hb (j.iso u)) (r.reduceCmp ha hb (k.iso u)) (c u) (d u) := by
  obtain ⟨w,e,hw,h⟩ :=
    ((hy.broad le).and ((eventually_ge_atTop 0).and (eventually_ge_atTop u))).exists
  apply right_leg (r.carries_reduce ha hb (j.rad q h)) (hx.iso h le).epic
  erw [← hc.rad q h, ← hd.rad q h]
  refine AF.Carries.seq ?_ (r.carries_reduce ha hb (k.rad q h))
  apply left_leg (r.carries_reduce ha hb (k.ev hw)) e
  erw [hc.ev hw, hd.ev hw]
  exact r.carries_reduce ha hb (j.ev hw)

end Ray

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Boarding
