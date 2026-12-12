module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.Duality

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# The pairing descends

On cycles use the usual two-patch cup formula on the overlap,
taking residue at infinity.
-/
open LaurentPolynomial Matrix
variable {K : Type} [Field K] [Algebra ℚ K]
variable {n : Type} [DecidableEq n] [Fintype n] {d : ℕ}

namespace LaurentComplex
variable (U : LaurentComplex K d n)

def cup (a f b g : Col n K) : K :=
  U.chord a g - U.chord f (b - U.D g)

namespace Sound
variable {U} (s : U.Sound)
variable {a f a' f' b g : Col n K}
include s

lemma cup_swap (a f b g) :
    U.cup b g a f = (-1:K)^(U.w+1) * U.cup a f b g := by
  unfold cup
  rw [s.chord_swap f b, s.chord_swap (a - U.D f) g,
    map_sub, LinearMap.sub_apply, map_sub, s.by_parts,
    zpow_add₀ (by simp : (-1:K) ≠ 0), zpow_one]
  ring

lemma cup_zero (ha : U.Cycle a f) (hb : U.Cycle b g)
    (hz : U.cl a = 0) :
    U.cup a f b g = 0 := by
  obtain ⟨x,hx,rfl⟩ := (s.toReg.cl_eq_zero ha.plus).mp hz
  have hm := s.chord_minus (by omega) (s.toReg.cycle_boundary ha) hb.minus
  rw [map_sub U.chord, LinearMap.sub_apply, map_sub, s.chord_plus hx hb.plus, zero_sub] at hm
  rwa [cup, s.by_parts]

lemma cup_eq (ha : U.Cycle a f) (ha' : U.Cycle a' f') (hb : U.Cycle b g)
    (h : U.cl a = U.cl a') :
    U.cup a f b g = U.cup a' f' b g := by
  rw [cup, cup, ← sub_eq_zero, sub_sub_sub_comm,
    ← LinearMap.sub_apply, ← LinearMap.sub_apply, ← map_sub, ← map_sub]
  exact s.cup_zero (ha.sub ha') hb (by rw [s.toReg.cl_sub, h, sub_self])

lemma duet_cup (ha : U.Cycle a f) (hb : U.Cycle b g) :
    U.cupForm (U.cl a) (U.cl b) = U.cup a f b g := by
  have ha' := s.toReg.cycle_pack (U.cl a)
  have hb' := s.toReg.cycle_pack (U.cl b)
  rw [duet_eq, ← cup,
    s.cup_eq ha' ha hb' (s.toReg.cl_pack _),
    s.cup_swap, s.cup_eq hb' hb ha (s.toReg.cl_pack _), ← s.cup_swap]

lemma duet_swap (v w) :
    U.cupForm w v = (-1:K)^(U.w+1) * U.cupForm v w :=
  s.cup_swap ..

lemma duet_zero {p q} {v w} (h : p+q = U.w+2)
    (hv : v ∈ U.F p) (hw : w ∈ U.F q) :
    U.cupForm v w = 0 := by
  obtain ⟨a,f,ha,rfl⟩ := s.toReg.mem_F.mp hv
  obtain ⟨b,g,hb,rfl⟩ := s.toReg.mem_F.mp hw
  rw [s.duet_cup ha.toCycle hb.toCycle, cup,
    s.chord_step (by omega) ha.ha hb.hf, s.chord_step (by omega) ha.hf (s.at_minus hb), sub_zero]
