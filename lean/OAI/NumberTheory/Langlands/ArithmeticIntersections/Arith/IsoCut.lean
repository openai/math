module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltBonus
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Invariance of cut data and exactness via cut degrees
-/

/-!
## Cut degree invariant under integral isomorphisms
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R S : Arith}

namespace Bundle

variable (A B : R.Bundle)

theorem d_le_push_of_monic {f : Mor A.obj B.obj} (h : f.Monic) (X : A.Cut) :
    A.d X ≤ B.d ((A.map B f).push X) := by
  apply A.d_le
  rintro U rfl
  rw [← A.fiber_push B, ← R.deg_push_of_monic h U]
  exact B.deg_le_d_fiber _

theorem d_iso (e : IsoA A.obj B.obj) (X : A.Cut) :
    B.d ((A.mapIso B e).hom.push X) = A.d X := by
  refine le_antisymm ?_ (A.d_le_push_of_monic B e.hom_monic X)
  let t := A.mapIso B e
  calc
    _ ≤ A.d (t.inv.push (t.hom.push X)) := B.d_le_push_of_monic A e.symm.hom_monic _
    _ = _ := by rw [← Mor.seq_push,t.hom_inv,Mor.aid_push]

end Bundle

theorem AddMap.fiber_sub (m : AddMap R S) (A : R.Bundle) (U : Sb A.obj) :
    (m.bundle A).fiber (m.c.sub U) = m.g.sub (A.fiber U) := by
  change ((m.fiber.app _).hom ≫ₐ m.g.map _).push (S.η.sub (m.c.sub _)) = _
  rw [Mor.seq_push, ← m.exactC.seq_sub, m.fiber.push_sub,
    R.exact.seq_sub, ← m.exactG.sub_push]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

/-!
## Exactness of bundle sequences via degrees
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped Ac

variable {R : Arith} (A B C : R.Bundle)
  {f : Mor A.obj B.obj} {g : Mor B.obj C.obj}

theorem generic_exact (h : ExactA f g) : ExactA (A.map B f) (B.map C g) := by
  rw [ExactA.iff_range, ← A.fiber_range, ← B.fiber_ker, h.range]

theorem d_le_of_exact (hf : f.Monic) (h : ExactA f g) (X : B.Cut) :
    B.d X ≤ A.d ((A.map B f).pull X) + C.d ((B.map C g).push X) := by
  apply B.d_le
  rintro U rfl
  rw [← A.fiber_pull, ← B.fiber_push]
  refine le_trans ?_ (add_le_add (A.deg_le_d_fiber _) (C.deg_le_d_fiber _))
  rw [← EReal.coe_add, EReal.coe_le_coe_iff, R.deg_push, ← R.deg_push_of_monic hf (f.pull U),
    Mor.push_pull, h.range]
  linarith

theorem exact_of_d_le (hf : f.Monic)
    (he : ExactA (A.map B f) (B.map C g))
    (hd : B.d (A.map B f).range ≤ A.deg) : ExactA f g := by
  have k : B.fiber f.range = B.fiber g.ker := by
    rw [A.fiber_range, B.fiber_ker, he.range]
  rw [ExactA.iff_range]
  apply R.eq_of_le_of_deg
  · rw [Mor.range_le_ker_iff, ← A.map_eq_zero (B := C), A.map_seq B]
    exact Mor.range_le_ker_iff.mp he.range.le
  · rw [← B.rank_fiber, ← B.rank_fiber, k]
  · rw [← A.fiber_range, k] at hd
    rw [R.deg_range_of_monic hf]
    exact EReal.coe_le_coe_iff.mp ((B.deg_le_d_fiber _).trans hd)

theorem epic_of_exact (hf : f.Monic) (he : ExactA f g) (hg : (B.map C g).Epic)
    (hd : A.deg + C.deg ≤ B.deg) : g.Epic := by
  rw [Mor.epic_iff_range]
  apply R.eq_of_le_of_deg le_top
  · rw [← C.rank_fiber, ← C.rank_fiber, B.fiber_range, hg.range, C.fiber_top]
  · have h := R.deg_exact g.short_factor
    rw [← he.range,R.deg_range_of_monic hf] at h
    unfold deg at hd
    rw [R.deg_top]
    linarith

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

/-!
## Invariance of tilted transforms under integral isomorphisms
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped NNReal

variable {R S : Arith} (A : R.Bundle) (B : S.Bundle)

theorem bonus_map (f : A.Cut → B.Cut) (hr : ∀ U, S.rank (f U).obj = R.rank U.obj)
    (hi : ∀ U V, f (U ⊓ V) = f U ⊓ f V)
    (J : List (ℝ≥0 × A.Cut)) (x : ℝ) (U : A.Cut) :
    B.bonus (J.map fun p => (p.1, f p.2)) x (f U) = A.bonus J x U := by
  induction J with
  | nil => simp [hr]
  | cons p J ih => rw [List.map_cons, bonus_cons, bonus_cons, ih, ← hi, hr]

theorem tiltSup_of_surjective (f : A.Cut → B.Cut) (hr : ∀ U, S.rank (f U).obj = R.rank U.obj)
    (hi : ∀ U V, f (U ⊓ V) = f U ⊓ f V)
    (hd : ∀ U, B.d (f U) = A.d U) (hf : Function.Surjective f)
    (J : List (ℝ≥0 × A.Cut)) (x : ℝ) :
    B.tiltSup (J.map fun p => (p.1, f p.2)) x = A.tiltSup J x := by
  rw [tiltSup_eq_bonus, tiltSup_eq_bonus, ← hf.iSup_comp]
  exact iSup_congr fun U =>
    congrArg₂ _ (hd U) (congrArg _ (A.bonus_map B f hr hi J x U))

theorem tiltSup_iso (C : R.Bundle) (e : IsoA A.obj C.obj)
    (J : List (ℝ≥0 × A.Cut)) (x : ℝ) :
    C.tiltSup (J.map fun p => (p.1, (A.mapIso C e).hom.push p.2)) x = A.tiltSup J x :=
  let q := A.mapIso C e
  A.tiltSup_of_surjective C q.sub ((len _).sb_push_monic q.hom_monic)
    (map_inf q.sub) (A.d_iso C e) q.sub.surjective J x

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
