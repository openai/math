module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Press
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Conservatory.PitchLaw

/-!
# The raw samples of a ready press are sound
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Filter
open scoped Ac PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {p : Nat.Primes}

open Node
variable [Full B.R] {E : Finset Nat.Primes}

namespace Press

namespace Ready

variable [VerticalSystem] [TestAPI] [HaveSys] {d : Press B}


private lemma old_blank (rd : d.Ready) (n) (i : d.c.Sky p) (M : ℝ)
    (A : Row B.R.Bs) :
    d.heat n i M ((d.L n).inclR.row A) = 0 := by
  rw [rd.oven]
  let A' := (d.L n).inclR.row A
  let r := (d.c.harp i).r
  let x := Drawer.reds (J := n.factorial) (max M 0)
  have hx : 0 ≤ x := Drawer.reds_nonneg (le_max_right ..)
  have h := (rd.scans n i).dist_sq A' (r.oven_tame _ hx) (r.oven_tame _ (le_refl _))
    (r.oven_curve _ hx le_rfl)
  have size (d') : A'.lLab.dec.size d' = 0 := Shelf.Decor.size_unit _
  have rw0 : (d.w n i).point (d.k n i) A' (r.oven A'.lLab 0) = 0 := by
    rw [r.oven_zero]
    exact (rd.scans n i).blank A'
  simp only [rw0, size, zero_mul, finsum_zero] at h
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp h)

theorem sound (rd : d.Ready) (E : Finset Nat.Primes) : (d.raw E).Sound where
  pure _ n i := (rd.shines 0 n i).pure
  heat_rk _ n i M A := by
    change rk (d.heat n i M A) = 0
    rw [rd.oven]
    exact (rd.scans n i).rank A
      ((d.c.harp i).r.oven_tame _ (Drawer.reds_nonneg (le_max_right ..)))
  heat_old _ n i := rd.old_blank n i
  spreads _ n i := by
    have v := rd.voice n i
    exact ⟨v.zero, v.act, v.shift, v.sum, v.mul⟩
  mean p n A x y hx hy := by
    have ex {z : (d.raw E).O p A} (h : IsScalarBound 0 z) :
        ∃ a : (B.prime p).Lat A.asB.bdl, a.pt = z :=
      (Place.exists_pt_iff _).mpr h
    obtain ⟨a,rfl⟩ := ex hx
    obtain ⟨b,rfl⟩ := ex hy
    refine Eq.trans ?_ (d.c.mean_pitch_sq a b)
    exact congrArg (d.c.mean p) (funext fun i =>
      congrArg (· ^ 2) ((rd.voice n i).sample_dist a b))

end Ready
end Press
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
