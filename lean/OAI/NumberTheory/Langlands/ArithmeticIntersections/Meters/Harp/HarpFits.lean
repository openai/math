module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Harp

/-!
# Stand validity
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Filter
open scoped Ac PF.PrimeCentral Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {p : Nat.Primes} {N : Type}
open Patchwork

namespace Harp

open Analysis.Langlands

variable (h : Harp B p N)

abbrev scene (s) := (h.X s).localD p (h.i s)

lemma size_le (s) {X Y : (B.prime p).L}
    (hx : Bundle.BoundedSlopes X) (hy : Bundle.BoundedSlopes Y)
    {f : Mor X Y} {a} (hf : (B.prime p).HasBound f a) :
    (h.scene s).size 0 0 f ≤ ↑(scale s * a) := by
  rw [← h.tuned s]
  exact (h.X s).law.size_le (PF.post B p) (h.i s) hx hy hf _ _

lemma size_at (s) {X Y : B.R.B}
    (hx : Bundle.BoundedSlopes X) (hy : Bundle.BoundedSlopes Y) (f : Mor X Y) :
    (h.scene s).size 0 0 ((B.prime p).atL.map f) ≤ 0 := by
  simpa using! h.size_le s hx hy ((B.prime p).hasBound_atL f)

lemma size_aid (s) {X : B.R.B} (hx : Bundle.BoundedSlopes X) :
    (h.scene s).size 0 0 (aid ((B.prime p).atL X)) ≤ 0 := by
  simpa using h.size_at s hx hx (aid X)

variable [Full B.R] [Nontrivial N]

lemma valid {D : Type} (L : LabelCat B.R.Bs (Shelf D)) [L.Law] :
    (h.stand L).Valid where
  tariff s := {
    center := h.r.fence_center _
    rays := inferInstance
    book := (h.r.c s).bookLaw
    bip_good := Bundle.BoundedSlopes.bip
    inl hx hy := h.size_at s hx (Bundle.BoundedSlopes.bip hx hy) bip.inl
    inr hx hy := h.size_at s hy (Bundle.BoundedSlopes.bip hx hy) bip.inr
    fst hx hy := h.size_at s (Bundle.BoundedSlopes.bip hx hy) hx bip.fst
    snd hx hy := h.size_at s (Bundle.BoundedSlopes.bip hx hy) hy bip.snd
  }
  fits s := {
    ok A := A.obj.2
    map A B f := h.size_at s A.obj.2 B.obj.2 f
    mul A B :=
      have a := h.size_aid s (A * B).obj.2
      ⟨a,a⟩
    unit :=
      have a := h.size_aid s (tUnit B.R.Bs).2
      ⟨a,a⟩
  }
  pair A H hH s := by
    have pair : (h.scene s).cost
        (.leaf ((B.prime p).atL A.asB.obj) 0 0)
        (.leaf ((B.prime p).atL A.asB.obj) H 0)
        (aid _) = ↑((H-0) * Real.log A.dim) :=
      (h.X s).law.wire (PF.post B p) (h.i s) A.obj.2 A.dim_pos hH.le _ _
    exact (congrArg wExtend pair).trans (by rw [sub_zero]; rfl)

end Harp
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
