module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Grouping
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.IsPartProj.PartProj
public import Mathlib.Order.Hom.BoundedLattice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
public import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Projection to a sector preserves lattice operations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} (u v : R.Place) {X Y : R.C}

lemma partOut_natural (a b : ℝ) (f : Mor X Y) :
    (u.reduce a b).map f ≫ₐ u.partOut v a b Y =
      u.partOut v a b X ≫ₐ (v.reduce a b).map f :=
  (wr_seq_wl f _).trans (wl_seq_wr f _).symm

lemma partIn_natural (a b : ℝ) (f : Mor X Y) :
    (v.reduce a b).map f ≫ₐ u.partIn v a b Y =
      u.partIn v a b X ≫ₐ (u.reduce a b).map f :=
  (wr_seq_wl f _).trans (wl_seq_wr f _).symm

namespace SectorOf

variable {u v} [Grouping R]

lemma partIsLocal (h : v.SectorOf u) (hx : u.IsLocal X) :
    v.IsLocal (v.part X).obj := (h.api.part hx).isLocal

lemma partProj_natural (h : v.SectorOf u) (hx : u.IsLocal X) (hy : u.IsLocal Y) (f : Mor X Y) :
    v.partProj X ≫ₐ f = f ≫ₐ v.partProj Y :=
  (h.api.part hx).natural (h.api.part hy) f

lemma partProj_mem (h : v.SectorOf u) (hx : u.IsLocal X) {S : Sb X}
    {x : El X} (hs : x ∈ S) : v.partProj X x ∈ S :=
  (h.api.part hx).proj_mem (h.api.part (hx.of_monic S.incl_monic)) hs

lemma partProj_push (h : v.SectorOf u) (hx : u.IsLocal X) (S : Sb X) :
    (v.partProj X).push S = v.part X ⊓ S :=
  (h.api.part hx).push (h.api.part (hx.of_monic S.incl_monic))

variable {a b : ℝ}

lemma out_in_apply (h : v.SectorOf u) (x : El (u.reduce a b X)) :
    u.partIn v a b X (u.partOut v a b X x) = v.partProj (u.reduce a b X) x := by
  rw [← Mor.seq_apply, h.api.out_in]

lemma in_out_apply (h : v.SectorOf u) (x : El (v.reduce a b X)) :
    u.partOut v a b X (u.partIn v a b X x) = x := by
  rw [← Mor.seq_apply, h.api.in_out]
  simp

lemma partOut_epic (h : v.SectorOf u) (a b : ℝ) (X : R.C) :
    (u.partOut v a b X).Epic := fun y => ⟨_, h.in_out_apply y⟩

lemma partIn_monic (h : v.SectorOf u) (a b : ℝ) (X : R.C) :
    (u.partIn v a b X).Monic := by
  intro x y e
  rw [← h.in_out_apply x, e, h.in_out_apply]

lemma partOut_push (h : v.SectorOf u) (S : Sb (u.reduce a b X)) :
    (u.partOut v a b X).push S = (u.partIn v a b X).pull S := by
  apply le_antisymm
  · rintro x ⟨y, hy, rfl⟩
    change u.partIn v a b X _ ∈ S
    rw [h.out_in_apply]
    exact h.partProj_mem (u.isLocal_reduce ..) hy
  · exact fun x hx => ⟨_, hx, h.in_out_apply x⟩

lemma partOut_push_top (h : v.SectorOf u) (a b : ℝ) (X : R.C) :
    (u.partOut v a b X).push ⊤ = ⊤ := by rw [h.partOut_push, Mor.pull_top]

lemma partOut_push_inf (h : v.SectorOf u) (S T : Sb (u.reduce a b X)) :
    (u.partOut v a b X).push (S ⊓ T) =
      (u.partOut v a b X).push S ⊓ (u.partOut v a b X).push T := by
  simp only [h.partOut_push, Mor.pull_inf]

/-- Projection to a sector as a bounded lattice hom. -/
def partOutHom (h : v.SectorOf u) (a b : ℝ) (X : R.C) :
    BoundedLatticeHom (Sb (u.reduce a b X)) (Sb (v.reduce a b X)) where
  toFun := (u.partOut v a b X).push
  map_top' := h.partOut_push_top a b X
  map_bot' := Mor.push_bot _
  map_sup' := Mor.push_sup _
  map_inf' := h.partOut_push_inf

lemma partOutHom_apply (h : v.SectorOf u) (S : Sb (u.reduce a b X)) :
    h.partOutHom a b X S = (u.partOut v a b X).push S := rfl

lemma incl_push_part (h : v.SectorOf u) (hx : u.IsLocal X) (S : Sb X) :
    S.incl.push (v.part S.obj) = (v.partProj X).push S := by
  rw [part, ← Mor.range_seq, h.partProj_natural (hx.of_monic S.incl_monic) hx,
    Mor.range_seq, S.range_incl]

lemma iso_partOut (h : v.SectorOf u) (S : Sb (u.reduce a b X)) :
    Nonempty (IsoA ((u.partOut v a b X).push S).obj (v.part S.obj).obj) := by
  refine ⟨(Mor.Monic.seq (Sb.incl_monic _) (h.partIn_monic a b X)).iso
    (Mor.Monic.seq (Sb.incl_monic _) S.incl_monic) ?_⟩
  rw [Mor.range_seq, Mor.range_seq, Sb.range_incl, Sb.range_incl, ← Mor.seq_push,
    h.api.out_in, h.incl_push_part (u.isLocal_reduce ..)]

end SectorOf

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
