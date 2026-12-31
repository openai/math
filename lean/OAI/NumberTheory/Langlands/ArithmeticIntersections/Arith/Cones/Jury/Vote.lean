module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cones.Trials
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodBridge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimTilt
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongCuts

/-!
# The wide-limit vote
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter (Tendsto)

variable {I : Type} {U : UFrame I} {R : I → Arith}


namespace Cones.Jury

open Filter CategoryTheory.Langlands.Aud

variable [Serre.Available.{0}] {L : Arith} {l : ALim U R (Map.id L)}
  {a : ∀ i, Deck (R i)}
  (j : Jury l) (r s : Trial U a)

variable (A B : r.T.Bundle)

abbrev base (l : ALim U R (Map.id L)) (r : Trial U a) (A : r.T.Bundle) :=
  l.pass.bridge (r.ui A)

@[instance_reducible]
def integral : j.model.aud.Seat :=
  ⟨⟨_,((base l r A).good j.model).good⟩,
   (l.pass.lim (r.ui A)).obj, ((base l r A).good j.model).iso⟩

private theorem calls :
    (j.integral r A).Calls r.p (fun i h => (r.m i h).c A.obj) := by
  refine .of_forall fun i h => ?_
  change ((r.patch i).bundle A).obj = _
  rw [r.patch_eq i h]; rfl

theorem basemap (f : Mor A.obj B.obj) :
    (j.integral r A).Holds (j.integral r B) r.p (fun i h => (r.m i h).c.map f)
      ((base l r A).mor (base l r B) (fun i => (r.patch i).arrow A B f)
        (B' := l.pass.lim (r.ui B))) := by
  rw [← Bridge.good_mor (m := j.model)]
  refine ⟨_, .of_forall fun i h => ?_, rfl⟩
  change Like ((r.patch i).arrow A B f) _
  rw [r.patch_eq i h]
  exact .refl _

theorem align_ex :
    ∃ e : IsoA (j.integral r A).out (j.x r A.obj).out,
      (j.integral r A).Holds (j.x r A.obj) r.p (fun i h => aid ((r.m i h).c A.obj)) e.hom ∧
      (j.x r A.obj).Holds (j.integral r A) r.p (fun i h => aid ((r.m i h).c A.obj)) e.inv :=
  (j.calls r A).iso ((j.cPencil r).calls A.obj) r.large (fun _ _ => .refl _)

def align : IsoA (l.pass.lim (r.ui A)).obj (j.C r A.obj) :=
  (j.align_ex r A).choose

theorem bundle (X : r.T.C) [IsBundle X] : IsBundle (j.C r X) :=
  IsBundle.of_iso (j.align r (.of X)).symm

@[instance_reducible]
def vote : Map r.T L where
  c := (j.C r).toAF
  g := (j.G r).toAF
  fiber := j.fiberAI r
  exactC := j.exactC r
  exactG := j.exactG r
  isBundle := j.bundle r _
  tc := (j.C r).monoidal
  tg := (j.G r).monoidal
  fiber_mul := j.fiber_mul r
  fiber_unit := j.fiber_unit r
  rank_eq := j.rank r
  deg_eq := j.deg r

def bridge : Bridge l.pass (r.bundle A) ((j.vote r).bundle A) :=
  (base l r A).via (j.align r A)

theorem mor (f : Mor A.obj B.obj) :
    (j.bridge r A).mor (j.bridge r B) (fun i => (r.patch i).arrow A B f) =
      (j.vote r).c.map f := by
  rw [bridge,bridge,Bridge.via_mor]
  exact ((j.align_ex r A).choose_spec.2.seq
    ((j.basemap r A B f).seq (j.align_ex r B).choose_spec.1)).uniq r.large
      ((j.cPencil r).arrow f) (by intros; rw [Mor.aid_seq, Mor.seq_aid]; rfl)

theorem cut_range (f : Mor A.obj B.obj) :
    (j.bridge r B).Cut (fun i => (r.patch i).cut B (A.map B f).range)
      ((j.vote r).g.sub (A.map B f).range) := by
  have g := (j.bridge r A).GenMor_mor (j.bridge r B) (fun i => (r.patch i).arrow A B f)
  rw [mor, AddMap.bundle_map] at g
  rw [(j.vote r).exactG.sub_range]
  refine g.range.congr (r.large.mono fun i h => ?_)
  dsimp only [Trial.bundle]
  rw [r.patch_eq i h]
  change (((r.m i h).bundle A).map ((r.m i h).bundle B) ((r.m i h).c.map f)).range =
    (r.m i h).g.sub (A.map B f).range
  rw [AddMap.bundle_map,(r.m i h).exactG.sub_range]

theorem cut (X : A.Cut) :
    (j.bridge r A).Cut (fun i => (r.patch i).cut A X)
      ((j.vote r).g.sub X) := by
  let f := fun x => (j.vote r).g.sub (X := A.gen) x
  let g := fun x => (j.bridge r A).cut (fun i => (r.patch i).cut A x)
  have hg : Isometry g := by
    apply Isometry.of_dist_eq
    intro x y
    refine tendsto_nhds_unique
      (((j.bridge r A).Cut_cut _).tendsto_dist ((j.bridge r A).Cut_cut _))
      (tendsto_const_nhds.congr' (r.large.mono fun i h => ?_))
    change _ = dist ((r.patch i).cut A x) ((r.patch i).cut A y)
    rw [r.patch_eq i h]
    exact ((r.m i h).dist_g_sub x y).symm
  have hc : IsClosed {x | g x = f x} :=
    isClosed_eq hg.continuous (j.vote r).isometry_g_sub.continuous
  rw [← Bridge.cut_eq_iff]
  change X ∈ {x | g x = f x}
  refine closure_minimal ?_ hc (IsDense.dense A X)
  rintro x ⟨u,rfl⟩
  let B := Bundle.of u.obj
  have : (B.map A u.incl).range = A.fiber u := by
    rw [← B.fiber_range, Sb.range_incl]
  rw [← this]
  exact (Bridge.cut_eq_iff ..).mpr (j.cut_range r B A u.incl)

theorem strong : (j.vote r).Strong := by
  intro A J t
  refine tendsto_nhds_unique
    ((j.bridge r A).tendsto_tiltSup J (fun x => j.cut r A x.2)
      (c := fun x _ => x.1) (fun _ => tendsto_const_nhds) tendsto_const_nhds)
    (tendsto_const_nhds.congr' (r.large.mono fun i h => ?_))
  dsimp only [Trial.bundle]
  rw [r.patch_eq i h]
  exact (r.strong i h A J t).symm

end Cones.Jury
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
