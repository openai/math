module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Reindex
import OAI.NumberTheory.Langlands.Wires.Free
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-! # Erasing rank one spectators for ambient -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom

open scoped Ac
open Filter Topology Low Display

variable [Wires.ExtensionKit.{0,0}]

lemma wl_cyl {A : Cloud} {d} {X Y Z : A.N}
    {f : Mor (A.W.eval d Y) (A.W.eval d Z)} (hf : f.IsIso)
    {p} (hp : A.R.SupportsSb (d := d) (X := X) ⊥ p) :
    ((A.R.activeAt d).wl X f).push (A.R.cyl Y p) = A.R.cyl Z p := by
  apply le_antisymm
  · exact A.R.cyl_disjoint hp ((A.R.storedAt d).supports_top _) disjoint_bot_left
  · obtain ⟨g,-,h⟩ := hf
    have k := ((A.R.activeAt d).wl X f).push_mono
      (A.R.cyl_disjoint (g := g) hp ((A.R.storedAt d).supports_top _) disjoint_bot_left)
    rwa [← Mor.seq_push, ← Active.wl_seq,h,Active.wl_aid,Mor.aid_push] at k

lemma sub_isometry {A B : Cloud} (e : A.Emb B) {X : A.N} {d} :
    Isometry (e.sub (X := X) (d := d)) := by
  refine Isometry.of_dist_eq fun p q => ?_
  rw [dist_eq_rdist,dist_eq_rdist,rdist_eq,rdist_eq,← e.sub_sup,← e.sub_inf]
  exact congrArg₂ (· - ·) (e.sb_sub _) (e.sb_sub _)

lemma range_sub_of_near {A B : Cloud} [LengthComplete A.C] (e : A.Emb B)
    {d} {X : A.N} (p : Sb (B.W.eval d (e.F X)))
    (h : ∀ ε > 0, ∃ q, dist (e.sub q) p ≤ ε) : ∃ q, e.sub q = p := by
  refine (sub_isometry e (X := X) (d := d)).isClosedEmbedding.isClosed_range.closure_subset
    (Metric.mem_closure_iff.mpr fun ε hε => ?_)
  obtain ⟨q,hq⟩ := h (ε/2) (half_pos hε)
  exact ⟨_,⟨q,rfl⟩,(dist_comm ..).trans_lt (hq.trans_lt (half_lt_self hε))⟩

variable [Serre.Available.{0}] [Brew] [Blend]
  {I M : Type} {B : Cloud} {D : DiskChart}
  {V : UFrame M} {S : Slots B D V} {a : Band D} {U : UFrame I}

noncomputable abbrev World (U : UFrame I) (B : Cloud) (a : Band D) :=
  U.brew fun _ => a.g.brew fun _ => B

variable (R : Rig S a U) {d : ℝ} {X Y Z : R.actor.N}

lemma ambient_wl (f : Mor (R.actor.W.eval d Y) (R.actor.W.eval d Z)) (X : R.actor.N) :
    R.ambient.arr ((R.actor.R.activeAt d).wl X f) =
      ((World U B a).R.activeAt d).wl (R.ambient.F X) (R.ambient.arr f) := by
  have h := R.ambient.arr_wr f X
  have e (Y) : (R.ambient.F.mul Y X).hom = aid _ := rfl
  rw [e,e,AF.map_aid,AF.map_aid,Mor.aid_seq,Mor.seq_aid] at h
  rw [Active.wl, R.ambient.arr_seq, R.ambient.arr_seq,R.ambient.arr_eval,
    R.ambient.arr_eval, ← h]
  rfl

lemma ambient_erase [LengthComplete R.actor.C] (p)
    (hp : (World U B a).R.SupportsSb (d := d) (X := R.ambient.F X) ⊥ p)
    (approx : ∀ ε > 0, ∃ Y : R.actor.N, R.actor.W.rank Y = 1 ∧
      ∃ q : Sb (R.actor.W.eval d (X ⊗ₒ Y)),
        dist (R.ambient.sub q) ((World U B a).R.cyl (X := R.ambient.F X) (R.ambient.F Y) p) ≤ ε) :
    ∃ q : Sb (R.actor.W.eval d X), R.ambient.sub q = p := by
  refine range_sub_of_near R.ambient (X := X) p fun ε hε => ?_
  obtain ⟨Y,hY,q,hq⟩ := approx ε hε
  obtain ⟨g⟩ := R.actor.W.iso_of_rank_eq (hY.trans R.actor.R.rank_unit.symm)
  let f := R.actor.W.coeff g.hom d
  let k := (R.actor.R.activeAt d).wl X f ≫ₐ (R.actor.W.eval d).map (tRUnit X).hom
  have iso : (R.ambient.arr f).IsIso := by
    obtain ⟨i,h₁,h₂⟩ := R.actor.W.coeff_isIso g.hom_isIso d
    exact ⟨R.ambient.arr i, by rw [← R.ambient.arr_seq,h₁,R.ambient.arr_aid],
      by rw [← R.ambient.arr_seq,h₂,R.ambient.arr_aid]⟩
  have e : (R.ambient.arr k).push ((World U B a).R.cyl (X := R.ambient.F X) (R.ambient.F Y) p) = p := by
    rw [R.ambient.arr_seq, R.ambient.arr_eval,ambient_wl,Mor.seq_push,wl_cyl iso hp]
    exact (World U B a).R.cyl_unit p
  refine ⟨k.push q,?_⟩
  rw [R.ambient.sub_push, ← e]
  exact (Mor.dist_push_le ..).trans hq

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom
