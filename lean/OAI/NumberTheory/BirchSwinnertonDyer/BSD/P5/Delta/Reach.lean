module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Bud

/-!
# Pins and incidence

Ordinary restriction by incidence is defined integrally on the
cells. Splittings on sections for a fixed face. The restriction
adding a critical pin is an isomorphism.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
open _root_.CategoryTheory CategoryTheory P2 P4 SharedCat

open P3.Stars

variable {s : Setting} {P : Platform s} {q : Motif}
variable {X Y Z : Scene s} {i j : ℝ}

lemma Platform.edge_mono (P : Platform s) (i j) : Monotone (P.edge i j) := by
  intro v w h
  have le : (monochrome v).seam ≤ (monochrome w).seam :=
    ((Spoke.Valid.const v).profile_le (.const w)).mpr (fun _ => h)
  exact OrderHomClass.monotone (LegTwist.pair ..) (fun _ => le)

namespace Scene
variable {v w : Window}

lemma Drops.edge_mono (d : X.Drops (.edge i j v)) (le : v ≤ w) :
    X.Drops (.edge i j w) :=
  fun P h => (d h).mono (P.edge_mono i j le)

lemma Drops.edge_flip (d : X.Drops (.edge i j w)) :
    X.Drops (.edge j i w.transpose) := by
  intro P h
  change P.W.station.Kills _ (P.edge ..)
  rw [P.edge_flip]
  exact d h

lemma Drops.inc {c : SpanCut} (d : X.Drops c) (e : X.Inc Y) : Y.Drops c :=
  fun _ h => (d (h.mono e.sub)).res (e.restr h)

lemma inc (sub : X.face ⊆ Y.face)
    (drop : ∀ c ∈ X.cuts, Y.Drops c) :
    X.Inc Y := by
  refine ⟨sub, fun {P} h => P.W.station.restr_iff_kills.mpr ?_⟩
  intro p m
  obtain ⟨c,n,rfl⟩ := (P.mem_cuts X).mp m
  exact drop c n h

lemma inc_of_subset (sub : X.face ⊆ Y.face) (m : X.cuts ⊆ Y.cuts) :
    X.Inc Y := inc sub (fun _ n => drops (m n))

lemma Inc.refl (X : Scene s) : X.Inc X :=
  inc_of_subset Finset.Subset.rfl (fun _ => id)

lemma Inc.trans (e : X.Inc Y) (d : Y.Inc Z) : X.Inc Z :=
  ⟨e.sub.trans d.sub, fun h => (e.restr (h.mono d.sub)).trans (d.restr h)⟩

/-- Shorten marks and edges. -/
lemma inc_of (sub : X.face ⊆ Y.face)
    (pins : ∀ i t, X.Pin i t → ∃ u ≤ t, Y.Pin i u)
    (edges : ∀ i j w, X.Edge i j w → ∃ v ≤ w, Y.Edge i j v) :
    X.Inc Y := by
  apply inc sub
  rintro (_|_) m
  · obtain ⟨u,h,p⟩ := pins _ _ m
    exact (drops p).pin_mono h
  · obtain ⟨v,h,p⟩ := edges _ _ _ m
    exact (drops p).edge_mono h

lemma Joint.inc_left {U : Ground s} (x : X.Joint U Z) : X.Inc Z :=
  inc_of_subset x.left (fun _ m => x.cuts.mem_iff.mpr (List.mem_append_left _ m))

lemma Inc.joint {U : Ground s} {W : Scene s}
    (e : X.Inc Y) (x : X.Joint U Z) (y : Y.Joint U W) :
    Z.Inc W := by
  apply inc (by rw [x.face,y.face]; exact Finset.union_subset_union e.sub Finset.Subset.rfl)
  intro _ m
  rcases List.mem_append.mp (x.cuts.mem_iff.mp m) with n|n
  · exact (drops n).inc (e.trans y.inc_left)
  · exact drops (y.cuts.mem_iff.mpr (List.mem_append_right _ n))

lemma light_cuts (X : Scene s) (h : i ∈ s.k.axes) :
    (X.light h).cuts =
      if i ∈ X.face then X.cuts else .pin i s.R.b :: X.cuts := rfl

lemma light_inc (X : Scene s) (h : i ∈ s.k.axes) : X.Inc (X.light h) := by
  apply inc_of_subset (Finset.subset_insert ..)
  rw [light_cuts]
  split
  · exact fun _ => id
  · exact fun _ => List.mem_cons_of_mem _

lemma Inc.light (e : X.Inc Y) (h : i ∈ s.k.axes) (k : i ∈ X.face ↔ i ∈ Y.face) :
    (X.light h).Inc (Y.light h) := by
  apply inc (Finset.insert_subset_insert i e.sub)
  rw [light_cuts]
  have d := e.trans (Y.light_inc h)
  split
  · exact fun _ m => (drops m).inc d
  next n =>
    intro c m
    rcases List.mem_cons.mp m with rfl|m
    · exact drops ((Y.light_pin h).mpr (.inr ⟨k.not.mp n,rfl,rfl⟩))
    exact (drops m).inc d

end Scene

namespace Platform

def Confined (P : Platform s) (I : Finset ℝ) : Prop :=
  P.W.support P.i ⊆ s.B.model.spread I

lemma confined_table (X : Scene s) : X.table.Confined X.face :=
  (WX.support_basis X.block).le

variable {I : Finset ℝ} {w v : P.Word} {ps qs : P.Cuts}
variable {A E : Dress s.C}

/-- Arithmetic descent at any confined window. -/
lemma peer_over (e : P.Confined I) (a : P.Medal w ps A) (b : P.Medal v qs E)
    (f : P.obj w ps ⟶ P.obj v qs) :
    s.Over I ((win a).peer (win b) f) :=
  fun _ _ => s.R.palette.live.mono e (a.sees.send_over b.sees f _ _)

namespace Pass

variable {a : P.Medal w ps A} {b : P.Medal w qs E} {k : P.Restr ps qs}
    {f : A.raw ⟶ E.raw} (h : Pass a b k f)
include h

lemma over (e : P.Confined I) : s.Over I f := by
  unfold Pass at h
  rw [← h]
  exact peer_over e _ _ _

lemma lift (e : P.Confined I) (u : IsSplitEpi (pass b.solid k)) :
    s.HasLift I f := by
  unfold Pass at h
  refine ⟨(win b).peer (win a) (section_ (pass b.solid k)),peer_over e _ _ _,?_⟩
  rw [← h,← Viewer.peer_comp,IsSplitEpi.id,Viewer.peer_id]

lemma unit (e : P.Confined I) (u : IsIso (pass b.solid k)) :
    s.UnitOver I f :=
  ⟨h.iso u,h.lift e (by infer_instance)⟩

end Pass
end Platform

namespace Scene.Inc

open Platform
variable (e : X.Inc Y)
include e

lemma canPass (A : Blank X q) (B : Blank Y q) : CanPass A.dress B.dress :=
  canPass_of Y.block Y.nonempty fun _ h =>
    ⟨_,_,_,A.medal (h.mono e.sub),B.medal h,e.restr h⟩

lemma pass (A : Blank X q) (B : Blank Y q) (h : P.Has Y.face) :
    Pass (A.medal (h.mono e.sub)) (B.medal h) (e.restr h) (A.res B) :=
  e.canPass A B _ _ _

lemma over (A : Blank X q) (B : Blank Y q) : s.Over Y.face (A.res B) :=
  (e.pass A B Y.tight.has).over (confined_table Y)

@[reassoc]
lemma comp (d : Y.Inc Z) (A : Blank X q) (B : Blank Y q) (C : Blank Z q) :
    A.res B ≫ B.res C = A.res C :=
  ((e.pass A B (Z.tight.has.mono d.sub)).comp (d.pass B C Z.tight.has)).unique
    ((e.trans d).pass A C Z.tight.has)

/-- All ordinary restriction arrows at a fixed face split over that face. -/
lemma hasLift (h : X.face = Y.face)
    (A : Blank X q) (B : Blank Y q) : s.HasLift Y.face (A.res B) := by
  have t : Y.table.Tight X.face := by rw [h]; exact Y.tight
  exact (e.pass A B Y.tight.has).lift (confined_table Y)
    (((X.safe t.has).ahead t).split (A.medal t.has).solid _ _)

end Scene.Inc

lemma Blank.res_self (A : Blank X q) : A.res A = 𝟙 _ :=
  ((Scene.Inc.refl X).pass A A X.tight.has).unique (Platform.pass_id ..)


namespace Scene
open Platform

/-- Activating critical pins gives an isomorphism. -/
lemma Inc.unit (e : X.Inc Y)
    (pin : ∀ i ∈ Y.face, i ∉ X.face → Y.Pin i s.R.b)
    (all : ∀ c ∈ Y.cuts, c ∈ X.cuts ∨ ∃ i ∈ Y.face, i ∉ X.face ∧ c = .pin i s.R.b)
    (A : Blank X q) (B : Blank Y q) :
    s.UnitOver Y.face (A.res B) := by
  have h := Y.tight.has
  have k := h.mono e.sub
  apply (e.pass A B h).unit (confined_table Y)
  apply grows _ h (Y.face \ X.face) (X.outfit k) (k.places_word A.fits) _
  · exact Finset.union_subset e.sub Finset.sdiff_subset
  · exact Finset.disjoint_left.mpr fun _ a b => (Finset.mem_sdiff.mp b).2 a
  · intro i hi
    obtain ⟨m,n⟩ := Finset.mem_sdiff.mp hi
    exact Y.table.pin_cuts (pin i m n)
  · intro p hp
    obtain ⟨c,m,rfl⟩ := (Y.table.mem_cuts Y).mp hp
    rcases all c m with g | ⟨i,a,n,rfl⟩
    · exact .inl ((Y.table.mem_cuts X).mpr ⟨_,g,rfl⟩)
    · exact .inr ⟨i,Finset.mem_sdiff.mpr ⟨a,n⟩,rfl⟩

lemma light_unit (h : i ∈ s.k.axes)
    (A : Blank X q) (B : Blank (X.light h) q) :
    s.UnitOver (X.light h).face (A.res B) := by
  apply (X.light_inc h).unit
  · intro j m n
    obtain rfl := (Finset.mem_insert.mp m).resolve_right n
    exact (X.light_pin h).mpr (.inr ⟨n,rfl,rfl⟩)
  · rw [light_cuts]
    split
    · exact fun _ => Or.inl
    next n =>
      intro c m
      rcases List.mem_cons.mp m with rfl|m
      · exact .inr ⟨_,Finset.mem_insert_self ..,n,rfl⟩
      exact .inl m

end Scene

namespace Chest

variable {B D : Chest s}

lemma inc (u : B ≤ D) : B.scene.Inc D.scene := by
  refine Scene.inc_of u.sub ?_ (fun _ _ _ p => (B.no_edge p).elim)
  intro i t p
  obtain ⟨m,rfl⟩ := B.pin_iff.mp p
  exact ⟨_,u.le m,D.pin_iff.mpr ⟨u.sub m,rfl⟩⟩

lemma unit (u : B ≤ D)
    (same : ∀ i ∈ B.face, D.time i = B.time i)
    (add : ∀ i ∈ D.face, i ∉ B.face → D.time i = s.R.b)
    (A : Blank B.scene q) (E : Blank D.scene q) :
    s.UnitOver D.face (A.res E) := by
  apply (inc u).unit
  · exact fun _ m n => D.pin_iff.mpr ⟨m,add _ m n⟩
  · rintro (⟨i,t⟩|_) p
    · obtain ⟨m,rfl⟩ := D.pin_iff.mp p
      by_cases h : i ∈ B.face
      · exact .inl (B.pin_iff.mpr ⟨h,(same i h).symm⟩)
      exact .inr ⟨_,m,h,by rw [add i m h]⟩
    · exact (D.no_edge p).elim

end Chest

namespace Scene

lemma drops_depth (X : Scene s) {i t} (m : i ∈ X.face) (g : (X.depth : ℝ) ≤ t) :
    X.Drops (.pin i t) :=
  fun P h => ((X.safe h).kills i m).mono (P.pin_mono i g)

lemma deep {B : Chest s} (sub : B.face ⊆ X.face)
    (h : ∀ i ∈ B.face, (X.depth : ℝ) ≤ B.time i) : B.scene.Inc X := by
  apply inc sub
  rintro (_|_) p
  · obtain ⟨m,rfl⟩ := B.pin_iff.mp p
    exact X.drops_depth (sub m) (h _ m)
  exact (B.no_edge p).elim

lemma deeper (X : Scene s) : ∃ B : Chest s,
    B.face = X.face ∧ B.Whole ∧ B.scene.Inc X :=
  ⟨⟨_,X.live,X.nonempty,fun _ => X.depth + 1,fun _ _ => by positivity⟩,
    rfl,fun _ _ => ⟨_,rfl⟩,deep Finset.Subset.rfl (fun _ _ => le_add_of_nonneg_right zero_le_one)⟩

lemma deeper_pair {B : Chest s} (h : B.face = X.face) :
    ∃ D : Chest s, D.face = X.face ∧ D ≤ B ∧ D.scene.Inc X :=
  ⟨⟨_,B.live,B.nonempty,fun i => max (B.time i) X.depth,
      fun i m => (B.pos i m).trans_le (le_max_left ..)⟩,
    h,⟨Finset.Subset.rfl,fun _ => le_max_left ..⟩,deep h.le (fun _ _ => le_max_right ..)⟩

end Scene

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
