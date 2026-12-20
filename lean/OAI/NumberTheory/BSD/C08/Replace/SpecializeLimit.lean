module
import OAI.NumberTheory.BSD.Cat.Arrow.Metric
public import OAI.NumberTheory.BSD.C08.Replace.Specialize
public import OAI.NumberTheory.BSD.C08.Replace.Covers
public import OAI.NumberTheory.BSD.C03.Transport.Torsion
public import OAI.NumberTheory.BSD.C03.Regular
import OAI.NumberTheory.BSD.C03.Place.Local

/-!
# Bridge specialization with torsion links

Suppose two poses have a comparison covering an iso, and are near.
Suppose also we have torsion links through which specializations at
some fixed duration specialize the graph (a relation).
If the comparing map is injective on the reduction, the specialization is
the graph of an iso, and this iso too is covered via the reductions.
-/

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Function Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.AC.Place

variable {A : AC} [A.Tensor] (v : A.Place) (t : ℝ) {X Y : A.Bundle}

theorem sync_of_total_subrelation (e : X.fiber ≅ₒ Y.fiber)
    (R : (v.R t X ×ₒ v.R t Y).Cut)
    (hle : R ≤ v.bridgeSpecRel t X Y e.hom.graph)
    (hl : ((v.R t X).fst _).map R = ⊤)
    (hr : ((v.R t X).snd _).map R = ⊤) :
    ∃ g : v.R t X ≅ₒ v.R t Y, v.Sync t X Y e.hom g.hom ∧ R = g.hom.graph := by

  have sx : A.dlen (v.bridgeSpecRel t X Y e.hom.graph) = A.degree (v.R t X) := by
    have ge : e.hom.graphOn ⊤ = e.hom.graph := by simp [Hom.graphOn]
    rw [bridgeSpecRel, dlen_iso_map, dlen_spec, BarePlace.degree_R, ← ge, Hom.len_graphOn]
    rfl
  have xy : A.degree (v.R t X) = A.degree (v.R t Y) := by
    rw [BarePlace.degree_R, BarePlace.degree_R, Bundle.rank, Bundle.rank, e.vol_eq]
  have ok := A.torSlice.ok_prod (v.vol_R t X) (v.vol_R t Y)
  have eq : R = v.bridgeSpecRel t X Y e.hom.graph := by
    apply A.torSlice.eq_of_len ok hle
    rw [torSlice_len, sx, ← dlen_top, ← hl]
    exact A.torSlice.len_map_le ok ..
  have zero {Z : A.C.Obj} (f : v.R t X ×ₒ v.R t Y ⟶ₒ Z) (hz : f.map R = ⊤)
      (d : A.degree (v.R t X) = A.degree Z) : R ⊓ f.ker = ⊥ := by
    rw [← A.torSlice.len_eq_zero ok, torSlice_len]
    exact add_left_cancel (show _ + _ = _ + _ from (A.dlen_rank f R).trans (by
      rw [hz, dlen_top, eq, sx, add_zero, d]))
  obtain ⟨g,hg⟩ := (Hom.exists_graph_iff R).mpr ⟨hl, zero _ hl rfl⟩

  have inj : Injective g := by
    rw [← Hom.ker_eq_bot]
    apply le_bot_iff.mp
    intro x hx
    have h : (x,g x) ∈ R ⊓ ((v.R t X).snd _).ker := ⟨hg.le (g.graph_mem x),hx⟩
    rw [zero _ hr xy, Cut.mem_bot] at h
    exact Cut.mem_bot.mpr (congrArg Prod.fst h)
  have surj : Surjective g := by
    intro y
    obtain ⟨p,hp,rfl⟩ := Hom.mem_map.mp (hr.ge (Cut.mem_top (x := y)))
    exact ⟨p.1,hg.ge hp⟩
  exact ⟨⟨g,inj,surj⟩, sync_iff.mpr (eq.symm.trans hg.symm), hg.symm⟩

end OAI.NumberTheory.BSD.AC.Place

namespace OAI.NumberTheory.BSD.AC.Transport
variable {I : Type} {u : Ultrafilter I} {A D : AC} [A.Tensor] [D.Tensor]
variable {T : AC.Transport u (fun _ => A) D}

private theorem cut_le {X : I → A.C.Obj} {x : D.C.Obj}
    {l : T.T.Link X x} {S R : ∀ i, (X i).Cut} {s r : x.Cut}
    (hl : l.relCut S s) (hr : l.relCut R r)
    {c : ℝ} {b : I → ℝ} (hb : Tendsto b u (𝓝 0))
    (bd : ∀ᶠ i in (u : Filter I), A.torSlice.gap (S i) (R i) ≤ c * b i) :
    s ≤ r := by
  rw [← hl.eq, ← hr.eq, T.T_cut_le]
  refine squeeze_zero' (.of_forall (fun i => A.torSlice.gap_nonneg (l.adm.2 i) (S i) (R i))) bd ?_
  simpa using hb.const_mul c

variable {B C X Y : I → A.Bundle} {x y : D.Bundle}
variable (v : A.Place) (w : D.Place) (t : ℝ)
variable (P : ∀ i, (B i).Pose (X i)) (Q : ∀ i, (C i).Pose (Y i))
variable (p : ∀ i, (v.R t (B i)).Pose (v.R t (X i)))
variable (q : ∀ i, (v.R t (C i)).Pose (v.R t (Y i)))

open ShaFiniteness.Stage.Obj.Pose in
theorem bridge_sync
    (f : ∀ i, B i ⟶ᵦ C i)
    (hp : ∀ i, Bundle.Pose.RedData v t (P i) (p i))
    (hq : ∀ i, Bundle.Pose.RedData v t (Q i) (q i))
    (hnear : Near u (fun i => (P i).fiber) (fun i => (Q i).fiber) (fun i => (f i).fiber))
    (hinj : ∀ᶠ i in (u : Filter I), Injective ((v.red t).map (f i).obj))
    (l : T.T.Link (fun i => v.R t (X i)) (w.R t x))
    (m : T.T.Link (fun i => v.R t (Y i)) (w.R t y))
    (e : x.fiber ≅ₒ y.fiber)
    (hs : (l.prod m).relCut
      (fun i => v.bridgeSpecRel t (X i) (Y i)
        ((P i).fiber.bridge (Q i).fiber (f i).fiber))
      (w.bridgeSpecRel t x y e.hom.graph)) :
    ∃ g : w.R t x ≅ₒ w.R t y, w.Sync t x y e.hom g.hom ∧
      Covers p q (fun i => (v.red t).map (f i).obj) l m g := by
  let U i := (f i).fiber.map (P i).hi
  let V i := (Q i).hi
  have hn : Tendsto (fun i => d1 (U i) (V i)) u (𝓝 0) :=
    hnear.hi.congr (fun _ => dist_eq_d1 ..)
  have hn' : Tendsto (fun i => gap (U i) (V i)) u (𝓝 0) :=
    squeeze_zero (fun _ => gap_nonneg ..) (fun _ => gap_le_d1 ..) hn

  have hn'' : Tendsto (fun i => gap (V i) (U i)) u (𝓝 0) :=
    squeeze_zero (fun _ => gap_nonneg ..) (fun _ => gap_le_d1 ..)
      (hn.congr (fun _ => d1_comm ..))
  let S i := (p i).bridge (q i) ((v.red t).map (f i).obj)
  have hl := (l.prod m).rel_cut S
  apply w.sync_of_total_subrelation
  · exact cut_le hl hs hn' (.of_forall fun i =>
      Bundle.Pose.red_bridge_gap_le (f i) (hp i) (hq i))
  · exact top_unique (cut_le l.rel_top ((l.rel_fst m).map hl) hn'
      (.of_forall fun i => Bundle.Pose.red_bridge_left_le (f i) (hp i) (hq i)))
  · refine top_unique (cut_le (c := v.n * max t 0)
      m.rel_top ((l.rel_snd m).map hl) hn'' ?_)
    filter_upwards [hnear.bij,hinj] with i hb hi
    exact Bundle.Pose.red_bridge_right_le (f i) (hp i) (hq i) hb.injective hi

end OAI.NumberTheory.BSD.AC.Transport
