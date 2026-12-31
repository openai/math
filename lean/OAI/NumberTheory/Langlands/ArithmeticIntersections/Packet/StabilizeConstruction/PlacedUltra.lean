module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WordKit.Placed.PlacedTransport
public import OAI.NumberTheory.Langlands.RankUL.ULArr
public import OAI.NumberTheory.Langlands.RankUL.IsHeightUL.HeightUL
public import OAI.NumberTheory.Langlands.RawPP.Height.HeightComp
import OAI.NumberTheory.Langlands.HeightULBasic
import OAI.NumberTheory.Langlands.RankUL.HeightULExists
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Constructing a cone

Take cofinal UL. Its UL height restricted to closed span is precisely
the relaxed height: a recovering sequence in ambient UL can be used to
recover with word values, by comparing distances to an approximating
placed predicate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.StabilizeConstruction
open Filter Topology

abbrev I := ℕ × Finset Wire

open scoped Classical in
def U : UFrame I := ⟨Ultrafilter.of atTop⟩

theorem eventually_ge (j : I) : ∀ᶠ i in U.f, j ≤ i := by
  classical
  exact Ultrafilter.of_le atTop (eventually_ge_atTop j)

instance : U.CI :=
  ⟨Prod.fst, tendsto_atTop.mpr fun n => (eventually_ge (n, ∅)).mono fun _ h => h.1⟩

def z (i : I) : Word := (Word.Placement.exists_cover _ i.2.finite_toSet).choose

def c (i : I) : (z i).Placement :=
  (Word.Placement.exists_cover _ i.2.finite_toSet).choose_spec.choose

theorem cover (i : I) : (i.2 : Set Wire) ⊆ (c i).range :=
  (Word.Placement.exists_cover _ i.2.finite_toSet).choose_spec.choose_spec

variable {K : WordKit} {X Y : Word} {a : Mat}

def ok (e : X.Placement) (i : I) : Prop := e.range ⊆ (c i).range

theorem fine (e : X.Placement) : ∀ᶠ i in U.f, ok e i :=
  (eventually_ge (0,e.finite_range.toFinset)).mono fun i h _ hw =>
    cover i (h.2 (e.finite_range.mem_toFinset.mpr hw))

def arr (e : X.Placement) (i) (h : ok e i) : X.Ar (z i) :=
  (e.exists_pull _ h).choose

@[simp] theorem pull_arr (e : X.Placement) (i) (h : ok e i) :
    (c i).pull (arr e i h) = e :=
  (e.exists_pull _ h).choose_spec

abbrev seq (K : WordKit) (i : I) := (K.sys (z i)).toRankPP

variable {S : RankPP Mat}

section
variable {T : I → RankPP Mat} (R : RankPP.UL U T S)
  {B : RankPP Mat} {D : I → Prop}
  (hd : ∀ᶠ i in U.f, D i) (f : ∀ i, D i → B.Emb (T i))

def liftEmb : B.Emb S where
  toHom := R.liftPartial hd (fun i h => (f i h).toHom)
  len_app p := by
    obtain ⟨q,hq,h⟩ := R.liftPartial_exists hd (fun i h => (f i h).toHom) p
    rw [hq]
    exact tendsto_nhds_unique (R.tendsto_len q) (tendsto_const_nhds.congr'
      (hd.mono fun i hi => by beta_reduce; rw [← h i hi, (f i hi).len_app]))

end

variable (Q : RankPP.UL U (seq K) S)

def put (e : X.Placement) : (K.sys X).Emb S :=
  liftEmb Q (fine e) (fun i h => ⟨K.cyl (arr e i h), K.len_cyl _⟩)

theorem rep (e : X.Placement) (p : (K.sys X).pred a) :
    ∃ q, put Q e p = Q.cls q ∧ ∀ i h, K.cyl (arr e i h) p = q i :=
  Q.liftPartial_exists (fine e) ..

theorem put_cyl (f : X.Ar Y) (e : Y.Placement) (p : (K.sys X).pred a) :
    put Q e (K.cyl f p) = put Q (e.pull f) p := by
  obtain ⟨q,hq,h⟩ := rep Q e (K.cyl f p)
  obtain ⟨r,hr,k⟩ := rep Q (e.pull f) p
  rw [hq,hr]
  refine Q.cls_congr ?_
  filter_upwards [fine e, fine (e.pull f)] with i hi hj
  have t : f.seq (arr e i hi) = arr (e.pull f) i hj :=
    (c i).pull_injective (by rw [Word.Placement.pull_seq, pull_arr, pull_arr])
  rw [← h i hi, ← k i hj, ← K.cyl_seq, t]

def P : K.Placed S where
  put := put Q
  put_cyl f e _ p := put_cyl Q f e p

theorem relaxed {h : K.Height} {k : S.Height}
    (hk : Q.IsHeightUL (fun i => h (z i)) k) :
    (P Q).close.Relaxed h (k.comp (P Q).incl) where
  lsc a := (hk.lsc a).comp (Isometry.of_dist_eq (P Q).incl.dist_app).continuous
  upper e _ p := by
    change k (put Q e p) ≤ _
    obtain ⟨q,hq,t⟩ := rep Q e p
    rw [hq]
    exact hk.le_of_le q tendsto_const_nhds ((fine e).mono fun i hi =>
      by rw [← t i hi]; exact h.cyl_le ..)
  recover p ε hε b hb := by
    obtain ⟨X,e,x,hx⟩ := (P Q).close.isDense_iff.mp (P Q).close_isDense p (ε/2) (half_pos hε)
    obtain ⟨r,hr,tr⟩ := rep Q e x
    obtain ⟨q,hq,tq⟩ := hk.recover ((P Q).incl p)
    have near : ∀ᶠ i in U.f, dist (q i) (r i) < ε/2 := by
      simp only [RankPP.dist_eq]
      apply (Q.tendsto_dist q r).eventually (gt_mem_nhds _)
      rw [hq, ← hr, ← S.dist_eq]
      rwa [← (P Q).incl.dist_app] at hx
    obtain ⟨i,hi,hd,hlo⟩ :=
      ((fine e).and (near.and (tq.eventually (gt_mem_nhds hb)))).exists
    refine ⟨_,c i,q i,?_,hlo⟩
    apply lt_of_le_of_lt (dist_triangle _ ((P Q).close.put e x) _)
    rw [← add_halves ε]
    apply add_lt_add hx
    have hc := (P Q).close.put_cyl (arr e i hi) (c i) x
    rw [pull_arr, tr] at hc
    rwa [← hc, dist_comm, RankPP.Emb.dist_app]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.StabilizeConstruction
