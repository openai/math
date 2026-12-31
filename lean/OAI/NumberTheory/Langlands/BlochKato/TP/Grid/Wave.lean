module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Unary

/-!
# Two waves in the contact argument
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Grid

open Function Filter Studio
open scoped ENNReal

variable {P S : Type} [AddCommGroup P] [AddCommGroup S]
variable {I : ℕ → Type}

def weightNet (g : Mesh I P) : RowsOf I P :=
  fun n i ↦ whole (g n i)

variable [Lattice P] [PartialOrder S] [Turn S]
variable {X : World P S} {A : System X}

namespace System

/-- Data for a horizontal viewing of a contact pair. The two decrements
become disjoint vertical unary decrements on the viewing screen. We may
include an extra vertical unary decrement `r`. -/
structure Wave (A : System X) (x y : ℕ) (d e f b : Plan P S I)
    (r : RowsOf I P) (g : Mesh I P) where
  ne : x ≠ y
  c : Plan P S (Expand g)
  p : RowsOf (Expand g) P
  q : RowsOf (Expand g) P
  top : A.Screen x d c
  local_top : Space.Local x x d c
  left : A.Screen x e (snip c y p)
  right : A.Screen x f (snip c y q)
  bottom : A.Screen x b (snip c y (p + q))
  extra : A.Screen x (snip d y r) (snip c y (onSpots g r))
  off : ∀ᶠ n in Scale.uf.f, ∀ j,
    Off (p n j) (q n j) ∧ Off (p n j + q n j) (r n j.i)

end System

variable {x y : ℕ} {d e f b : Plan P S I} {r : RowsOf I P} {g : Mesh I P}

namespace System.Wave

variable (v : A.Wave x y d e f b r g)
include v

theorem good (ok : A.OK) (hd : X.s.Good d) (cheap : X.s.Cheap x d g) :
    X.s.Good v.c :=
  v.top.view.good ok.space hd cheap v.local_top

theorem pair : X.s.Two v.c y v.p v.q := by
  filter_upwards [v.off,v.bottom.view.slices.tall] with n h hh j
  exact ⟨(h j).1, sub_nonneg.mp (by rw [← Space.w_cut]; exact (hh j).2 _)⟩

theorem total (hr : ∀ᶠ n in Scale.uf.f, ∀ i, X.s.bed.pole (r n i) = X.s.bed.w (b n i) y) :
    ∀ᶠ n in Scale.uf.f, ∀ j, X.s.bed.pole ((v.p + v.q + onSpots g r) n j) =
      X.s.bed.w (v.c n j) y := by
  filter_upwards [hr,v.bottom.view.slices] with n hr h j
  rw [Pi.add_apply, Pi.add_apply, map_add, onSpots, hr, ← (h j).rest _ v.ne.symm,
    snip, Space.w_cut, add_sub_cancel]

end System.Wave

variable {z : A.ambient I} {w : A.ambient (Expand g)}
variable [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]

theorem System.OK.beam_out (ok : A.OK) {c : Plan P S (Expand g)}
    (h : A.Screen x d c) (hz : z ∈ A.w d) (beam : A.Beam x (g := g) z 0) :
    z ∈ A.w (snip d x (weightNet g)) := by
  rw [mem_w]
  filter_upwards [mem_w.mp hz,X.pull h.view.tall,X.pull h.view.nets,X.pull h.view.fresh,
    beam,X.T.rep_zero (X := fun n ↦ Expand g n → (A.stage n).V)]
    with ω hz hd hg hf beam eq i
  rw [eq] at beam
  exact (ok.stage _).sat_many (hd i).1 (hg i) (hz i) fun m hm ↦
    Model.ker_mono _ (hf ⟨i,m,hm⟩).symm (by simpa using Submodule.neg_mem _ (beam ⟨i,m,hm⟩))

namespace System.Wave

open Gauge

variable (v : A.Wave x y d e f b r g)
include v
variable (ok : A.OK)
include ok
variable {u : Gauge A} (hu : u.Rule)
variable (hd : X.s.Good d) (cheap : X.s.Cheap x d g)
include hu hd cheap

/-- Representation by a subtwist modulo gauge passes to the beam target. -/
theorem forward {a : Plan P S I} {p : RowsOf (Expand g) P}
    (ha : A.Screen x a (snip v.c y p))
    (hp : ∀ᶠ n in Scale.uf.f, ∀ j, 0 ≤ p n j)
    (hz : z ∈ u.halo d a) (hw : w ∈ A.w v.c) (bw : A.Beam x z w) :
    w ∈ u.halo v.c (snip v.c y p) := by
  obtain ⟨t,ht,hz⟩ := mem_halo.mp hz
  obtain ⟨s,hs,bs⟩ := ok.beam ha ht
  refine mem_halo.mpr ⟨s,hs,?_⟩
  have hc := v.good ok hd cheap
  have hs' := ok.batch_mono ha.view.slices.tall hc.high
    (hp.mono fun _ h j ↦ sub_le_self _ (mark_nonneg.mpr (h j))) hs
  exact hu.closed ok (fun h ↦ h.high) x hd hc
    (v.top.view.shuffle v.local_top).scatter_paths hz (Submodule.sub_mem _ hw hs')
    ((beam_iff v.top.view).mp (bw.sub bs))

theorem both (he : z ∈ u.halo d e) (hf : z ∈ u.halo d f)
    (hw : w ∈ A.w v.c) (bw : A.Beam x z w) :
    w ∈ u.halo v.c (snip v.c y (v.p + v.q)) :=
  hu.unary_pair ok (v.good ok hd cheap) v.pair
    (v.forward ok hu hd cheap v.left (v.off.mono fun _ h j ↦ (h j).1.left) he hw bw)
    (v.forward ok hu hd cheap v.right (v.off.mono fun _ h j ↦ (h j).1.right) hf hw bw)

/-- If the projected element is in the gauge, the original comes modulo gauge
from the decrement by the total of the horizontal grid. -/
theorem out (hz : z ∈ A.w d) (hw : w ∈ u.val v.c) (bw : A.Beam x z w) :
    z ∈ u.halo d (snip d x (weightNet g)) := by
  obtain ⟨t,ht,h⟩ := hu.gather_cells ok hd (v.good ok hd cheap)
    (v.top.view.shuffle v.local_top) v.top.view.nets cheap hw
  have bt := (beam_iff v.top.view).mpr h
  exact mem_halo.mpr ⟨z - t,
    ok.beam_out v.top (Submodule.sub_mem _ hz (hu.le hd ht)) (by simpa using bw.sub bt), by simpa⟩

theorem residual (hb : A.w b ≤ A.w d) (price : X.s.Cheap x b g)
    (hz : z ∈ A.w d) (he : z ∈ u.halo d e) (hf : z ∈ u.halo d f) :
    ∃ t ∈ A.w b, z - t ∈ u.halo d (snip d x (weightNet g)) := by
  obtain ⟨w,hw,bw⟩ := ok.beam v.top hz
  obtain ⟨s,hs,h⟩ := mem_halo.mp (v.both ok hu hd cheap he hf hw bw)
  obtain ⟨t,ht,bt⟩ := ok.from_beam v.bottom price hs
  exact ⟨t,ht, v.out ok hu hd cheap (Submodule.sub_mem _ hz (hb ht)) h (bw.sub bt)⟩

omit cheap in
/-- A second projection can test vanishing of the residual itself. -/
theorem endgame (price : X.s.Exact x d g)
    (hr : ∀ᶠ n in Scale.uf.f, ∀ i, X.s.bed.pole (r n i) = X.s.bed.w (b n i) y)
    (hz : z ∈ A.w d) (he : z ∈ u.halo d e) (hf : z ∈ u.halo d f)
    (last : z ∈ u.halo d (snip d y r)) :
    z ∈ u.val d := by
  obtain ⟨w,hw,bw⟩ := ok.beam v.top hz
  have hc := v.good ok hd price.cheap
  have h : X.s.Two v.c y (v.p + v.q) (onSpots g r) := by
    filter_upwards [v.off,v.total hr] with n ho ht j
    exact ⟨(ho j).2,(ht j).le⟩
  have win := hu.unary_pair ok hc h (v.both ok hu hd price.cheap he hf hw bw)
    (v.forward ok hu hd price.cheap v.extra (v.off.mono fun _ h j ↦ (h j).2.right) last hw bw)
  rw [RuleOn.halo_snip_exact ok hc.high (v.total hr)] at win
  have h : u.ClosedOn X.s.fullDomain x x := hu.closed ok (fun h ↦ h.high) x
  exact (h.beam hd hc v.top.view v.local_top price hz hw bw).mpr win

end System.Wave

end OAI.NumberTheory.Langlands.BlochKato.TP.Grid
