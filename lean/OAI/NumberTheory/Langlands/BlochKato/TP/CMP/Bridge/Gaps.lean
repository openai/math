module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Fuse
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Bunch
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Jet

/-!
# Fuse from the elementary split fee

Localization part of the subdivision-to-cell bridge. We assume here
a quantitative gap-guard and pair monicity, and a shrink hot/cold
slot theory supplied separately.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio
open scoped DC


variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {R : Type} [Ring R]
variable {F : Fabric R (Paint K)}

namespace Bridge

variable (K) in
abbrev chip (i r : ℕ) (w : Win) : Paint K :=
  seam i r (w.run K)

def Boxed (w : Win) (L : ℝ) :=
  ∀ t, 0 < w t → |t| ≤ L

def Gaps (F : Fabric R (Paint K)) :=
  ∀ {S h}, Scene S h → ∀ L, 1 ≤ L → ∃ C : ℝ, 1 ≤ C ∧ ∀ M, 1 ≤ M →
    ∀ {i r}, i ≠ r → ∀ {w u v m : Win}, w.Split u v m → w.Short h → Boxed w L →
      Cello.Jet 1 M u → Cello.Jet 1 M v → Cello.Jet 1 M m →
      let p := chip K i r u - chip K i r m
      let q := chip K i r v - chip K i r m
      F.Monic {p} q ∧ ∃ g, Here S g ∧ (∀ z, g z ≤ C*M) ∧
        F.Guard {p,q} (drip K r g)

structure Lights (F : Fabric R (Paint K)) : Prop where
  gaps : Gaps F
  reg : ∀ {k}, Forest (shortRoad K) k → F.Reg k
  warm {X Y : Fan} : Y.Shrink X →
    ∃ T, ∀ d, charge d ≤ T →
      ∀ f : F.To (X.cut K) (-drip K X.root d) (Y.cut K) (-drip K X.root d),
        Function.Surjective (f.map.cycles 0)

variable {X : Fan}

variable (K) in
private def debris (X : Fan) (i : ℕ) :=
  arcs X.root (X.leaves.erase i) (fun j => (X.win j).run K)

variable (K) in
private lemma cut_debris {i} (hi : i ∈ X.leaves) (w : Win) :
    (X.atLeaf i w).cut K = insert (chip K i X.root w) (debris K X i) := by
  change arcs X.root X.leaves (fun j => ((X.atLeaf i w).win j).run K) = _
  rw [← Finset.insert_erase hi, arcs_insert]
  congr 1
  · simp [Fan.atLeaf, chip]
  · refine arcs_congr fun j hj => ?_
    simp [Fan.atLeaf, (Finset.mem_erase.mp hj).1]

private lemma mono_debris (l : Lights F) {i} (hi : i ∈ X.leaves) (w : Win) :
    F.Monic (debris K X i) (chip K i X.root w) := by
  apply Arbor.mono_arc l.reg (Arbor.arbor_arcs (by simp [Fan.leaves])
    (fun _ _ => ⟨Win.run_nonneg K _, Win.run_compact ..⟩)) (by simp)
    (by simp [(Finset.mem_erase.mp hi).1]) ⟨Win.run_nonneg K _, Win.run_compact ..⟩

variable (K) in
private lemma chip_split (i r : ℕ) {w u v m : Win} (s : w.Split u v m) :
    chip K i r w = chip K i r u + chip K i r v - chip K i r m := by
  unfold chip
  rw [eq_sub_iff_add_eq, ← map_add, ← map_add]
  apply congrArg
  apply Seam.ext
  intro z
  change w _ + m _ = u _ + v _
  rw [s.top,s.meet,max_add_min]

structure Fuel (F : Fabric R (Paint K)) (S : Finset VPlace) (h L C : ℝ) : Prop where
  heat (M) (hM : 1 ≤ M) {X : Fan} (c : X.Cut) (sh : X.Short h)
    (boxed : Boxed (X.win c.i) L)
    (u : Cello.Jet 1 M c.u) (v : Cello.Jet 1 M c.v) (w : Cello.Jet 1 M c.w) :
    ∃ g, Here S g ∧ (∀ z, g z ≤ C*M) ∧ c.Fuse F g

lemma Lights.fuel (l : Lights F) {S h} (s : Scene S h) (L) (hL : 1 ≤ L) :
    ∃ C, 1 ≤ C ∧ Fuel F S h L C := by
  obtain ⟨C,hC,t⟩ := l.gaps s L hL
  refine ⟨C,hC,⟨?_⟩⟩
  intro M hM X c sh boxed u v w
  obtain ⟨mono,g,here,le,fee⟩ :=
    t M hM (Finset.mem_erase.mp c.hi).1 c.split (sh _ c.hi) boxed u v w
  refine ⟨g,here,le,?_,l.warm ?_⟩
  · have top := cut_debris K c.hi (X.win c.i)
    rw [Fan.atLeaf_same] at top
    unfold Fan.Cut.l Fan.Cut.r Fan.Cut.m
    rw [top, cut_debris K c.hi, cut_debris K c.hi, cut_debris K c.hi]
    exact Coupon.blend (mono_debris l c.hi _)
      (seam_mono _ _ (Win.run_mono _ c.split.le_l))
      (seam_mono _ _ (Win.run_mono _ c.split.le_r))
      (chip_split _ _ _ c.split) mono fee
  · have hle : c.w ≤ (X.atLeaf c.i c.u).win c.i := by
      simpa [Fan.atLeaf] using c.split.le_l
    simpa [Fan.Cut.m, Fan.Cut.l] using Fan.Shrink.atLeaf hle

lemma exists_boxed (w : Win) : ∃ L, 1 ≤ L ∧ Boxed w L := by
  obtain ⟨C,h⟩ := w.compact.exists_bound_of_continuousOn continuousOn_id
  exact ⟨max 1 C, le_max_left .., fun t ht =>
    (h t (subset_tsupport _ ht.ne')).trans (le_max_right ..)⟩

lemma Lights.matchstick (l : Lights F) {S h} (s : Scene S h) (c : X.Cut) (sh : X.Short h) :
    ∃ g, Here S g ∧ c.Fuse F g := by
  obtain ⟨L,hL,boxed⟩ := exists_boxed (X.win c.i)
  obtain ⟨C,_,f⟩ := l.fuel s L hL
  obtain ⟨a,ha,u⟩ := Cello.Jet.exists_compact 1 c.u.smooth c.u.compact
  obtain ⟨b,hb,v⟩ := Cello.Jet.exists_compact 1 c.v.smooth c.v.compact
  obtain ⟨d,hd,w⟩ := Cello.Jet.exists_compact 1 c.w.smooth c.w.compact
  obtain ⟨g,here,_,fuse⟩ := f.heat (a+b+d) (by linarith) c sh boxed
    (u.mono (by linarith)) (v.mono (by linarith)) (w.mono (by linarith))
  exact ⟨g,here,fuse⟩

end Bridge

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
