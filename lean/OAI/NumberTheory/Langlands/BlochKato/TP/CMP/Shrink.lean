module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Sys.Extension
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Patch
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Sys.Low

/-!
# Arbitrary shrinking from short shrinking cubes

For short fans assume vanishing in first cohomology of a full trim
cube. Extend sections against a **boundary** (union of prescribed
restriction regions). This passes one leaf at a time from short to
long windows by the relative patch lemma. Taking a single shrink as
boundary gives ordinary surjectivity.

This is a low-degree variant of extension by subdivision in Synthetic II;
higher trim cube vanishing isn't needed here.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Function

noncomputable section

namespace Fan

def bar (r i : ℕ) (w : Win) : Fan :=
  ⟨{r,i}, r, by simp, fun _ ↦ w⟩

variable {r i : ℕ} {D : Fan}

lemma leaves_bar (h : i ≠ r) (w) : (bar r i w).leaves = {i} :=
  Finset.erase_insert (by simpa using h.symm)

lemma mask_bar (h : i ≠ r) (w) (x) :
    x ∈ (bar r i w).mask ↔
      x.a i + Real.exp (-(x.lag i r)) * x.a r < w (x.lag i r) := by
  simp only [mask, Set.mem_ofPred, leaves_bar h, Finset.mem_singleton,
    forall_eq]
  rfl

lemma meet_bar (hi : i ∈ D.leaves) {w} (hw : w ≤ D.win i) :
    D.area ⊓ (bar D.root i w).area = (D.atLeaf i w).area := by
  obtain ⟨ne,m⟩ := Finset.mem_erase.mp hi
  have b := atLeaf_le hw
  refine le_antisymm ?_ (le_inf (area_mono b) (area_mono ?_))
  · intro E p
    have ed := Fan.mem_area.mp p.1
    have eb := Fan.mem_area.mp p.2
    exact Fan.mem_area.mpr ⟨ed.1, fun x hx ↦
      (mem_atLeaf (ed.2 hx) hi).mpr ((mask_bar ne w x).mp (eb.2 hx))⟩
  · have sub : (bar D.root i w).face ⊆ D.face := by simp [bar, Finset.insert_subset_iff,D.rooted,m]
    exact ⟨sub, fun x hx ↦ (mask_bar ne w x).mpr ((mem_atLeaf (b.2 hx) hi).mp hx)⟩

/-- Boundary from prescribed windows along the indicated leaves. -/
def wall (r : ℕ) (I : Finset ℕ) (v : ℕ → Win) :=
  I.sup (fun i ↦ (bar r i (v i)).area)

lemma meet_wall {v} (hv : v ≤ D.win) :
    D.area ⊓ wall D.root D.leaves v =
      D.leaves.sup (fun i ↦ (D.trim v {i}).area) := by
  rw [wall, Finset.sup_inf_distrib_left]
  exact Finset.sup_congr rfl fun i hi ↦ by rw [meet_bar hi (hv i), trim_singleton]

lemma wall_sep (r : ℕ) {s : Finset ℕ} (hi : i ∈ s) (v : ℕ → Win) (w) :
    wall r s (update v i w) =
      wall r (s.erase i) v ⊔ (bar r i w).area := by
  unfold wall
  conv_lhs => rw [← Finset.insert_erase hi, Finset.sup_insert, update_self]
  rw [sup_comm]
  exact congrArg (· ⊔ _) (Finset.sup_congr rfl fun j hj ↦ by
    rw [update_of_ne (Finset.mem_erase.mp hj).1])

lemma meet_wall_at (hi : i ∈ D.leaves) (v) {w u} (uw : u ≤ w) :
    (D.atLeaf i w).area ⊓ wall D.root D.leaves (update v i u) =
    (D.atLeaf i w).area ⊓
      (wall D.root (D.leaves.erase i) v ⊔ (D.atLeaf i u).area) := by
  rw [wall_sep _ hi, inf_sup_left, inf_sup_left]
  refine congrArg₂ (· ⊔ ·) rfl ?_
  rw [inf_eq_right.mpr (area_mono (D.atLeaf_mono i uw))]
  calc
    _ = ((D.atLeaf i w).atLeaf i u).area :=
      meet_bar (D := D.atLeaf i w) hi (by simpa [atLeaf])
    _ = _ := by rw [atLeaf_twice]

end Fan

namespace Sys
variable {R : Type} [Ring R] {X : Sys R Area} {h : ℝ}

lemma fill_scene (xs : X.Sheaf) (S : Strip Area ℕ) (s₀ : S.live ∅)
    (van : (X.cell S).total.Van 1)
    {A : Area} (a : A ≤ S.area ∅ s₀)
    (sub : ∀ i h, S.area {i} h ≤ A)
    (cover : A ≤ ⨆ i : { i : ℕ // S.live {i} }, S.area {i.val} i.property) :
    Surjective (X.res a) := by
  intro x
  obtain ⟨y,e⟩ := X.fill S s₀ van (fun i t ↦ X.res (sub i t) x)
    (by intros; rw [res_res, res_res])
  refine ⟨y, xs.unique (fun (i : { i : ℕ // S.live {i} }) ↦ sub i.val i.property) cover _ _ ?_⟩
  intro i
  rw [res_res]
  exact e i.val i.property

def WallFill (X : Sys R Area) (D : Fan) :=
  ∀ v, v ≤ D.win → X.Fills D.area (Fan.wall D.root D.leaves v)

open Fan

lemma wall_short (xs : X.Sheaf) (tr : (X.germ h).Trims)
    (D : Fan) (hd : D.Short h) : X.WallFill D := by
  intro v hv
  let S := (D.trimScene v hv D.leaves).map area area_mono
  have s₀ : S.live ∅ := Finset.empty_subset _
  have start : S.area ∅ s₀ = D.area := congrArg area (trim_empty _ _)
  -- change parent to the initial term
  rw [← start]
  unfold Fills
  apply fill_scene xs S s₀ (tr D hd v hv)
  · rw [start, meet_wall hv]
    intro i hi
    exact Finset.le_sup (f := fun i ↦ (D.trim v {i}).area)
      (Finset.singleton_subset_iff.mp hi)
  · rw [start, meet_wall hv]
    exact Finset.sup_le fun i hi ↦
      le_iSup (fun j : { j : ℕ // S.live {j} } ↦ S.area {j.val} j.property)
        ⟨i, Finset.singleton_subset_iff.mpr hi⟩

lemma wall_step (xs : X.Sheaf) (hp : 0 < h)
    (D : Fan) (i : ℕ) (hi : i ∈ D.leaves)
    (ih : ∀ w : Win, w.Short h → X.WallFill (D.atLeaf i w)) :
    X.WallFill D := by
  intro v hv
  let F w := (D.atLeaf i w).area
  let T := wall D.root (D.leaves.erase i) v
  have iff (w u) (uw : u ≤ w) :
      X.Fills (F w) (wall D.root D.leaves (update v i u)) ↔
        X.Fills (F w) (T ⊔ F u) :=
    fills_iff (meet_wall_at hi _ uw)
  have all : ∀ w u, u ≤ w → X.Fills (F w) (T ⊔ F u) := by
    refine fill_long xs hp F (area_mono.comp (D.atLeaf_mono i)) ?_ ?_
    · intro w u r p spl
      let c : (D.atLeaf i w).Cut :=
        ⟨i,hi,u,r,p,by simpa [atLeaf]⟩
      have l : c.l.area = F u := congrArg area (atLeaf_twice ..)
      have r' : c.r.area = F r := congrArg area (atLeaf_twice ..)
      have m : c.m.area = F p := congrArg area (atLeaf_twice ..)
      rw [← l, ← r', ← m, inf_comm]
      exact ⟨c.sup.ge, c.inf⟩
    · intro w u uw sh
      apply (iff w u uw).mp
      refine ih w sh (update v i u) (fun j ↦ ?_)
      obtain rfl|ne := eq_or_ne j i
      · simpa [atLeaf]
      · simpa [atLeaf,ne] using hv j
  have p := (iff _ _ (hv i)).mpr (all _ _ (hv i))
  simpa [F] using p

lemma wall_all (xs : X.Sheaf) (hp : 0 < h) (tr : (X.germ h).Trims)
    (D : Fan) : X.WallFill D := by
  suffices aux : ∀ s : Finset ℕ, ∀ D : Fan, s ⊆ D.leaves →
      (∀ j ∈ D.leaves, j ∉ s → (D.win j).Short h) → X.WallFill D from
    aux D.leaves D (by rfl) (fun _ p q ↦ (q p).elim)
  intro s
  induction s using Finset.induction with
  | empty =>
    exact fun D _ hs ↦ wall_short xs tr D (fun j hj ↦ hs j hj (by simp))
  | @insert i s _ ih =>
    intro D sub hs
    apply wall_step xs hp D i (sub (Finset.mem_insert_self ..))
    intro w hw
    refine ih _ (fun j hj ↦ sub (Finset.mem_insert_of_mem hj)) (fun j hj k ↦ ?_)
    obtain rfl|ne := eq_or_ne j i
    · simpa [atLeaf]
    · simpa [atLeaf,ne] using hs j hj (by simp [ne,k])

/-- Realize a single shrink as the whole boundary by choosing
zero prescriptions at all other leaves. -/
lemma single_boundary {D : Fan} {i : ℕ} (hi : i ∈ D.leaves)
    {w : Win} (hw : w ≤ D.win i) :
    ∃ v : ℕ → Win, v ≤ D.win ∧ D.area ⊓ wall D.root D.leaves v =
      (D.atLeaf i w).area := by
  let v := update (fun _ ↦ (0 : Win)) i w
  have le : v ≤ D.win := by
    intro j
    obtain rfl|ne := eq_or_ne j i
    · simpa [v]
    · simpa [v,ne] using (D.win j).zero_le
  refine ⟨v,le,?_⟩
  rw [meet_wall le]
  let B j := (D.trim v {j}).area
  have bi : B i = (D.atLeaf i w).area := by simp [B,trim_singleton,v]
  refine le_antisymm (Finset.sup_le fun j hj ↦ ?_)
    (bi.ge.trans (Finset.le_sup (f := B) hi))
  obtain rfl|ne := eq_or_ne j i
  · exact bi.le
  rw [trim_singleton]
  have z : v j = 0 := update_of_ne ne ..
  rw [z]
  refine area_mono ⟨by rfl, fun x hx ↦ ?_⟩
  have := Fan.pos hx (show j ∈ (D.atLeaf j 0).leaves from hj)
  simp [atLeaf] at this

lemma surj_leaf {D : Fan} (wf : X.WallFill D) {i} (hi : i ∈ D.leaves)
    {w} (hw : w ≤ D.win i) :
    Surjective (X.res (area_mono (D.atLeaf_le hw))) := by
  obtain ⟨v,hv,e⟩ := single_boundary hi hw
  have wf' := wf v hv
  let P (A : Area) := ∀ p : A ≤ D.area, Surjective (X.res p)
  have g : P (D.atLeaf i w).area := e ▸ (show P _ from fun _ ↦ wf')
  exact g _

public lemma shrinks (X : Sys R Area) (xs : X.Sheaf)
    (hp : 0 < h) (tr : (X.germ h).Trims) :
    X.Shrinks := by
  intro D E shrink
  suffices aux : ∀ s : Finset ℕ, s ⊆ D.leaves → ∀ E : Fan, ∀ sh : D.Shrink E,
      (∀ j ∈ D.leaves, j ∉ s → D.win j = E.win j) →
      Surjective (X.res (area_mono sh.le)) from
    aux D.leaves (by rfl) E shrink (fun _ p q ↦ (q p).elim)
  intro s
  induction s using Finset.induction with
  | empty =>
    intro _ E sh eq
    have rev : E.Shrink D := ⟨sh.face.symm, sh.root.symm, fun j hj ↦
      (eq j (sh.leaves.symm ▸ hj) (by simp)).ge⟩
    exact (X.bijective_res _ (area_mono rev.le)).2
  | @insert i s _ ih =>
    intro sub E sh eq
    have hi := sub (Finset.mem_insert_self ..)
    let F := E.atLeaf i (D.win i)
    have df : D.Shrink F := by
      refine ⟨sh.face, sh.root, fun j hj ↦ ?_⟩
      obtain rfl|ne := eq_or_ne j i
      · simp [F, atLeaf]
      · simpa [F, atLeaf, ne] using sh.le_win j hj
    have fixed : ∀ j ∈ D.leaves, j ∉ s → D.win j = F.win j := by
      intro j hj k
      obtain rfl|ne := eq_or_ne j i
      · simp [F, atLeaf]
      · simpa [F, atLeaf, ne] using eq j hj (by simp [ne,k])
    intro x
    obtain ⟨y,rfl⟩ := ih (fun _ p ↦ sub (Finset.mem_insert_of_mem p)) F df fixed x
    obtain ⟨z,rfl⟩ := surj_leaf (wall_all xs hp tr E) (sh.leaves ▸ hi) (sh.le_win i hi) y
    exact ⟨z, (X.res_res _ _ _).symm⟩

end Sys

end
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
