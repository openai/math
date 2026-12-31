module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Scale
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cube

/-!
# Insertion and omission

Insertion extends to arbitrary long fans as long as each inserted arm
contains a short supercritical subwindow. Subdivide noninserted long arms
by ribbons; an inserted arm may be narrowed since, in the row comparison
fixing its presence, both rows are concentrated (induction on fewer
insertions). Finally the mixed rows for the projection formal → formal
block are increasing ribbons of insertion cubes.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

noncomputable section
open DC Function Finset

variable {R : Type} [Ring R]

variable {I : Finset ℕ} {b : ℕ → ℝ} {h : ℝ}

def Win.Room (w : Win) (b h : ℝ) : Prop :=
  ∃ u : Win, u ≤ w ∧ u.Short h ∧ b < u.mass

namespace Sys

variable {X : Sys R Area} {D : Fan} {j : ℕ}

private theorem High.fixed (hj : j ∈ I)
    (a : X.Sharp (D.cube (I.erase j))) :
    X.High ((D.cube I).scene.row {j} {j}ᶜ) (I.card - 1) := by
  have e : (#(I.erase j) : ℤ) = I.card - 1 := by
    have := card_erase_add_one hj
    omega
  rw [← e]
  apply a.of
  · intro s
    change ({j} ∪ s ⊆ I ∧ ↑s ⊆ ({j} : Set ℕ)ᶜ) ↔ s ⊆ I.erase j
    rw [union_subset_iff, singleton_subset_iff, and_iff_right hj]
    exact ⟨fun h _ k ↦ mem_erase.mpr ⟨h.2 k,h.1 k⟩, fun h ↦
      ⟨h.trans (erase_subset ..), fun _ k ↦ (mem_erase.mp (h k)).1⟩⟩
  · intro s _ _
    apply le_antisymm_iff.mp

    have u : I \ ({j} ∪ s) = I.erase j \ s := by
      ext; simp; tauto
    exact congrArg (fun t ↦ (D.prune t).area) u

private theorem widen (hj : j ∈ I) {u} (le : u ≤ D.win j)
    (a : X.Sharp (D.cube (I.erase j)))
    (a' : X.Sharp ((D.atLeaf j u).cube (I.erase j)))
    (v : X.Sharp ((D.atLeaf j u).cube I)) :
    X.Sharp (D.cube I) := by
  have ar : (D.cube I).scene.Arrow ((D.atLeaf j u).cube I).scene :=
    Cube.arrow fun s _ ↦ Fan.area_mono
      (Fan.atLeaf_le (X := D.prune (I \ s)) le)
  apply v.of_through (X.through_row ar _ {j}ᶜ ?_)
  intro σ hσ
  rw [compl_compl] at hσ
  rcases subset_singleton_iff.mp (show σ ⊆ {j} by exact fun _ i ↦ mem_singleton.mpr (hσ i))
    with rfl|rfl
  · apply Hom.Quasi.through
    apply X.arr_total_quasi
    refine ⟨fun h ↦ h, fun h _ _ ↦ h, ?_⟩
    intro s hs
    let P := D.prune (I \ (∅ ∪ s))
    have hj' : j ∉ s := fun h ↦ hs.2 h rfl
    have n : j ∉ P.leaves := by simp [P, hj, hj']
    have e : P.Shrink (P.atLeaf j u) := by
      refine ⟨rfl,rfl,fun i hi ↦ ?_⟩
      have ne : i ≠ j := by rintro rfl; exact n hi
      simp [Fan.atLeaf, ne]
    exact Fan.area_mono e.le
  · rw [card_singleton]
    exact High.through ((High.fixed hj a).mono (by omega))
      ((High.fixed hj a').mono (by omega)) _

private theorem split (p : X.Palm b h) (hj : j ∈ D.leaves)
    (n : j ∉ I) {w l r m : Win} (cut : w.Split l r m)
    (a : X.Sharp ((D.atLeaf j l).cube I))
    (b' : X.Sharp ((D.atLeaf j r).cube I))
    (c : X.Sharp ((D.atLeaf j m).cube I)) :
    X.Sharp ((D.atLeaf j w).cube I) := by
  let E (s) := D.prune (I \ s)
  let sp (s) : ((E s).atLeaf j w).Cut :=
    ⟨j, show j ∈ (E s).leaves by simp [E, hj, n],
      l,r,m, by simpa [Fan.atLeaf]⟩
  have shrink (s) : ((E s).atLeaf j m).Shrink ((E s).atLeaf j r) := by
    refine ⟨rfl,rfl,fun i _ ↦ ?_⟩
    obtain rfl|ne := eq_or_ne i j
    · simpa [Fan.atLeaf] using cut.le_r
    simp [Fan.atLeaf, ne]
  refine Sharp.pair p.sheaf ?_ ?_
    (fun s _ ↦ Fan.area_mono (shrink s).le) (fun s _ ↦ p.shrinks (shrink s)) a b' c
  · intro s _
    simpa only [Fan.Cut.l, Fan.Cut.r, sp, Fan.atLeaf_twice] using! (sp s).sup
  · intro s _
    simpa only [Fan.Cut.l, Fan.Cut.r, Fan.Cut.m, sp, Fan.atLeaf_twice] using! (sp s).inf


theorem Palm.insertion (p : X.Palm b h)
    (sub : I ⊆ D.leaves) (mass : ∀ i ∈ I, (D.win i).Room (b i) h) :
    X.Sharp (D.cube I) := by
  induction I using Finset.strongInductionOn generalizing D with
  | _ I lower =>
    suffices step : ∀ J : Finset ℕ, J ⊆ D.leaves →
        (∀ i ∈ D.leaves, i ∉ J → (D.win i).Short h) → X.Sharp (D.cube I) from
      step D.leaves Subset.rfl fun _ hi n ↦ absurd hi n
    intro J
    induction J using Finset.induction_on generalizing D with
    | empty =>
      intro _ s
      have sh : D.Short h := fun i hi ↦ s i hi (notMem_empty i)
      apply p.inserts D sh I sub
      intro i hi
      obtain ⟨u,le,_,lt⟩ := mass i hi
      exact lt.trans_le (Win.mass_mono le)
    | @insert j J _ ih =>
      intro t s
      have done (u : Win) (sh : u.Short h) (m : j ∈ I → b j < u.mass) :
          X.Sharp ((D.atLeaf j u).cube I) := by
        refine ih sub ?_ ((subset_insert ..).trans t) ?_
        · intro i hi
          obtain rfl|n := eq_or_ne i j
          · simpa [Fan.atLeaf] using
              (show u.Room (b i) h from ⟨u,le_rfl,sh,m hi⟩)
          simpa [Fan.atLeaf, n] using mass i hi
        · intro i hi k
          obtain rfl|n := eq_or_ne i j
          · simpa [Fan.atLeaf]
          simpa [Fan.atLeaf, n] using s i hi (by simp [n,k])
      by_cases hj : j ∈ I
      · obtain ⟨u,le,sh,m⟩ := mass j hj
        refine widen hj le ?_ ?_ (done u sh (fun _ ↦ m))
        · exact lower _ (erase_ssubset hj) ((erase_subset ..).trans sub)
            fun i hi ↦ mass i (mem_of_mem_erase hi)
        · refine lower _ (erase_ssubset hj) ((erase_subset ..).trans sub) ?_
          intro i hi
          obtain ⟨n,k⟩ := mem_erase.mp hi
          simpa [Fan.atLeaf, n] using mass i k
      rw [← D.atLeaf_same j]
      exact Win.split_induction p.horizon (D.win j)
        (fun u ↦ X.Sharp ((D.atLeaf j u).cube I))
        (fun u _ sh ↦ done u sh (fun k ↦ absurd k hj))
        (fun _ _ _ _ _ ↦ split p (t (mem_insert_self ..)) hj)

end Sys

/-- Parameters for an insertion row, with given outer face. -/
structure Rack (σ : Finset ℕ) where
  root : ℕ
  rooted : root ∈ σ
  win : ℕ → Win

variable {σ : Finset ℕ}

namespace Rack

variable (r : Rack σ)

/-- Fan on an enlarged face. -/
def fan (s : Finset ℕ) : Fan :=
  ⟨σ ∪ s, r.root, mem_union_left _ r.rooted, r.win⟩

theorem anti : Antitone r.fan :=
  fun _ _ sub ↦ Fan.mk_le (union_subset_union_right sub) (fun _ _ ↦ le_rfl)

abbrev cube (I) : Cube Area I where
  area s _ := (r.fan s).area
  anti _ _ sub := Fan.area_mono (r.anti sub)

theorem leaves (d : Disjoint σ I) : I ⊆ (r.fan I).leaves := by
  intro i hi
  refine mem_erase.mpr ⟨?_,mem_union_right _ hi⟩
  change i ≠ r.root
  rintro rfl
  exact disjoint_left.mp d r.rooted hi

theorem prune (d : Disjoint σ I) {s} (sub : s ⊆ I) :
    (r.fan I).prune (I \ s) = r.fan s := by
  refine Fan.eq_of ?_ rfl rfl
  rw [Fan.face_prune (sdiff_subset.trans (r.leaves d))]
  ext i
  simp only [fan, mem_sdiff, mem_union]
  have : i ∈ s → i ∈ I := fun h ↦ sub h
  have : i ∈ σ → i ∉ I := fun h ↦ disjoint_left.mp d h
  tauto

end Rack

variable {X : Sys R Area}

theorem Sys.Palm.rack (p : X.Palm b h) (r : Rack σ)
    (d : Disjoint σ I) (m : ∀ i ∈ I, (r.win i).Room (b i) h) :
    X.Sharp (r.cube I) := by
  refine (p.insertion (r.leaves d) m).of (fun _ ↦ .rfl) ?_
  intro s hs _
  exact le_antisymm_iff.mp (congrArg Fan.area (r.prune d hs).symm)

open Filter

theorem Win.room_scale {a : ℝ} (ha : 0 < a) (hp : 0 < h) :
    ∀ᶠ n in atTop, (scale n).Room a h := by
  obtain ⟨u,m,s,_⟩ := Win.pad 0 (h/2) (4*a/h) a h (by linarith)
    (by positivity) (by field_simp; linarith) (by linarith)
  filter_upwards [Win.le_scale u] with n hn
  exact ⟨u,hn,s,m⟩

theorem Sys.Palm.omission (p : X.Palm b h) (I : Finset ℕ) :
    (X.project (.full I)).Through I.card := by
  have enough : ∀ᶠ n in atTop, ∀ i ∈ I, (Win.scale n).Room (b i) h :=
    (eventually_all_finset ..).2 fun i _ ↦ Win.room_scale (p.width i) p.horizon
  obtain ⟨N,hN⟩ := eventually_atTop.mp enough
  apply X.restrict_through (Plan.full I).arrow (fun _ _ _ ↦ le_rfl)
  intro σ l d
  obtain ⟨r,hr⟩ := l.1
  let f (n : ℕ) : Rack σ := ⟨r,hr,fun _ ↦ Win.scale (n+N)⟩
  have sharp (n) : X.Sharp ((f n).cube I) :=
    p.rack _ d (hN (n+N) (by omega))
  have step (s) {i j} (le : i ≤ j) : ((f i).fan s).Shrink ((f j).fan s) :=
    Fan.star_shrink (mem_union_left _ hr) (Win.scale_mono (by omega))
  have rb (s) : Ribbon (Area.full (σ ∪ s))
      (fun n ↦ ((f n).fan s).area) (fun n ↦ ((f n).fan s).area) :=
    Ribbon.tower (fun _ ↦ Fan.area_le_full.mpr Subset.rfl)
      (Fan.star_scale_cover (mem_union_left _ hr) (tendsto_add_atTop_nat N))
      (fun _ _ le ↦ Fan.area_mono (step s le).le)
  exact Sharp.ribbon p.sheaf _ _ (fun s _ ↦ rb s)
    (fun s _ _ ↦ p.shrinks (step s (Nat.le_succ _))) sharp sharp

end
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
