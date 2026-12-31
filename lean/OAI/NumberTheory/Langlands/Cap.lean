module

public import OAI.NumberTheory.Langlands.Probe.Slab
public import OAI.NumberTheory.Langlands.Probe.Resolved
import Mathlib.Data.Pi.Interval
import Mathlib.Data.Int.Interval
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.TriCat.TriAPI

/-!
# Caps: restriction equivalences on integral slabs

A slab truncated above, and upward closed below this cutoff, has box
restriction equivalences (to *any* box in the slab). First prove restriction
to the last box, by cofree diagrams. Dually slabs with a first box.
Bridge the two by rectangles.
-/

@[expose] public section

noncomputable section


open CategoryTheory Limits

namespace OAI.NumberTheory.Langlands.Cube

variable {n : ℕ}

lemma positive_level {v : Vtx n} (ne : v ≠ fun _ => false) : 0 < level v := by
  by_contra! k
  have c : codim v = n := by have := level_add_codim v; omega
  exact ne (eq_of_codim (show (fun _ => false) ≤ v from fun i => by simp)
    (by rw [c]; simp [codim])).symm

lemma lt_of_ne_last {v : Vtx n} (ne : v ≠ fun _ => true) : level v < n := by
  by_contra! k
  have c : codim v = 0 := by have := level_add_codim v; omega
  exact ne (eq_of_codim (fun i => by simp) (by rw [c]; exact Nat.zero_le _))

variable {D : TriCat} {Y : Vtx n ⥤ D}

lemma Resolved.zero_vertex (h : Resolved Y) (v : Vtx n)
    (rest : ∀ w ≠ v, IsZero (Y.obj w)) : IsZero (Y.obj v) := by
  obtain ⟨L,i,o,d,diag,_,total,_,R,z⟩ := h
  have zL (k : ℕ) (ne : k ≠ level v) : IsZero (L k) := by
    rw [IsZero.iff_id_eq_zero, ← total]
    apply Finset.sum_eq_zero
    intro w _
    have zw := rest w (fun e => ne (w.2.symm.trans (congrArg level e)))
    rw [zw.eq_of_tgt (o ..) 0, zero_comp]
  have front (k) (le : k ≤ level v) : IsZero (R.Z k) := by
    induction k with
    | zero => exact R.zero
    | succ k ih =>
      exact (R.tri k).iso₁_iff.mp
        ((ih (by omega)).isIso (zL k (by omega)) _)
  have rear (k) (kn : k ≤ n+1) (lt : level v < k) : IsZero (R.Z k) := by
    induction kn using Nat.decreasingInduction with
    | self => exact z _ (by omega)
    | @of_succ k _ ih =>
      exact (R.tri k).iso₂_iff.mp
        ((zL k (by omega)).isIso (ih (by omega)) _)
  have := (R.tri (level v)).iso₁ (rear _ (by have := level_add_codim v; omega) (by omega))
  have tip := (front _ le_rfl).of_iso (asIso (R.f (level v))).symm
  let s : Layer n (level v) := ⟨v,rfl⟩
  change IsZero (Y.obj s)
  rw [IsZero.iff_id_eq_zero, ← diag, tip.eq_of_tgt (i _ s) 0, zero_comp]

end OAI.NumberTheory.Langlands.Cube

namespace OAI.NumberTheory.Langlands.Probe.Slab

private theorem to_top {α : Type} [PartialOrder α]
    (finite : ∀ a b : α, (Set.Icc a b).Finite)
    (s : Set α) (b : α) (bound : s ⊆ Set.Iic b)
    (P : ∀ x, x ∈ s → Prop)
    (step : ∀ x hx, (∀ y hy, x < y → P y hy) → P x hx)
    (x hx) : P x hx := by
  by_contra bad
  let r := {y | x ≤ y ∧ ∃ hy, ¬ P y hy}
  have fin : r.Finite := (finite x b).subset (by
    rintro y ⟨h,hy,_⟩
    exact ⟨h,bound hy⟩)
  obtain ⟨y,⟨xy,hy,ny⟩,m⟩ := fin.exists_maximal ⟨x,le_rfl,hx,bad⟩
  refine ny (step y hy ?_)
  intro z hz yz
  by_contra nz
  exact yz.not_ge (m ⟨xy.trans yz.le,hz,nz⟩ yz.le)

private theorem to_bot {α : Type} [PartialOrder α]
    (finite : ∀ a b : α, (Set.Icc a b).Finite)
    (s : Set α) (b : α) (bound : s ⊆ Set.Ici b)
    (P : ∀ x, x ∈ s → Prop)
    (step : ∀ x hx, (∀ y hy, y < x → P y hy) → P x hx)
    (x hx) : P x hx :=
  to_top (α := αᵒᵈ) (fun a b => (finite b a).subset (fun _ h => ⟨h.2,h.1⟩))
    s b bound P step x hx

open DG SubLine

variable {ι : Type} (d : ι → ℕ) (s : Set (ι → ℤ)) (a : ι → ℤ)


/-- Last box of a capped slab. -/
structure Last : Prop where
  sub : box d a ⊆ s
  late : s ⊆ Set.Iic (lid d a)
  closed : ∀ y ∈ s, Set.Icc y (lid d a) ⊆ s

/-- First box. -/
structure First : Prop where
  sub : box d a ⊆ s
  early : s ⊆ Set.Ici a
  closed : ∀ y ∈ s, Set.Icc a y ⊆ s

set_option backward.isDefEq.lazyProjDelta false

variable {d s a} {T : DGCat} [Stable T]

abbrev term (X : Diag (shape d s) T) (x : ι → ℤ) (hx : x ∈ s) :=
  X.ob ((spec d s).corner (mk d x hx))

lemma resolved (X : Diag (shape d s) T) (x : ι → ℤ) (i : ι) {h} (hh : 0 ≤ h)
    (fit : Fits d s x i h) :
    Cube.Resolved (D := T.triCat) (cube d s x i hh fit ⋙ (spec d s).run X) :=
  Cube.resolved_of_zero _ _ ((spec d s).under X).exact
    ((spec d s).killed X _ ⟨x,i,h,hh,fit,rfl⟩)

lemma term_zero (X : Diag (shape d s) T) (x : ι → ℤ) (i : ι)
    (fit : Fits d s x i 1) (v) {y} {hy : y ∈ s} (e : Koszul.level d x i 1 v = y)
    (rest : ∀ w ≠ v, IsZero (term X _ (fit w))) : IsZero (term X y hy) := by
  subst y
  exact (resolved X x i zero_le_one fit).zero_vertex v rest

variable [Finite ι]

private lemma finite_icc (a b : ι → ℤ) : (Set.Icc a b).Finite := by
  classical
  let := Fintype.ofFinite ι
  exact Set.finite_Icc _ _

lemma Last.sees (h : Last d s a) : Sees T h.sub := by
  intro X zero l
  refine to_top finite_icc s _ h.late (fun x hx => IsZero (term X x hx)) ?_ l.level l.ok
  intro x hx ih
  have xl : x ≤ lid d a := h.late hx
  by_cases ax : ∀ i, a i ≤ x i
  · exact zero ⟨x,fun i => ⟨ax i,xl i⟩⟩
  push Not at ax
  obtain ⟨i,xi⟩ := ax
  have low (w) : x ≤ Koszul.level d x i 1 w :=
    Koszul.le_level d x i zero_le_one w
  have fit : Fits d s x i 1 := by
    intro w
    refine h.closed x hx ⟨low w,?_⟩
    intro j
    rw [Koszul.level_eq, Pi.add_apply]
    obtain rfl|ne := eq_or_ne i j
    · have := Cube.level_add_codim w
      simp [lid]
      omega
    · rw [axis_away ne.symm, add_zero]
      exact xl j
  refine term_zero X x i fit _ (Koszul.initial ..) (fun w ne => ih _ _ ?_)
  refine lt_of_le_not_ge (low w) (fun ge => ?_)
  have z := ge i
  simp [Koszul.level_eq] at z
  have := Cube.positive_level ne
  omega

lemma First.sees (h : First d s a) : Sees T h.sub := by
  intro X zero l
  refine to_bot finite_icc s _ h.early (fun x hx => IsZero (term X x hx)) ?_ l.level l.ok
  intro y hy ih
  have ay : a ≤ y := h.early hy
  by_cases yl : ∀ i, y i ≤ a i + d i
  · exact zero ⟨y,fun i => ⟨ay i,yl i⟩⟩
  push Not at yl
  obtain ⟨i,yi⟩ := yl
  let x := y - axis i ((d i + 1) • (1 : ℤ))
  have ax : a ≤ x := by
    intro j
    obtain rfl|ne := eq_or_ne j i
    · simp [x]; omega
    · simpa [x,ne] using ay j
  have high (w) : Koszul.level d x i 1 w ≤ y := by
    intro j
    obtain rfl|ne := eq_or_ne j i
    · have := Cube.level_add_codim w
      simp [Koszul.level_eq, x]
      omega
    · simp [Koszul.level_eq, x, ne]
  have fit : Fits d s x i 1 := fun w =>
    h.closed y hy ⟨ax.trans (Koszul.le_level d x i zero_le_one w),high w⟩
  refine term_zero X x i fit (fun _ => true)
    ((Koszul.terminal ..).trans (sub_add_cancel ..)) (fun w ne => ih _ _ ?_)
  refine lt_of_le_not_ge (high w) (fun ge => ?_)
  have z := ge i
  simp [Koszul.level_eq,x] at z
  have := Cube.lt_of_ne_last ne
  omega

end OAI.NumberTheory.Langlands.Probe.Slab

namespace OAI.NumberTheory.Langlands.DG.Strict

variable {A B C : DGCat}

/-- Equivalence on homotopy categories. -/
abbrev HEquiv (F : Strict A B) := F.h.IsEquivalence

variable {F : Strict A B} {G : Strict B C} {H : Strict A C}

lemma hcomp (f : F.HEquiv) (g : G.HEquiv) : (G.comp F).HEquiv := by
  rw [HEquiv, comp_h]
  let : F.h.IsEquivalence := f
  let : G.h.IsEquivalence := g
  infer_instance

lemma hcancel_right (e : G.comp F = H) (g : G.HEquiv) (h : H.HEquiv) : F.HEquiv := by
  let : G.h.IsEquivalence := g
  let : (F.h ⋙ G.h).IsEquivalence := by rw [← comp_h, e]; exact h
  exact F.h.isEquivalence_of_comp_right G.h

lemma hcancel_left (e : G.comp F = H) (f : F.HEquiv) (h : H.HEquiv) : G.HEquiv := by
  let : F.h.IsEquivalence := f
  let : (F.h ⋙ G.h).IsEquivalence := by rw [← comp_h, e]; exact h
  exact F.h.isEquivalence_of_comp_left G.h

lemma HEquiv.bij (f : F.HEquiv) (X Y) : BijHom F.h X Y :=
  letI : F.h.IsEquivalence := f
  ⟨F.h.map_injective,F.h.map_surjective⟩

end OAI.NumberTheory.Langlands.DG.Strict

namespace OAI.NumberTheory.Langlands.Probe.Slab

open DG SubLine

universe u

variable {ι : Type} {d : ι → ℕ} {a b : ι → ℤ} {s : Set (ι → ℤ)}

lemma lid_le : lid d a ≤ lid d b ↔ a ≤ b :=
  forall_congr' fun i => add_le_add_iff_right (d i : ℤ)

lemma first_rectangle (le : b ≤ a) : First d (Set.Icc b (lid d a)) b where
  sub := by rw [box_eq]; exact Set.Icc_subset_Icc le_rfl (lid_le.mpr le)
  early := Set.Icc_subset_Ici_self
  closed _ hy := Set.Icc_subset_Icc le_rfl hy.2

lemma last_rectangle (le : b ≤ a) : Last d (Set.Icc b (lid d a)) a where
  sub := by rw [box_eq]; exact Set.Icc_subset_Icc le le_rfl
  late := Set.Icc_subset_Iic_self
  closed _ hy := Set.Icc_subset_Icc hy.1 le_rfl

lemma first_tail : First d (Set.Ici a) a where
  sub := by rw [box_eq]; exact Set.Icc_subset_Ici_self
  early := .rfl
  closed _ _ := Set.Icc_subset_Ici_self

lemma last_down : Last d (Set.Iic (lid d a)) a where
  sub := by rw [box_eq]; exact Set.Icc_subset_Iic_self
  late := .rfl
  closed _ _ := Set.Icc_subset_Iic_self

variable [Finite ι] [MoritaLaw] [VertexLaw.{u}] (T : DGCat.{u}) [Stable T]

lemma First.equivalence (h : First d s a) : (view d h.sub T).HEquiv :=
  h.sees.equivalence_left h.early

lemma Last.equivalence (h : Last d s a) : (view d h.sub T).HEquiv :=
  h.sees.equivalence_right h.late

/-- Capped slab equivalence to any box it contains. -/
lemma Last.view (h : Last d s a) (p : box d b ⊆ s) :
    (Slab.view d p T).HEquiv := by
  have le : b ≤ a := lid_le.mp (h.late (p (box_last d b)))
  have sub := h.closed b (p (box_first d b))
  have f := first_rectangle (d := d) le
  have l := last_rectangle (d := d) le
  have n := Strict.hcancel_right (view_narrow d l.sub sub T)
    (l.equivalence T) (h.equivalence T)
  have r := Strict.hcomp n (f.equivalence T)
  rwa [view_narrow] at r


variable {t : Set (ι → ℤ)}

lemma box_lan (p : box d a ⊆ s) (q : s ⊆ t) (bot : t ⊆ Set.Ici a)
    (X : (Probe.cat ℤ d T).Obj) (Y : (SubLine.cat d t T).Obj) :
    BijHom (trim d q T).h ((restrict d t T).obj X) Y := by
  rw [← view_res d bot]
  exact first_tail.sees.lan .rfl q bot p ((res d _ T).obj X) Y

lemma box_ran (p : box d a ⊆ s) (q : s ⊆ t) (top : t ⊆ Set.Iic (lid d a))
    (X : (SubLine.cat d t T).Obj) (Y : (Probe.cat ℤ d T).Obj) :
    BijHom (trim d q T).h X ((restrict d t T).obj Y) := by
  rw [← view_res d top]
  exact last_down.sees.ran .rfl q top p ((res d _ T).obj Y) X

end OAI.NumberTheory.Langlands.Probe.Slab
