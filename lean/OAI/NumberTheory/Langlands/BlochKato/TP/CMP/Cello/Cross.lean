module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Board

/-!
# Acyclicity by two free vertices
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello


open Finset

variable {E : Point} {D : Deck}

/-- Exact square of entries. -/
structure Board.Patch (X : Board E D) {a b c d : Tab D}
    (p : b ≤ a) (q : c ≤ a) (s : d ≤ b) (t : d ≤ c) : Prop where
  inj (x) : X.res p x = 0 → X.res q x = 0 → x = 0
  glue (y z) : X.res s y = X.res t z → ∃ x, X.res p x = y ∧ X.res q x = z
  split (w) : ∃ y z, X.res s y - X.res t z = w

section

open DC
variable {R : Type} [Ring R] (C : Cell R ℕ)
  {i j : ℕ}

private lemma two (lt : i < j)
    (support : ∀ s, C.live s → s ⊆ {i,j})
    (zero : ∀ s h x, (C.X s h).d x = 0)
    (ha : C.live ∅) (hb : C.live {i}) (hc : C.live {j}) (hd : C.live {i,j})
    (inj : ∀ x,
      (C.res (empty_subset _) ha hb).f x = 0 →
      (C.res (empty_subset _) ha hc).f x = 0 → x = 0)
    (glue : ∀ y z,
      (C.res (by simp) hb hd).f y = (C.res (by simp) hc hd).f z →
      ∃ x, (C.res (empty_subset _) ha hb).f x = y ∧
        (C.res (empty_subset _) ha hc).f x = z)
    (split : ∀ w, ∃ y z,
      (C.res (by simp) hb hd).f y - (C.res (by simp) hc hd).f z = w)
    (n) : C.total.Van n := by
  have feed (s t u : Finset ℕ) (l : s ⊆ u) (k : t ⊆ u) (e : s = t)
      (hs : C.live s) (ht : C.live t) (hu : C.live u) (x : C.total) :
      (C.res l hs hu).f (x s ⟨hs⟩) = (C.res k ht hu).f (x t ⟨ht⟩) := by subst t; rfl
  have single (k) (h : C.live {k}) (x) :
      C.total.d x {k} ⟨h⟩ = (C.res (empty_subset _) ha h).f (x ∅ ⟨ha⟩) := by
    rw [C.total_d_live]
    simp [zero,Cell.sign,ha,filter_singleton]
    exact feed _ _ _ _ _ (by simp) _ _ _ x
  have both (x) : C.total.d x {i,j} ⟨hd⟩ =
      (C.res (by simp) hc hd).f (x {j} ⟨hc⟩) - (C.res (by simp) hb hd).f (x {i} ⟨hb⟩) := by
    rw [C.total_d_live]
    have ej : ({i,j}:Finset ℕ).erase j = {i} := by rw [pair_comm]; simp [lt.ne']
    simp [zero,Cell.sign,hb,hc,lt.ne,lt,not_lt_of_ge lt.le,
      ej,filter_insert,filter_singleton,sub_eq_add_neg]
    exact congrArg₂ _ (feed _ _ _ _ _ (by simp [lt.ne]) _ _ _ x)
      (congrArg Neg.neg (feed _ _ _ _ _ ej _ _ _ x))
  rw [van_iff]
  intro v _ dv
  have a : v ∅ ⟨ha⟩ = 0 := by
    apply inj
    · rw [← single,dv]; rfl
    · rw [← single,dv]; rfl
  obtain ⟨x,xb,xc⟩ := glue (v {i} ⟨hb⟩) (v {j} ⟨hc⟩) (by
    symm; rw [← sub_eq_zero,← both,dv]; rfl)
  obtain ⟨y,z,e⟩ := split (-(v {i,j} ⟨hd⟩))
  let u : C.total :=
    Function.update (Function.update (Function.update (0 : C.total)
      ∅ (fun _ => x)) {i} (fun _ => y)) {j} (fun _ => z)
  have ux : u ∅ ⟨ha⟩ = x := by simp [u]
  have uy : u {i} ⟨hb⟩ = y := by simp [u,lt.ne]
  have uz : u {j} ⟨hc⟩ = z := by simp [u]
  refine ⟨u,?_⟩
  funext s h
  have := mem_powerset.mpr (support s h.down)
  have p : ({i,j}:Finset ℕ).powerset = {∅,{i},{j},{i,j}} := by
    rw [powerset_insert,show ({j}:Finset ℕ).powerset = {∅,{j}} by
      rw [← insert_empty_eq,powerset_insert]; simp,image_insert,image_singleton]
    ext
    simp [or_left_comm]
  rw [p] at this
  simp only [mem_insert,mem_singleton] at this
  rcases this with rfl|rfl|rfl|rfl
  · cases h
    rw [C.total_d_live,a]
    simp [zero]
  · rw [single _ hb,ux,xb]
  · rw [single _ hc,ux,xc]
  · rw [both,uy,uz,← neg_sub, e, neg_neg]

end

/-- If two toggleable vertices form exact squares, the total is acyclic. -/
lemma Board.double (X : Board E D) {i j : ℕ} (lt : i < j)
    (P : Finset ℕ → Prop)
    (on : ∀ s, P s → Live D.base s)
    (off : ∀ a, ¬ P a.face → Subsingleton (X.val a))
    (toggle : ∀ σ s, s ⊆ {i,j} → (P (σ ∪ s) ↔ P σ))
    (patch : ∀ {a b c d : Tab D} (p : b ≤ a) (q : c ≤ a) (s : d ≤ b) (t : d ≤ c),
      P a.face → P b.face → P c.face → P d.face →
      i ∉ a.face → j ∉ a.face →
      b.face = insert i a.face → c.face = insert j a.face →
      d.face = insert i c.face → X.Patch p q s t)
    (n) : X.total.Van n := by
  let pair := ({i,j} : Finset ℕ)
  refine Cell.total_van_of_row _ pair n (fun σ dis => ?_)
  let C := (X.cell D.strip).row σ pair
  have support : ∀ u, C.live u → u ⊆ pair := fun _ h => h.2
  by_cases ps : P σ
  swap
  · refine DC.van_of _ _ (fun x => ?_)
    funext u h
    exact (off ⟨_,h.down.1⟩ (fun p => ps ((toggle σ u (support u h.down)).mp p))).elim ..
  have e (u) (h : u ⊆ pair) : P (σ ∪ u) := (toggle _ _ h).mpr ps
  have live u (h : u ⊆ pair) : C.live u := ⟨on _ (e u h),h⟩
  let a : Tab D := ⟨σ ∪ ∅,(live ∅ (empty_subset _)).1⟩
  have u : {i} ⊆ pair := by simp [pair]
  have v : {j} ⊆ pair := by simp [pair]
  let b : Tab D := ⟨_,(live _ u).1⟩
  let c : Tab D := ⟨_,(live _ v).1⟩
  let d : Tab D := ⟨_,(live pair le_rfl).1⟩
  have h := patch
    (show b ≤ a from union_subset_union le_rfl (empty_subset _))
    (show c ≤ a from union_subset_union le_rfl (empty_subset _))
    (show d ≤ b from union_subset_union le_rfl u)
    (show d ≤ c from union_subset_union le_rfl v)
    (e _ (empty_subset _)) (e _ u) (e _ v) (e _ le_rfl)
    (by simp only [a,union_empty]; exact fun hi => dis hi (by simp [pair]))
    (by simp only [a,union_empty]; exact fun hj => dis hj (by simp [pair]))
    (by simp [b,a]) (by simp [c,a]) (by simp [d,c,pair])
  exact two C lt support (fun _ _ _ => rfl) (live ∅ (empty_subset _)) (live _ u)
    (live _ v) (live pair le_rfl) h.inj h.glue h.split _

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello
