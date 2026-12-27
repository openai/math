module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Prepare.Stock

/-!
# Choosing high labels

Choose one high label on each axis, in increasing order of axes.
Cost comparisons on replacing one label by this one may involve
high labels already chosen on previous axes. Heights have to go up
fast in this order.

The level E for a comparison must cover all previous and new labels,
and be unramified at the contact places in use. But doesn't need to
cover later labels.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Prepare
open Finset Filter Real
open scoped Classical Topology

variable {ι : Type} [Fintype ι]

open Showcase (tiny)

def notch (N : ℕ) := 1 / (N:ℝ)^4
def aspect (W : ℝ) (N : ℕ) := W / (notch N)^2

lemma tinypos (ι : Type) (N : ℕ) : 0 < tiny ι N := exp_pos _

def Agenda.rough {p : Problem ι} (A : Agenda p) (N : ℕ) (X : Tuple p) :=
  exp 2 * ((p.W + ∑ i, A.rate 1 X i) + (A.tag X).price A.k * aspect p.W N)

variable [LinearOrder ι] {p : Problem ι} {A : Agenda p} {N : ℕ}

namespace Stock
variable (s : Stock A N)

/-- Precision per finite sum (and separately, budget for loss
relative to the finite-N target). -/
def fine := min s.ε ((1 / N ^ 10) / 4)

omit [LinearOrder ι] in
lemma fine_pos : 0 < s.fine := lt_min s.εpos (by have := s.Npos; positivity)

def page (i : ι) := s.low i ∪ A.tests i

omit [LinearOrder ι] in
lemma low_page (i) : s.low i ⊆ s.page i := subset_union_left

omit [LinearOrder ι] in
lemma test_page (i) : A.tests i ⊆ s.page i := subset_union_right

def First (F : Level) :=
  ∀ j x, x ∈ s.page j → (p.P j).Based x F

omit [LinearOrder ι] in
lemma first : ∀ᶠ B in atTop, s.First B :=
  eventually_all.mpr fun i ↦ (s.page i).eventually_all.mpr
    (fun z _ ↦ (p.P i).eventually_based z)

def Pre (i : ι) (Y X : Tuple p) :=
  ∀ j, X j ∈ s.page j ∨ j < i ∧ X j = Y j

structure Step (R : ℝ) (i : ι) (E : Level) (Y : Tuple p) : Prop where
  le : A.L ≤ E
  pos : 0 < value p i (Y i)
  fresh : ∀ x ∈ s.page i, Y i ≠ x
  degree : ((p.P i).stamp (Y i)).degree ≤ s.M
  based : (p.P i).Based (Y i) E
  tall : R ≤ (p.P i).ht (Y i)
  emit : ∀ x ∈ s.page i, Nonempty ((p.P i).Broadcast x (Y i) Set.univ s.fine E)
  old (X) (hx : s.Pre i Y X) :
    A.rough N X ≤ value p i (Y i) * tiny ι N ∧
    total p X ≤ s.ε * value p i (Y i) ∧
    ∀ j, (p.P j).Based (X j) E

variable {s} {i : ι} {Y Y' X : Tuple p} {R : ℝ} {E F : Level}

lemma Pre.own (h : s.Pre i Y X) : X i ∈ s.page i :=
  (h i).resolve_right (fun c ↦ lt_irrefl i c.1)

lemma Pre.sub (h : s.Pre i Y X) (a : ∀ j, j < i → Y j = Y' j) : s.Pre i Y' X :=
  fun j ↦ (h j).imp_right (fun ⟨lt,e⟩ ↦ ⟨lt,e.trans (a j lt)⟩)

lemma Step.sub (h : s.Step R i E Y) (a : ∀ j, j ≤ i → Y' j = Y j) : s.Step R i E Y' := by
  have e := a i le_rfl
  refine ⟨h.le,e.symm ▸ h.pos,e.symm ▸ h.fresh,
    e.symm ▸ h.degree,e.symm ▸ h.based,e.symm ▸ h.tall,e.symm ▸ h.emit,fun X hx ↦ ?_⟩
  rw [e]
  exact h.old X (hx.sub (fun j lt ↦ a j lt.le))

variable (s)

def Uses (Y X : Tuple p) := ∀ i, X i ∈ s.page i ∨ X i = Y i

omit [LinearOrder ι] in
lemma uses_finite (Y) : Set.Finite {X | s.Uses Y X} :=
  Set.Finite.pi' (fun i ↦ (s.page i).finite_toSet.union (Set.finite_singleton (Y i)))

lemma Pre.uses {s : Stock A N} (h : s.Pre i Y X) : s.Uses Y X :=
  fun j ↦ (h j).imp_right And.right

def At (F : Level) (Y : Tuple p) :=
  ∀ j x, (x ∈ s.page j ∨ x = Y j) → (p.P j).Based x F

lemma next (i) (R : ℝ) (le : A.L ≤ F) (a : s.At F Y) :
    ∃ E : Level, ∃ Y' : Tuple p, F ≤ E ∧
      (∀ j, j < i → Y' j = Y j) ∧ s.At E Y' ∧ s.Step R i E Y' := by
  have fast : Tendsto (fun t : ℝ ↦ p.a i * t) atTop atTop :=
    tendsto_id.const_mul_atTop (aper p i)
  have huge : ∀ᶠ t : ℝ in atTop, ∀ X, s.Uses Y X →
      A.rough N X ≤ p.a i * t * tiny ι N ∧ total p X ≤ s.ε * (p.a i * t) :=
    (s.uses_finite Y).eventually_all.mpr fun _ _ ↦
      ((fast.atTop_mul_const (tinypos ι N)).eventually (eventually_ge_atTop _)).and
        ((fast.const_mul_atTop s.εpos).eventually (eventually_ge_atTop _))
  have fresh : ∀ᶠ t : ℝ in atTop, ∀ x ∈ s.page i, (p.P i).ht x < t :=
    (s.page i).eventually_all.mpr fun _ _ ↦ eventually_gt_atTop _
  obtain ⟨H,hH⟩ := eventually_atTop.mp (huge.and (fresh.and (fast.eventually (eventually_gt_atTop 0))))
  have b x (hx : x ∈ s.page i) := (a i x (.inl hx))
  obtain ⟨y,h,deg,f⟩ := s.high i F (s.page i) b _ univ_mem s.fine s.fine_pos (max H R)
  let E := ((p.P i).stamp y).hull F
  have fe : F ≤ E := Sticker.le_hull ..
  have based : (p.P i).Based y E := (p.P i).based_stamp ..
  obtain ⟨ht,tall⟩ := max_le_iff.mp h
  obtain ⟨g,lt,pos⟩ := hH _ ht
  let Y' := Function.update Y i y
  have same : Y' i = y := Function.update_self ..
  have prev : ∀ j, j < i → Y' j = Y j := fun j hj ↦ Function.update_of_ne hj.ne ..
  refine ⟨E,Y',fe,prev,?_,?_⟩
  · intro j x hx
    rcases hx with hx|rfl
    · exact (a j x (.inl hx)).mono fe
    by_cases h : j = i
    · subst j; rwa [same]
    exact (a j _ (.inr (Function.update_of_ne h ..))).mono fe
  refine ⟨le.trans fe,by rw [same]; exact pos,fun x hx ↦ ?_,by rwa [same],
    by rwa [same],by rwa [same], by rwa [same],fun X hx ↦ ?_⟩
  · rw [same]; exact ne_of_apply_ne _ (lt x hx).ne'
  · have u := (hx.sub prev).uses
    rw [same]
    exact ⟨(g X u).1,(g X u).2,fun j ↦ (a j _ (u j)).mono fe⟩

lemma climb {B} (le : A.L ≤ B) (first' : s.First B) (R : ℝ) :
    ∃ (F : Level) (E : ι → Level) (Y : Tuple p), B ≤ F ∧ s.At F Y ∧
      (∀ i, E i ≤ F) ∧ ∀ i, s.Step R i (E i) Y := by
  choose X x using A.tester
  have start : s.At B X := fun i _ h =>
    first' i _ (h.elim id (fun e => e.symm ▸ s.test_page i (x i)))
  have build (t : Finset ι) : ∃ (F : Level) (Y : Tuple p), B ≤ F ∧
      s.At F Y ∧ ∀ i ∈ t, ∃ E, E ≤ F ∧ s.Step R i E Y := by
    induction t using Finset.induction_on_max with
    | empty => exact ⟨B,X,le_rfl,start,by simp⟩
    | insert i t top ih =>
      obtain ⟨F,Y,l,a,h⟩ := ih
      obtain ⟨E,Y',fe,prev,a',step⟩ := s.next i R (le.trans l) a
      refine ⟨E,Y',l.trans fe,a',fun j hj ↦ ?_⟩
      rcases mem_insert.mp hj with rfl|hj
      · exact ⟨E,le_rfl,step⟩
      obtain ⟨G,gf,old⟩ := h j hj
      exact ⟨G,gf.trans fe,old.sub (fun k hk ↦ prev k (hk.trans_lt (top j hj)))⟩
  obtain ⟨F,Y,l,a,h⟩ := build univ
  choose E ef step using fun i ↦ h i (mem_univ i)
  exact ⟨F,E,Y,l,a,ef,step⟩


/-- After switching at i we use only low and high points. -/
def Post (i : ι) (Y X : Tuple p) :=
  ∀ j, X j ∈ s.low j ∨ j ≤ i ∧ X j = Y j

variable {s}

lemma Post.uses (h : s.Post i Y X) : s.Uses Y X :=
  fun j ↦ (h j).imp (fun l ↦ s.low_page _ l) And.right

lemma Step.total (g : s.Step R i E Y) (h : s.Post i Y X) :
    total p X ≤ (1+s.ε)*value p i (Y i) := by
  have pre j (hj : j ≠ i) : X j ∈ s.page j ∨ j < i ∧ X j = Y j :=
    (h j).imp (fun l ↦ s.low_page _ l) (fun c ↦ ⟨c.1.lt_of_ne hj,c.2⟩)
  rcases h i with l|⟨_,eq⟩
  · have u : s.Pre i Y X := fun j ↦ by
      by_cases e : j = i
      · subst j; exact .inl (s.low_page _ l)
      exact pre j e
    linarith only [g.pos,(g.old X u).2.1]
  · obtain ⟨x,hx⟩ := A.tester i
    have u : s.Pre i Y (Function.update X i x) := by
      intro j
      by_cases e : j = i
      · subst j; rw [Function.update_self]; exact .inl (s.test_page _ hx)
      rw [Function.update_of_ne e]; exact pre j e
    refine (total_le p (Y := Function.update X i x) i
      (fun j hj ↦ (Function.update_of_ne hj ..).symm)).trans ?_
    rw [eq]
    linarith only [(g.old _ u).2.1]

end Stock
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Prepare
