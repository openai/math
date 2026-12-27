module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Raw
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Step and rectangle laws

This file gives the relations on the reading part of the raw quiver alone
(vs relations also involving sections). And constructs the induced extension
by zero for steps. For rectangles' extension by zero and tiling arguments
see `Tiles`. Everything here is finite.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open CategoryTheory Limits
open P3.Stars


universe v u
variable {C : Type u} [Category.{v} C]

/-- Binary subdivision property (the two restrictions exhibit the parent as
a product). -/
structure Bisect {A B D : C} (f : A ⟶ B) (g : A ⟶ D) : Prop where
  joint {Z} {x y : Z ⟶ A} : x ≫ f = y ≫ f → x ≫ g = y ≫ g → x = y
  pair {Z} (l : Z ⟶ B) (r : Z ⟶ D) : ∃ x, x ≫ f = l ∧ x ≫ g = r

variable {p : Cfg}

/-- Restrict a step just by narrowing the slab. -/
abbrev View.proj (X : Sight p C) (s : p.Plays) {I J : Slab} (h : I ≤ J) :
    X.step s I ⟶ X.step s J := X.turn (.self s h)

/-- Finite activation and subdivision laws on plates and steps. -/
structure SightLaw (X : Sight p C) : Prop where
  act_id (A : Plate) : X.act (le_refl A) = 𝟙 _
  act_act {A B D} (h : A ≤ B) (k : B ≤ D) : X.act h ≫ X.act k = X.act (h.trans k)
  cell_split (A : Plate) (i) (hi : i ∈ A.face) (c) :
    Bisect (X.act (A.le_left i c)) (X.act (A.le_right i c))
  cell_empty (A : Plate) (h : ¬ A.Live) : IsZero (X.cell A)
  turn_id (s : p.Plays) (I) : X.turn (.self s (le_refl I)) = 𝟙 _
  turn_turn {s t u : p.Plays} {I J K} (h : Pass s t I J) (j : Pass t u J K)
    (k : Pass s u I K) : X.turn h ≫ X.turn j = X.turn k
  step_split (s : p.Plays) (I : Slab) (c) :
    Bisect (X.proj s (I.le_left c)) (X.proj s (I.le_right c))
  step_empty (s) (I : Slab) (h : I.hi ≤ I.lo) : IsZero (X.step s I)
  step_dead (s : p.Plays) (I) (h : s.val.mask = ∅) : IsZero (X.step s I)
  skim_turn {s t : p.Plays} {A B} (st : s ≤ t) (ab : A ≤ B)
    (a : Gen s A) (b : Gen t B) :
    X.skim a ≫ X.turn (a.pass b st ab) = X.act ab ≫ X.skim b
  showCell_skim {s t : p.Plays} {B} (e : Elem s t)
    (a : Thick p.height s B) (b : Gen t B) :
    X.showCell a ≫ X.skim b = X.turn (e.pass (show B.slab s.val.root ≤ B.slab t.val.root from by
      rw [e.root]))
  epi_showCell {s : p.Plays} {B} (b : Thick p.height s B) : Epi (X.showCell b)

attribute [reassoc] SightLaw.act_act SightLaw.turn_turn SightLaw.skim_turn SightLaw.showCell_skim

namespace SightLaw
variable {X : Sight p C} (h : SightLaw X) (s : p.Plays)
variable {I J K : Slab}
include h

theorem proj_id (I) : X.proj s (le_refl I) = 𝟙 _ := h.turn_id ..

@[reassoc] theorem proj_proj (i : I ≤ J) (j : J ≤ K) :
    X.proj s i ≫ X.proj s j = X.proj s (i.trans j) := h.turn_turn ..

@[reassoc] theorem turn_proj {s t : p.Plays} (i : Pass s t I J) (j : J ≤ K) :
    X.turn i ≫ X.proj t j = X.turn (i.mono j) := h.turn_turn ..

theorem skim_single {s : p.Plays} {B} (b : Gen s B) (eqn : s.val.face = {s.val.root}) :
    IsIso (X.skim b) := by
  have a : Thick p.height s B := ⟨b.face, fun i hi ↦
    (hi.2 (Finset.mem_singleton.mp (eqn ▸ hi.1))).elim⟩
  have q : X.showCell a ≫ X.skim b = 𝟙 _ :=
    (h.showCell_skim ⟨le_rfl,rfl⟩ a b).trans (h.turn_id ..)
  refine ⟨X.showCell a, ?_, q⟩
  have := h.epi_showCell a
  rw [← cancel_epi (X.showCell a), ← Category.assoc, q, Category.id_comp, Category.comp_id]

/-- Test equality after projection to subslabs lying inside `J`, or wholly
to one side of `J`. -/
theorem step_joint {Z} {x y : Z ⟶ X.step s I} (J : Slab)
    (on : ∀ (K) (i : I ≤ K), J ≤ K → x ≫ X.proj s i = y ≫ X.proj s i)
    (off : ∀ (K) (i : I ≤ K), (K.hi ≤ J.lo ∨ J.hi ≤ K.lo) →
      x ≫ X.proj s i = y ≫ X.proj s i) : x = y := by
  apply (h.step_split s I J.lo).joint
  · exact off _ _ (.inl (min_le_right ..))
  · apply (h.step_split s (I.right J.lo) J.hi).joint
    · rw [Category.assoc, Category.assoc, h.proj_proj]
      exact on _ _ ⟨le_max_right .., min_le_right ..⟩
    · rw [Category.assoc, Category.assoc, h.proj_proj]
      exact off _ _ (.inr (le_max_right ..))

theorem step_joint' {Z} {x y : Z ⟶ X.step s I} (i : I ≤ J)
    (on : x ≫ X.proj s i = y ≫ X.proj s i)
    (off : ∀ (K) (k : I ≤ K), (K.hi ≤ J.lo ∨ J.hi ≤ K.lo) →
      x ≫ X.proj s k = y ≫ X.proj s k) : x = y := by
  refine h.step_joint s J (fun K _ j ↦ ?_) off
  rw [← h.proj_proj s i j, ← Category.assoc, ← Category.assoc, on]

variable [HasZeroMorphisms C]

theorem exists_pad (i : I ≤ J) :
    ∃ x : X.step s J ⟶ X.step s I, x ≫ X.proj s i = 𝟙 _ ∧
      ∀ {K} (k : I ≤ K), (K.hi ≤ J.lo ∨ J.hi ≤ K.lo) → x ≫ X.proj s k = 0 := by
  obtain e | e := le_total J.hi J.lo
  · refine ⟨0, (h.step_empty s J e).eq_of_src _ _, by simp⟩
  let L := I.right J.lo
  have l : I ≤ L := I.le_right _
  have m : J ≤ L.left J.hi := ⟨le_max_right .., min_le_right ..⟩
  obtain ⟨y, yon, yoff⟩ := (h.step_split s L J.hi).pair (X.proj s m) 0
  obtain ⟨x, xoff, xon⟩ := (h.step_split s I J.lo).pair 0 y
  refine ⟨x, ?_, ?_⟩
  · have n : L.left J.hi ≤ J := ⟨max_le i.1 le_rfl, le_min i.2 le_rfl⟩
    rw [← h.proj_proj s l ((L.le_left J.hi).trans n), ← Category.assoc, xon,
      ← h.proj_proj s (L.le_left _) n, ← Category.assoc, yon, h.proj_proj, h.proj_id]
  · intro K k d
    rcases d with d | d
    · have m' : I.left J.lo ≤ K := ⟨k.1, le_min k.2 d⟩
      rw [← h.proj_proj s (I.le_left _) m', ← Category.assoc, xoff, zero_comp]
    · have m' : L.right J.hi ≤ K := ⟨max_le (max_le k.1 (e.trans d)) d, k.2⟩
      rw [← h.proj_proj s l ((L.le_right _).trans m'), ← Category.assoc, xon,
        ← h.proj_proj s (L.le_right _) m', ← Category.assoc, yoff, zero_comp]

/-- Inclusion of a finite step into a wider slab (extension by zero). -/
def pad (i : I ≤ J) : X.step s J ⟶ X.step s I := (h.exists_pad s i).choose

@[reassoc] theorem pad_proj (i : I ≤ J) :
    h.pad s i ≫ X.proj s i = 𝟙 _ := (h.exists_pad s i).choose_spec.1

@[reassoc] theorem pad_proj_off (i : I ≤ J) (k : I ≤ K) (d : K.hi ≤ J.lo ∨ J.hi ≤ K.lo) :
    h.pad s i ≫ X.proj s k = 0 := (h.exists_pad s i).choose_spec.2 k d

@[reassoc] theorem pad_proj_on (i : I ≤ J) (k : I ≤ K) (j : J ≤ K) :
    h.pad s i ≫ X.proj s k = X.proj s j := by
  rw [← h.proj_proj s i j, h.pad_proj_assoc]

theorem pad_id (I : Slab) : h.pad s (le_refl I) = 𝟙 _ := by
  have := h.pad_proj s (le_refl I)
  rwa [h.proj_id, Category.comp_id] at this

/-- After projecting to `K`, restricting to `J` gives a summand. -/
@[reassoc] theorem pad_proj_sup (i : I ≤ J) (k : I ≤ K) :
    h.pad s i ≫ X.proj s k =
      X.proj s (show J ≤ J ⊔ K from le_sup_left) ≫ h.pad s le_sup_right := by
  apply h.step_joint s J
  · intro L l j
    rw [Category.assoc, Category.assoc, h.proj_proj, h.pad_proj_on s _ _ j,
      h.pad_proj_on s _ _ (sup_le j l), h.proj_proj]
  · intro L l d
    rw [Category.assoc, Category.assoc, h.proj_proj, h.pad_proj_off s _ _ d,
      h.pad_proj_off, comp_zero]
    exact d.imp (fun e ↦ e.trans (le_max_left ..)) (fun e ↦ (min_le_left ..).trans e)

/-- Same formula, with an arbitrary slab witnessing the intersection of the
two. -/
@[reassoc] theorem pad_proj_inter {L} (i : I ≤ J) (k : I ≤ K)
    (j : J ≤ L) (k' : K ≤ L) (e : L = J ⊔ K) :
    h.pad s i ≫ X.proj s k = X.proj s j ≫ h.pad s k' := by
  subst L; exact h.pad_proj_sup ..

@[reassoc] theorem pad_pad (j : J ≤ K) (i : I ≤ J) :
    h.pad s j ≫ h.pad s i = h.pad s (i.trans j) := by
  apply h.step_joint' s i
  · rw [Category.assoc, h.pad_proj,
      h.pad_proj_inter s (i.trans j) i le_rfl j (sup_eq_left.mpr j).symm,
      h.proj_id, Category.id_comp, Category.comp_id]
  · intro L l d
    rw [Category.assoc, h.pad_proj_off s _ _ d, comp_zero, h.pad_proj_off]
    exact d.imp (fun e ↦ e.trans j.1) (fun e ↦ j.2.trans e)

/-- Maps respecting projections respect extension by zero. -/
@[reassoc]
theorem pad_natural {Y : Sight p C} (g : SightLaw Y) (t : p.Plays)
    (f : ∀ K, X.step s K ⟶ Y.step t K)
    (nat : ∀ {I J} (i : I ≤ J), X.proj s i ≫ f J = f I ≫ Y.proj t i) (i : I ≤ J) :
    h.pad s i ≫ f I = f J ≫ g.pad t i := by
  apply g.step_joint' t i
  · rw [Category.assoc, Category.assoc, ← nat, h.pad_proj_assoc, g.pad_proj, Category.comp_id]
  · intro K k d
    rw [Category.assoc, Category.assoc, ← nat, h.pad_proj_off_assoc s _ _ d,
      g.pad_proj_off t _ _ d, comp_zero, zero_comp]

@[reassoc]
theorem pad_turn_elem {s t : p.Plays} (e : Elem s t) (i : I ≤ J) :
    h.pad s i ≫ X.turn (e.pass le_rfl) = X.turn (e.pass le_rfl) ≫ h.pad t i := by
  refine h.pad_natural s h t (fun K ↦ X.turn (e.pass (le_refl K))) (fun k ↦ ?_) i
  rw [h.turn_proj]
  exact h.turn_turn ..

@[reassoc]
theorem pad_app {Y : Sight p C} (g : SightLaw Y) (α : X ⟶ Y) (i : I ≤ J) :
    h.pad s i ≫ α.app (.step s I) = α.app (.step s J) ≫ g.pad s i :=
  h.pad_natural s g s _ (fun _ ↦ α.nat_turn _) i

theorem factors_pad {Z} (x : Z ⟶ X.step s I) (y : Z ⟶ X.step s J) (i : I ≤ J) :
    x = y ≫ h.pad s i ↔
      x ≫ X.proj s i = y ∧
      ∀ {K} (k : I ≤ K), (K.hi ≤ J.lo ∨ J.hi ≤ K.lo) → x ≫ X.proj s k = 0 := by
  constructor
  · rintro rfl
    constructor
    · rw [Category.assoc, h.pad_proj, Category.comp_id]
    · intro K k d; rw [Category.assoc, h.pad_proj_off s _ _ d, comp_zero]
  · rintro ⟨rfl, off⟩
    apply h.step_joint' s i
    · rw [Category.assoc, h.pad_proj, Category.comp_id]
    · intro K k d; rw [off k d, Category.assoc, h.pad_proj_off s _ _ d, comp_zero]

end SightLaw
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
