module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Species.Language
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Array
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Axis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open BSD.SharedCat FM

namespace BSD.P2.Purify.Species

variable {C : Type*} [Category* C] [Abelian C] [Length C]

/-- PP system for the species construction: an exchangeable normalized model
with independence for definable cuts on disjoint axis sets. -/
class System (X : C) where
  U : Type
  B : Type
  K : ℕ → Type
  model : Lab U B K ℕ → Subobject X
  t : ℝ
  pos : 0 < t
  /-- Require equivariance. Without this, we have the raw category of
  PP families, including those concentrated at arbitrary single supports. -/
  equivariant : Prop
  norm : len X = 1
  exchange {i : Type} [Finite i] (a : Fml (Lab U B K ℕ) i) (σ : Equiv.Perm ℕ) :
    size (a.eval (model ∘ Lab.rename σ)) = size (a.eval model)
  independent {i j : Type} [Finite i] [Finite j]
      (a : Fml (Lab U B K ℕ) i) (b : Fml (Lab U B K ℕ) j) :
    Disjoint a.axes b.axes →
    size (PCut.box (a.eval model) (b.eval model)) = size (a.eval model) * size (b.eval model)

attribute [simp] System.norm


variable {X : C} [System X]

class Equivariant (X : C) [System X] : Prop where
  enabled : System.equivariant X

abbrev Sym (X : C) [System X] := Lab (System.U X) (System.B X) (System.K X)
abbrev SysLab (X : C) [System X] := Sym X ℕ

variable {i j k : Type} [Finite i] [Finite j]

def Pattern (s : Finset ℕ) (A : Equiv.Perm ℕ → PCut X i) : Prop :=
  ∃ a : Fml (SysLab X) i,
    a.axes ⊆ s ∧ ∀ σ, A σ = a.eval (System.model ∘ Lab.rename σ)

namespace Pattern

variable {s t : Finset ℕ} {A B : Equiv.Perm ℕ → PCut X i}

theorem size_eq (h : Pattern s A) (σ τ : Equiv.Perm ℕ) :
    size (A σ) = size (A τ) := by
  obtain ⟨a, _, he⟩ := h
  rw [he, he, System.exchange, System.exchange]

lemma exists_id (h : Pattern s A) :
    ∃ a : Fml (SysLab X) i, a.axes ⊆ s ∧ A (Equiv.refl _) = a.eval System.model := by
  obtain ⟨a, ha, he⟩ := h
  exact ⟨a, ha, by simp [he]⟩

theorem size_box_id (h : Pattern s A) {D : Equiv.Perm ℕ → PCut X j}
    (g : Pattern t D) (d : Disjoint s t) :
    size (PCut.box (A (Equiv.refl _)) (D (Equiv.refl _))) =
      size (A (Equiv.refl _)) * size (D (Equiv.refl _)) := by
  obtain ⟨a, ha, ea⟩ := h.exists_id
  obtain ⟨b, hb, eb⟩ := g.exists_id
  rw [ea, eb]
  exact System.independent _ _ ((Finset.disjoint_coe.mpr d).mono ha hb)

theorem mono (h : Pattern s A) (hs : s ⊆ t) : Pattern t A := by
  obtain ⟨a, ha, he⟩ := h
  exact ⟨a, ha.trans hs, he⟩

lemma top : Pattern s (fun _ => (⊤ : PCut X i)) :=
  ⟨.top, Set.empty_subset _, fun _ => rfl⟩

lemma label (n : i) (l : SysLab X) (hl : l.axes ⊆ s) :
    Pattern s (fun σ => PCut.label n (System.model (l.rename σ))) :=
  ⟨.label n l, hl, fun _ => rfl⟩

lemma add (a b c : i) :
    Pattern s (fun _ => PCut.add X a b c) :=
  ⟨.add a b c, Set.empty_subset _, fun _ => rfl⟩

lemma inf (h : Pattern s A) (g : Pattern s B) :
    Pattern s (fun σ => A σ ⊓ B σ) := by
  obtain ⟨a, ha, ea⟩ := h
  obtain ⟨b, hb, eb⟩ := g
  exact ⟨.inf a b, Set.union_subset ha hb, by simp [ea, eb]⟩

lemma pull (h : Pattern s A) (f : i → j) :
    Pattern s (fun σ => PCut.pullVar f (A σ)) := by
  obtain ⟨a, ha, ea⟩ := h
  exact ⟨.pull f a, ha, by simp [ea]⟩

lemma push (h : Pattern s A) (f : j → i) :
    Pattern s (fun σ => PCut.pushVar f (A σ)) := by
  obtain ⟨a, ha, ea⟩ := h
  exact ⟨.push f a, ha, by simp [ea]⟩


lemma cong (h : Pattern s A)
    (e : ∀ σ x, x ∈ PCut.rows (A σ) ↔ x ∈ PCut.rows (B σ)) : Pattern s B :=
  (funext fun σ => PCut.rows_ext (e σ)) ▸ h

end Pattern

section
omit [Length C] [System X]

def conj [Finite k] (f : k → PCut X i) : PCut X i :=
  letI := Fintype.ofFinite k
  Finset.univ.inf f

@[simp] lemma mem_conj [Finite k] (f : k → PCut X i) {x} :
    x ∈ PCut.rows (conj f) ↔ ∀ n, x ∈ PCut.rows (f n) := by
  let := Fintype.ofFinite k
  simp [conj, PCut.mem_rows]

end

namespace Pattern

variable {s : Finset ℕ} {A : Equiv.Perm ℕ → PCut X i}

lemma all [Finite k] {f : k → Equiv.Perm ℕ → PCut X i} (h : ∀ n, Pattern s (f n)) :
    Pattern s (fun σ => conj fun n => f n σ) := by
  let := Fintype.ofFinite k
  have : Pattern s (Finset.univ.inf f) :=
    Finset.inf_induction top (fun _ ha _ => ha.inf) (fun n _ => h n)
  simpa only [conj, ← Finset.inf_apply]

lemma bot : Pattern s (fun _ => (⊥ : PCut X i)) :=
  (all fun n : i => add n n n).cong (fun _ _ => by simp [funext_iff])


lemma box (h : Pattern s A) {D : Equiv.Perm ℕ → PCut X j} (g : Pattern s D) :
    Pattern s (fun σ => PCut.box (A σ) (D σ)) :=
  ((all fun n : j => h.pull (fun m => (m,n))).inf
    (all fun m => g.pull (Prod.mk m))).cong (fun _ _ => by simp)

end Pattern

/-! ### Blockwise definitions -/

variable {I J K : Shape}

abbrev Families (X : C) (I : Shape) := (s : Finset ℕ) → PCut X (I.fiber s)

def Arr.block {M : Type*} (x : Arr M I) (σ : Equiv.Perm ℕ)
    (s : Finset ℕ) (i : I.fiber s) : M :=
  x (I.move σ i)

lemma Arr.block_injective {M : Type*} (σ : Equiv.Perm ℕ) {x y : Arr M I}
    (h : ∀ s, x.block σ s = y.block σ s) : x = y := by
  funext j
  obtain ⟨i, rfl⟩ := (I.move σ).surjective j
  exact congrFun (h _) ⟨i, rfl⟩

lemma Arr.block_surjective {M : Type*} (σ : Equiv.Perm ℕ)
    (y : ∀ s, I.fiber s → M) :
    ∃ x : Arr M I, ∀ s, x.block σ s = y s := by
  let f : Arr M I := fun i => y _ ⟨i, rfl⟩
  refine ⟨f ∘ (I.move σ).symm, fun s => ?_⟩
  funext ⟨i, hi⟩
  subst s
  simp [block]; rfl

def V.fiber (v : V I J) (s) (j : J.fiber s) : I.fiber s :=
  ⟨v.idx j, by rw [v.supp_idx, j.property]⟩


lemma V.block_sel {M : Type*} (v : V I J) (x : Arr M I) (σ : Equiv.Perm ℕ) (s) :
    (v.sel x).block σ s = fun i => x.block σ s (v.fiber s i) := by
  funext i; simp [Arr.block, fiber]

section
omit [Length C] [System X]

/-- Independent prescriptions on exact-support blocks
(as read after a coordinate move). -/
def Splits (σ : Equiv.Perm ℕ) (p : Arr (El X) I → Prop) (A : Families X I) : Prop :=
  ∀ x, p x ↔ ∀ s, x.block σ s ∈ PCut.rows (A s)

namespace Splits

variable {σ : Equiv.Perm ℕ} {p q : Arr (El X) I → Prop} {A B : Families X I}

lemma onto (h : Splits σ p A) (s : Finset ℕ) (y) :
    y ∈ PCut.rows (A s) ↔ ∃ x, p x ∧ x.block σ s = y := by
  classical
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := Arr.block_surjective σ (Function.update (fun _ => 0) s y)
    refine ⟨x, (h x).mpr fun t => ?_, by simp [hx]⟩
    by_cases ht : t = s
    · subst t; simpa [hx]
    · simp [hx, ht]
  · rintro ⟨x, hx, rfl⟩
    exact (h x).mp hx s

lemma mono (h : Splits σ p A) (g : Splits σ q B) (hl : ∀ x, p x → q x) (s) :
    A s ≤ B s := by
  apply PCut.le_rows
  intro y hy
  obtain ⟨x, hx, rfl⟩ := (h.onto s y).mp hy
  exact (g x).mp (hl x hx) s


lemma unique (h : Splits σ p A) (g : Splits σ p B) (s) :
    A s = B s :=
  le_antisymm (h.mono g (fun _ => id) s) (g.mono h (fun _ => id) s)

lemma zero (h : Splits σ p A) : p 0 :=
  (h 0).mpr fun _ => (PCut.rows _).zero_mem

lemma sub (h : Splits σ p A) {x y} (hx : p x) (hy : p y) : p (x-y) :=
  (h _).mpr fun s => (PCut.rows _).sub_mem ((h x).mp hx s) ((h y).mp hy s)

lemma top : Splits σ (fun _ : Arr (El X) I => True) (fun _ => ⊤) := by
  intro; simp

lemma bot : Splits σ (fun x : Arr (El X) I => x = 0) (fun _ => ⊥) := by
  intro x
  simp only [PCut.rows_bot, AddSubgroup.mem_bot]
  exact ⟨by rintro rfl _; rfl, fun h => Arr.block_injective σ h⟩

lemma inf (h : Splits σ p A) (g : Splits σ q B) :
    Splits σ (fun x => p x ∧ q x) (fun s => A s ⊓ B s) := by
  intro x
  simp [h x, g x, forall_and]

lemma pull (h : Splits σ p A) (v : V J I) :
    Splits σ (fun x => p (v.sel x)) (fun s => PCut.pullVar (v.fiber s) (A s)) := by
  intro x
  simp [h (v.sel x), V.block_sel]


lemma push (h : Splits σ p A) (v : V I J) :
    Splits σ (fun y => ∃ x, p x ∧ v.sel x = y)
      (fun s => PCut.pushVar (v.fiber s) (A s)) := by
  intro y
  simp only [PCut.rows_pushVar, Rows.mem_push]
  constructor
  · rintro ⟨x, hx, rfl⟩ s
    exact ⟨_, (h x).mp hx s, (v.block_sel ..).symm⟩
  · intro hy
    choose z hz hz' using hy
    obtain ⟨x, hx⟩ := Arr.block_surjective σ z
    refine ⟨x, (h x).mpr (fun s => by rw [hx]; exact hz s), Arr.block_injective σ ?_⟩
    intro s
    rw [V.block_sel, hx]
    exact hz' s

lemma add (v w u : V I J) :
    Splits σ (fun x => v.sel x + w.sel x = u.sel x)
      (fun s => conj fun j => PCut.add X (v.fiber s j) (w.fiber s j) (u.fiber s j)) := by
  intro x
  have hb (s) :
      (v.sel x + w.sel x).block σ s = (v.sel x).block σ s + (w.sel x).block σ s := rfl
  dsimp only
  rw [show _ ↔ ∀ s, (v.sel x + w.sel x).block σ s = (u.sel x).block σ s from
    ⟨fun he s => congrArg (fun y => Arr.block y σ s) he, Arr.block_injective σ⟩]
  simp [hb, V.block_sel, funext_iff]

end Splits

end

def Coded (p : Arr (El X) I → Prop) : Prop :=
  ∃ A : Equiv.Perm ℕ → Families X I, (∀ s, Pattern s (fun σ => A σ s)) ∧
    ∀ σ, (System.equivariant X ∨ σ = Equiv.refl _) → Splits σ p (A σ)

namespace Coded

variable {p q : Arr (El X) I → Prop}

lemma zero (h : Coded p) : p 0 := by
  obtain ⟨_, _, h⟩ := h
  exact (h _ (.inr rfl)).zero

lemma sub (h : Coded p) {x y} (hx : p x) (hy : p y) : p (x-y) := by
  obtain ⟨_, _, h⟩ := h
  exact (h _ (.inr rfl)).sub hx hy

lemma top : Coded (fun _ : Arr (El X) I => True) :=
  ⟨fun _ _ => ⊤, fun _ => .top, fun _ _ => .top⟩

lemma inf : Coded p → Coded q → Coded (fun x => p x ∧ q x)
  | ⟨A, h, h'⟩, ⟨B, g, g'⟩ =>
    ⟨fun σ s => A σ s ⊓ B σ s, fun s => (h s).inf (g s), fun σ e => (h' σ e).inf (g' σ e)⟩

lemma pull : Coded p → ∀ v : V J I, Coded (fun x => p (v.sel x))
  | ⟨A, h, h'⟩, v =>
    ⟨fun σ s => PCut.pullVar (v.fiber s) (A σ s),
      fun s => (h s).pull _, fun σ e => (h' σ e).pull _⟩


lemma push : Coded p → ∀ v : V I J, Coded (fun y => ∃ x, p x ∧ v.sel x = y)
  | ⟨A, h, h'⟩, v =>
    ⟨fun σ s => PCut.pushVar (v.fiber s) (A σ s),
      fun s => (h s).push _, fun σ e => (h' σ e).push _⟩

lemma add (v w u : V I J) :
    Coded (fun x : Arr (El X) I => v.sel x + w.sel x = u.sel x) :=
  ⟨_, fun _ => Pattern.all (fun _ => .add ..), fun _ _ => .add v w u⟩

end Coded

/-! ### The size of a block only depends on cardinality -/

def Shape.moveFiber (I : Shape) (σ : Equiv.Perm ℕ) (s : Finset ℕ) :
    I.fiber s ≃ I.fiber (s.image σ) :=
  (I.move σ).subtypeEquiv (by
    intro i
    simp [Finset.image_injective σ.injective |>.eq_iff])

omit [System X] [Length C] in
lemma mono_select (e : i ≃ j) : Mono (Power.select X e) := by
  constructor
  intro _ _ _ h
  apply Power.hom_ext
  rintro n
  obtain ⟨n, rfl⟩ := e.surjective n
  simpa using h =≫ Power.π X n


omit [System X] in
lemma Splits.size_move {p : Arr (El X) I → Prop} {A B : Families X I}
    (h : Splits (Equiv.refl _) p A) {σ} (g : Splits σ p B) (s) :
    size (A (s.image σ)) = size (B s) := by
  let e := I.moveFiber σ s
  have he (x : Arr (El X) I) :
      (fun i => x.block (Equiv.refl _) _ (e i)) = x.block σ s := by
    funext i
    simp [Arr.block]
    rfl
  have : B s = PCut.pushVar e (A _) := by
    apply PCut.rows_ext
    intro y
    rw [g.onto, PCut.rows_pushVar, Rows.mem_push]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, (h x).mp hx _, he x⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨x, hx, rfl⟩ := (h.onto _ _).mp hz
      exact ⟨_, hx, (he x).symm⟩
  have := mono_select (X := X) e
  rw [‹B s = _›, PCut.pushVar, size_push_mono]

lemma exists_perm_image {s t : Finset ℕ} (h : s.card = t.card) :
    ∃ σ : Equiv.Perm ℕ, s.image σ = t := by
  let e : s ≃ t := Fintype.equivOfCardEq (by simpa)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair Subtype.val (Subtype.val ∘ e)
    Subtype.val_injective (Subtype.val_injective.comp e.injective)
  refine ⟨σ, Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_image_of_injective _ σ.injective, h])⟩
  refine Finset.image_subset_iff.mpr fun n hn => ?_
  exact hσ ⟨n, hn⟩ ▸ (e _).property


lemma Coded.size_eq [Equivariant X] {p : Arr (El X) I → Prop} {A : Families X I} (h : Coded p)
    (g : Splits (Equiv.refl _) p A) {s t : Finset ℕ} (hst : s.card = t.card) :
    size (A s) = size (A t) := by
  obtain ⟨B, hB, eB⟩ := h
  obtain ⟨σ, rfl⟩ := exists_perm_image hst
  rw [g.size_move (eB σ (.inl Equivariant.enabled)), g.unique (eB _ (.inr rfl))]
  exact (hB s).size_eq _ _

end BSD.P2.Purify.Species

end OAI.NumberTheory.BirchSwinnertonDyer
