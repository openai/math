module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Sheaf

/-!
# Pointed subsets

On any reduced abelian sheaf `X`, `X.Part` is the complete lattice
of pointed subsets (pointed subsheaves of sets). `A x` means
membership for a section `x : X U`. The bounds and binary operations
are pointed closures of the corresponding pointwise operations.
In particular supremum means local membership in the union (zero for
the empty family). Addition and negation are pointwise in the sheaf
sense; the singleton zero notation `0` is definitionally `⊥`.

Also the definitions of capacity `h` and entropy (`X.entropy`).
-/

@[expose] public section

noncomputable section
universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped ENNReal

namespace BSD.Probe
namespace RAb

variable {P : Probe.{u}}

/-- A pointed subsheaf of sets. -/
structure Part (X : P.RAb) where
  has {U : P.C} (x : X U) : Prop
  zero {U} : has (U := U) 0
  res {U V} {x : X U} (f : V ⟶ U) : has x → has (X.res f x)
  of_loc {U} {x : X U} : Loc (fun f => has (X.res f x)) → has x

variable {X Y Z : P.RAb} {U V : P.C}

namespace Part

instance : CoeFun (Part X) (fun _ => ∀ {U}, X U → Prop) := ⟨fun A => @A.has⟩

attribute [simp] Part.zero

instance : LE X.Part :=
  ⟨fun A B => ∀ ⦃U⦄ ⦃x : X U⦄, A x → B x⟩

theorem le_iff {A B : X.Part} : A ≤ B ↔ ∀ ⦃U⦄ ⦃x : X U⦄, A x → B x :=
  Iff.rfl

@[ext] theorem ext {A B : X.Part} (h : ∀ {U} (x : X U), A x ↔ B x) : A = B := by
  have : @A.has = @B.has := by funext U x; exact propext (h x)
  cases A; cases B; cases this; rfl

instance : PartialOrder X.Part where
  le_refl _ := fun _ _ => id
  le_trans _ _ _ h g := fun _ _ a => g (h a)
  le_antisymm _ _ h g := ext fun _ => ⟨fun a => h a, fun b => g b⟩

instance : OrderBot X.Part where
  bot := {
    has := fun x => x = 0
    zero := rfl
    res := by intros; subst_vars; simp
    of_loc := fun h => X.sheaf.sep (h.mono fun _ hx => by rw [X.res_zero]; exact hx) }
  bot_le A := by
    rintro U x (h : x = 0)
    simp [h]

instance : OrderTop X.Part where
  top := {
    has := fun _ => True
    zero := trivial
    res := fun _ _ => trivial
    of_loc := fun _ => trivial }
  le_top _ := fun _ _ _ => trivial

instance : Min X.Part where
  min A B := {
    has := fun x => A x ∧ B x
    zero := ⟨A.zero, B.zero⟩
    res := fun f h => ⟨A.res f h.1, B.res f h.2⟩
    of_loc := fun h => ⟨A.of_loc (h.mono fun _ h => h.1), B.of_loc (h.mono fun _ h => h.2)⟩ }

/-- Close a pointed predicate under locality, usually applied when the predicate
already respects restriction. -/
def localize (p : ∀ {U}, X U → Prop) (h : ∀ {U : P.C}, p (0 : X U)) : X.Part where
  has x := Loc (fun f => p (X.res f x))
  zero := Loc.pure fun f => by simp only [X.res_zero]; exact h
  res f hx := (hx.res f).mono fun g hg => by simpa using hg
  of_loc hx := hx.bind fun f hf => hf.mono fun g hg => by simpa using hg

instance : InfSet X.Part where
  sInf S := {
    has := fun x => ∀ A ∈ S, (A : X.Part) x
    zero := fun A _ => A.zero
    res := fun f h A hA => A.res f (h A hA)
    of_loc := fun h A hA => A.of_loc (h.mono fun _ h => h A hA) }

instance : SupSet X.Part where
  sSup S := localize (fun x => x = 0 ∨ ∃ A ∈ S, (A : X.Part) x) (Or.inl rfl)

instance : CompleteLattice X.Part where
  inf := min
  inf_le_left _ _ := fun _ _ h => h.1
  inf_le_right _ _ := fun _ _ h => h.2
  le_inf _ _ _ h g := fun _ _ a => ⟨h a, g a⟩
  sup A B := localize (fun x => A x ∨ B x) (Or.inl A.zero)
  le_sup_left A B := fun _ _ a => Loc.pure fun f => Or.inl (A.res f a)
  le_sup_right A B := fun _ _ b => Loc.pure fun f => Or.inr (B.res f b)
  sup_le A B D h g := by
    intro U x hx
    exact D.of_loc (Loc.mono hx fun _ h' => h'.elim (fun a => h a) (fun b => g b))
  isGLB_sInf S := by
    constructor
    · intro A a _ _ h
      exact h A a
    · intro A a _ _ h B b
      exact a b h
  isLUB_sSup S := by
    constructor
    · intro A a _ _ h
      exact Loc.pure fun f => Or.inr ⟨A,a,A.res f h⟩
    · intro D d U x hx
      change Loc (fun f => X.res f x = 0 ∨ ∃ A ∈ S, (A : X.Part) (X.res f x)) at hx
      apply D.of_loc
      apply hx.mono
      rintro V f (h0 | ⟨A,a,h⟩)
      · rw [h0]; exact D.zero
      · exact d a h

@[simp] theorem bot_apply (x : X U) : (⊥ : X.Part) x ↔ x = 0 := .rfl

@[simp] theorem top_apply (x : X U) : (⊤ : X.Part) x := trivial

@[simp] theorem inf_apply (A B : X.Part) (x : X U) :
    (A ⊓ B) x ↔ A x ∧ B x := .rfl

@[simp] theorem sInf_apply (S : Set X.Part) (x : X U) :
    sInf S x ↔ ∀ A ∈ S, (A : X.Part) x := .rfl

@[simp] theorem iInf_apply {ι : Sort*} (A : ι → X.Part) (x : X U) :
    (⨅ i, A i) x ↔ ∀ i, A i x := by simp [iInf]

theorem sup_apply (A B : X.Part) (x : X U) :
    (A ⊔ B) x ↔ Loc (fun f => A (X.res f x) ∨ B (X.res f x)) := .rfl

theorem sSup_apply' (S : Set X.Part) (x : X U) :
    sSup S x ↔ Loc (fun f => X.res f x = 0 ∨ ∃ A ∈ S, (A : X.Part) (X.res f x)) := .rfl

theorem sSup_apply {S : Set X.Part} (h : S.Nonempty) (x : X U) :
    sSup S x ↔ Loc (fun f => ∃ A ∈ S, (A : X.Part) (X.res f x)) := by
  rw [sSup_apply']
  constructor
  · intro e
    apply e.mono
    rintro V f (he | he)
    · obtain ⟨A,a⟩ := h
      exact ⟨A,a,by simp [he]⟩
    · exact he
  · exact fun e => e.mono fun _ => Or.inr

theorem iSup_apply {ι : Sort*} [Nonempty ι] (A : ι → X.Part) (x : X U) :
    (⨆ i, A i) x ↔ Loc (fun f => ∃ i, A i (X.res f x)) := by
  simp [iSup, sSup_apply (Set.range_nonempty _)]

instance : Zero X.Part := ⟨⊥⟩
@[simp] theorem zero_apply (x : X U) : (0 : X.Part) x ↔ x = 0 := .rfl
theorem bot_eq_zero : (⊥ : X.Part) = 0 := rfl

def image (A : X.Part) (f : X ⟶ Y) : Y.Part :=
  localize (fun y => ∃ x, A x ∧ f x = y) ⟨0,A.zero,by simp⟩

theorem image_apply (A : X.Part) (f : X ⟶ Y) (y : Y U) :
    A.image f y ↔ Loc (fun g => ∃ x, A x ∧ f x = Y.res g y) := .rfl


theorem mem_image {A : X.Part} {x : X U} (f : X ⟶ Y) (hx : A x) :
    A.image f (f x) :=
  Loc.pure fun g => ⟨_, A.res g hx, (f.natural ..).symm⟩

def preimage (B : Y.Part) (f : X ⟶ Y) : X.Part where
  has x := B (f x)
  zero := by simp
  res g hx := by simpa using B.res g hx
  of_loc h := B.of_loc (h.mono fun _ h => by simpa using h)

@[simp] theorem preimage_apply (B : Y.Part) (f : X ⟶ Y) (x : X U) :
    B.preimage f x ↔ B (f x) := .rfl

theorem image_le_iff_le_preimage {A : X.Part} {B : Y.Part} {f : X ⟶ Y} :
    A.image f ≤ B ↔ A ≤ B.preimage f := by
  constructor
  · exact fun h _ _ a => h (mem_image f a)
  · intro h U y b
    apply B.of_loc
    apply ((image_apply ..).mp b).mono
    rintro V g ⟨x,a,hx⟩
    rw [← hx]
    exact h a

instance : Neg X.Part where
  neg A := {
    has := fun x => A (-x)
    zero := by simp
    res := fun f a => by simpa using A.res f a
    of_loc := fun h => A.of_loc (h.mono fun _ h => by simpa using h) }

@[simp] theorem neg_apply (A : X.Part) (x : X U) : (-A) x ↔ A (-x) := .rfl

instance : Add X.Part where
  add A B := localize (fun z => ∃ x y, A x ∧ B y ∧ x + y = z)
    ⟨0,0,A.zero,B.zero,by simp⟩


theorem add_apply (A B : X.Part) (z : X U) :
    (A+B) z ↔ Loc (fun f => ∃ x y, A x ∧ B y ∧ x+y = X.res f z) := .rfl

theorem mem_add {A B : X.Part} {x y : X U} (a : A x) (b : B y) : (A+B) (x+y) :=
  Loc.pure fun f => ⟨_,_,A.res f a,B.res f b,by simp⟩

theorem add_le_iff {A B C : X.Part} :
    A+B ≤ C ↔ ∀ ⦃U⦄ ⦃x y : X U⦄, A x → B y → C (x+y) := by
  constructor
  · exact fun h _ _ _ a b => h (mem_add a b)
  · intro h U z hz
    apply C.of_loc
    apply ((add_apply ..).mp hz).mono
    rintro V f ⟨x,y,a,b,e⟩
    rw [← e]; exact h a b

instance : Sub X.Part := ⟨fun A B => A + -B⟩

theorem mem_sub {A B : X.Part} {x y : X U} (a : A x) (b : B y) : (A-B) (x-y) := by
  rw [sub_eq_add_neg x]
  exact mem_add a (show (-B) (-y) by simpa using b)

theorem sub_apply (A B : X.Part) (z : X U) :
    (A-B) z ↔ Loc (fun f => ∃ x y, A x ∧ B y ∧ x-y = X.res f z) := by
  change (A + -B) z ↔ _
  rw [add_apply]
  simp only [neg_apply, sub_eq_add_neg]
  constructor <;> intro h <;> apply h.mono <;>
    rintro V f ⟨x,y,a,b,e⟩ <;> exact ⟨x,-y,a,by simpa using b,by simpa using e⟩


instance : InvolutiveNeg X.Part where
  neg_neg A := by ext; simp

instance : AddCommMonoid X.Part where
  nsmul := nsmulRec
  add_comm A B := by
    apply le_antisymm <;> rw [add_le_iff] <;>
      introv a b <;> rw [add_comm] <;> exact mem_add b a
  zero_add A := by
    apply le_antisymm
    · rw [add_le_iff]
      rintro U x y (a : x = 0) b
      simpa [a] using b
    · intro _ x a
      simpa using mem_add (A := (0 : X.Part)) (zero _) a
  add_zero A := by
    apply le_antisymm
    · rw [add_le_iff]; simp
    · intro _ x a
      simpa using mem_add a (B := (0 : X.Part)) (zero _)
  add_assoc A B C := by
    apply le_antisymm <;> rw [add_le_iff]
    · intro U x y hx hy
      apply of_loc
      apply ((add_apply ..).mp hx).mono
      rintro V f ⟨x₁,x₂,a,b,e⟩
      rw [X.res_add, ←e, add_assoc]
      exact mem_add a (mem_add b (C.res f hy))
    · intro U x y hx hy
      apply of_loc
      apply ((add_apply ..).mp hy).mono
      rintro V f ⟨y₁,y₂,b,c,e⟩
      rw [X.res_add, ←e, ←add_assoc]
      exact mem_add (mem_add (A.res f hx) b) c

instance : IsOrderedAddMonoid X.Part where
  add_le_add_left _ _ h _ := add_le_iff.mpr (fun _ _ _ a b => mem_add (h a) b)

def cost (B : X.Part) (x : X U) : ℝ≥0∞ :=
  Probe.cost (fun f => B (X.res f x))

end Part
end RAb

variable {P : Probe.{u}} {X : P.RAb}

def h (A B : X.Part) : ℝ≥0∞ :=
  ⨆ U, ⨆ x : X U, ⨆ _ : A x, B.cost x

def RAb.entropy (X : P.RAb) : ℝ≥0∞ := h (⊤ : X.Part) ⊥

end BSD.Probe

end OAI.NumberTheory.BirchSwinnertonDyer
