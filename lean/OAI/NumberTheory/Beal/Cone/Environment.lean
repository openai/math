module
public import OAI.NumberTheory.Beal.Cone.Sector

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone

/-- An explicit product presentation for an environment. -/
structure Rows (X : Type) where
  ι : Type
  [fintype : Fintype ι]
  α : ι → Type
  tag : ι → Sector
  equiv : X ≃ ∀ i, α i

attribute [instance] Rows.fintype

variable {X Y Z W κ : Type} {I J : Sector}

def Rows.rel (R : Rows X) (I : Sector) (x x' : X) : Prop :=
  ∀ i, R.tag i ≤ I → R.equiv x i = R.equiv x' i

/-- Independent variables tagged with sectors. `X` is the type of assignments. -/
structure Env (X : Type) where
  /-- `rel I x x'` if `x` and `x'` agree on all variables tagged by subsectors of `I`. -/
  rel : Sector → X → X → Prop
  valid : ∃ R : Rows X, R.rel = rel

@[ext] theorem Env.ext {A B : Env X} (h : ∀ I x x', A.rel I x x' ↔ B.rel I x x') : A = B := by
  have h : A.rel = B.rel := funext fun I => funext fun x => funext fun x' => propext (h I x x')
  cases A; cases B; congr

namespace Rows
variable (R : Rows X)

def env : Env X := ⟨R.rel, R, rfl⟩

instance [Nonempty X] (i : R.ι) : Nonempty (R.α i) := ⟨R.equiv (Classical.arbitrary _) i⟩

instance [Finite X] [Nonempty X] (i : R.ι) : Finite (R.α i) :=
  .of_surjective _ ((Function.surjective_eval i).comp R.equiv.surjective)

def atom (I : Sector) (X : Type) : Rows X where
  ι := Unit
  α _ := X
  tag _ := I
  equiv := (Equiv.funUnique Unit X).symm

theorem atom_rel {x x' : X} :
    (atom I X).rel J x x' ↔ (I ≤ J → x = x') :=
  ⟨fun h => h (), fun h _ => h⟩

def prod (S : Rows Y) : Rows (X × Y) where
  ι := R.ι ⊕ S.ι
  α := Sum.elim R.α S.α
  tag := Sum.elim R.tag S.tag
  equiv := (R.equiv.prodCongr S.equiv).trans
    (Equiv.sumPiEquivProdPi (Sum.elim R.α S.α)).symm

theorem prod_rel (S : Rows Y) {x x' : X × Y} :
    (R.prod S).rel I x x' ↔ R.rel I x.1 x'.1 ∧ S.rel I x.2 x'.2 := by
  refine ⟨fun h => ⟨fun i => h (.inl i), fun j => h (.inr j)⟩, fun h i => ?_⟩
  cases i with
  | inl i => exact h.1 i
  | inr j => exact h.2 j

def pi [Fintype κ] {X : κ → Type} (R : ∀ i, Rows (X i)) : Rows (∀ i, X i) where
  ι := Σ i, (R i).ι
  α p := (R p.1).α p.2
  tag p := (R p.1).tag p.2
  equiv := (Equiv.piCongrRight fun i => (R i).equiv).trans
    (Equiv.piCurry fun i => (R i).α).symm

theorem pi_rel [Fintype κ] {X : κ → Type} (R : ∀ i, Rows (X i)) {x x' : ∀ i, X i} :
    (pi R).rel I x x' ↔ ∀ i, (R i).rel I (x i) (x' i) :=
  ⟨fun h i j => h ⟨i,j⟩, fun h p => h p.1 p.2⟩

end Rows

namespace Env

theorem rows_exists (A : Env X) : ∃ R : Rows X, R.env = A := by
  obtain ⟨R,hR⟩ := A.valid
  exact ⟨R, ext fun I x x' => by rw [← hR]; rfl⟩

def rows (A : Env X) : Rows X := A.rows_exists.choose

@[simp] theorem rows_env (A : Env X) : A.rows.env = A := A.rows_exists.choose_spec

def atom (I : Sector) (X : Type) : Env X where
  rel J x x' := I ≤ J → x = x'
  valid := ⟨Rows.atom I X, funext fun _ => funext fun _ => funext fun _ =>
    propext Rows.atom_rel⟩

instance : Inhabited (Env X) := ⟨atom default X⟩

@[simp] theorem atom_rel {x x' : X} :
    (atom I X).rel J x x' ↔ (I ≤ J → x = x') := Iff.rfl

def prod (A : Env X) (B : Env Y) : Env (X × Y) where
  rel I x x' := A.rel I x.1 x'.1 ∧ B.rel I x.2 x'.2
  valid := by
    obtain ⟨R,rfl⟩ := A.rows_exists
    obtain ⟨S,rfl⟩ := B.rows_exists
    exact ⟨R.prod S, funext fun _ => funext fun _ => funext fun _ => propext (R.prod_rel S)⟩

@[simp] theorem prod_rel {A : Env X} {B : Env Y} {x x' : X × Y} :
    (A.prod B).rel I x x' ↔ A.rel I x.1 x'.1 ∧ B.rel I x.2 x'.2 := Iff.rfl

def pi [Finite κ] {X : κ → Type} (A : ∀ i, Env (X i)) : Env (∀ i, X i) where
  rel I x x' := ∀ i, (A i).rel I (x i) (x' i)
  valid := by
    let := Fintype.ofFinite κ
    choose R hR using fun i => (A i).valid
    refine ⟨Rows.pi R, ?_⟩
    funext I x x'
    simp only [Rows.pi_rel, hR]

@[simp] theorem pi_rel [Finite κ] {X : κ → Type} {A : ∀ i, Env (X i)} {x x' : ∀ i, X i} :
    (pi A).rel I x x' ↔ ∀ i, (A i).rel I (x i) (x' i) := Iff.rfl

/-- `f` only depends on variables tagged within `I`. -/
def Typed (A : Env X) (I : Sector) (f : X → Y) : Prop :=
  ∀ ⦃x x'⦄, A.rel I x x' → f x = f x'

/-- Type-preserving map. -/
def Local (A : Env X) (B : Env Y) (f : X → Y) : Prop :=
  ∀ ⦃I x x'⦄, A.rel I x x' → B.rel I (f x) (f x')

def IsIso (A : Env X) (B : Env Y) (f : X ≃ Y) : Prop :=
  ∀ I x x', A.rel I x x' ↔ B.rel I (f x) (f x')

theorem rel_equivalence (A : Env X) (I : Sector) : Equivalence (A.rel I) := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  exact ⟨fun _ _ _ => rfl, fun h i hi => (h i hi).symm,
    fun h k i hi => (h i hi).trans (k i hi)⟩

variable {A : Env X} {B : Env Y} {C : Env Z}
variable {f : X → Y} {g : Y → Z} {x x' : X}

@[simp] theorem rel_refl : A.rel I x x := (A.rel_equivalence I).refl x

theorem rel_anti (hle : I ≤ J) (h : A.rel J x x') : A.rel I x x' := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  exact fun i hi => h i (hi.trans hle)

theorem typed_exists (A : Env X) : ∃ I, A.Typed I id := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  obtain ⟨I,hI⟩ := Finite.exists_le R.tag
  exact ⟨I, fun _ _ h => R.equiv.injective (funext fun i => h i (hI i))⟩

theorem Typed.mono (hf : A.Typed I f) (hle : I ≤ J) : A.Typed J f :=
  fun _ _ h => hf (rel_anti hle h)

theorem Typed.post (hf : A.Typed I f) (g : Y → Z) : A.Typed I (g ∘ f) :=
  fun _ _ h => congrArg g (hf h)

theorem Typed.comp (hg : B.Typed I g) (hf : A.Local B f) : A.Typed I (g ∘ f) :=
  fun _ _ h => hg (hf h)

theorem Local.comp (hg : B.Local C g) (hf : A.Local B f) : A.Local C (g ∘ f) :=
  fun _ _ _ h => hg (hf h)

@[simp] theorem local_atom : A.Local (atom I Y) f ↔ A.Typed I f :=
  ⟨fun h _ _ k => h k le_rfl, fun h _ _ _ k hle => h.mono hle k⟩

@[simp] theorem typed_atom : (atom I X).Typed I f := fun _ _ h => congrArg f (h le_rfl)

@[simp] theorem local_id : A.Local A id := fun _ _ _ h => h

@[simp] theorem local_fst : (A.prod B).Local A Prod.fst := fun _ _ _ h => h.1
@[simp] theorem local_snd : (A.prod B).Local B Prod.snd := fun _ _ _ h => h.2

theorem local_prod {k : X → Y × Z} :
    A.Local (B.prod C) k ↔ A.Local B (Prod.fst ∘ k) ∧ A.Local C (Prod.snd ∘ k) :=
  ⟨fun h => ⟨local_fst.comp h, local_snd.comp h⟩, fun h _ _ _ r => ⟨h.1 r, h.2 r⟩⟩

variable {e : X ≃ Y} {d : Y ≃ Z}

theorem IsIso.local (he : A.IsIso B e) : A.Local B e := fun _ _ _ => (he ..).mp

theorem IsIso.symm (he : A.IsIso B e) : B.IsIso A e.symm := by
  intro I y y'
  rw [he I]
  simp

theorem IsIso.trans (he : A.IsIso B e) (hd : B.IsIso C d) : A.IsIso C (e.trans d) :=
  fun _ _ _ => (he ..).trans (hd ..)

theorem isIso_iff : A.IsIso B e ↔ A.Local B e ∧ B.Local A e.symm := by
  refine ⟨fun h => ⟨h.local, h.symm.local⟩, fun h I x x' => ⟨fun k => h.1 k, fun k => ?_⟩⟩
  simpa using h.2 k

end Env

namespace Rows

@[simp] theorem env_atom : (atom I X).env = Env.atom I X :=
  Env.ext fun _ _ _ => atom_rel

@[simp] theorem env_prod (R : Rows X) (S : Rows Y) :
    (R.prod S).env = R.env.prod S.env :=
  Env.ext fun _ _ _ => R.prod_rel S

@[simp] theorem env_pi [Fintype κ] {X : κ → Type} (R : ∀ i, Rows (X i)) :
    (pi R).env = Env.pi (fun i => (R i).env) :=
  Env.ext fun _ _ _ => pi_rel _

end Rows
end OAI.NumberTheory.Beal.Cone
