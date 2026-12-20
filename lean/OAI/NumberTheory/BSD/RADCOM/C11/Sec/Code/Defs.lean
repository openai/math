module
public import Mathlib.Algebra.Algebra.Pi
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Cols
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length
public import OAI.NumberTheory.BSD.RADCOM.Cat.HomExtra

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet
open scoped Sheet.Ob.Hom

variable {C : Sheet}

structure SectCode (V : C.Ob) (T : Type) where
  obj : C.Ob
  ev : T → C.Arr
  on_ev (t) : ev t :ₒ obj ⟶ V

namespace SectCode
variable {T : Type} {V : C.Ob} (s : SectCode V T)

@[simp] theorem src_ev (t) : (s.ev t).src = s.obj := (s.on_ev t).src
@[simp] theorem tgt_ev (t) : (s.ev t).tgt = V := (s.on_ev t).tgt

def eval (t : T) : s.obj.Hom V := ⟨s.ev t, s.on_ev t⟩
@[simp] theorem arr_eval (t) : (s.eval t).arr = s.ev t := rfl

variable {ι : Type*}

def evs [Finite ι] (e : ι → T) : C.Arr :=
  (V.colsStack ι).lift s.obj fun i ↦ s.ev (e i)

theorem on_evs [Finite ι] (e : ι → T) : s.evs e :ₒ s.obj ⟶ V.cols ι := ⟨rfl, rfl⟩

/-- Eval at points of S separates sections. -/
def Detects (S : Set T) : Prop := ∀ ⦃x⦄, x ∈ s.obj.full → (∀ t ∈ S, s.ev t x = 0) → x = 0

def tests (e : ι → T) (U : ι → C.Cut) : C.Cut :=
  sInf (insert s.obj.full (Set.range fun i ↦ (s.ev (e i)).comap (U i)))

def via (S : Set T) (Y : C.Cut) : C.Cut := s.tests (Subtype.val (p := (· ∈ S))) (fun _ ↦ Y)

def through (Y : C.Cut) : C.Cut := s.via Set.univ Y

instance : Nonempty (SectCode V T) :=
  ⟨⟨V, fun _ ↦ V.id, fun _ ↦ ⟨rfl, rfl⟩⟩⟩

section Scalar

variable {K W : Type} [Field K] [C.Linear K]
  (B : (W → K) →ₐ[K] V.End)
  (ρ : T → V.End)
  (D : W → Submodule K (T → K))

/-- Scalar detection at S. -/
def Separates (D : W → Submodule K (T → K)) (S : Set T) : Prop :=
  ∀ w u, u ∈ D w → (∀ t ∈ S, u t = 0) → u = 0

/-- f is a generator of type u. -/
def Gen (u : W → T → K) (f : V.Hom s.obj) : Prop :=
  ∀ t, s.eval t ⊚ₜ f = ρ t * B (fun w ↦ u w t)

/-- s realizes the scalar codes via B, followed by ρ on evaluations.
Assumes detection, all generators exist, and they span split-surjectively. -/
structure IsModel : Prop where
  unit (t) : IsUnit (ρ t)
  detects : s.Detects Set.univ
  generate (u) (hu : ∀ w, u w ∈ D w) : ∃ f, s.Gen B ρ u f
  span : ∃ (J : Type) (_ : Fintype J) (u : J → W → T → K)
    (g : J → V.Hom s.obj) (a : J → s.obj.Hom V),
    (∀ j w, u j w ∈ D w) ∧ (∀ j, s.Gen B ρ (u j) (g j)) ∧
    (∑ j, (g j ⊚ₜ a j)) = 1

/-- Realize scalar codes if possible. Use when finite scalar detection. -/
@[no_expose] def model : SectCode V T := by
  classical
  exact if h : ∃ s : SectCode V T, s.IsModel B ρ D then h.choose
    else Classical.ofNonempty

theorem isModel_of_exists (h : ∃ s : SectCode V T, s.IsModel B ρ D) :
    (model B ρ D).IsModel B ρ D := by
  unfold model
  rw [dite_eq_left h]
  exact h.choose_spec

variable {s B ρ D}
theorem IsModel.generate_arr (h : s.IsModel B ρ D)
    (u : W → T → K) (hu : ∀ w, u w ∈ D w) :
    ∃ f, (f :ₒ V ⟶ s.obj) ∧ ∀ t, s.ev t ⊚ f = (ρ t * B (fun w ↦ u w t)).arr := by
  obtain ⟨f, hf⟩ := h.generate u hu
  exact ⟨_, f.on, fun t ↦ congrArg Ob.Hom.arr (hf t)⟩

end Scalar
end SectCode
end OAI.NumberTheory.BSD.RADCOM.C11
