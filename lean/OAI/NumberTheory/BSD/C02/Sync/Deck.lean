module
public import OAI.NumberTheory.BSD.C02.Sync.Sky
public import OAI.NumberTheory.BSD.C02.Sync.Mesh

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Sync
open HeckeWeil.AR HeckeWeil.G Filter
open scoped Topology

variable {F : Frame} [Copies F]

/-- Test syntax (as for the generators of `HeckeWeil.G.Bare.Testable`). -/
inductive Test : F → Type 1
  | anchor (A) (t : ℝ) : Test A
  | act {A B} (g : A ⟶ᵍ B) (x : Test A) : Test B
  | ten {A B} (x : Test A) (y : Test B) : Test (A ▣ B)
  | stack {A} (I : Slots) (x : I → Test A) : Test (F.copy I ▣ A)
  | mix {A} (I : Slots) (g : I.GLQ) (x : Test (F.copy I ▣ A)) : Test (F.copy I ▣ A)

/-- Evaluate a test. -/
@[simp] def Test.eval (W : Web F) [Lat W] [Blocks W] : ∀ {A}, Test A → W A
  | _, .anchor _ t => HeckeWeil.AR.anchor t
  | _, .act g x => g ▷ᵍ x.eval W
  | _, .ten x y => x.eval W ⊗ᵍ y.eval W
  | _, .stack I x => HeckeWeil.G.stack I fun i => (x i).eval W
  | _, .mix I g x => HeckeWeil.G.mix I g (x.eval W)

variable {P : Type} {ν : P → ℝ} {M : Mesh ν}

/-- Web families indexed by the mesh, with putative ray prices. -/
structure Persona (M : Mesh ν) (F : Frame) [Copies F] where
  W : M.Ω → Web F
  [lat : ∀ ω, Lat (W ω)]
  [blocks : ∀ ω, Blocks (W ω)]
  [trivialCenter : ∀ ω, TrivialCenter (W ω)]
  Quote : ∀ {A}, (∀ ω, (W ω).sky A) → ℝ → Prop

attribute [instance] Persona.lat Persona.blocks Persona.trivialCenter

namespace Persona

variable (D : Persona M F)

/-- A family of directions. -/
abbrev Family (A : F) := ∀ ω, (D.W ω).sky A

/-- The family specified by a test. -/
abbrev ray {A} (m : Test A) : D.Family A := fun ω => m.eval (D.W ω).sky

structure Valid [Fintype P] : Prop where
  test {A} (m : Test A) : D.Quote (D.ray m) 0
  ten {A B} {x : D.Family A} {y : D.Family B} {a b} (hx : D.Quote x a) (hy : D.Quote y b) :
    D.Quote (fun ω => x ω ⊗ᵍ y ω) (a + b)
  dilation {A} {x : D.Family A} {a} (hx : D.Quote x a) {t : ℝ} (ht : 0 < t) :
    D.Quote (fun ω => dil t (x ω)) (t * a)
  nonneg {A} {x : D.Family A} {a} (hx : D.Quote x a) : 0 ≤ a
  len_eq {A} {x : D.Family A} {a} (hx : D.Quote x a) (ω ω') :
    len (x ω 1) = len (x ω' 1)
  approx {A} {x : D.Family A} {a} (hx : D.Quote x a) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ ω, ∃ z : D.W ω A, anchor (-K) ≤ z ∧ z ≤ anchor K ∧ dist (x ω 1) z ≤ ε
  compare {A} {x : D.Family A} {a} (hx : D.Quote x a) (m : Test A) :
    M.Compare (fun ω => -rayPair (x ω) (D.ray m ω 1)) a

end Persona

namespace Test

/-- Test with scaled parameters. -/
@[simp] def scale (t : ℝ) : ∀ {A : F}, Test A → Test A
  | _, .anchor A s => .anchor A (t * s)
  | _, .act g x => .act g (x.scale t)
  | _, .ten x y => .ten (x.scale t) (y.scale t)
  | _, .stack I x => .stack I fun i => (x i).scale t
  | _, .mix I g x => .mix I g (x.scale t)

variable {A : F}

@[simp] lemma scale_one (m : Test A) : m.scale 1 = m := by
  induction m <;> simp [*]

variable (W : Web F) [Lat W] [Blocks W]

lemma sky_apply (m : Test A) {t : ℝ} (ht : 0 ≤ t) :
    (m.eval W.sky) t = (m.scale t).eval W := by
  induction m <;> simp [*, Sky.anchor_apply]

lemma sky_apply_one (m : Test A) :
    (m.eval W.sky) 1 = m.eval W := by
  rw [sky_apply W m zero_le_one, scale_one]

end Test

end OAI.NumberTheory.BSD.C02.Sync
