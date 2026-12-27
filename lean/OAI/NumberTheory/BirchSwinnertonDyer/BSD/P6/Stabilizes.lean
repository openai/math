module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Target
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Space
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Entire

/-!
# When coefficients operate on a quotient

Supports are sets of operators allowed as coefficients. Since all
coefficients actually used in detection data are tame, the relevant
notion of stability of a subspace (to operate on its quotient) tests
only by tame operators in a support.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
open _root_.CategoryTheory CategoryTheory P3.Vol

variable {P : Probe} [P.Saturated] {W : Ban ℝ P}

/-- Endomorphisms stabilizing a space. -/
@[expose] def preserves (V : W.Space) : Set (End W) :=
  {a | V.push a ≤ V}

/-- All tame operators belonging to A stabilize the space V. -/
@[expose] def Stabilizes (A : Set (End W)) (V : W.Space) : Prop :=
  ∀ a ∈ A, Tame a → a ∈ preserves V

namespace Stabilizes

variable {V V' : W.Space} {A B : Set (End W)}

theorem mono (h : Stabilizes A V) (h' : B ⊆ A) : Stabilizes B V :=
  fun _ ha => h _ (h' ha)

theorem bot : Stabilizes A ⊥ := by
  intro a _ _
  change Ban.Space.push a ⊥ ≤ ⊥
  simp

theorem sup (h : Stabilizes A V) (h' : Stabilizes A V') :
    Stabilizes A (V ⊔ V') := by
  intro a ha ht
  change Ban.Space.push a _ ≤ _
  rw [Ban.Space.push_sup]
  exact sup_le_sup (h _ ha ht) (h' _ ha ht)

end Stabilizes

section
variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C] [CostLinear ℝ C]
    {W' : C} {X Y : RList} {A B : Set (End W')}

theorem RM.tame_coeff (f : RM W' X Y) (i : Y) (j : X) (n : ℕ) :
    Tame (f i j n) := by
  obtain ⟨_, c, _, hc, h⟩ := f.regular
  exact ((h c hc.le le_rfl).coeff_decay (n := fun _ => n) (.const _ _) 0).tame (i, j)

theorem RM.Supported.tameMono {f : RM W' X Y}
    (h : f.Supported A) (hAB : ∀ a ∈ A, Tame a → a ∈ B) : f.Supported B :=
  fun i j n => hAB _ (h i j n) (f.tame_coeff i j n)

theorem Target.Supported.tameMono {X : Target W'}
    (h : X.Supported A) (hAB : ∀ a ∈ A, Tame a → a ∈ B) : X.Supported B where
  d := h.d.tameMono hAB
  e := h.e.tameMono hAB
  P₁ := h.P₁.tameMono hAB
  P₂ := h.P₂.tameMono hAB
  P₃ := h.P₃.tameMono hAB
  H := h.H.tameMono hAB
  K := h.K.tameMono hAB

theorem Detector.Supported.tameMono {q : Detector W'}
    (h : q.Supported A) (hAB : ∀ a ∈ A, Tame a → a ∈ B) : q.Supported B where
  T := h.T.tameMono hAB
  U := h.U.tameMono hAB
  h := h.h.tameMono hAB
  Δ := h.Δ.tameMono hAB
  α := h.α.tameMono hAB
  p := hAB _ h.p q.tame

theorem Cert.Supported.tameMono {q : Detector W'} {X : Target W'} {c : Cert q X}
    (h : c.Supported A) (hAB : ∀ a ∈ A, Tame a → a ∈ B) : c.Supported B where
  r := h.r.tameMono hAB
  H := h.H.tameMono hAB
  K := h.K.tameMono hAB
  L := h.L.tameMono hAB
  M := h.M.tameMono hAB

/-- Two supports commute elementwise. -/
@[expose] def CommuteAll (A B : Set (End W')) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, Commute a b

omit [Preadditive C] [Linear ℝ C] [CostCat C] [CostLinear ℝ C] in
theorem CommuteAll.symm (h : CommuteAll A B) : CommuteAll B A :=
  fun _ hb _ ha => (h _ ha _ hb).symm

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
