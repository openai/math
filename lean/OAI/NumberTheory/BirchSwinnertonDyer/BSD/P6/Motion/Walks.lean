module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Place
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.EdgeKit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.JetMatrix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Additive


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion
open CategoryTheory P3.Vol Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C]
variable {W : C} {I D : Type}

namespace Base
variable (A : Base W I)

abbrev wire (D : Type) : A.FCat D :=
  A.staticObj D (ScaledMSize.const 1)

/-- Observation of first coordinate. -/
def obs {m} (hm : (A.arch D).Size (1+m)) :
    (⟨1+m, hm⟩ : A.FCat D) ⟶ A.wire D :=
  ⟨_, (A.arch D).ctrl.good_select (A.wire D).size hm (fun _ => Sum.inl)⟩

end Base

abbrev EdgeKit.wire (G : EdgeKit W D) (A : Base W I) :
    (G.raw A).Hom (A.wire D) (A.wire D) :=
  G.mask A (ScaledMSize.const 1)

def Tracks (G : EdgeKit W D) (A : Base W I)
    {m : I × D → Log.Shape} (F : MF (fun _ => End W) (1+m) (1+m)) : Prop :=
  ∃ h : (A.arch D).Good F,
    let X : A.FCat D := ⟨1+m,h.row⟩
    ∃ u v : (G.raw A).Hom X X,
      (G.raw A).Equivar ⟨F,h⟩ u v ∧
      (G.raw A).Equivar (A.obs h.row) u (G.mask A (ScaledMSize.const 1))

/-- Depth cutoff in the test. -/
abbrev testDepth (N : ℕ) : ℕ := N * N.sqrt

abbrev testBase (W : C) : Base W ℕ where
  u N := ell N
  prec N := N
  strict := false

abbrev sample (t : ℝ) (x : ℕ × Cab t) : Place × ℕ :=
  (x.2.val,testDepth x.1)

variable {m : Place × ℕ → Log.Shape}

abbrev testSize (m : Place × ℕ → Log.Shape) (t : ℝ) (k : ℕ) (x : ℕ × Cab t) : Log.Shape :=
  1 + m (sample t x) * .of (JetIx (k*x.1+1))

variable (T : MF (fun _ => End (Formal.of W)) m m)
variable (h : MF (fun _ => End (Formal.of W)) m 1) (p : Place → End W)

def testMatrix (t : ℝ) (c r : ℂ) (k : ℕ) :
    MF (fun _ => End W) (testSize m t k) (testSize m t k) :=
  fun x => residual (p x.2.val) (T (sample t x)) (h (sample t x)) c r (k*x.1+1)

/-- Final transport test for finite models. -/
def Walks {t : ℝ} (G : EdgeKit W (Cab t))
    (T : MF (fun _ => End (Formal.of W)) m m)
    (h : MF (fun _ => End (Formal.of W)) m 1) (p : Place → End W) : Prop :=
  ∀ c r k, Tracks G (testBase W) (testMatrix T h p t c r k)

theorem Tracks.change {G : EdgeKit W D} {A : Base W I}
    {m : I × D → Log.Shape} {F : MF (fun _ => End W) (1+m) (1+m)}
    (h : Tracks G A F) {J : Type} {B : Base W J} {g : J → I} (r : A.Change g B) :
    Tracks G B (m := fun p => m (row g p)) (F.pull (row g)) := by
  obtain ⟨h,u,v,h₁,h₂⟩ := h
  have h₂' := (G.pullRaw r).square h₂
  rw [G.pullMask] at h₂'
  exact ⟨(r.reindex D).good h, _, _, (G.pullRaw r).square h₁, h₂'⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion
