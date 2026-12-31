module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Garden.Plots
import OAI.NumberTheory.Langlands.ED.PencilBasic

/-! # Copying input diagrams outside real widths, to have total landing -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Garden

open ArithmeticIntersections Arith ED
open scoped Ac


open scoped Classical
open Division (Arrow)

variable {d : Type}

def clip (W : Width d) : Width d := if W ∈ realWidths then W else 0

lemma clip_eq {W : Width d} (h : W ∈ realWidths) : clip W = W := ite_eq_left h

lemma clip_real (W : Width d) : clip W ∈ realWidths := by
  unfold clip; split <;> [assumption; exact real_zero]

variable [Division] [Fintype d]

def clipMap {W V : Width d} (f : Arrow W V) : Arrow (clip W) (clip V) :=
  if h : clip W = W ∧ clip V = V then
    Division.castArrow h.1.symm h.2.symm f
  else 0

def copy {C : Ac} (A : Diagram d C) : Diagram d C where
  obj W := A (clip W)
  map f := A.map (clipMap f)

lemma copy_iso {C : Ac} (A : Diagram d C) : (copy A).IsoOn A realWidths := by
  let u (W) : Mor (A (clip W)) (A W) :=
    if h : clip W = W then (IsoA.ofEq (congrArg A h)).hom else 0
  refine Diagram.Natural.isoOn (u := u) ?_ ?_
  · intro W V h k f
    change A.map (clipMap f) ≫ₐ u V = u W ≫ₐ _
    dsimp only [clipMap,u]
    rw [dite_eq_left ⟨clip_eq h,clip_eq k⟩, dite_eq_left (clip_eq k),dite_eq_left (clip_eq h)]
    generalize_proofs h₁ h₂ h₃ h₄
    revert h₁ h₂ h₃ h₄
    rw [clip_eq h,clip_eq k]
    intro _ _ _ _
    change A.map f ≫ₐ aid _ = aid _ ≫ₐ _
    simp
  · intro W h
    dsimp only [u]
    rw [dite_eq_left (clip_eq h)]
    exact (IsoA.ofEq _).hom_isIso

def clippings {R : Arith} (A : RelDiagram d R) : RelDiagram d R where
  obj W := A (clip W)
  rel f := A.rel (clipMap f)

variable {I : Type} {U : UFrame I} {S : Arith}

lemma LandsOn.copy {R : I → Arith} {p : Passage U R S} {Y : ∀ i, RelDiagram d (R i)}
    {A : Diagram d S.B} (h : LandsOn p realWidths Y A) :
    Lands p (fun i => clippings (Y i)) (copy A) := by
  obtain ⟨b,h⟩ := h
  exact ⟨fun W => b _ (clip_real W),fun f => h _ _ (clipMap f)⟩

variable {G : Type} [Group G] [TopologicalSpace G]
variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R}
variable {m : PrimeMotion P G}
variable {X : Raise I m false d}
variable {p : Passage U (fun _ => R) S} {s' : Scalar S}

def clipped (X : Raise I m false d) : Raise I m false d where
  X i := clippings (X.X i)
  v := X.v
  c := X.c
  r := X.r ∘ clip

variable {z : I → TimeGroup G} {t : TimeGroup G} {A : Diagram d S.B}

lemma Blooms.clip_lands (h : Blooms X p s' z t A) :
    Lands p ((clipped X).moved z) (copy A) := h.lands.copy

lemma Blooms.clip_firm (h : Blooms X p s' z t A) (W) :
    Bundle.Firm (R := S) (copy A W) (t.scale * (clipped X).r W) := h.firm (clip_real W)

end OAI.NumberTheory.Langlands.FundamentalCurve.Garden
