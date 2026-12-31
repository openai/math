module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Deforms
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Stream

/-! Explicit ordinary representative of the scalar-leg deformation. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Flow

open Arith Cyc

variable {B : Base} {s : Spindle B.R} (d : Flow B s)

def soloEmbedding (p : Nat.Primes) : (⊥ : GField) →+* Cp p :=
  (algebraMap ℚ (Cp p)).comp LField.botEquiv.toRingHom

/-- Stream retained by disk deformation. -/
def solo (w : ℝ) (p : Nat.Primes) (m : SoloLeg) : Stream p (B.prime p) (s.X w) :=
  d.stream w p (soloEmbedding p) (m.req p)

/-- Ordinary representative behind all evaluations of a disk deformation. -/
def soloY (w : ℝ) (p : Nat.Primes) (m : SoloLeg) (z : K p) (t : ℝ) : (B.prime p).Lat (s.X w) :=
  (d.solo w p m).Y ((p.val : AinfC p) - Cyc.B z) t

variable [LMS.RevalueAPI.{0}]

/-- Disk deformations realized evaluating the same ordinary family (soloY). -/
def Unified (M : Marking B) : Prop :=
  ∀ (w : ℝ) (p : Nat.Primes) (e : (B.prime p).Eval) (m : SoloLeg),
    m.Fits p w → ∃ D : Deformation s M w p e m, D.Y = d.soloY w p m

lemma Unified.deforms {M : Marking B} {d : Flow B s} (h : d.Unified M) : Deforms s M := by
  intro w p e m hf
  obtain ⟨D,-⟩ := h w p e m hf
  exact ⟨D⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Flow
