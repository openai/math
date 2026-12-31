module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FrameSum
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutMobile

/-!
# Permutation action on frames
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

variable {R : Type} [CommRing R] [LinearOrder R]
variable {S : MobilePP R} {κ : Type}

namespace FrameSum

instance : MulAction Sym (FrameSum S κ) where
  smul g F := ⟨g • F.inc, g • F.proj⟩
  one_smul _ := FrameSum.ext (one_smul Sym _) (one_smul Sym _)
  mul_smul g h _ := FrameSum.ext (mul_smul g h _) (mul_smul g h _)

variable (g : Sym) (F : FrameSum S κ) (i : κ)

lemma smul_inc : g • F.inc i = (g • F).inc i := rfl

lemma smul_proj : g • F.proj i = (g • F).proj i := rfl

lemma supports_iff {s} : Supports s F ↔
    (∀ i, Supports s (F.inc i)) ∧ ∀ i, Supports s (F.proj i) := by
  constructor
  · exact fun h => ⟨fun i g hg => by rw [smul_inc, h g hg],
      fun i g hg => by rw [smul_proj, h g hg]⟩
  · exact fun h g hg => FrameSum.ext (funext fun i => h.1 i g hg) (funext fun i => h.2 i g hg)

end FrameSum

variable {F : FrameSum S κ} {s : Set Wire}

lemma Supports.frameInc (h : Supports s F) (i : κ) : Supports s (F.inc i) :=
  (F.supports_iff.mp h).1 i

lemma Supports.frameProj (h : Supports s F) (i : κ) : Supports s (F.proj i) :=
  (F.supports_iff.mp h).2 i

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
