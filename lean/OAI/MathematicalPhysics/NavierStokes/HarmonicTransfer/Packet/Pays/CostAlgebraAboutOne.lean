module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MemoryEstimates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Cubic

/-!
# Cost algebra about one
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public section

namespace HarmonicTransfer

open Analysis.AsymptoticField
open scoped FastPack

variable [Scale]

namespace Packet.Pays

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {b : Tile X} {k : Key X} {f g : Packet b} {A : ℝ}

theorem inverse (hf : Pays k f 1) (h : ‖f - 1‖ < 1) : Pays k (Ring.inverse f) 1 := by
  refine inverse_induction (P := fun x => Pays k x 1) h hf (isClosed ..) (one hf.mem) ?_ ?_
  · intro a b ha hb; simpa using ha.sub hb
  · intro a b ha hb; simpa using ha.mul hb

theorem inverse_sub (hd : Pays k (f - g) A) (hf : Pays k f 1) (hg : Pays k g 1)
    (h : ‖f - 1‖ < 1) (h' : ‖g - 1‖ < 1) :
    Pays k (Ring.inverse f - Ring.inverse g) A := by
  rw [Ring.inverse_sub_inverse (iff_of_true (near_unit h) (near_unit h'))]
  simpa using ((hf.inverse h).mul hd.neg).mul (hg.inverse h')

theorem inverse_sub_one (hd : Pays k (f - 1) A) (h : ‖f - 1‖ < 1) (hA : A ≤ 1) :
    Pays k (Ring.inverse f - 1) A := by
  have hf : Pays k f 1 := by simpa using (hd.mono hA).add_same (one hd.mem)
  simpa using hd.inverse_sub hf (one hd.mem) h (by simp)

theorem half (hx : k.x ∈ b.dom) : Pays k (Cub.half : Packet b) 1 := by
  simpa [Cub.half] using algebraMap_complex hx (2⁻¹ : 𝓒)

theorem sqrt_sub_one (hd : Pays k (f - 1) A) (h : ‖f - 1‖ < 1) (hA : A ≤ 1) :
    Pays k (Cub.sqrt f - 1) A := by
  refine Cub.sqrt_induction (P := fun x => Pays k x A) h (isClosed ..)
    ((zero hd.mem).mono hd.nonneg) fun _ hy => ?_
  simpa using (half hd.mem).mul (hd.sub ((hy.mono hA).mul hy))

end Packet.Pays
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
