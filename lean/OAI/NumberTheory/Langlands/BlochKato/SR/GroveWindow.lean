module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Inflate
public import OAI.NumberTheory.Langlands.BlochKato.SR.Glass
import OAI.Probability.Langlands.CovarianceReindexing
import OAI.NumberTheory.Langlands.Concave.MoreauEnvelope

/-!
# Construction of precision windows, SR §§30–31

Application of matrix activation: envelope monotonicity and axis evaluation.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Probability.Langlands

open _root_.Filter
open scoped Topology

open Cal

variable {κ : Type} {E : κ → Type} {G : Grove E}
variable {a b c : Rack E}

open scoped ComplexOrder

lemma Ruler.continuous {X : Type} [MetricSpace X] {l : ℝ → X} {q}
    (h : Ruler l q) : Continuous l := by
  rw [continuous_iff_continuousAt]
  intro t
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  have e : Continuous fun s => √((s-t)^2*q) := by fun_prop
  have ee := e.tendsto t
  simpa [←h _,Real.sqrt_sq dist_nonneg] using ee

namespace Briar

def window (p : Briar G a) : Windowpane G a :=
  fun x P => p.inflate x P⁻¹

namespace Draft
variable {p : Briar G a}

/-- Positive-definite increase: extend the segment and use uniform chill. -/
lemma strict (h : p.Draft) (i x) {P Q : Cov.Point a.ι}
    (e : (Q.val - P.val).PosDef) {r} (hr : 0 < r) :
    (side (G.d a) i).M r (p.inflate x P) ≤ (side (G.d a) i).M r (p.inflate x Q) := by
  have l : Ruler (fun t => p.inflate x (Cov.line P Q t)) (dist P Q ^ 2 / G.n) := by
    intro s t; rw [h.dist_sq,dist_self,Cov.dist_line,mul_pow,sq_abs]; ring
  simpa only [Cov.line_zero,Cov.line_one] using h.base.env_mono _ i x l
    (h.chills_of x _ (fun R => Cov.eventually_le_line R e)) hr zero_le_one

lemma mono (h : p.Draft) (i x) {P Q} (e : P ≤ Q) {r} (hr : 0 < r) :
    (side (G.d a) i).M r (p.inflate x P) ≤ (side (G.d a) i).M r (p.inflate x Q) := by
  have t : Tendsto (fun t => (side (G.d a) i).M r (p.beam x Q t)) (𝓝[>] 0)
      (𝓝 ((side (G.d a) i).M r (p.inflate x Q))) :=
    ((((side (G.d a) i).continuous_M hr).comp (h.faces_beam x Q).ruler.continuous).tendsto
      0).mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto t
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [←h.scale]
  apply h.strict _ _ _ hr
  rw [←sub_add_sub_cancel (Cov.scale s Q).val Q.val P.val]
  exact Matrix.PosDef.add_posSemidef
    (by simpa using Cov.scale_posDef (P := Q) (show 0 < s from hs)) (Cov.le_iff.mp e)

lemma glass (h : p.Draft) : Glass G p.window where
  base := h.base
  metric x y P Q := (h.dist_sq ..).trans (by rw [Cov.dist_inv])
  mono i x _ hr P Q e := h.mono i x (Cov.inv_le_inv_iff.mpr (Cov.le_iff.mpr e)) hr
  limit i x _ hr P := h.base.env_le _ i x (h.faces_beam x P⁻¹).ruler (h.chills x P⁻¹) hr 0

end Draft
end Briar

lemma inv_block (j : Join a b c) (P Q) : (j.block P Q)⁻¹ = j.block P⁻¹ Q⁻¹ := by
  rw [Join.block,Join.block,←Cov.Point.reindex_inv,Cov.inv_prod]

lemma inv_ballQ {ι : Type} [Fintype ι] [DecidableEq ι] (s : ℝ) :
    (ballQ s : Cov.Point ι)⁻¹ = ballQ (-s) := by rw [ballQ,Cov.inv_diag]; rfl

variable {T : Torch G a} {U : Torch G b}

def Torch.Pair.window (h : T.Pair U) (j : Join a b c)
    (k : (duo T U j).Draft) (k' : ((duo T U j).tack (.plain c c)).Draft) :
    WindowPair T U j where
  small := (duo T U j).window
  large := ((duo T U j).tack (.plain c c)).window
  glass := k'.glass
  small_axis x s t := by
    rw [Briar.window,inv_block,inv_ballQ,inv_ballQ,h.inflate j k]
  prod x P Q := by
    rw [Briar.window,Cov.inv_prod,←Join.plain_block,k.block _ k']; rfl

def Briar.Draft.strip (k : T.patch.Draft) (j : Join a b c)
    (k' : (T.patch.tack j).Draft) :
    StripPane T j where
  window := (T.patch.tack j).window
  glass := k'.glass
  axis x s t := by
    rw [Briar.window,inv_block,inv_ballQ,inv_ballQ,k.block _ k',k.ball]; rfl

end OAI.NumberTheory.Langlands.BlochKato.SR
