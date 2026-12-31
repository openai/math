module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PropagatingRegionalPairEstimates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LowRatesAndSpan
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ExteriorPotential.WSharp
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ReleaseEquationsAndTrialScenes
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Packets


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section

namespace HarmonicTransfer.ExteriorPotential

open Analysis.AsymptoticField Packet
open scoped FastPack

/-!
## Vacuum estimates for release

Elementary consequences of the general estimates. In particular, working
with a unit flux box and allowing through-fields, we can apply Schwarz
directly to the total pressure map in all inputs.
-/

section

variable [Scale]

variable {u : Width} {y f p w : Skt}

lemma half_base : Base (half : Skt) := by
  rw [half_real]
  exact Base.one.smul _

lemma half_pale : Pale u (half : Skt) 1 :=
  half_base.pale norm_half.le

lemma graph_pale (hy : Pale u (y - half) (Real.exp (-0.30))) :
    Pale u y 1 := by
  simpa only [sub_add_cancel] using
    (hy.add half_pale).mono (l := 1) (by tfast)

variable [Vacuum] [WSharpAPI]

lemma all_pale [API] {M : ℝ} (hm : 1 ≤ M)
    (hy : Pale u (y - half) (Real.exp (-0.30))) (hf : Pale u f M) :
    Outputs fun g => Pale u (g y f) (Real.exp 10 * M^2) := by
  have b := all_wcost weightOK hm hy.bound hf.bound
  have m := all_macro hy.norm (graph_pale hy).macro hf.macro
  have r := all_real hy.norm (graph_pale hy).real hf.real
  exact Outputs.core.imp fun _ pick => ⟨pick b, pick m, pick r⟩

lemma all_pale_one [API] (hy : Pale u (y - half) (Real.exp (-0.30)))
    (hf : Pale u f 1) : Outputs fun g => Pale u (g y f) (Real.exp 10) := by
  simpa only [one_pow, mul_one] using all_pale le_rfl hy hf

lemma inc_pale [LowQual] {M : ℝ} (hy : Pale u (y - half) (Real.exp (-0.30)))
    (hp : Pale u p M) (hw : Pale u w M) :
    IncOutputs fun g => Pale u (g y p w) (Real.exp 10 * M) := by
  have b := inc_wcost weightOK hy.bound hp.bound hw.bound
  have m := inc_macro hy.norm (graph_pale hy).macro hp.macro hw.macro
  have r := inc_real hy.norm (graph_pale hy).real hp.real hw.real
  exact IncOutputs.core.imp fun _ pick => ⟨pick b, pick m, pick r⟩

omit [Vacuum] [WSharpAPI] in
private lemma d_pale {g : Skt} (hg : Pale u g (Real.exp 10)) :
    Pale u (dt g + (U : 𝓒) • dz g) (Real.exp 11) := by
  rw [algebraMap_smul]
  exact (hg.dt.add (hg.dz.smul U)).mono (by tfast)

variable [API] [LowQual]
  (hy : Pale u (y - half) (Real.exp (-0.30)))
  (hf : Pale u f 1) (hp : Pale u p 1) (hw : Pale u w 1)

include hy hf hp hw

lemma fullPot_pale (e) : Pale u (fullPot e y f p w) (Real.exp 10) :=
  (((all_pale_one hy hf).pot e).add (inc_pale hy hp hw).incPot).mono (by tfast)

lemma fullVel_pale (e d) : Pale u (fullVel e y f p w d) (Real.exp 10) :=
  (((all_pale_one hy hf).vel e d).add ((inc_pale hy hp hw).incVel d)).mono (by tfast)

lemma fullBern_pale (e) : Pale u (fullBern e y f p w) (Real.exp 21) := by
  have v := fullVel_pale hy hf hp hw e
  have d := d_pale ((graph_pale hy).mono (by tfast))
  exact ((((v _).mul d).sub (half_pale.mul ((v _).pow 2))).sub
    ((graph_pale hy).mul (((v _).pow 2).add ((v _).pow 2)))).mono (by tfast)

lemma fullPressure_pale (e) : Pale u (fullPressure e y f p w) (Real.exp 21) :=
  ((d_pale (fullPot_pale hy hf hp hw e)).neg.add
    (fullBern_pale hy hf hp hw e).red).mono (by tfast)

end

/-!
## Paired vacuum bounds in the unit flux box

Applying the lifting rule to the vacuum, including the mixed-difference
bound for restoring geometry.
-/

variable [Scale]

set_option backward.isDefEq.respectTransparency false in
/-- Coordinates of the input tuple (area deviation, self flux, incident data). -/
private inductive Index
  | y | f | p | w
deriving Fintype

private def k : Index → ℝ
  | .y => Real.exp (-0.30)
  | _ => 1

private def out (g : Skt → Skt → Skt → Skt → Skt) (x : Index → Skt) :=
  g (x .y + half) (x .f) (x .p) (x .w)

private def args (y f p w : Skt) : Index → Skt
  | .y => y - half
  | .f => f
  | .p => p
  | .w => w

private lemma eval (g) (y f p w) : out g (args y f p w) = g y f p w :=
  congrArg (fun y => g y f p w) (sub_add_cancel ..)

private lemma valid {u} {x : Index → Skt} (hx : ∀ i, Pale u (x i) (k i)) :
    Pale u (x .y + half - half) (Real.exp (-0.30)) := by
  rw [add_sub_cancel_right]
  exact hx .y

variable [Vacuum] [WSharpAPI] [API]

private lemma self_carries :
    Outputs fun g => Packet.Carries k (out (fun y f _ _ => g y f)) (Real.exp 10) := by
  refine Outputs.core.imp fun _ pick => ⟨fun _ _ hx => ?_, fun _ _ dx ok => ?_⟩
  · exact pick (all_pale_one (valid hx) (hx .f))
  · exact pick (all_disc ((dx.apply .y).add (Disc.const _)) (dx.apply .f)
      fun z hz => (valid (ok z hz)).norm)

private lemma full_carries [LowQual] (e) :
    Packet.Carries k (out (fullPressure e)) (Real.exp 21) where
  maps _ _ hx := fullPressure_pale (valid hx) (hx .f) (hx .p) (hx .w) e
  rig _ _ dx ok := fullPressure_disc e ((dx.apply .y).add (Disc.const _))
    (dx.apply .f) (dx.apply .p) (dx.apply .w) fun z hz => (valid (ok z hz)).norm

variable [Challenge] {y f p w y' f' p' w' : Duo Skt}

section
omit [Vacuum] [WSharpAPI] [API]

private lemma clear_args (hy : Clear (fun i => y i - half) (Real.exp (-0.30)))
    (hf : Clear f 1) (hp : Clear p 1) (hw : Clear w 1) :
    ∀ j, Clear (fun i => args (y i) (f i) (p i) (w i) j) (k j)
  | .y => hy
  | .f => hf
  | .p => hp
  | .w => hw

private lemma diff_args {g r} (hg : Packet.Carries k (out g) r)
    (hy : Clear (fun i => y i - half) (Real.exp (-0.30)))
    (hf : Clear f 1) (hp : Clear p 1) (hw : Clear w 1)
    {d : ℝ} (hd : 0 < d) (hd' : d < 1)
    (dy : Clear (y' - y) (d * Real.exp (-0.30)))
    (df : Clear (f' - f) d) (dp : Clear (p' - p) d) (dw : Clear (w' - w) d) :
    Clear (fun i => g (y' i) (f' i) (p' i) (w' i) - g (y i) (f i) (p i) (w i)) (d * r) := by
  simp only [← eval g]
  apply hg.sub hd hd' (clear_args hy hf hp hw)
  rintro (_|_|_|_)
  · simp only [args, sub_sub_sub_cancel_right]
    exact dy
  · simpa only [args, k, mul_one] using! df
  · simpa only [args, k, mul_one] using! dp
  · simpa only [args, k, mul_one] using! dw

end

lemma all_clear_sub
    (hy : Clear (fun i => y i - half) (Real.exp (-0.30))) (hf : Clear f 1)
    {d : ℝ} (hd : 0 < d) (hd' : d < 1)
    (dy : Clear (y' - y) (d * Real.exp (-0.30))) (df : Clear (f' - f) d) :
    Outputs fun g => Clear (fun i => g (y' i) (f' i) - g (y i) (f i))
      (d * Real.exp 10) :=
  self_carries.imp fun _ hg => diff_args hg hy hf hf hf hd hd' dy df df df

lemma fullPressure_clear_sub [LowQual] (e)
    (hy : Clear (fun i => y i - half) (Real.exp (-0.30)))
    (hf : Clear f 1) (hp : Clear p 1) (hw : Clear w 1)
    {d : ℝ} (hd : 0 < d) (hd' : d < 1)
    (dy : Clear (y' - y) (d * Real.exp (-0.30)))
    (df : Clear (f' - f) d) (dp : Clear (p' - p) d) (dw : Clear (w' - w) d) :
    Clear (fun i => fullPressure e (y' i) (f' i) (p' i) (w' i) -
      fullPressure e (y i) (f i) (p i) (w i)) (d * Real.exp 21) :=
  diff_args (full_carries e) hy hf hp hw hd hd' dy df dp dw

end HarmonicTransfer.ExteriorPotential

namespace HarmonicTransfer
open Analysis.AsymptoticField Packet
open scoped FastPack

/-! ## Graph and flux bounds for the virtual vacua -/

variable [Scale] [Challenge] [AxisymmetricTransport]

lemma AxisymmetricTransport.roofY [BedEst] :
    Clear (fun _ => AxisymmetricTransport.oY - ExteriorPotential.half) (Real.exp (-0.4)) :=
  .const ((BedEst.base_oY.sub ExteriorPotential.half_base).pale BedEst.norm_oY_sub)

lemma AxisymmetricTransport.roofF [BedEst] :
    Clear (fun _ => AxisymmetricTransport.oF) (Real.exp (-0.4)) :=
  .const (BedEst.base_oF.pale BedEst.norm_oF)

namespace Scene

variable {s : Duo Scene}

lemma roofY [BedEst] (hy : Fits (fun w => (s w).doY) (Real.exp (-0.30))) :
    Clear (fun w => (s w).oY - ExteriorPotential.half) (Real.exp (-0.30)) := by
  simp only [oY, add_sub_right_comm]
  exact (AxisymmetricTransport.roofY.add hy.clear).mono (by tfast)

variable [Vacuum]

lemma Bounds.boreY (h : Bounds s) :
    Clear (fun w => (s w).engine.iY - ExteriorPotential.half) (Real.exp (-0.30)) := by
  simp only [ElasticDrive.State.iY, ExteriorPotential.half_real, add_sub_cancel_left]
  exact h.diY.clear.mono (by tfast)

lemma Bounds.roofY [BedEst] (h : Bounds s) :
    Clear (fun w => (s w).oY - ExteriorPotential.half) (Real.exp (-0.30)) :=
  Scene.roofY (h.doY.mono (by tfast))

lemma Bounds.roofF [BedEst] (h : Bounds s) :
    Clear (fun w => (s w).oF) 1 :=
  (AxisymmetricTransport.roofF.add h.doF.clear).mono (by tfast)

end Scene
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
