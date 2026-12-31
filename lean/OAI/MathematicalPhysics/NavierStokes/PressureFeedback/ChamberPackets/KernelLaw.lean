module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.WholeSpaceKernelsForViscousPlay
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Z.VelocityEstimatesAndFirstVariation
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Z.Ambient

/-!
# Kernel law
-/

open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

open Set Filter

namespace PressureFeedback.ChamberPackets

open FieldOps
open scoped FastNormed FastVector FastPacket

namespace Z

variable {p : CostBounds} [p.Ready] {c : Camera p} {k : ℕ} {a b : Slot}

private theorem Stage.paired (s : Stage c k) (ha : a.Ok) {X Y d e}
    (hx : Displacement c k a s.nominal X d) (hy : Displacement c k a s.nominal Y d)
    (h : PlusBall c k a (X - Y) e) :
    Duo s a X Y e := ⟨s.posed ha hx, s.posed ha hy, h⟩

private theorem last {E} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : Film E} {A} (h : Ambient p f A) :
    Depth p (threshold p + 2) f A :=
  (show Depth p (2 * p.T) f A from ⟨le_rfl, h.good, h.jet⟩).order (room p)

-- Specialize distribution (pointwise lens scalar) for quick elaboration below.
private theorem split_one {E} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : ℝ) (x y : E) : w • (x - y) = w • x - w • y := smul_sub ..

private theorem split_two {E} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : ℝ) (x y z : E) : w • (x - y - z) = w • x - w • y - w • z := by
  rw [split_one, split_one]

variable [KernelTheory] [RatesCZ p]

theorem full (s : Stage c k) (g : Gap p a b 5) : ResponseBound c s.nominal k a b where
  moves hx := (s.posed g.src hx).moves
  inv_lip hx hy he :=
    (((s.paired g.src hx hy he).inv_diff).weaken (by spend [he.nonneg])).congr
      (fun _ _ => split_one ..)
  projected hx hm hs := (s.posed g.src hx).projected (g.shorter (by decide)) ⟨g.src, hm, hs⟩
  projected_lip hx hy he hm hs :=
    (s.paired g.src hx hy he).projected (g.shorter (by decide)) ⟨g.src, hm, hs⟩
  velocity hx hm hs := (s.posed g.src hx).velocity ⟨g.src, hm, hs⟩ (g.shorter (by decide))
  velocity_lip hx hy he hm hs :=
    ((s.paired g.src hx hy he).velocity ⟨g.src, hm, hs⟩ (g.shorter (by decide))).congr
      (fun _ _ => split_one ..)
  velocity_taylor hx hy he hm hs hd :=
    ((s.paired g.src hx hy he).expansion (s.duo g.src hx) (s.duo g.src hy)
      ⟨g.src, hm, hs⟩ hd g).congr (fun _ _ => split_two ..)
  ambient hx _ _ h :=
    (((s.posed g.src hx).sample ((last h).order (by omega))).slot s.ok g.le).weaken
      (by spend [(last h).nonneg])
  ambient_lip hx hy he _ _ h :=
    ((((s.paired g.src hx hy he).sample ((last h).order (by omega))).slot s.ok g.le).weaken
      (by spend [(last h).nonneg, he.nonneg])).congr (fun _ _ => split_one ..)
  ambient_taylor hx hy he _ _ h :=
    (((s.paired g.src hx hy he).curvature (s.duo g.src hx) (s.duo g.src hy)
      (last h)).slot s.ok g.le).congr (fun _ _ => split_two ..)

theorem law : KernelLaw p where
  vent hc f h := Scene.vent ⟨f, hc, h⟩
  vent_sharp hc _ hy _ h _ hk _ hm hs _ hb := vent_sharp hc hy h hk hm hs hb
  vent_sup hc _ hy _ h _ hk _ hm hs _ hb _ ha := vent_sup hc hy h hk hm hs hb ha
  vent_change hc _ _ hy hx _ _ hB hb hb' _ hm := vent_change hc hy hx hB hb hb' hm
  response hc f h _ hk _ _ ha hb le step :=
    full ⟨⟨f, hc, h.toLook⟩, h, hk⟩ (gap_five ha hb le step)

end Z

public section

theorem kernelLawTheory [KernelTheory] : KernelLawTheory := by
  constructor
  filter_upwards [provided_ready, Z.ratesCZ] with e r h sc
  filter_upwards [r, h] with i ri hi
  exact Z.law

end

end PressureFeedback.ChamberPackets

end OAI.MathematicalPhysics.NavierStokes
