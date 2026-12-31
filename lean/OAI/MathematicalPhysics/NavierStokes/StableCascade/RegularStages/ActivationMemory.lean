module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RegularStages.Game
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Clip
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.TripLaw

/-!
# Parts of the reports

Paper IV GM. We can identify the Main report (value and tangent) with
the individual reports on their respective time slots; similarly for
Minus in the side report (value).
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.RegularStages

open Analysis.AsymptoticField CapsuleExposure Set
open SmTime (trace)
open scoped FastCol

-- Pointwise sum of four reports that have consecutive half-open windows.
lemma four {T X : Type} [LinearOrder T] [AddMonoid X]
    {a b c d e t : T} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e)
    {u v w x y : X} (eq : y = u + v + w + x)
    (hu : t ∉ Ico a b → u = 0) (hv : t ∉ Ico b c → v = 0)
    (hw : t ∉ Ico c d → w = 0) (hx : t ∉ Ico d e → x = 0) :
    (t ∈ Ico a b → y = u) ∧ (t ∈ Ico b c → y = v) ∧
    (t ∈ Ico c d → y = w) ∧ (t ∈ Ico d e → y = x) ∧ (t ∉ Ico a e → y = 0) := by
  grind only [mem_Ico, add_zero, zero_add]

public section

variable [Scale] [Params]

private lemma report {a b c d y : Fax.X} (e : a + b + c + d = y) (t) :
    trace y t = trace a t + trace b t + trace c t + trace d t := by
  simp only [← e, map_add, MCad.add_apply]

lemma report_val {a b c d y} (h : report4.At ⦗a, b, c, d⦘ y) (t) :
    trace y.val t = trace a.val t + trace b.val t + trace c.val t + trace d.val t :=
  report h.val t

variable [Width]

open CascadeTransport in
private lemma dry {l : Leg} {m : Method l} {T : VS} {s : Load l .sign ⇝ T ×ₚ Fax}
    (r : SplashLaw m s) {x y z w} (h : s.At x y) (v : (scaleVis (T ×ₚ Fax)).At ⦗z, y⦘ w)
    {t} (ht : t ∉ l.active) : trace w.r.val t = 0 := by
  have e : w.r.val = z.val • y.val.2 := congrArg Prod.snd v.val.symm
  rw [e, map_smul, MCad.smul_apply, ← h.val, r.clips h.ok ht, smul_zero]

variable [Activation.Screens]

structure MainStitch (f : Film) : Prop where
  enter {t} (ht : t ∈ Ico 0.130 0.147) :
    trace f.main.val t = trace f.enter2.val t ∧ trace f.main.vel t = trace f.enter2.vel t
  flash {t} (ht : t ∈ Ico 0.147 0.153) :
    trace f.main.val t = trace f.flash2.val t ∧ trace f.main.vel t = trace f.flash2.vel t
  brush {t} (ht : t ∈ Ico 0.153 0.18) :
    trace f.main.val t = trace f.brush.val.1 t ∧ trace f.main.vel t = trace f.brush.vel.1 t
  burn {t} (ht : t ∈ Ico 0.18 Age.last) :
    trace f.main.val t = trace f.burn.val t ∧ trace f.main.vel t = trace f.burn.vel t
  idle {t} (ht : t ∉ Ico 0.130 Age.last) :
    trace f.main.val t = 0 ∧ trace f.main.vel t = 0

variable [Tests.Instrument] [FrameRegistration.Ops] [AmbientField.StageMaps]
  [CascadeTransport.Express] [CascadeTransport.Fleet]
  [Gates] [WakeConstruction.Palette] [Activation.Engine] [PortObservation.Op]
  {m : Mode} {f : Film}

section
variable [CascadeTransport.FleetLaw] (h : Calls m (fun g a b => g.At (a f) (b f))) {t : Hyper ℝ}
include h

lemma Calls.side (hs : t ∉ Leg.sail.active) (hi : t ∉ Leg.issue.active) :
    trace f.other.val t = trace f.minus.val t + trace f.wet0.r.val t := by
  rw [report_val h.other, dry CascadeTransport.FleetLaw.splash1 h.splash1 h.wet1 hs,
    dry CascadeTransport.FleetLaw.splash2 h.splash2 h.wet2 hi, add_zero, add_zero]

lemma Calls.side_minus (idle : ∀ l : Leg, t ∉ l.active) :
    trace f.other.val t = trace f.minus.val t := by
  rw [h.side (idle _) (idle _),
    dry CascadeTransport.FleetLaw.splash0 h.splash0 h.wet0 (idle _), add_zero]

end

variable [Aura.Clipped] [Aura.Coda] [Activation.Pace]

lemma Calls.mainStitch (h : Calls m (fun g a b => g.At (a f) (b f))) :
    MainStitch f := by
  have ab : (0.130 : Hyper ℝ) ≤ 0.147 := by norm_num
  have bc : (0.147 : Hyper ℝ) ≤ 0.153 := by norm_num
  have cd : (0.153 : Hyper ℝ) ≤ 0.18 := by norm_num
  have de : 0.18 ≤ Age.last := le_trans (by norm_num) Age.good.one_lt_last.le
  have ent := Aura.Clipped.main h.enter2
  have flash := Aura.Clipped.mainFlash h.flash2
  have brush := Aura.Coda.writer h.brush
  have burn := Activation.Pace.timed h.burn
  have val t := four ab bc cd de (report_val h.main t) ent.val flash.val brush.val burn.val
  have vel t := four ab bc cd de (report h.main.vel t) ent.vel flash.vel brush.vel burn.vel
  constructor
  · exact fun ht => ⟨(val _).1 ht, (vel _).1 ht⟩
  · exact fun ht => ⟨(val _).2.1 ht, (vel _).2.1 ht⟩
  · exact fun ht => ⟨(val _).2.2.1 ht, (vel _).2.2.1 ht⟩
  · exact fun ht => ⟨(val _).2.2.2.1 ht, (vel _).2.2.2.1 ht⟩
  · exact fun ht => ⟨(val _).2.2.2.2 ht, (vel _).2.2.2.2 ht⟩

lemma Valid.mainStitch (h : Valid m f) : MainStitch f :=
  Calls.mainStitch h.toCalls

end

end StableCascade.RegularStages

end

end OAI.MathematicalPhysics.NavierStokes
