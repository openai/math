module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.DetectBasic
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Err.Strata
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.CompactHigh
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Err.FarErr

/-!
# Detectors for the first-exit argument

The particular tests on the collar, top frame energy, and far end
all admit continuous detectors. Each follows by recognizing the
pointwise tests as readable.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false

open SmoothBranching

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open SmoothBranching.Ultra Set

variable {d : Drum}

/-! ## Collar -/

namespace Readable

lemma pcap (e : Err d) (k : ℕ) :
    Readable fun θ y a => e.PCap y k θ a :=
  let Z := Jet.cart _
  ((cap Z k e.a).and (cap Z k e.w)).congr fun _ _ _ =>
    ⟨fun ⟨a, w⟩ => ⟨a, w⟩, fun h => ⟨h.a, h.w⟩⟩

lemma tier (e : Err d) (k : ℕ) :
    Readable fun θ y a => e.Tier y k θ a :=
  ((pcap e (k-1)).and ((pcap e k).guard (S := Iic 0.27) isClosed_Iic)).congr
    fun _ _ _ => ⟨fun ⟨a, f⟩ => ⟨a, f⟩, fun h => ⟨h.all, h.full⟩⟩

end Readable

namespace Err

public theorem detect_collar (e : Err d) (N : ℕ) (l : Level) :
    Detect (fun ε θ t => e.Collar N ε θ t l) :=
  have h := ((Readable.tier e (l.order N)).weighted l).guard (S := Ici (1/8)) isClosed_Ici
  (h.bulk.and h.slices).congr fun _ _ _ =>
    ⟨fun ⟨b, s⟩ => ⟨b, s⟩, fun h => ⟨h.bulk, h.slice⟩⟩

end Err

/-! ## Top frame energy -/

namespace C

public theorem Scene.detect_high (s : Scene) : Detect s.High := by
  let eval (z : Jet s.d.zone (V 4)) := ((Jet.const _ evalSlot).ap z).ap (s.F s.n)
  have both := (Readable.jet (eval s.X)).and (Readable.jet (eval s.Y))
  have full := Readable.jet (s.F s.n)
  have out := (full.guard (S := Icc (1/8) 0.3) isClosed_Icc).bulk
  have inn := (full.guard (S := Ici 0.4) isClosed_Ici).bulk
  have esc := (both.guard (S := Icc 0.3 0.4) isClosed_Icc).bulk
  have flux := (full.guard (S := Ici (1/8)) isClosed_Ici).slices
  exact (out.and (inn.and (esc.and flux))).congr fun _ _ _ =>
    ⟨fun ⟨o, i, e, f⟩ => ⟨o, i, e, f⟩, fun h => ⟨h.outer, h.inner, h.escape, h.flux⟩⟩

end C

/-! ## Far end -/

open Far

lemma far_field (N : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Jet d.zone E) (b : Bool) (w : Level → V 4 → ℝ)
    (hc : ∀ l {z}, 0 < x z → x z < 2 → 0 ≤ z 0 → ContDiffAt ℝ 0 (w l) z)
    (hp : ∀ l {z}, 0 < x z → 0 ≤ z 0 → 0 < w l z) :
    Detect (fun ε θ t => ∀ l, FarCost f (w l) b (l.order N) ε θ t) := by
  apply Detect.all
  intro l
  have hx [UIdx] (z : d.zone.Loc) := d.good.x_pos z.property
  have wp [UIdx] (z : d.zone.Loc) := hp l (hx z) z.property.1.1
  have wc [UIdx] : Continuous (fun z : d.zone.Loc => w l z) :=
    continuous_iff_continuousAt.mpr fun z =>
      (hc l (hx z) (d.good.x_lt z.property) z.property.1.1).continuousAt.comp
        continuous_subtype_val.continuousAt
  have bp [UIdx] (z : d.zone.Loc) : 0 < bulkWeight (w l) b z := by
    cases b
    · exact div_pos (wp z) (hx z)
    · exact mul_pos (wp z) (hx z)
  have bc [UIdx] : Continuous (fun z : d.zone.Loc => bulkWeight (w l) b z) := by
    cases b
    · exact wc.div (continuous_x.comp continuous_subtype_val) (fun z => (hx z).ne')
    · exact wc.mul (continuous_x.comp continuous_subtype_val)
  -- Read the weighted caps at each level.
  have fld := (Readable.cap d.vec (l.order N) f).guard (S := Iic (1/8)) isClosed_Iic
  have slice := fld.div _ wc.sqrt (fun z => (Real.sqrt_pos_of_pos (wp z)).ne')
  have bulk := fld.div _ bc.sqrt (fun z => (Real.sqrt_pos_of_pos (bp z)).ne')
  exact (slice.slices.and bulk.bulk).congr fun _ _ _ =>
    ⟨fun ⟨f, g⟩ => ⟨f, g⟩, fun h => ⟨h.slice, h.bulk⟩⟩

public theorem Err.detect_far (e : Err d) (N : ℕ) : Detect (e.Far N) := by
  have w := far_field N e.w true farWeight (fun l => contDiffAt_farWeight l) farWeight_pos
  have rest := far_field N e.rest false farWeight (fun l => contDiffAt_farWeight l) farWeight_pos
  have a := far_field N e.a false transportWeight
    (fun l => contDiffAt_transportWeight l) transportWeight_pos
  have deep := far_field N e.deep false deepWeight (fun l => contDiffAt_deepWeight l) deepWeight_pos
  have pk := (Readable.cap d.vec (N - 15) e.basic).guard (S := Iic (1/8)) isClosed_Iic
  exact (w.and (rest.and (a.and (deep.and pk.peak)))).congr fun _ _ _ =>
    ⟨fun ⟨w, r, a, d, p⟩ => ⟨w, r, a, d, p⟩,
      fun h => ⟨h.w, h.rest, h.a, h.deep, h.peak⟩⟩

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
