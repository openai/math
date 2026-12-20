module
public import OAI.NumberTheory.EllipticRank.HX.ZoneImage
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Sing

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096

attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
open HX.Knobs

variable {z : Input}

abbrev C (z : Input) := (Lab.cold z).model
abbrev H (z : Input) := (ambient z).model

@[internal] def span (v : Mode z) : ℝˢ := ★[F := z.f](hurdle F v)
@[simp] theorem span_cold (z : Input) : span (cold z) = 1 := by standardize; rfl
@[simp] theorem span_hot (i : z.loc) : span (hot z i) = z.D := by standardize; rfl

@[trop_trigger span] theorem span_size (v : Mode z) : 0 ≤ span v ∧ z.G.Mod (span v) := by
  have : span v = 1 ∨ span v = z.D := by standardize; cases v <;> simp [hurdle]
  cases this <;> trop

namespace Batch
variable (ω : Oracle.Eye) (v : Mode z) {a : z.sig.Wire} (x : Batch a)

def plan (h : x.Ready) : Plan a := x.rawPlan _ h.sings

@[legal] theorem legal_plan : Legal (@plan z) := by unfold plan; legal

/-- Batch zone at one mode. -/
def pane (h : x.Ready) := (Slice ω v).zone (x.plan h)

@[legal] theorem legal_pane :
    Legal (@pane z ω v) := by unfold pane; legal

theorem shows (h : x.Ready) : Shows (x.scene v) (x.pane ω v h) :=
  (depicts_raw _ _ h.sings).shows

/-- Same zone with other voice, by same depiction. -/
theorem zone_rawPlan (h : x.Ready) {r} (s : x.Sings r) :
    (Slice ω v).zone (x.rawPlan _ s) = x.pane ω v h :=
  (depicts_raw _ _ s).shows.eq (x.shows _ _ h)

variable {b : z.sig.Wire}

@[internal] def scan (f : z.sig.Arr a b) : Scan x.stage := ★(⟨_,liftHom f⟩)

/-- Image length by tap price. -/
theorem image_record (h : x.Ready) (f : z.sig.Arr a b) :
    Record ω ((x.scan f).tap v (span v)) ((x.pane ω v h).image f).dim := by
  let g := (x.scan f).good h v ((span_size v).2)
  refine ⟨g,?_⟩
  have e := ((x.shows ω v h).image f).reads
  have d := e.eq (g.reads ω) h.on (by
    fqstd
    intro w hw
    simp [Mold.invoice,Mold.map,Mold.lock,Mold.stamp,Kiln.glass]
    exact sub_eq_self.mpr (hw.db.zero _))
  rw [d]; exact g.reads ω

theorem pane_dim (h : x.Ready) :
    (x.pane ω v h).dim = z.G.res (span v) * x.rate ω := by
  rw [← HX.Zone.image_id (x.pane ω v h),← (x.image_record ω v h _).fare]
  rw [Scan.step_like ω _ h (by standardize; exact fun _ _ => _root_.id) _ (span_size v).2,
    max_eq_left (span_size v).1]

/-- Cold pane. -/
abbrev sale (h : x.Ready) := x.pane ω (cold z) h

@[legal] theorem legal_sale : Legal (@sale z ω) := by unfold sale; legal

theorem sale_dim (h : x.Ready) : (x.sale ω h).dim = x.rate ω := by
  simp [sale,pane_dim]

theorem dim_reads (h : x.Ready) : Reads z ω x.stage.rateRead (x.sale ω h).dim := by
  rw [sale_dim]; exact h.rate_reads ω

theorem sale_record (h : x.Ready) (f : z.sig.Arr a b) :
    Record ω (x.scan f).one ((x.sale ω h).image f).dim := by
  simpa only [span_cold] using! x.image_record ω (cold z) h f

theorem scan_eq (h : x.Ready) (f : z.sig.Arr a b) :
    (x.scan f).h ω = ((x.sale ω h).image f).dim :=
  (x.sale_record ω h f).fare

/-- Cold batch zone at master. -/
abbrev zone (h : x.Ready) := x.sale Oracle.master h

@[legal] theorem legal_zone : Legal (@zone z) := by unfold zone; legal
