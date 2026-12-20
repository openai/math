module
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.PaintField
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Sample
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Wave
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Tasks
import OAI.NumberTheory.BSD.RADCOM.C07.A.NetBasic

/-!
# Score from clipped events

Rate readings use scores for success-cone(s) clipped to a subbox. The
base quotient is for this positive field event; normalize the entire
score by the batch multiplier.

-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Sheet Pen Cones Eul
set_option linter.unusedSectionVars false

namespace Kit

variable {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
  {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete]
  {P : GoodSet} [W.RRegular P] {k : Kit T W P}
  {L : Arena T W P} {D : Finset Draw}
  [FrameLaw] [Coh.MarkerAPI] [Pen.Laws] [VMark.PECTheory]
  {a b : Ask} {A : Box}

/-- Available event in the batch. -/
def Small (B : Box) (D : Finset Draw) (e : Event) : Prop :=
  ∃ z : PosExpr Stone, stoneExpr B D z = e

namespace Small
variable {B : Box} {e f : Event}

theorem box (ha : A ≤ B) : Small B D (.box A) :=
  ⟨.var (.clock A), ite_eq_left ha⟩

theorem cone (ha : a.Live B D) : Small B D a.cone :=
  ⟨.var (.cone a), ite_eq_left ha⟩

theorem inf (he : Small B D e) (hf : Small B D f) : Small B D (.inf e f) := by
  obtain ⟨x,rfl⟩ := he; obtain ⟨y,rfl⟩ := hf
  exact ⟨.inf x y, rfl⟩

theorem valid (he : Small B D e) : e.Valid B (eyes D) := by
  obtain ⟨x,rfl⟩ := he; exact stoneExpr_valid x

end Small

abbrev clip (A : Box) (e : Event) : Event := .inf e (Event.box A)
abbrev two (a b : Ask) : Event := .inf a.cone b.cone

/-- Score normalized to give rates. -/
def scale (k : Kit T W P) (L : Arena T W P) (D : Finset Draw) (e : Event) : PSys :=
  (k.mult L D)⁻¹ • k.music L D (L.eventKer D e)

namespace Active
variable (h : k.Active L D)
include h

variable {e : Event}

theorem small_flat (x : Small L.B D e) : fieldCut L D (L.eventKer D e) := by
  obtain ⟨z,rfl⟩ := x; exact h.field_flat z

theorem small_tail {Λ : Type*} (x : Small L.B D e) :
    L.fieldDom D ⊆ e.tail (fieldAxes L.v.y D) L.B (batchPair D : Pairing Λ) := by
  obtain ⟨z,rfl⟩ := x; exact h.field_tail z

theorem scale_score (x : Small L.B D e) :
    Score (fieldAxes L.v.y D) (L.fieldPt D) (k.scale L D e) :=
  (h.score (h.small_flat x)).smul (inv_nonneg.mpr h.mult_pos.le)

theorem scale_base (x : Small L.B D e) {U} (hu : U ∈ L.fieldDom D) :
    k.scale L D e ∅ U =
      (k.mult L D)⁻¹ * ((L.v.eventQ (legs D) L.B L.w (batchPair D) e).obj U).rk := by
  rw [scale, Pi.smul_apply, Poly.smul_apply, h.music_empty (h.small_flat x) hu]
  rfl

theorem event_backing (x : Small L.B D e) :
    k.backing L D (L.eventKer D e) =
      (L.net D).event L.B (batchPair D) e * (W.η.ob (k.passive D)).full := by
  rw [backing, h.eventKer_base x.valid]

omit h
private theorem shuffle_one {β : Type*} [SemilatticeSup β] (c x y z : β) :
    c ⊔ (x ⊔ y ⊔ z) = (y ⊔ z) ⊔ (x ⊔ c) := by
  ac_rfl

variable [FusionLaw]

theorem rate (g : k.Active L {a.t}) (ha : a.Live L.B {a.t}) (c : A ≤ L.B) (i) :
    k.engine.rate L {a.t} A a i = a.t.tone (k.scale L {a.t} (clip A a.cone)) (L.fieldPt {a.t}) i := by
  have x : Small L.B {a.t} (clip A a.cone) := .inf (.cone ha) (.box c)
  funext b
  rw [Engine.rate, Engine.mass, (FusionLaw.get k).hit g ha.mem, k.fire_live L _ ha,
    scale, Draw.tone_smul, ← g.tone (g.small_flat x), sample, Draw.keys_sup,
    g.event_backing x, clip, Net.event_inf, Cut.sup_mul_cut, cone, k.clock, Net.event_box,
    div_eq_inv_mul]
  rw [shuffle_one]

omit [FusionLaw] in
private theorem shuffle {β : Type*} [SemilatticeSup β] (c x y z x' y' z' : β) :
    c ⊔ (x ⊔ y ⊔ z) ⊔ (x' ⊔ y' ⊔ z') =
    (y ⊔ z ⊔ (y' ⊔ z')) ⊔ (x ⊔ x' ⊔ c) := by ac_rfl

theorem rate2 (g : k.Active L {a.t,b.t}) (ha : a.Live L.B {a.t,b.t}) (hb : b.Live L.B {a.t,b.t})
    (hne : a.t ≠ b.t) (c : A ≤ L.B) (i) :
    k.engine.rate2 L {a.t,b.t} A a b i =
      a.t.duet b.t (k.scale L {a.t,b.t} (clip A (two a b))) (L.fieldPt {a.t,b.t}) i := by
  have x : Small L.B {a.t,b.t} (clip A (two a b)) :=
    .inf (.inf (.cone ha) (.cone hb)) (.box c)
  funext s r
  rw [Engine.rate2, Engine.mass, (FusionLaw.get k).hit g ha.mem, k.fire_live L _ ha,
    (FusionLaw.get k).hit g hb.mem, k.fire_live L _ hb, scale, Draw.duet_smul,
    ← g.duet (g.small_flat x) hne, sample, Finset.sup_union, Draw.keys_sup, Draw.keys_sup,
    g.event_backing x, clip, two, Net.event_inf, Net.event_inf, Cut.sup_mul_cut,
    Cut.sup_mul_cut, cone, cone, k.clock, Net.event_box, div_eq_inv_mul]
  rw [shuffle]

end Active

end Kit
end OAI.NumberTheory.BSD.RADCOM.Trials
