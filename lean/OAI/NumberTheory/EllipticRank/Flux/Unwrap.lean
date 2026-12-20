module
public import OAI.NumberTheory.EllipticRank.Flux.StratumOps
public import OAI.NumberTheory.EllipticRank.HX.Envelope
public import OAI.NumberTheory.EllipticRank.HX.Viewlift

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

open HX.Obj
namespace Menu
variable (d : Menu p)

namespace Band
variable {d} (b : d.Band)

/-- Roof: envelope of north. -/
def roof := b.n.envelope

/-- South as cut of roof. -/
def sill : b.roof.obj.Sub := b.roof.inc.preimage b.s.envelope

/-- Paired interval, carrier for Plate (distinct from `Menu.tray` in Quiver). -/
abbrev tray : m.C.Obj := b.sill.quo

/-- Presentation of powered tray as subquotient of two powered stocks. -/
def boxIncl (I : NSA.Obj.{0}) [z.G.Small I] :
    b.roof.obj.pow I ⟶ₕ (p.V.pow I ×ₕ p.V.pow I) :=
  (p.V.prodPow p.V I).hom.comp (b.roof.inc.pow I)

/-- Presentation of powered tray as subquotient of two powered stocks. -/
def boxProj (I : NSA.Obj.{0}) [z.G.Small I] : b.roof.obj.pow I ⟶ₕ b.tray.pow I :=
  b.sill.proj.pow I

/-- Lift cut through subquotient presentation. -/
def reveal := Viewlift.up (b.boxIncl I) (b.boxProj I)
def close := Viewlift.down (b.boxIncl I) (b.boxProj I)

/-- Least enclosing pair. -/
def release (U : (b.tray.pow I).Sub) := Sector.openAt (b.reveal U)
/-- Wrap in-band pair as cut. -/
def wrap (x : (p.V.pow I).Sector) := b.close x.envelope

@[legal] theorem legal_boxIncl : Legal b.boxIncl := by unfold boxIncl; legal
@[legal] theorem legal_boxProj : Legal b.boxProj := by unfold boxProj; legal

@[legal] theorem legal_reveal : Legal (fun (I : NSA.Obj.{0}) [z.G.Small I] => b.reveal (I := I)) := by
  unfold reveal; legal

@[legal] theorem legal_close : Legal (fun (I : NSA.Obj.{0}) [z.G.Small I] => b.close (I := I)) := by
  unfold close; legal

@[legal] theorem legal_release : Legal (fun (I : NSA.Obj.{0}) [z.G.Small I] => b.release (I := I)) := by
  unfold release; legal

@[legal] theorem legal_wrap : Legal (fun (I : NSA.Obj.{0}) [z.G.Small I] => b.wrap (I := I)) := by
  unfold wrap; legal

theorem inj_incl : (b.boxIncl I).Injective := by
  apply (p.V.prodPow p.V I).injective.comp
  rw [← Hom.ker_eq_bot_iff,Hom.pow_ker,b.roof.inc_injective.ker]
  exact Sub.pi_bot

theorem epi_proj : (b.boxProj I).Surjective := by
  rw [boxProj, ← Hom.range_eq_top_iff, Hom.pow_range,b.sill.proj_surjective.range]
  exact Sub.pi_top (by legal)

theorem reveal_top : b.reveal (I := I) ⊤ = (b.n.pow I).envelope := by
  rw [reveal,Viewlift.up_top,boxIncl,Hom.range,Hom.image_comp,Hom.image_top,Hom.pow_range,
    Sub.inc_range,roof,Sector.envelope_pow]

theorem reveal_bot : b.reveal (I := I) ⊥ = (b.s.pow I).envelope := by
  have e : b.roof.inc.image b.sill = b.s.envelope := by
    rw [sill,Hom.image_preimage,Sub.inc_range]
    exact inf_eq_right.mpr (Sector.envelope_le_iff.mpr b.le)
  rw [reveal,Viewlift.up_bot,boxIncl,boxProj,Hom.image_comp,Hom.pow_ker,
    Sub.proj_ker,Hom.pow_image,e,Sector.envelope_pow]

theorem reveal_le_iff {U V : (b.tray.pow I).Sub} :
    b.reveal U ≤ b.reveal V ↔ U ≤ V :=
  Viewlift.up_reflect b.inj_incl b.epi_proj

/-- Actual cut codes a pair: lifts to its envelope. In particular that pair
  lies between powered south and north. -/
def Codes (U : (b.tray.pow I).Sub) (x : (p.V.pow I).Sector) :=
  b.reveal U = x.envelope

/-- Codes a tight pair. -/
def Valid (U : (b.tray.pow I).Sub) :=
  b.Codes U (b.release U) ∧ b.Tight (b.release U)

theorem codes_bot : b.Codes ⊥ (b.s.pow I) := b.reveal_bot
theorem codes_top : b.Codes ⊤ (b.n.pow I) := b.reveal_top

variable {b} {U V : (b.tray.pow I).Sub} {x y : (p.V.pow I).Sector}

theorem Codes.release (c : b.Codes U x) : b.release U = x := by
  rw [Band.release,c,Sector.open_envelope]

theorem Codes.wrap (c : b.Codes U x) : b.wrap x = U := by
  rw [Band.wrap, ← c]
  exact Viewlift.down_up b.inj_incl b.epi_proj _

theorem Tight.codes (h : b.Tight x) : b.Codes (b.wrap x) x := by
  have g : b.reveal (b.wrap x) = b.reveal ⊥ ⊔ (b.reveal ⊤ ⊓ x.envelope) :=
    Viewlift.up_down ..
  rwa [reveal_bot,reveal_top,inf_eq_right.mpr (Sector.envelope_le_iff.mpr h.2.1),
    sup_eq_right.mpr (Sector.envelope_le_iff.mpr h.1)] at g

theorem Codes.le_iff (c : b.Codes U x) (d : b.Codes V y) : U ≤ V ↔ x ≤ y := by
  rw [← b.reveal_le_iff,c,d,Sector.envelope_le_iff]

theorem Codes.inf (c : b.Codes U x) (d : b.Codes V y) : b.Codes (U ⊓ V) (x ⊓ y) := by
  rw [Codes,Sector.envelope_inf, ← c, ← d]
  exact Viewlift.up_inf b.inj_incl ..

theorem Codes.sup (c : b.Codes U x) (d : b.Codes V y) : b.Codes (U ⊔ V) (x ⊔ y) := by
  rw [Codes,Sector.envelope_sup, ← c, ← d]
  exact Viewlift.up_sup b.epi_proj ..

theorem Codes.valid (c : b.Codes U x) (h : b.Tight x) : b.Valid U := by
  rw [Valid,c.release]; exact ⟨c,h⟩

theorem Codes.of_crisp (c : b.Codes U x) (h : b.Crisp x) : b.Tight x :=
  ⟨(b.codes_bot.le_iff c).mp bot_le,(c.le_iff b.codes_top).mp le_top,h⟩

theorem Tight.wrap_valid (h : b.Tight x) : b.Valid (b.wrap x) := h.codes.valid h

variable [compileScale.Small I]

theorem Valid.inf (u : b.Valid U) (v : b.Valid V) : b.Valid (U ⊓ V) :=
  (u.1.inf v.1).valid (u.2.inf v.2)

theorem Valid.sup (u : b.Valid U) (v : b.Valid V) : b.Valid (U ⊔ V) :=
  (u.1.sup v.1).valid (u.2.sup v.2)
