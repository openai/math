module
public import OAI.NumberTheory.EllipticRank.Flux.Offer
public import OAI.NumberTheory.EllipticRank.Flux.Invoice
public import OAI.NumberTheory.RankCircuits.NSA.RSumMore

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

open HX.Obj Harp
variable {T : NSA.Obj.{0}} {α : Type*}

def canvas (p : Job m) : Canvas p.pool p.V := p.ok.plain_V.canvas.some

abbrev MoldV (p : Job m) (u : α → p.V.Sub) : Mold m α := ⟨p.V,u⟩

/-- Use identity graph to charge travel (up to additive constant, per slot pair). -/
theorem edge_offer (I : NSA.Obj.{0}) [z.G.Small I] (u v : α → p.V.Sub) :
    Offer p.pool (((p.MoldV u).pow I).prod ((p.MoldV v).pow I))
      (fun (_ : T) x => z.G.res (hcard I) * (u x).travel (v x)) := by
  apply Offer.const ((p.canvas.pow I).graph (p.canvas.pow I) (.id _)) (p.V.pow I).dim
  intro x
  change (((u x).pow I).prod ((v x).pow I)).travel _ = _
  rw [travel_graph_epi (f := Hom.id _) (by intro _ y; exact ⟨y,by simp⟩),
      Hom.id_preimage, travel_pow]

abbrev Repeat := HFin (EjN 20)
instance : z.G.Small Repeat := Scale.small_hFin (by xrtrop)

abbrev Links (p : Job m) := Repeat ×ᵢ p.guards
/-- Guard-layout slots: two slots for each guard repetition. -/
abbrev Eyes (p : Job m) := UnionObj p.Links p.Links

/-- Guard graph layout charges twice spill per link. -/
theorem guard_offer (u : α → p.V.Sub) :
    Offer p.pool ((p.MoldV u).pow p.Eyes)
      (fun (_ : T) x => 2 * tier z 20 * p.base.leaks (u x)) := by
  refine Offer.via ?_ (.split _ _ _) (p.canvas.pow _)
  let f : p.Links → p.V ⟶ₕ p.V := fun i => p.guardMap (isnd i)
  have hf : Legal f := by unfold f; legal
  obtain ⟨d,hd,w⟩ := p.ok.plain_guard
  let cv := p.canvas.pow p.Links
  refine Offer.const (Shade.block (f := f) (fun i => ⟨_,w (isnd i)⟩) (cv.prod cv))
    (p.V.pow p.Links).dim ?_
  intro x
  change (((u x).pow p.Links).prod ((u x).pow p.Links)).travel _ = _
  rw [travel_graph_guard,spill_block f (fun _ => u x)]
  unfold f
  rw [Scale.sum_prod (by legal)]
  simp only [isnd_ipair]
  rw [Scale.sum_const,mul_assoc,hcard_hFin]
  rfl

namespace Menu
variable (d : Menu p)

/-- Stacked tube carrier. -/
abbrev Bin := Πₕ i, p.src (d i)

/-- Product of the tube test cuts for this menu. -/
def probe (V : p.V.Sub) : d.Bin.Sub :=
  Sub.pi (fun i => p.base.test (d i) V)

theorem charge_probe (V : p.V.Sub) :
    charge m (d.probe V) = d.testCost p.base V :=
  charge_pi (fun i => p.base.test (d i) V)

theorem bareBin : Bare d.Bin :=
  Bare.pi (fun i => p.ok.bare_src (d i))

theorem has_canvas : Nonempty (Canvas p.pool d.Bin) := by
  obtain ⟨a,ha,ga⟩ := p.ok.plain_tube
  obtain ⟨b,hb,gb⟩ := p.ok.plain_den
  exact ⟨Canvas.pi (fun i => Canvas.source
    (f := p.tube (d i)) ⟨_,ga (d i)⟩ ⟨_,gb (d i)⟩)⟩

/-- Slots for tube outputs. -/
abbrev Cells (p : Job m) := Page ×ᵢ p.K

abbrev moldBin (z : α → d.Bin.Sub) : Mold m α := ⟨_,z⟩

/-- Joint graph charges travel to probe. -/
theorem tube_offer (v : α → p.V.Sub) (w : α → d.Bin.Sub) :
    Offer p.pool (((p.MoldV v).pow (Cells p)).prod (d.moldBin w))
      (fun (_ : T) x => (w x).travel (d.probe (v x))) := by
  obtain ⟨cb⟩ := d.has_canvas
  refine Offer.via ?_ ((Mold.Folds.flip _ _).trans
    (.prod (.refl _) (.block _ _ _))) ((p.canvas.pow _).prod cb)
  obtain ⟨a,ha,ga⟩ := p.ok.plain_tube
  let f : ∀ i, p.src (d i) ⟶ₕ p.V.pow p.K := fun i => p.tube (d i)
  have hf : Legal f := by unfold f; legal
  let Y := (p.V.pow p.K).pow Page
  refine Offer.const (Shade.block (f := f) (fun i => ⟨_,ga (d i)⟩)
    (cb.prod ((p.canvas.pow p.K).pow Page))) Y.dim ?_
  have epi : (Hom.block f).Surjective := by
    rw [← Hom.range_eq_top_iff, Hom.range_block]
    simp (disch := licit) [f,(p.ok.epi _).range]
  intro x
  change ((w x).prod (((v x).pow p.K).pow Page)).travel _ = _
  rw [travel_graph_epi epi, Hom.preimage_block_pi]
  rfl
