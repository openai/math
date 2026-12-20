module
public import OAI.NumberTheory.EllipticRank.Desk.Pair
public import OAI.NumberTheory.EllipticRank.Flux.Charge
public import OAI.NumberTheory.EllipticRank.Ambient.Pool

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Desk
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq HX Casting Square
set_option synthInstance.maxSize 4096

attribute [local implicit_reducible] Knobs.prod Knobs.pi

open FQ Flux

private theorem probe_floor {z : Input} {m : Mill z} {V Z : m.C.Obj}
    {I K : NSA.Obj.{0}} [z.G.Small I] [z.G.Small K] (t : Z ⟶ₕ V.pow K) :
    probe (I := I) t ⊥ = t.ker.pow I := by
  rw [probe, Obj.Sub.pow, Obj.Sub.pi_bot, tubePow, Hom.preimage_comp, Obj.Iso.preimage_eq,
    Hom.image_bot, Hom.preimage_bot, Hom.pow_ker]

namespace Roost
variable (z : Roost) {c : Quote} {f : z.M.Cart}
attribute [local implicit_reducible] Params.ports Params.loft Params.basic Params.bigger Params.cuff

abbrev high := (z.fuel .high).toMill
abbrev mid := (z.fuel .mid).toMill

/-- Total object, in the high system. -/
abbrev total := (z.H.V 1).pow Chorus

/-- Tube in high solo. -/
abbrev duct (c) (f : z.H.Cart) : z.H.Load c ⟶ₕ (z.H.V 1).pow z.K :=
  z.upper.tube c f

/-- Charge of probing a total cut via a tube (height of preimage after powering). -/
abbrev toll (c) (f : z.H.Cart) (Y : z.total.Sub) :=
  charge z.high (probe (z.duct c f) Y)

@[simp] theorem card_chorus : (hcard Chorus : ℝˢ) = Ej 12 := by
  unfold Ej Chorus; simp

theorem toll_floor (h : z.M.Client c) (f) :
    z.toll c f ⊥ = z.H.G.res (Ej 12) * z.H.costCart c f ⊥ := by
  rw [toll, probe_floor, charge_pow, card_chorus]
  exact congrArg (_ * ·) (z.upper.probe_zero (z.upstairs h) f)

/-- Transfer total cuts to middle chorus unit tape. -/
abbrev enter (Y : z.total.Sub) : (z.M.V 1).Sub := z.line.send Y

/-- Toll matches middle charge for transferred cut. -/
theorem toll_corr (h : z.M.Client c) (hf : z.M.Filled c f) (Y) :
    (z.toll c f Y).val =ₐ[z.M.G.v]
      (charge z.mid ((z.lit.tube c f).preimage ((z.enter Y).pow z.K))).val := by
  have e := (z.loadRel h).send_probe z.line (z.duct c f) Y
  have t := z.runs_tube h hf
  unfold Relay.Runs at t
  rw [t] at e
  rw [enter, ←e]
  exact (z.loadRel h).ht_send _

theorem toll_cash (h : z.M.Client c) (hf : z.M.Filled c f) :
    (z.toll c f ⊥).val =ₐ[z.M.G.v] (z.M.costCart c f ⊥).val := by
  have a := z.toll_corr h hf ⊥
  rw [enter,Relay.send_bot, Obj.Sub.pow, Obj.Sub.pi_bot, Hom.preimage_bot] at a
  rw [← z.lit.probe_zero h f]
  exact a

/-- High-solo bottom bill scales to middle-chorus bottom bill (through middle precision). -/
theorem transfer_cash (h : z.M.Client c) (hf : z.M.Filled c f) :
    Ej 12 * (z.H.costCart c f ⊥).val =ₐ[z.M.G.v] (z.M.costCart c f ⊥).val := by
  have a := z.toll_cash h hf
  rw [z.toll_floor h f,Scale.R.val_mul] at a
  have b : Ej 12 * (z.H.costCart c f ⊥).val =ₐ[z.M.G.v]
      (z.H.G.res (Ej 12)).val * (z.H.costCart c f ⊥).val := by
    change _ - _ ≺ₐ[_] 1
    rw [←sub_mul]; rtrop
  rtrop

end Roost
end OAI.NumberTheory.EllipticRank.Desk
