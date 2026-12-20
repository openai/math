module
public import OAI.NumberTheory.EllipticRank.Desk.Threshold
public import OAI.NumberTheory.EllipticRank.Flux.Target
public import OAI.NumberTheory.EllipticRank.Rebase.Bind
public import OAI.NumberTheory.EllipticRank.Desk.Score

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Desk
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq HX Casting Square
set_option synthInstance.maxSize 4096

attribute [local implicit_reducible] Knobs.prod Knobs.pi

namespace Roost
open FQ
variable (z : Roost) {x y : ℝˢ} {s : Slot}
attribute [local implicit_reducible] Params.ports Params.loft Params.basic Params.bigger Params.cuff
open Flux

lemma extend_inf (Y V) : z.extend (Y ⊓ V) = z.extend Y ⊓ z.extend V := by
  have ee : z.enter (Y ⊓ V) = z.enter Y ⊓ z.enter V := Relay.send_inf ..
  unfold extend Marquee.spread
  rw [ee, ←Obj.Sub.zone_inf, ←Hom.image_inf_preimage,
    z.lit.digits_inj.preimage_image]
  congr 2
  have : z.M.G.Small (HFin z.lit.W) := Scale.small_hFin z.lit.canopy.mod
  exact Obj.Sub.pi_inf (A := fun _ : HFin z.lit.W => z.M.V 1) (U := fun _ => z.enter Y) (V := fun _ => z.enter V)

attribute [local implicit_reducible] Span.sheets
section
open Obj
variable {p : Plates true} [Rooted p] (b : Span p)
variable {U V : p.C.Zone p.w}

lemma reb_v : b.sheets.v 1 = (b.U ⊓ p.v 1) ⊔ b.L := by
  change _ ⊓ p.v (min p.ledge (max 0 1)) ⊔ _ = _
  rw [max_eq_right (by trop), min_eq_right (by trop)]

lemma reb_restrict_lo : b.sheets.restrict b.L 1 = ⊥ :=
  Sub.zone_injective (by rw [b.sheets.zone_restrict_of (U := b.L) le_rfl]; exact inf_eq_left.mpr (b.sheets.V 1).le)

lemma reb_restrict_hi : b.sheets.restrict b.U 1 = ⊤ :=
  Sub.zone_injective (by
    rw [b.sheets.zone_restrict_of b.le, inf_eq_right.mpr ?_]
    · rfl
    · rw [reb_v]; exact sup_le inf_le_left b.le)

lemma reb_restrict_inf (h : b.L ≤ U) (k : b.L ≤ V) :
    b.sheets.restrict (U ⊓ V) 1 = b.sheets.restrict U 1 ⊓ b.sheets.restrict V 1 :=
  Sub.zone_injective (by
    rw [b.sheets.zone_restrict_of (le_inf h k),Sub.zone_inf,

      b.sheets.zone_restrict_of h,b.sheets.zone_restrict_of k,inf_inf_inf_comm U (b.sheets.v 1),inf_idem])

/-- Between span endpoints, length of a restriction to rebased unit tape is given by
difference of masses in original tape. -/
lemma reb_restrict_dim (h : b.L ≤ U) (k : U ≤ b.U) :
    (b.sheets.restrict U 1).dim = p.mass U - p.mass b.L := by
  unfold Sheets.mass Sub.dim
  rw [b.sheets.zone_restrict_of h,p.toSheets.zone_restrict,p.toSheets.zone_restrict,reb_v]
  change (U ⊓ (_ ⊔ b.L)).dim - b.L.dim = _
  rw [inf_comm U,sup_comm _ b.L, sup_inf_assoc_of_le _ h,
    inf_comm b.U, inf_assoc,inf_eq_right.mpr k,inf_comm (p.v 1)]
  have e := b.L.dim_inf_add_sup (U ⊓ p.v 1)
  rw [←inf_assoc,inf_eq_left.mpr h] at e
  linarith

lemma reb_dim : (b.sheets.V 1).dim = b.amount := by
  rw [←Sub.dim_top, ←reb_restrict_hi, reb_restrict_dim b b.le le_rfl]; rfl

end

open OAI.NumberTheory.RankCircuits.XTR

/-- A successful consultation of Flux. -/
structure Hit (p : Concert) where
  t : Template z.H.C
  reads : Reads p t
  room : z.total.Sector
  lower : z.ask.Sync room.lo
  upper : z.ask.Sync room.hi
  size : 1 ≤ room.obj.dim
  pay : ∀ j, z.ask.price j room.hi - z.ask.price j room.lo ≤ 10 * z.ask.target j * room.obj.dim
  x : t.N → room.obj.Sub
  legal : Legal x
  sync (i) : z.ask.Sync (room.up (t.emit x i))
  cheap : t.penalty x ≤ room.obj.dim / 100

attribute [legal] Hit.legal

/-- The flux answer applied to a readable template. -/
lemma hit (music : SheetMusic) (sat : ∀ t, z.ask.Answer t) (p : Concert) :
    Nonempty (z.Hit p) := by
  obtain ⟨t,r⟩ := music (by trop) z.H.C p
  obtain ⟨s,x,l,h,a,b,c,d,e⟩ := sat t
  exact ⟨⟨t,r,s,l,h,b,a,x,c,d,e⟩⟩

namespace Hit
variable {z} {p : Concert} (d : z.Hit p)

/-- The resulting rebasing span. -/
abbrev b : Span z.M := z.span d.lower d.upper d.room.le

lemma mint : d.b.Mint z.sheet :=
  z.mint _ _ _ (d.room.dim_obj ▸ d.size)
    (fun j => d.room.dim_obj ▸ d.pay j)

/-- Transfer sector cuts into the span. -/
abbrev pass (U : d.room.obj.Sub) := z.extend (d.room.up U)
/-- Pass all emits. -/
abbrev menu (i : d.t.N) := d.pass (d.t.emit d.x i)

@[legal] lemma legal_menu : Legal d.menu := by unfold menu pass; legal

lemma pass_mono : Monotone d.pass := fun _ _ h => z.extend_mono (d.room.up_le_up.mpr h)

lemma low (U) : d.b.L ≤ d.pass U := z.extend_mono (d.room.lo_le U)
lemma high (U) : d.pass U ≤ d.b.U := z.extend_mono (d.room.le_hi U)

lemma amountCarry : Carry d.room.obj.dim d.b.amount := by
  rw [d.room.dim_obj]; exact z.amount_carry d.lower d.upper d.room.le

lemma grid : d.b.Grid z.lit.grid := z.grid_span d.lower d.upper d.room.le

variable [Rooted z.M]

/-- Seat sector cuts in the rebased unit tape. -/
abbrev seat (U) := d.b.sheets.restrict (d.pass U) 1

lemma seat_bot : d.seat ⊥ = ⊥ := reb_restrict_lo d.b
lemma seat_top : d.seat ⊤ = ⊤ := reb_restrict_hi d.b
lemma seat_mono : Monotone d.seat := fun _ _ h => d.b.sheets.restrict_mono (d.pass_mono h) _

lemma seat_inf (U V) : d.seat (U ⊓ V) = d.seat U ⊓ d.seat V := by
  rw [seat,pass,d.room.up_inf,z.extend_inf]
  exact reb_restrict_inf d.b (d.low _) (d.low _)

/-- Lengths of sector cuts survive seating (through middle precision). -/
lemma seat_dim (U : d.room.obj.Sub) : Carry U.dim (d.seat U).dim := by
  rw [seat,reb_restrict_dim d.b (d.low _) (d.high _),
    ←add_sub_cancel_right U.dim d.room.lo.dim,←d.room.dim_up]
  exact (z.dim_extend _).sub (z.dim_extend _)

end Hit
end Roost
end OAI.NumberTheory.EllipticRank.Desk
