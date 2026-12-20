module
public import OAI.NumberTheory.EllipticRank.Arrow.Jam
public import OAI.NumberTheory.EllipticRank.Arrow.Little
public import OAI.NumberTheory.EllipticRank.Arrow.Keeps

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting.Showpiece
open OAI.NumberTheory.RankCircuits NSA Growth
open Performance Arrow Square
set_option synthInstance.maxSize 4096

open HX Obj
attribute [local implicit_reducible] Knobs.prod Knobs.pi

variable {z : Playhouse} (b : Showpiece z) (v : View)

/-- Solo plate section as a subobject of booth. -/
abbrev pit (x : ℝˢ) : (z.box v).Sub := (z.box v).subzone ((b.plates v .solo).v x)
@[legal] theorem legal_pit : Legal (b.pit v) := by unfold pit; legal

abbrev _root_.OAI.NumberTheory.EllipticRank.Casting.Playhouse.soloBand (z : Playhouse) (v : View) :
    Housing.Action (z.showing v).env (z.showing v).stock (z.box v) :=
  z.band v .solo

namespace Signed

variable {b} {t : Souvenirs z} (s : b.Signed t)
include s

theorem stable {x} (hx : (z.raw v).Width x) :
    (z.soloBand v).Stable (b.pit v x) :=
  fun k => z.keeps_pin v (s.sharp v hx) k _ (s.solo v hx)

/-- Section action by restriction (stable by sharp-mask presentation). -/
def session {x} (hx : (z.raw v).Width x) :
    Housing.Action (z.showing v).env (z.showing v).stock ((b.plates v .solo).V x) :=
  (z.soloBand v).sub (b.pit v x) (s.stable v hx)

theorem spark {x} (hx : (z.raw v).Width x)
    {a tol} (h : (z.showing v).Ready tol a) (nn : 0 ≤ tol) (mod : v.level.Mod tol) :
    ((s.session v hx).gate a).ker.dim ≤ v.level.res tol * (z.box v).dim :=
  ((z.soloBand v).ker_sub_le (b.pit v x) (.inr a) (s.stable v hx)).trans
    (z.beat_active v .solo h nn mod)

variable (k : (z.showing v).Key)

abbrev op {x} (hx : (z.raw v).Width x) := (s.session v hx).atKey k

theorem legal_op : Legal (fun x hx => s.op v k (x := x) hx) := by
  change Legal (fun x hx => (z.soloBand v).atSub (b.pit v x) k (s.stable v hx))
  suffices ∀ f : (U : (z.box v).Sub) → (z.soloBand v).Stable U → (U.obj ⟶ₕ U.obj),
      Legal f → Legal (fun x hx => f (b.pit v x) (s.stable v hx)) from
    this (fun U e => (z.soloBand v).atSub U k e) ((z.soloBand v).legal_atSub k)
  intro f h; legal

theorem links {x y} (hx : (z.raw v).Width x) (hy : (z.raw v).Width y)
    (f : (b.plates v .solo).V x ⟶ₕ (b.plates v .solo).V y)
    {u} (hu : (z.showing v).Sharp u) (e : f.graph.zone = z.pins v u) :
    f.Links (s.op v k hx) (s.op v k hy) := by
  refine (z.soloBand v).links_of_billboard (b.pit v x) (b.pit v y) k
    (s.stable v hx) (s.stable v hy) f ?_
  apply z.keeps_pins v hu k
  exact (Hom.zone_billboard (U := b.pit v x) (V := b.pit v y) f).trans e

/-- Each key of these actions gives a symmetry. Uses intertwining for struts,
and graph invariance (by sharp-mask presentation) for eligible evaluations
and branches. -/
def jam : Jam (b.plates v .solo) (b.grid v .solo) where
  op := s.op v k
  legal_op := s.legal_op v k
  clean {x} hx := by
    have := (z.raw v).g_small
    exact (z.soloBand v).sub_weight (b.pit v x) k (s.stable v hx)
      (z.gauge v).ht_isWeight (z.ht_beat v .solo k) ((b.plates v .solo).ht_v x)
  strut {x y M} hx hy d :=
    (z.soloBand v).links_of_map (b.pit v x) (b.pit v y) k
      (s.stable v hx) (s.stable v hy) d (z.beat_bank v .solo k M)
  ev hs hx hy :=
    s.links v k hx hy _ (s.ev v hs hx).sharp (s.ev v hs hx).solo
  br hs ha :=
    s.links v k hs.mu hs.mu _ (s.br v hs ha).sharp (s.br v hs ha).solo

end Signed
end OAI.NumberTheory.EllipticRank.Casting.Showpiece
