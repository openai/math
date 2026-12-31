module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Vertical
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Harbor.Broadcast

/-!
# A pickup for the polar actor

Interpret its cuts in horizontal laboratory cuts across the month-angle
horizon. Provide a junction and a way to replace by seed-supported
representatives. We state this locally (given a seed region and a cut
supported in it); no simultaneous choices are needed for validity.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Harbor

open Diagonal WireSys
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}}
    {B : ChartBook S} {M : PackOn B K} {P Q : WireSys K} {σ : SpoolData K}
    [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Reamp.{0}]
    [QLinear K]
    (d : Harbor M P Q σ)
    {X : K}

omit [QLinear K] in section
theorem read_south (x : (d.south.port ()).sys.pred X) :
    d.south.read () x = x :=
  suit_read d.g _

theorem read_north (x : (d.north.port ()).sys.pred X) :
    d.north.read () x = x :=
  suit_read d.h _

/-- Identity-on-cuts into north. -/
def fromH : d.H.sys.Emb (d.north.lab ()) :=
  (d.north.read ()).comp d.h.toPort

theorem fromH_apply (x : d.H.sys.pred X) : d.fromH x = x :=
  d.read_north x

end

variable {L : Type} (A : UFrame L)

abbrev month := extent d.s A
abbrev old := ((d.polar A).port ()).sys

theorem read_polar (x : (d.old A).pred X) :
    (d.polar A).read () x = x :=
  (d.pier A).up.canoe_read (yacht d.s A) (X := X) x

def pickup : (d.old A).Junction (fun _ : interval d.s (M := L) => d.H.sys) :=
  (d.land A (d.month A) id).junction.trimWire ((d.polar A).read ()) (fun _ => d.fromH)

theorem pickup_row (q : d.Row L X) :
    (d.pickup A).rel (d.row A q) q := by
  change (d.land A (d.month A) id).Line ((d.polar A).read () _) (fun i => d.fromH (q i))
  simp_rw [read_polar, fromH_apply]
  exact d.land_line ..

theorem pickup_special (p : P.pred X) :
    (d.pickup A).rel (((d.polar A).special ()).sp p)
      (fun _ => d.h.amp.base (d.k.sp p)) := by
  have e : ((d.polar A).special ()).sp p = d.row A (X := X) (fun _ => d.h.amp.base (d.k.sp p)) :=
    snow_special ..
  rw [e]
  exact pickup_row ..

variable {d A} (h : d.Ready)
include h

theorem pickup_valid : (d.pickup A).Valid (d.month A) :=
  (Leg.valid (land_safe h Filter.tendsto_id).fresh.valid).trimWire _ _ (fun _ _ x => ⟨x,d.fromH_apply _⟩)

theorem pickup_eq {x : (d.old A).pred X} {q : d.Row L X} (hq : (d.pickup A).rel x q) :
    x = d.row A q :=
  dist_eq_zero.mp (tendsto_nhds_unique ((pickup_valid h).tendsto_dist hq (pickup_row ..))
    (_root_.tendsto_const_nhds.congr fun _ => (dist_self _).symm))

theorem pickup_supported {x : (d.old A).pred X} {r} (hr : S.Bank r)
    (hx : ((d.polar A).a.ctrl ()).Supports ((d.polar A).loc r)
      (X := (d.polar A).wire X) x) :
    ∃ q, (d.pickup A).rel x q ∧ ∀ a, d.H.ctrl.Supports r (q a) := by
  obtain ⟨q,eq,hq⟩ := (h.built A).buffered (X := yacht d.s A X) x r hr hx
  exact ⟨q,(show x = d.row A q from eq.symm) ▸ pickup_row d A q,hq⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Harbor

/-!
# Servo equations

Wind tracks for individual tours and through their composition. For
through-reading the angles are supplied on the final index. A polar
signal is represented by its month pickup, used at the prior intermediate
month and the final angle. In particular these are *not* evaluated both
at indices chosen on the final frame independently: we use the base
map of the final branch for the month.

The outputs `reply` are cuts at the port; by definition they just
give the speaker calls when read in the laboratory.

-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

open LatticeModifications Filter

variable {B : Backdrop} {P Q R : WireSys B.N} {Ω : Store.{0}}
    {I J K : Type} {U : UFrame I} {V : UFrame J} {W : UFrame K}
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {g : Foundry B S} (s : g.Shop)

namespace Cruise

variable {x : Ship Ω P.op} {y : Ship Ω Q.op} {z : Ship Ω R.op}
    {v : I → x.View} {w : J → y.View} {t : K → z.View}
    {b : U.Branch V} {c : V.Branch W}
    (f : Cruise x v y w b) (e : Cruise y w z t c)
    (i : I)

abbrev twist : (x.port (v i)).sys.Junction (fun j => (y.port (w j)).sys) :=
  (f.tour s i).wind.junction

abbrev via := (f.twist s i).branch (c.intoAfter (b.over i)) (e.twist s)

theorem twist_iff {X} (a : (x.port (v i)).sys.pred X) (a') :
    (f.twist s i).rel a a' ↔
    (f.leg i).Line (x.read (v i) a) (fun j => y.read (w j) (a' j)) :=
  Leg.tracks ..

theorem via_of_lines {X} {a : (x.port (v i)).sys.pred X} {r m}
    (hf : (f.leg i).Line (x.read (v i) a) m)
    (he : ∀ᶠ j in (b.over i).f, (e.leg j).Line (m j) (fun k => z.read (t k) (r k))) :
    (f.via s e i).rel a r := by
  choose q hq using fun j => y.onto_read (w j) (m j)
  have ff : (f.twist s i).rel a q := by
    rw [twist_iff, funext hq]
    exact hf
  refine WireSys.Junction.rel_branch _ ff (he.mono fun j hj => ?_)
  rw [twist_iff,hq]
  exact hj

end Cruise

namespace Harbor

variable {D : ChartBook Ω} {M : PackOn D B.N.op} {σ : SpoolData B.N.op}
    [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Reamp.{0}]
    [QLinear B.N.op]
    {d : Harbor M P.op Q.op σ} (h : d.Ready)
    {L : Type} {A : UFrame L}
    (b : U.Branch V)
    {X : B.N.op}

include h in
theorem servo_pick (i : I) (η)
    {x : (d.old A).pred X} {q}
    (hq : (d.pickup A).rel x q) :
    ((d.ferryPick A b η).cruise.twist s i).rel x (fun j => q (η j)) := by
  rw [Cruise.twist_iff]
  simp_rw [read_polar, read_north, pickup_eq h hq]
  exact land_line ..

namespace Broadcast

variable {o : PortCall Ω R.op} (p : d.Broadcast o K)

def reply (k : K) (t : SpanWidth) (x : d.G.sys.pred X) :
    (o.ship.port t).sys.pred X :=
  (o.ship.read t).inv (o.ship.onto_read t) ((p.speaker k).call t.property x)

omit [QLinear B.N.op] [Reamp] in
theorem read_reply (k : K) (t : SpanWidth) (x : d.G.sys.pred X) :
    o.ship.read t (p.reply k t x) = (p.speaker k).call t.property x :=
  (o.ship.read t).app_inv (o.ship.onto_read t) _

variable {p} {c : V.Branch W}
    {a : K → d.s.I} {w : J → SpanWidth} {t : K → SpanWidth}
    {i : I}
    (hp : ∀ᶠ j in (b.over i).f, p.Row c a w t j)

include hp h

theorem servo_rise (x : (d.south.port ()).sys.pred X) :
    ((d.ferryRise b w).cruise.via s (p.decode c a w t) i).rel x
      (fun k => p.reply k (t k) x) := by
  apply Cruise.via_of_lines _ _ _ _ (high_line d _ w _)
  refine hp.mono fun j hj => ?_
  simp_rw [read_south,read_reply]
  exact (hj.heard h).cut h.sky _

theorem servo_eddy (x : (d.north.port ()).sys.pred X) :
    ((d.ferryEddy b w).cruise.via s (p.decode c a w t) i).rel x
      (fun k => p.reply k (t k) (d.t.inc.sb x)) := by
  apply Cruise.via_of_lines _ _ _ _ (low_inc h _)
  refine hp.mono fun j hj => ?_
  simp_rw [read_north,read_reply]
  exact (hj.heard h).cut h.sky _

theorem servo_dive (m : J → L)
    {x : (d.old A).pred X} {q}
    (hq : (d.pickup A).rel x q) :
    ((d.ferryDive A b w m).cruise.via s (p.decode c a w t) i).rel x
      (fun k => p.reply k (t k) (d.t.inc.sb (q ⟨m (c.base k),a k⟩))) := by
  obtain ⟨_,h₁,h₂⟩ := sleet_via (U := b.over i) (w := w) (m := m) (A := A) h q
  rw [← pickup_eq h hq, ← read_polar d A x] at h₁
  apply Cruise.via_of_lines _ _ _ _ h₁
  refine hp.mono fun j hj => ?_
  simp_rw [read_reply]
  have valid := Leg.valid (hj.sound h).leg.fresh.valid
  refine valid.congr ((hj.heard h).surf h.sky (h₂ j)) ?_
  filter_upwards [c.back j] with k e
  rw [e]

end Broadcast
end Harbor
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest
