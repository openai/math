module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cruise
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Ferry
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Personnel
import OAI.NumberTheory.Langlands.WireSys.OpBasic
import OAI.NumberTheory.Langlands.WireSys.Spec.SpecLocus
import OAI.NumberTheory.Langlands.LatticeModifications.Tailor.Cursor
import OAI.NumberTheory.Langlands.LatticeModifications.Tender.Hull

/-!
# Heading

A useful precursor to shop availability. Often our passive crossings
come from a specified family of answers (either stationary or from
reading the passive terrain). At a given year, validity requires
both passive and active clearance.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

open LatticeModifications Costume Emission Filter

variable {B : Backdrop} {P Q R : WireSys B.N} {Ω : Store.{0}}
    {I J K : Type} {U : UFrame I} {V : UFrame J} {W : UFrame K}
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {g : Foundry B S}

structure Heading (P Q : WireSys B.N) (J : Type) where
  call (j : J) {X : B.N} : P.pred X → Q.pred X

def Heading.still (P : WireSys B.N) (J : Type) : Heading P P J :=
  ⟨fun _ _ x => x⟩

def Heading.after (u : Heading P Q J) (f : K → J) : Heading P Q K :=
  ⟨fun k => u.call (f k)⟩

abbrev Heading.op (u : Heading P Q J) (j : J) {X}
    (p : P.op.pred X) : Q.op.pred X :=
  Q.toOp _ (u.call j ((P.toOp X.unop).symm p))

namespace Cruise

variable {x : Ship Ω P.op} {y : Ship Ω Q.op}
    {v : I → x.View} {w : J → y.View} {b : U.Branch V}

structure Sound (d : Cruise x v y w b) (u : Heading P Q J) (i : I) : Prop where
  leg : (d.leg i).Safe (b.over i) u.op
  valid : (d.cross i).Valid (b.over i)
  calls {X} (a : P.pred X) : (d.cross i).rel a (fun j => u.call j a)

variable {d : Cruise x v y w b} {u : Heading P Q J} {i : I}

theorem Sound.synchronized (h : d.Sound u i) (s : g.Shop)
    {X : B.N} {a : P.pred X} {c}
    (hc : (d.cross i).rel a c) :
    (d.tour s i).wind.Tracks X.op ((x.special (v i)).sp (P.toOp _ a))
      (fun j => (y.special (w j)).sp (Q.toOp _ (c j))) := by
  apply (Leg.valid_wind s (d.cross i) h.leg).junction.close
    (Leg.sends s (d.cross i) h.leg (P.toOp _ a))
  refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_)
    (h.valid.same (h.calls a) hc)
  exact le_trans ((y.special (w j)).dist_sp_le
    (Q.toOp _ (u.call j a)) (Q.toOp _ (c j))) (Q.dist_toOp ..).le

variable {I' J' : Type} {U' : UFrame I'} {V' : UFrame J'} {b' : U'.Branch V'}
    {σ : I' → I} {ρ : J' → J}

theorem Sound.square {e : Cruise x (v ∘ σ) y (w ∘ ρ) b'} {i}
    (h : d.Sound u (σ i)) (h' : e.Sound (u.after ρ) i)
    (hρ : Tendsto ρ (b'.over i).f (b.over (σ i)).f)
    (twin : Leg.Twin ρ (d.leg (σ i)) (e.leg i)) :
    d.Square e i where
  cross hp := h'.valid.close (h'.calls _) ((h.valid.same (h.calls _) hp).comp hρ)
  twin := twin

section

variable {y : Ship Ω P.op} {z : Ship Ω Q.op}
    {w : J → y.View} {t : K → z.View} {c : V.Branch W}
    {d : Cruise x v y w b} {e : Cruise y w z t c}
    {f : Cruise x v z t (b.trans c)} {u : Heading P Q K}

theorem Sound.angle (hd : d.Sound (.still ..) i)
    (he : ∀ᶠ j in (b.over i).f, e.Sound u j)
    (hf : f.Sound u i)
    (triangle : Leg.Triangle (c.intoAfter (b.over i)) (d.leg i) e.leg (f.leg i)) :
    d.Angle e f i where
  triangle := triangle
  cross {X a m n} hp hq := by
    let B := c.intoAfter (b.over i)
    have hv : ((d.cross i).branch B e.cross).Valid ((b.trans c).over i) :=
      hd.valid.branch B (he.mono fun _ h => h.valid)
    exact hf.valid.close (hf.calls _) (hv.same
      (WireSys.Junction.rel_branch B (hd.calls a) (he.mono fun _ h => h.calls a))
      (WireSys.Junction.rel_branch B hp hq))

/-- Once the active legs are set to the stitched ones,
the remaining clearance test is purely passive. -/
theorem Sound.stitch (hd : d.Sound (.still ..) i)
    (he : ∀ᶠ j in (b.over i).f, e.Sound u j)
    (active : f.leg i = (d.leg i).stitch (c.intoAfter (b.over i)) e.leg)
    (valid : (f.cross i).Valid ((b.trans c).over i))
    (calls : ∀ X (a : P.pred X), (f.cross i).rel a (fun k => u.call k a)) :
    f.Sound u i where
  leg := active.symm ▸ Leg.stitch_safe _ hd.leg (he.mono fun _ h => h.leg)
  valid := valid
  calls := calls _

end

section

variable {y : Ship Ω P.op} {w : J → y.View}

@[instance_reducible]
def still (b : U.Branch V) (f : ∀ i, Leg x (v i) y w) :
    Cruise x v y w b where
  leg := f
  cross i := WireSys.facet (b.over i) (fun _ => .id _)

theorem still_sound [RankQuotients.{0}] {f : ∀ i, Leg x (v i) y w}
    (hf : (f i).SelfSafe (b.over i)) :
    (still b f).Sound (.still ..) i where
  leg := hf
  valid := WireSys.Crystal.valid (WireSys.crystal_emb _ (fun _ => WireSys.Emb.id _))
  calls a := WireSys.facet_own _ _ a

end
end Cruise
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

/-!
# Handoff at a chamber

Rendering a ferry with the stationary passive crossing.
Entry to another cruise through such a ferry is a convenient test
using only a final passive drop, provided both cruises individually
are sound on the same heading. This already furnishes a triangle
certificate for the legs.

-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

open LatticeModifications Costume Emission Filter

variable {B : Backdrop} {P Q R : WireSys B.N} {Ω : Store.{0}}
    {I J K : Type} {U : UFrame I} {V : UFrame J} {W : UFrame K}
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {g : Foundry B S}

namespace Ferry

variable {x y z : Ship Ω P.op}
    {v : I → x.View} {w : J → y.View} {t : K → z.View}
    {b : U.Branch V} {c : V.Branch W}
    (f : Ferry x v y w b)

@[instance_reducible]
def cruise := Cruise.still b f.leg

abbrev shift [Serre.Available.{0}] (s : g.Shop) :=
  f.cruise.shift s

variable {f}

theorem OK.sound [RankQuotients.{0}] (hf : f.OK) :
    ∀ᶠ i in U.f, f.cruise.Sound (.still ..) i :=
  (show ∀ᶠ i in U.f, (f.leg i).SelfSafe (b.over i) from hf).mono fun _ hi =>
    Cruise.still_sound hi

private theorem angle
    {r : Ferry y w z t c} {k : Ferry x v z t (b.trans c)}
    (h : f.Triangle r k) :
    ∀ᶠ i in U.f, f.cruise.Angle r.cruise k.cruise i := by
  unfold Ferry.Triangle at h
  filter_upwards [h] with i hi
  refine ⟨?_,hi⟩
  intro X a m n hp hq
  exact WireSys.facet_branch (S := P) (P := fun _ => P) (Q := fun _ => P) (f := fun _ => .id _)
    (g := fun _ _ => .id _) (X := X) (p := a) (x := m) (y := n) (c.intoAfter (b.over i)) hp hq

theorem Triangle.chains [TicketKit] [Serre.Available.{0}]
    {r : Ferry y w z t c} {k : Ferry x v z t (b.trans c)}
    (h : f.Triangle r k) {s : g.Shop}
    (hf : f.cruise.Fair s) (hr : r.cruise.Fair s) (hk : k.cruise.Fair s) :
    (f.shift s).Chains (r.shift s) (k.shift s) :=
  Cruise.chains hf hr hk (angle h)

variable {z : Ship Ω Q.op} {t : K → z.View}
    (f) (r : Cruise y w z t c)
    (cross : I → P.Junction (fun _ : K => Q))

@[instance_reducible]
def transfer : Cruise x v z t (b.trans c) where
  leg i := (f.leg i).stitch (c.intoAfter (b.over i)) r.leg
  cross := cross

variable [RankQuotients.{0}] {f r cross}
    {u : Heading P Q K} {i : I}
    (hf : (f.leg i).SelfSafe (b.over i))
    (hr : ∀ᶠ j in (b.over i).f, r.Sound u j)
include hf hr

theorem transfer_sound
    (valid : (cross i).Valid ((b.trans c).over i))
    (calls : ∀ X (a : P.pred X), (cross i).rel a (fun k => u.call k a)) :
    (f.transfer r cross).Sound u i :=
  Cruise.Sound.stitch (d := f.cruise) (Cruise.still_sound hf) hr rfl valid calls

theorem transfer_angle (h : (f.transfer r cross).Sound u i) :
    f.cruise.Angle r (f.transfer r cross) i := by
  apply Cruise.Sound.angle (Cruise.still_sound hf) hr h
  intro X a
  obtain ⟨m,hm⟩ := (Leg.valid hf.fresh.valid).lifts a
  let g := c.intoAfter (b.over i)
  obtain ⟨n,hn⟩ := WireSys.Junction.lifts_branch g
    (hr.mono fun _ hh => Leg.valid hh.leg.fresh.valid) m
  exact ⟨_,_,hm,hn,Leg.stitch_line g (hr.mono fun _ hh => hh.leg.fresh) hm hn⟩

end Ferry
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

/-!
# Inspecting tours

Cursor test and deployment over a common foundry. A registrar grants
approval to any sound tour between ships with proper berths and keys.
This yields the license (regardless of era availability).

-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

open LatticeModifications Costume Emission Filter

variable {B : Backdrop} {P Q : WireSys B.N} {Ω : Store.{0}}
    {I J : Type} {U : UFrame I} {V : UFrame J}
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {g : Foundry B S}

structure Ship.Pass (x : Ship Ω P.op) (s : g.Shop) (r : Ω.Region) : Prop where
  key : x.tailor.Key s
  berth : x.Berth r

namespace Harbor

variable {D : ChartBook Ω} {M : PackOn D B.N.op} {σ : SpoolData B.N.op}
    [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Reamp.{0}]
    [QLinear B.N.op]

structure Register (d : Harbor M P.op Q.op σ) (s : g.Shop) : Prop where
  ready : d.Ready
  on : g.costumer.On
  lots : Lots d.seed d.test
  key : ∀ x, d.Crew x → x.tailor.Key s

variable {d : Harbor M P.op Q.op σ} {s : g.Shop}

theorem Register.pass (h : d.Register s) {x} (hx : d.Crew x) :
    x.Pass s d.seed :=
  ⟨h.key x hx,(other hx).toBerth⟩

end Harbor
namespace Cruise

variable {x : Ship Ω P.op} {y : Ship Ω Q.op}
    {v : I → x.View} {w : J → y.View} {b : U.Branch V}
    {d : Cruise x v y w b} {u : Heading P Q J} {i : I}

theorem Sound.fine (h : d.Sound u i) (on : g.costumer.On)
    {r t : Ω.Region} (hl : Lots r t)
    {s : g.Shop} (hx : x.Pass s r) (hy : y.Pass s r) :
    d.Fine s i := by
  have valid := Leg.valid_wind s (d.cross i) h.leg
  have cursor : Tailor.Cursor s x.tailor (v i) (Y := fun _ => Q)
      (fun _ => y.tailor) w (d.tour s i) (d.cross i) :=
    ⟨rfl, fun {X _ _} hp => h.synchronized s (X := X.unop) hp⟩
  refine
    { fresh := h.leg.fresh
      avail :=
        { on := on
          shine := ⟨s.glaze,hx.key.shiny,.of_forall fun _ => hy.key.shiny⟩
          valid := valid
          fidelity := Leg.fidelity s (d.cross i) h.leg hl.here hl.there
            (hy.berth.apart hl.separate)
          seeds := Leg.seeds s (d.cross i) h.leg hl.here hx.berth.seed hy.berth.seed
          works := Tender.reel_works h.valid
          reads := fun ha => (cursor.reads_signs _ h.valid valid hx.key
            (.of_forall fun _ => hy.key) ha).1
          signs := fun ha => (cursor.reads_signs _ h.valid valid hx.key
            (.of_forall fun _ => hy.key) ha).2 } }

end Cruise
namespace Harbor.Register

variable {D : ChartBook Ω} {M : PackOn D B.N.op} {σ : SpoolData B.N.op}
    [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Reamp.{0}]
    [QLinear B.N.op]
    {d : Harbor M P.op Q.op σ} {s : g.Shop}

theorem fair [RankQuotients.{0}] (h : d.Register s)
    {x y} (hx : d.Crew x) (hy : d.Crew y) {v w} {b : U.Branch V}
    {f : Ferry x v y w b} (ok : f.OK) :
    f.cruise.Fair s :=
  ok.sound.mono fun _ hi => hi.fine h.on h.lots (h.pass hx) (h.pass hy)

end Harbor.Register
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest
