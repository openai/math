module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Ferry
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Outfit
import OAI.NumberTheory.Langlands.LatticeModifications.Couture.RankDress.Sew
import OAI.NumberTheory.Langlands.SpoolSupply

/-!
# Staffing and berth credentials

All ships have contractible reserve locations at fixed banks through
their berth. In chambers, the berth also preserves boolean operations.
Here we certify that and spool the rotor supply needed to staff these
actors.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

open Diagonal LatticeModifications
open scoped Ac

variable {S : Store.{0}}

structure Lots (r t : S.Region) : Prop where
  here : S.Bank r
  there : S.Bank t
  separate : Disjoint r t
  room : S.Bank (r ⊔ t)ᶜ

variable {B : ChartBook S}

section
variable {K : Ac.{0}} [Tensor K] {P Q : WireSys K}

namespace Ship

structure Berth (x : Ship S P) (r : S.Region) : Prop where
  seed : x.seed = x.loc r
  bank {a} : S.Bank a → x.a.B.S.Bank (x.loc a)
  apart {a b} : Disjoint a b → Disjoint (x.loc a) (x.loc b)

structure Other (x : Ship S P) (r t : S.Region) : Prop extends x.Berth r where
  test : x.test = x.loc t
  bot : x.loc ⊥ = ⊥
  sup (a b) : x.loc (a ⊔ b) = x.loc a ⊔ x.loc b
  inf (a b) : x.loc (a ⊓ b) = x.loc a ⊓ x.loc b
  compl (a) : x.loc aᶜ = (x.loc a)ᶜ

theorem Other.lots {x : Ship S P} {r t} (ho : x.Other r t) (hl : Lots r t) :
    Lots x.seed x.test := by
  rw [ho.seed,ho.test]
  refine ⟨ho.bank hl.here,ho.bank hl.there,ho.apart hl.separate,?_⟩
  rw [← ho.sup,← ho.compl]
  exact ho.bank hl.room

end Ship

namespace Harbor

variable {M : PackOn B K} {σ : SpoolData K}
    [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Reamp.{0}]
    [QLinear K] {d : Harbor M P Q σ}

theorem other {x} (hx : d.Crew x) : x.Other d.seed d.test := by
  cases hx with
  | south | north => exact ⟨⟨rfl,id,id⟩,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl⟩
  | vert =>
    exact ⟨⟨rfl,
      fun h => (d.s.U.store_bank _ _).mpr (.of_forall fun _ => h),
      fun h => (d.s.U.cls_disjoint _ _).mpr (.of_forall fun _ => h)⟩,rfl,rfl,
      fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl⟩
  | polar A =>
    exact ⟨⟨rfl,
      fun h => ((extent d.s A).store_bank _ _).mpr (.of_forall fun _ => h),
      fun h => ((extent d.s A).cls_disjoint _ _).mpr (.of_forall fun _ => h)⟩,rfl,rfl,
      fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl⟩

open Spigot

variable (s : Stage σ S)

omit [Wires.ExtensionKit] [Serre.Available] [Brew] [Reamp] [QLinear K] in section

private theorem thick_rank : IsRank (thickness s).mass where
  nonneg := (thickness s).nonneg
  bip := (thickness s).add
  tensor := (thickness s).mul
  iso {X Y} e := (s.weight X).symm.trans ((s.D.W.rank_iso e).trans (s.weight Y))

private theorem thick_supply (hr : IsRank σ.mass) (hv : Supply σ.mass) :
    Supply (thickness s).mass :=
  s.U.spool_supply _ (fun _ => hr) (fun _ => hv)

open Filter in
theorem weight_yacht {L : Type} (A : UFrame L) (X) :
    (Pier.mass s A).mass (yacht s A X) = σ.mass X :=
  (tendsto_nhds_unique (A.tendsto_spoolMass _ (yacht s A X)) tendsto_const_nhds).trans
    ((s.weight _).symm.trans (s.rank_root X))
end

theorem polar_rank (h : d.Ready) {L : Type} (A : UFrame L) (X) :
    (d.polar A).a.B.rank ((d.polar A).wire X) = σ.mass X :=
  ((h.built A).gauge (yacht d.s A X)).trans (weight_yacht ..)

theorem polar_supply (h : d.Ready) {L : Type} (A : UFrame L)
    (hr : IsRank σ.mass) (hv : Supply σ.mass) :
    Supply (d.polar A).a.B.rank :=
  Supply.ofSurj (d.polar A).inc (r := (Pier.mass d.s A).mass) (h.built A).gauge
    (d.polar A).bij.surjective
    (A.spool_supply _ (fun _ => thick_rank d.s) fun _ => thick_supply d.s hr hv)

variable (d)

theorem vert_rank (X) : d.vert.a.B.rank (d.vert.wire X) = σ.mass X :=
  d.s.rank_root X

theorem vert_supply (hr : IsRank σ.mass) (hv : Supply σ.mass) :
    Supply d.vert.a.B.rank :=
  Supply.ofSurj d.vert.inc d.s.weight d.vert.bij.surjective (thick_supply d.s hr hv)

end Harbor
end

namespace Harbor
open Spigot

variable {D : Backdrop} {P Q : WireSys D.N}
    {M : PackOn B D.N.op} {σ : SpoolData D.N.op}
    [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Reamp.{0}]
    [QLinear D.N.op] {d : Harbor M P.op Q.op σ}

theorem staffed {F : Type} [Field F] [NumberField F] {Z : FieldSetup F}
    {g : Foundry D Z} (s : g.Shop) (on : g.costumer.On)
    (hm : P.op.mass = g.rank) (he : σ.mass = g.rank)
    (h : d.Ready) (hl : Lots d.seed d.test) {x} (hx : d.Crew x) :
    (x.actor s).Staffed := by
  have l := (other hx).lots hl
  have hr : IsRank σ.mass := he.symm ▸ on.rank
  have hv : Supply σ.mass := by rw [he]; exact fun _ => ⟨_,on.rotor _⟩
  cases hx with
  | south => exact d.g.staffed _ _ s on hm hl.here hl.there hl.separate hl.room
  | north =>
    have j := d.h.staffed _ _ s on ((funext d.i.mass_eq).trans hm)
      hl.here hl.there hl.separate hl.room
    exact ⟨j.rank,l.here,l.there,l.separate,l.room,j.supply⟩
  | polar A =>
    exact ⟨fun X => (polar_rank h A X).trans (congrFun he X),
      l.here,l.there,l.separate,l.room,polar_supply h A hr hv⟩
  | vert =>
    exact ⟨fun X => (d.vert_rank X).trans (congrFun he X),
      l.here,l.there,l.separate,l.room,d.vert_supply hr hv⟩

end Harbor
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest
