module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Regatta
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Cairn
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.PGKit

/-!
# Horizontal transport of patron signals at recore

The recore operation `swirl` is indexed by an independent target bundle, and
only the *equation* saying this is the repaint licenses comparison with the
literal courier duct. We transport the whole duct witness through that
equation before using stability of patrons to get strict transmission.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open _root_.Filter LatticeModifications
open scoped Ac

open PIT Supply Place Display Lander Alps Coat

set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory DG

private theorem linked {J G H H' : Graph} {C D : Type*} [Category* C] [Category* D]
    (p : Pigeon G H) (u : (H.box J).Rep C)
    (q : Pigeon G H') (v : (H'.box J).Rep D) (F : C ⥤ D)
    (j : H.Map H')
    (i : Nonempty ((u.post F) ≅ v.pre (j.box (.id _))))
    (vert : j.obj ∘ p.v = q.v)
    (step : ∀ {x y} (g : G.edge x y) (a : p.paths g), ∃ b : q.paths g,
      j.map (p.den g a) ≍ q.den g b ∧ j.map (p.num g a) ≍ q.num g b) :
    Nonempty (Transmits (p.box J) u (q.box J) v F) := by
  obtain ⟨i⟩ := i
  cases q with
  | mk w s e d n =>
    change _ = w at vert
    subst w
    let A : Address p u ⟨j.obj ∘ p.v,s,e,d,n⟩ v F :=
      { iso := fun x t => Graph.Rep.isoAt i (p.v x,t)
        vert := fun x _ _ k => i.hom.naturality (.vertical (p.v x) k) }
    refine ⟨A.transmits ?_⟩
    intro x y g a t
    obtain ⟨b,r,r'⟩ := step g a
    refine ⟨b, ?_, ?_⟩
    · rw [← eq_of_heq r]
      exact i.hom.naturality (.horizontal _ t)
    · rw [← eq_of_heq r']
      exact i.hom.naturality (.horizontal _ t)

namespace Atlas
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {B : Backdrop} [QLinear B.N]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {x : Atlas F B U V} {k : x.Voyages} {n : x.Fleet} {T : I → Tray}
variable [JacketKit]
variable {Fl : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Fleet B.rates x.p} {day : x.t.DayRights x.s x.l x.y Fl}

variable {μ : Mist x.l x.y x.t} {c d : Cabin}
variable {f : Face} {D : Deck V}

namespace Cache

variable (z : Cache k n T)

private theorem flotation
    (r : Cairn μ day) (ρ : d.Reindex c)
    {y : x.form d} (yr : (x.rise d).RawD x.s y)
    (e : y = repainted n ρ)
    (hc : (x.rise c).Stay x.t f D (n c)) (hy : (x.rise d).Stay x.t f D y)
    {w : x.ways c} {v : x.ways d} (rec : Policy.Recore ρ w v) :
    ∃ (q : Duct ((x.rise c).engine x.s (n c)) ((x.rise d).engine x.s y)
               (fun j => (x.t.reframe x.valid (x.host c j) ρ).obj))
      (h : q.Clear (z.hedge f c) (yr.hedge x.valid V f (x.rise d).W₀))
      (o : x.m.toPodium.Charter x.s),
      Cart.Direct _ _ (h.seeds _)
        ((z.raw c).swirl ρ yr x.valid V f (x.rise c).W₀ w v) ∧
      ∀ (a b : Aglet J) (p : Slip (x.ship n c) a b),
        q.shoot p = z.send ρ o y yr e (a := a) (b := b) p := by
  subst y
  have hv := r.bend (x := x.rise c) (r := n c) (f := f) (d := D) (k := d)
    (u := w) (w := v) (H := (x.rise c).W₀) ρ hc hy
    (Tale.thin (r := n c) hc) (.thin hy) rec
  have g : (x.rise c).Charted x.s (n c) := hv.ok
  refine ⟨_, (z.raw c).clear x.valid ρ yr g V f (x.rise c).W₀, g.charter, ?_, fun a b p => rfl⟩
  exact Eq.mpr (congrArg (Cart.Direct _ _ _)
    ((z.raw c).swirl_exact ρ x.valid V f (x.rise c).W₀ w v yr)) hv.direct

namespace Patron

lemma ripple [Horizon]
    (r : Cairn μ day) (P : z.Patron f) (st : P.Stable)
    (pa : Paints n) (stay : ∀ a, (x.rise a).Stay x.t f D (n a))
    (small : ∀ a (w : x.ways a), (z.carriage f w).Small)
    (ρ : d.Reindex c) (w : x.ways c) (v : x.ways d) (h : Policy.Recore ρ w v) :
    P.Ripple (z.carriage f w) (z.carriage f v) ((z.route day f).recore ρ w v h) := by
  have e : n d = repainted n ρ := (pa c d ρ).symm
  obtain ⟨q,j,o,u,send⟩ := flotation (f := f) z r (c := c) (d := d) (w := w) (v := v)
    ρ (z.raw d) e (stay c) (stay d) h
  constructor
  · exact (UnitPrice.iff_passport (small c w).tested (small d v).tested).mpr u.toPassport
  refine linked (P.pigeon c) (J := mapKey f) (z.carriage f w).gen
    (P.pigeon d) (z.carriage f v).gen
    ((z.route day f).recore ρ w v h).h j.graph u.gen rfl ?_
  intro a b g p
  let hd := st (c := c) (d := d) ρ o e (a := a) (b := b) (g := g) (p := p.val) p.property
  refine ⟨⟨_, hd⟩, heq_of_eq ?_, heq_of_eq ?_⟩
  · apply Hedge.Arrow.ext
    exact send (x.onwards a) (x.onwards a) p.val.peg
  · apply Hedge.Arrow.ext
    exact send (x.onwards a) (x.onwards b) p.val.num

end Patron
end Cache
end Atlas

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
