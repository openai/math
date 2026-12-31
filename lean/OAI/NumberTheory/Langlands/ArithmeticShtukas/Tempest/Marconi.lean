module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Vertical
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Reflection

/-!
# Raw readout

This file gives active readout from the vertical chamber to an
actual cloud (earth). The `PortCall` is the actor, with the necessary
joints. The `speaker` specifies an answer procedure on a raw cut at
one width. Given a speaker per angle we can define a leg. Crucially,
that definition never depends on the forecasts (even for a total
width observable which is correct only eventually).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

open Filter Diagonal
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}}
    {B : ChartBook S} {M : PackOn B K} {P Q : WireSys K} {σ : SpoolData K}

variable [Wires.ExtensionKit.{0,0}]

/-- Cloud actor ingredient. -/
structure PortCall (S : Store.{0}) (R : WireSys K) where
  A : Cloud
  [linear : QLinear A.C]
  wire : TFun K A.N
  loc : S.Region → A.S.Region
  seed : A.S.Region
  test : A.S.Region
  special (v : SpanWidth) : R.Spec ((steamer A wire).port v).sys

attribute [instance] PortCall.linear

variable {R : WireSys K}

@[instance_reducible]
def PortCall.ship (o : PortCall S R) : Ship S R where
  toDavit := steamer o.A o.wire
  loc := o.loc
  seed := o.seed
  test := o.test
  special := o.special

namespace Harbor

variable [Serre.Available.{0}] [Brew] [Reamp.{0}]
    [QLinear K] (d : Harbor M P Q σ)
    (o : PortCall S R)

abbrev Call := Speaker d.G o.A o.wire

variable {I : Type} (U : UFrame I)
    (ζ : I → d.s.I) (p : I → d.Call o) (v : SpanWidth) (w : I → SpanWidth)

@[instance_reducible]
def relay : Leg d.vert v o.ship w :=
  ⟨flare d.sky v.property U ζ p (w := rates w) (fun i => (w i).property)⟩

structure Current (q : I → ℝ) : Prop where
  lit : ∃ ℓ, ∃ b : Bulb σ d.G p q ℓ, ∃ ha : Tendsto ζ U.f d.s.U.f,
    (∃ e, b.On ha d.sky e) ∧ (∀ r, ℓ r ≤ o.loc r)
  bank (r) : S.Bank r → o.A.S.Bank (o.loc r)

def Tuned (z : I → ∀ {X}, P.pred X → R.pred X) : Prop :=
  ∀ X (a : P.pred X) (i) (t : SpanWidth),
    (p i).call t.property (d.amp a) = (o.ship.signal t).sp (z i a)

def Ratio (q : I → ℝ) : Prop :=
  ∀ᶠ i in U.f, (w i).val = q i * v.val

abbrev Heard :=
  Aglow d.sky v.property U ζ p (w := rates w) (fun i => (w i).property)

variable {d o U ζ p v w}
    (h : d.Ready) {q : I → ℝ}
    (hc : d.Current o U ζ p q) (hw : Ratio U v w q)
include h hc hw

omit [QLinear K] in
theorem heard : d.Heard o U ζ p v w := by
  obtain ⟨_,_,_,⟨_,on⟩,_⟩ := hc.lit
  exact Bulb.aglow on hw h.sky

theorem relay_fresh : (d.relay o U ζ p v w).Fresh U where
  valid := (heard h hc hw).valid
  guards r hr := by
    obtain ⟨_,_,_,⟨_,on⟩,le⟩ := hc.lit
    exact Bulb.flare_guards on hw h.sky r _ (le r) (hc.bank r hr)

theorem relay_safe {z} (hz : d.Tuned o p z) :
    (d.relay o U ζ p v w).Safe U z where
  fresh := relay_fresh h hc hw
  signal a := by
    simp_rw [d.vert_signal, ← hz _ _]
    exact (heard h hc hw).cut h.sky _

section
variable (d o U ζ p v w)
abbrev Reveals {X Y} (f : d.s.D.W.Mat (d.s.root X) (d.s.root Y))
    (k : I → o.A.W.Mat (o.wire X) (o.wire Y)) :=
  (d.relay o U ζ p v w).Line (d.s.D.W.coeff f v).range
    (fun i => (o.A.W.coeff (k i) (w i)).range)

end

theorem reveals_down {X Y f k}
    (hr : d.Reveals o U ζ p v w (X := X) (Y := Y) f k)
    {v' : SpanWidth} (le : v'.val ≤ v.val)
    {w'} (hw' : Ratio U v' w' q) :
    d.Reveals o U ζ p v' w' f k := by
  obtain ⟨_,_,_,⟨_,on⟩,_⟩ := hc.lit
  exact Bulb.flare_down on hw h.sky v'.property le _ hw' f k hr

omit hc hw


theorem relay_twin {J : Type} (V : UFrame J) (ρ : J → I) :
    Leg.Twin ρ (d.relay o U ζ p v w) (d.relay o V (ζ ∘ ρ) (p ∘ ρ) v (w ∘ ρ)) := by
  intro X x
  obtain ⟨_,hc⟩ := h.sky.coverage _ _ x
  exact ⟨_,flare_line _ _ _ _ _ _ hc,flare_line _ _ _ _ _ _ hc⟩

variable {J : Type} {V : UFrame J}
    (b : U.Branch V) {p : J → d.Call o} {r : J → SpanWidth} {ξ : I → J → d.s.I}
    (hb : ∀ᶠ i in U.f, d.Heard o (b.over i) (ξ i) p (w i) r)
include hb

theorem again_relay {a : J → d.s.I}
    (ha : Tendsto ζ U.f d.s.U.f) (he : ∀ᶠ i in U.f, (w i).val = v.val)
    (join : ∀ᶠ i in U.f, ∀ᶠ j in (b.over i).f, a j = ζ i) :
    Leg.Triangle b (d.again U w v ζ)
      (fun i => d.relay o (b.over i) (ξ i) p (w i) r) (d.relay o V a p v r) := by
  intro X x
  obtain ⟨_,_,h₁,h₂,h₃⟩ := playthrough (V := V) v.property (w := rates w)
    (fun i => (w i).property) h.sky ha he b.over p (r := rates r)
    (fun j => (r j).property) a ξ join hb x
  exact ⟨_,_,h₂,h₃,h₁⟩

end Harbor
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest
