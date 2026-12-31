module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Glow
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Exchange


import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Sight.SightAlgebra

/-!
# Bridging D to a route using heated plates
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
open Filter LatticeModifications Custodian Epic Mirror
open scoped Ac

set_option linter.unusedSectionVars false
open Lander Place Cabinet Supply

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
    [GenericKit.{0}] [VelocityKit.{0}]
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {B : Backdrop} [QLinear B.N] {m : Actual B p}
    {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {t : Timbral m} {g : Foundry B S} {s : g.Shop} {H : Fleet B.rates p}
    (w : m.Warranty s l H)
variable {Z : Finset ℕ} {σ : Type} (L : Legend l y Z σ)
    (z : Island l y)
    {I : Type} (U : UFrame I) (c : I → Cabin) (e : I → ℝ)
    (ρ : I → Badge → ℕ) (A M C : Badges)

open Chief
variable (t)
abbrev hearth := fun i => locker t (rows z c i) (e i)
abbrev dStack := fun i => (hearth t z c e i).shelf
abbrev racks := fun i => (eastLocker w (e i)).shelf

abbrev dPair (_w : m.Warranty s l H) := fun i =>
  (g.lib.map (t.here (rows z c i)).wire).mul
    (marks ρ A i) (marks ρ M i) (marks ρ C i)
abbrev ePair (_w : m.Warranty s l H) := fun i =>
  (g.lib.map m.wire).mul (marks ρ A i) (marks ρ M i) (marks ρ C i)

abbrev linkWire (g : Foundry B S) := fun i =>
  parcel (g := g) t (rows z c i) (marks ρ A i)

variable {z c}
namespace Route
variable (d : Route z c)

lemma matches_pair (v : t.Valid) (i : I) :
    (t.post v z.v.a (c i) (d.hop i)).MatchesArrow (span (e i))
      (X := linkWire t z c ρ A g i ⊗ₒ linkWire t z c ρ M g i)
      (Y := linkWire t z c ρ C g i)
      (dPair t z c ρ A M C w i) (fun _ => ePair ρ A M C w i) :=
  (t.post_mul_hom v _ _ _ _ (g.lib.v _) (g.lib.v _)).seq
    (t.post_wire v _ _ _ _ (g.lib.mul ..))

lemma currency : Currency (bill (bank t w L z U c e ρ A)) (bill (d.crate w L U e ρ A)) := by
  refine Eventually.of_forall ?_
  rintro ⟨i,j⟩
  have same : (eastStamp w (e i) (marks ρ A i)).factor =
      (stamp t w (rows z c i) (e i) (marks ρ A i)).factor :=
    (m.toPodium.stamp_factor ..).trans ((t.here _).stamp_factor ..).symm
  exact congrArg (fun x => 1 * (x * (dShed t z c i).t.unit B.gears (marks ρ A i))) same

end Route
variable (z c)
abbrev dHeat (Ea : dDust t z c e ρ A) (Eb : dDust t z c e ρ M)
    (Ec : dDust t z c e ρ C) :=
  Heat (g := fun i => (hearth t z c e i).gear) (dStack t z c e)
    (bill (bank t w L z U c e ρ A)) (bill (bank t w L z U c e ρ M))
    (dPair t z c ρ A M C w)
    (dMint t w z c e ρ A Ea) (dMint t w z c e ρ M Eb) (dMint t w z c e ρ C Ec)

variable {z c}
namespace Route
variable (d : Route z c)

abbrev heat (Ga : d.dust m e ρ A) (Gb : d.dust m e ρ M) (Gc : d.dust m e ρ C) :=
  Heat (g := fun i => (eastLocker w (loft c e i)).gear) (racks w (loft c e))
    (bill (d.crate w L U e ρ A)) (bill (d.crate w L U e ρ M))
    (ePair (loft c ρ) A M C w)
    (d.mint w e ρ A Ga) (d.mint w e ρ M Gb) (d.mint w e ρ C Gc)

variable [SemiRotorKit.{0,0}]
    {t w L U d e ρ A M C}
    {v : t.Valid}

lemma relight (sep : Display.Separable z.v.a t.pod)
    {Ea : dDust t z c e ρ A} {Eb : dDust t z c e ρ M} {Ec : dDust t z c e ρ C}
    {Ga Gb Gc}
    (ha : d.Twin v Ea Ga) (hb : d.Twin v Eb Gb) (hc : d.Twin v Ec Gc)
    {δ x} (h : d.heat w L U e ρ A M C Ga Gb Gc δ x) :
    dHeat t w L z U c e ρ A M C Ea Eb Ec δ x := by
  refine heat_iff_fires.mpr (Fires.ascend (currency ..) (currency ..) ?_ (heat_iff_fires.mp h))
  refine Eventually.of_forall (fun i => ?_)
  exact lights (t.back z.v.a) (v.valid _) sep (dirigibles w) w.rent.supply
    ((d_civil t w (rows z c i)).stock (e i))
    (.id (c i).V) (d.hop i)
    (matches_pair t w e ρ A M C d v i)
    (Sees.matches_stamp w v (ha i))
    (Sees.matches_stamp w v (hb i))
    (Sees.matches_stamp w v (hc i))

end Route

variable (z c) (r : ℝ → ℝ)

abbrev glowing :=
  Glow L.O r (hue L z A) (hue L z M)
    (bank t w L z U c e ρ A) (bank t w L z U c e ρ M) (bank t w L z U c e ρ C)
    (dStack t z c e) (dPair t z c ρ A M C w)

variable {z c}
namespace Route
variable (d : Route z c)

structure Hot : Prop where
  context : Quote L.O (hue L z A) (d.crate w L U e ρ A)
  slow : Quote L.O (hue L z M) (d.crate w L U e ρ M)
  blaze : Blaze L.O r (hue L z A) (hue L z M)
    (d.crate w L U e ρ A) (d.crate w L U e ρ M) (d.crate w L U e ρ C)
    (racks w (loft c e)) (ePair (loft c ρ) A M C w)

variable {t w L U e ρ r A M C}
lemma room_of {a} (h : (bank t w L z U c e ρ A).Room a) :
    (d.crate w L U e ρ A).Room a :=
  (room ..).mpr ((bank_room ..).mp h)

lemma eligible_of {b : Bid L.O r (hue L z A) (hue L z M)}
    (h : b.Eligible (bank t w L z U c e ρ A) (bank t w L z U c e ρ M)
      (bank t w L z U c e ρ C)) :
    b.Eligible (d.crate w L U e ρ A) (d.crate w L U e ρ M) (d.crate w L U e ρ C) := by
  exact ⟨⟨h.deep.1, (Cabin.fst U c).eventually_iff.mpr h.deep.2⟩,
    d.room_of h.air, d.room_of h.iri, d.room_of h.heat⟩

end Route

variable [SemiRotorKit.{0,0}]
    {t w L U e ρ A M C r} {P : Legend.Patch l}
    {ω : FrostCode S.clock.totalDim} {f : Face}

theorem glowing_of_hot [U.CI]
    (ha : Episode t w L z U ρ A P ω f)
    (hb : Episode t w L z U ρ M P ω f)
    (hc : Episode t w L z U ρ C P ω f)
    (so : L.O.Sound) (no : ¬ L.O.credit)
    (h : ∀ d : Route z c, d.Good L U P f → d.Hot w L U e ρ A M C r) :
    glowing t w L z U c e ρ A M C r := by
  intro i hi
  have a := (bank_room ..).mp (hi.left no)
  have b := (bank_room ..).mp (hi.right no)
  have m := (bank_room ..).mp hi.heat
  obtain ⟨Ea,va,fa⟩ := ha.witness c a
  obtain ⟨Eb,vb,fb⟩ := hb.witness c b
  obtain ⟨Ec,vc,fc⟩ := hc.witness c m
  refine ⟨_,_,_,fa.pays,fb.pays,fc,heat_of_eps (fun ε pos => ?_)⟩
  obtain ⟨d,good,reach⟩ := ha.route c i.va a ε pos
  specialize h d good
  obtain ⟨Ga,ta⟩ := d.twin ha.gold.valid va
  obtain ⟨Gb,tb⟩ := d.twin ha.gold.valid vb
  obtain ⟨Gc,tc⟩ := d.twin ha.gold.valid vc
  exact Route.relight (ha.sep _) ta tb tc
    (h.blaze i (d.eligible_of hi) _ _ _
      (ha.pays_ep good a fa ta i.va)
      (hb.full_ep good b fb tb i.live h.slow)
      (hc.pays_ep good m fc tc (i.vc so))
      _ (ha.cost_ep a fa ta)
      ε (sub_le_iff_le_add.mp (East.lower h.context.healthy ((loft_adm ..).mpr a) reach)))


end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
