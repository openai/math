module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Front
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Legitimate
public import OAI.NumberTheory.Langlands.LatticeModifications.Crossing
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Anchor
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.SparkMore

/-!
# Moving at the singleton
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Travel Emission _root_.CategoryTheory

variable {F : Type} [Field F] [NumberField F] {g : Config F} {L : Ac.{0}} [Tensor L]
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
variable [Evaluators K] [Serre.Available.{0}] {G : GGov g L}
variable {R : RGov g K L} {u : Traffic R G (loose g)} {S : Finset Nat.Primes} {q : Fuel}
variable {D : Depot L} {p : Spark g} {z : Fin g.n → ZF K g.ι}

/-- Engine in the rank direction. -/
abbrev motor (u : Traffic R G (loose g)) (z : Fin g.n → ZF K g.ι) : Engine G :=
  Maker.shift u (g.start z)

omit [Serre.Available] in
private lemma narrow (h : Allowed (fullSpark p)) : Allowed (hubOnly p) :=
  ⟨⟨Finset.singleton_nonempty _, fun a ha => h.all a ((hub_le p).sub ha)⟩,
    ⟨p.slot,Finset.image_singleton Prod.fst p.hub⟩⟩

omit [Serre.Available] in
private lemma spark_open {i} (h : OpenPad G (fullSpark p) i) :
    Full G p.slot (fullSpark p) i :=
  ⟨⟨p.slots,p.stars _,h.allowed.all⟩,h.apt⟩

variable (high : GUp G q (loose g)) (a : u.Open S)
include high a

lemma crossing {x y : Parlor g} {A : Face}
    (t : g.Twine (loose g) (.id mainU) (fun _ => g.start z) x.toRamp y.toRamp)
    (hx : Allowed x) (hy : Allowed y)
    (ne : A.Nonempty) (e : A ⊆ x.shape) :
    (motor u z).Crossing fixedBand fixedBand (G.coupon _) (G.coupon _) g.dimensions
      (G.gPatch x.toRamp) (G.gPatch y.toRamp) A x.shape
      (slotScale (g.clock.vol (direction g z))) := by
  refine ⟨foyer high hx ne e, ?_, a.woven _ (thrust z),
    (a.weave (thrust z) t (drift z) hx.toVariegated hy.toVariegated).lets _ _⟩
  rw [t.shape] at e ⊢
  exact foyer high hy ne e

variable [CableKit]

private lemma launch {x y : Parlor g} {j}
    (t : g.Twine (loose g) (.id mainU) (fun _ => g.start z) x.toRamp y.toRamp)
    (hx : OpenPad G x j) (hy : Allowed y) :
    ∃ j', OpenPad G y j' ∧ Flies z (motor u z) x.shape j j' := by
  have c := crossing high a t hx.allowed hy hx.allowed.nonempty le_rfl
  have h := c.board (hx.fits le_rfl)
  let m := (motor u z).board (G.gPatch y.toRamp) j
  refine ⟨j.roll (.id mainU) m, ⟨hy, ?_, hx.face.trans t.shape⟩, rfl, ?_⟩
  · apply board_fits (foyer high hy hy.nonempty le_rfl)
    rw [← t.shape]
    exact h.fits ⟨hx.fits le_rfl,hx.time⟩
  · obtain ⟨n,hn⟩ := hx.allowed.unary
    simpa only [slotScale, hn, Finset.prod_singleton] using c.air ⟨hx.fits le_rfl,hx.time⟩ h

lemma lift_off [Theme.GrowLaw] (l : D.BasicLaw) (s : FullLicense G D)
    {j i'} (src : OpenPad G (hubOnly p) j) (dst : OpenPad G (shifted p z) i') :
    ∃ j' board', OnBoard G D (translated p z) j' i' board' ∧
      Flies z (motor u z) {p.hub} j j' := by
  obtain ⟨j',hj,f⟩ := launch high a (z := z) (x := hubOnly p)
    (y := hubOnly (translated p z))
    ⟨rfl, fun r e => (twine p z).weft r ((hub_le p).sub e)⟩ src (narrow dst.allowed)
  exact ⟨j',_,enters_inc high l hj dst (hub_le _) (expands_hub s (spark_open dst)),f⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
