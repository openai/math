module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Orchestra
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw

/-!
# Propagating EP signals after year repetition
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open _root_.Filter LatticeModifications
open scoped Ac

open _root_.CategoryTheory PIT Supply Emission DG

namespace Wick
variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K] {E : Costumer K}
variable {I J : Type} {S : Theme I} {U : UFrame I} {V : UFrame J}
variable {y : Ketch.Deck E S U} {f : Face}

lemma garden [DayLaw] {x : Years K S} {p : x.Buttons} {s} {m}
    (h : x.Grown U p s f m) : Garden (x.scene U f m) :=
  let a := h.choose_spec.lights .direct
  ⟨a.ready,a.staffed.bound⟩

lemma Prime.garden [DayLaw] (h : Prime y f) : Garden (world y f) :=
  Wick.garden h.choose_spec

namespace Bleach
variable (b : Bleach y f) (π : V.Reindex U)
lemma broadcast [DayLaw] [BareLaw] {R : Scene f.cone} {G : Graph} {i : G.Map R.seed}
    {g} {s : Signal G (seeds y f)}
    (a : Broadcast i b.gate s g)
    {n} (h : y.years.Again π y.buttons n f y.recs) :
    Broadcast i (b.aperture π) s (g ≫ stroke y f π) := by
  have q := (BareLaw.valid _ .direct).replayed h
  rw [eq_aperture]
  exact a.post ((UnitPrice.iff_passport (garden h.src).tested (garden h.tgt).tested).mpr
    q.toPassport) (Graph.Rep.isoPre q.gen.some b.gate)

end Bleach
end Wick

open PIT Supply Place Display Alps DG

namespace Atlas
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {B : Backdrop} [QLinear B.N]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {x : Atlas F B U V} {k : x.Voyages} {n : x.Fleet} {T : I → Tray}
variable {f : Face}

variable [WickKit] [DayLaw]
variable {g : x.Crossing f}

namespace Tuned

omit [DayLaw] in
lemma prepared (h : Tuned k g) : Wick.Prepared x.old f :=
  WickKit.prepared _ _ h.ready h.old

lemma source (h : Tuned k g) : Source (S := x.east f) (x.gate f) :=
  ⟨h.old.garden.ready,h.prepared.dense⟩

omit [WickKit] in
lemma tuned (h : Tuned k g) (e) (c : Cabin) : Garden (x.horn f c e) :=
  Wick.garden (h.echo e c).choose_spec.tgt

lemma vibrates [BareLaw] (h : Tuned k g) (c : Cabin) (e) :
    ∃ (w : Window k f e) (b : Wick.Bleach (x.finish e) f),
      Broadcast (x.gate f) (b.aperture (c.fstBurst V)) w.signal (g e ≫ x.reed f c e) := by
  obtain ⟨w,b,r⟩ := broadcast h.old.garden.tested (h.fresh e).garden.tested (h.hoist e)
    (WickKit.prepared _ _ (h.steady e) (h.fresh e)).bleach
  exact ⟨w,b,b.broadcast _ r (h.echo e c).choose_spec⟩

lemma resonance [BareLaw] (h : Tuned k g) : Resonance k g where
  source := h.source
  tested := h.old.garden.tested
  prepared := h.prepared
  tuned := h.tuned
  vibrates := h.vibrates

end Tuned
end Atlas

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
