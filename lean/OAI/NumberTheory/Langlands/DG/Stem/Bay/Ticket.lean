module
import OAI.NumberTheory.Langlands.DSeries.DSeriesBasic
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.Price.D

public import OAI.NumberTheory.Langlands.DG.Stem.Bay.Rainbow
public import OAI.NumberTheory.Langlands.BUP.IntegralMatch.IntegerBUP

/-!
# Meaning of representing a paid object
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.Stem.Bay

open CategoryTheory DGCat Filter


open Topology CategoryTheory.Limits

variable {I : Type} {U : UFrame I}
variable [RoofLaw] [BUP.Law] [U.CI]

variable (b : Bay U)

abbrev price : Price b.sea.triCat :=
  b.standard.price b.series b.matchNow.priced

/-- Represents a paid object. -/
def Tickets (X : b.germ.Obj) (V : b.sea.Obj) : Prop :=
  Nonempty (b.sail.h.obj X ≅ b.arch.h.obj V)

lemma ticketsRep (X : b.standard.pre.Obj) :
    b.Tickets X.val (b.standard.ob X) :=
  ⟨(b.arc.app X).symm⟩

variable {b} {X Y : b.germ.Obj} {V W : b.sea.Obj}

lemma ticket_exists (h : b.Bulk X) : ∃ V, b.Tickets X V :=
  ⟨_,b.ticketsRep ⟨X,h⟩⟩

lemma Tickets.iso (p : b.Tickets X V) (e : X ≅ Y) (d : V ≅ W) :
    b.Tickets Y W :=
  ⟨(b.sail.h.mapIso e).symm ≪≫ p.some ≪≫ b.arch.h.mapIso d⟩

lemma Tickets.unique (p : b.Tickets X V) (q : b.Tickets X W) :
    Nonempty (V ≅ W) := ⟨b.arch.h.preimageIso (p.some.symm ≪≫ q.some)⟩

omit [BUP.Law] [U.CI] in
lemma bulk_sail (h : b.Bulk Y) (i : b.sail.h.obj X ≅ b.sail.h.obj Y) : b.Bulk X := by
  obtain ⟨Z,s,g,d,w⟩ := b.verdier.roof i.hom
  have z := b.bulk_left g (by rw [← w]; infer_instance) h
  obtain ⟨_,_,t⟩ := b.germ.triCat.cone s
  exact b.bulk_stable.mid t.ext z (b.verdier.isZero_iff.mp
    ((b.sail.exact t).iso₁_iff.mp d)).1

lemma Tickets.bulk (p : b.Tickets X V) : b.Bulk X := by
  obtain ⟨Y,⟨i⟩⟩ := b.matchNow.valid.exists_rep V
  exact bulk_sail Y.2 (p.some ≪≫ b.arch.h.mapIso i.symm ≪≫ (b.ticketsRep Y).some.symm)

lemma Tickets.out (p : b.Tickets X V) :
    Nonempty (V ≅ b.standard.ob ⟨X,p.bulk⟩) :=
  p.unique (b.ticketsRep ⟨X,p.bulk⟩)

lemma Tickets.mass (p : b.Tickets X V) :
    Tendsto (fun i => (b.P i).mass (X i)) U.f (𝓝 (b.price.mass V)) := by
  erw [b.price.mass_iso p.out.some,b.matchNow.mass]
  exact p.bulk.tendsto_mass

lemma Tickets.r (p : b.Tickets X V) (q : ℝ) :
    Tendsto (fun i => (b.P i).r q (X i)) U.f (𝓝 (b.price.r q V)) := by
  erw [b.price.r_iso q p.out.some,b.matchNow.r q]
  exact p.bulk.tendsto_r q

lemma Tickets.Z (p : b.Tickets X V) :
    Tendsto (fun i => (b.P i).Z (X i)) U.f (𝓝 (b.price.Z V)) := by
  erw [b.price.Z_iso p.out.some,b.matchNow.charge]
  exact p.bulk.tendsto_Z

class Coins (b : Bay U) : Prop where
  integral : ∀ i, (b.P i).IsIntegral

variable [b.Coins] {p : ℝ}

omit [RoofLaw] [BUP.Law] [U.CI] in
lemma imprint (b : Bay U) [b.Coins] : b.standard.IntegralMatch b.P :=
  ⟨b.matchNow, Coins.integral⟩


lemma Tickets.high (t : b.Tickets X V) (h : ∀ᶠ i in U.f, (b.P i).High p (X i)) :
    b.price.High p V :=
  b.price.high_iso (b.imprint.high h) t.out.some.symm

lemma high_ticket (h : b.price.High p V) :
    ∃ X, b.Tickets X V ∧ ∀ᶠ i in U.f, (b.P i).High p (X i) := by
  obtain ⟨Y,l,⟨e⟩⟩ := b.imprint.raw_high h
  exact ⟨_,(b.ticketsRep Y).iso (.refl _) e,Eventually.of_forall l⟩

lemma Tickets.low (t : b.Tickets X V) (h : ∀ᶠ i in U.f, (b.P i).Low p (X i)) :
    b.price.Low p V :=
  b.price.low_iso (b.imprint.low h) t.out.some.symm

lemma low_ticket (h : b.price.Low p V) :
    ∃ X, b.Tickets X V ∧ ∀ᶠ i in U.f, (b.P i).Low p (X i) := by
  obtain ⟨Y,l,⟨e⟩⟩ := b.imprint.raw_low h
  exact ⟨_,(b.ticketsRep Y).iso (.refl _) e,Eventually.of_forall l⟩

end OAI.NumberTheory.Langlands.DG.Stem.Bay
