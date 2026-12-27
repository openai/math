module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Reel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Scribe.Crown
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Crest
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.Strict

/-! # Finite Laurent aggregate and the principal parts -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory BSD.Bound



open SharedCat P2 Limits

namespace Shore

variable {R : Realization} {C : Type*} [Category* C] [Abelian C]
variable (J : Fog R ⥤ C)
variable {S T U : Set Nat.Primes}
variable {q r : ℝ} {a b : Caps}

variable [J.Additive]

open Rec.Scribe

namespace Restrict

variable (s : Finset Nat.Primes)

abbrev ranges (v : s) := reels J s v

/-- Aggregate finite readings. -/
abbrev bank := sound (ranges J s)

/-- Laurent maps to the aggregate. -/
@[instance_reducible]
def toBank : waters J s ⟶ bank J s where
  app X := biproduct.lift (fun p : s => X.merLocal J s p)
  naturality X Y f := by
    apply biproduct.hom_ext
    intro p
    rw [Category.assoc,Category.assoc,biproduct.lift_π,sound_map,biproduct.map_π,
      biproduct.lift_π_assoc]
    exact f.mem.merMap_merLocal J p

@[reassoc]
lemma toBank_π (X) (p : s) :
    (toBank J s).app X ≫ biproduct.π _ p =
      X.merLocal J s p :=
  biproduct.lift_π ..

end Restrict

variable (X : Shore R)

/-- Depth target of a pole profile. -/
abbrev levels (s : Finset Nat.Primes) (a : Caps) (p : s) :=
  -a (.finite p)

/-- Principal parts. -/
abbrev heads (s : Finset Nat.Primes) (a : Caps) :=
  top (Restrict.ranges J s) (X.restrict s) (levels s a)

/-- Joint Laurent reading projected to heads. -/
def skim (s : Finset Nat.Primes) (a : Caps) :
    X.mer J s ⟶ X.heads J s a :=
  (Restrict.toBank J s).app (X.restrict s) ≫ clip _ _ _


@[reassoc]
lemma skim_π (s a) (p : ↥(s : Finset Nat.Primes)) :
    X.skim J s a ≫ biproduct.π _ p =
      X.merLocal J s p ≫ (X.reel J p).headπ _ := by
  rw [skim,clip,Category.assoc,biproduct.map_π,Restrict.toBank_π_assoc]
  rfl

end Shore

namespace Wide.Band.Hom

variable {C : Type*} [Category* C] [Abelian C] {X Y : Band C}

lemma epi_tailMap_strict {f : X ⟶ Y} (u : f.Fits 1)
    (h : ∀ k l, Epi (f.app (u.refl k) (u.refl l))) (k) :
    Epi (f.tailMap (u.refl k)) := by
  erw [tailMap_eq u]
  have : Epi (tailDiagramMap u k) := by
    let aux (l) : Epi ((tailDiagramMap u k).app l) := h _ _
    exact NatTrans.epi_of_epi_app _
  exact inferInstanceAs (Epi (tailLimit.map (tailDiagramMap u k)))

lemma epi_laurMap_strict {f : X ⟶ Y} (u : f.Fits 1)
    (h : ∀ k l, Epi (f.app (u.refl k) (u.refl l))) :
    Epi f.laurMap := by
  constructor
  intro Z a b e
  apply Y.laurIP_ext
  intro k
  have := epi_tailMap_strict u h k
  rw [← cancel_epi (f.tailMap (u.refl k)),← tailι_map_assoc,← tailι_map_assoc,e]

end Wide.Band.Hom

namespace Shore
variable {R : Realization} {C : Type*} [Category* C] [Abelian C]
variable (J : Fog R ⥤ C) {S : Set Nat.Primes}

namespace Hom.Crest
variable {X Y : Shore R} {f : X ⟶ Y} (h : f.Crest)
include h

lemma epi_merMap (m : f.In S) : Epi (m.merMap J) := by
  constructor
  intro D a b e
  apply mer_ext
  intro q z hz
  have := h.sectionMap q z
  rw [← cancel_epi ((flash J).map (h.pays q z).sectionMap),
    ← In.ι_merMap_assoc J m _ hz hz, ← In.ι_merMap_assoc J m _ hz hz, e]

lemma epi_laurMap [J.Additive] (p) : Epi ((f.reel J p).laurMap) := by
  refine Wide.Band.Hom.epi_laurMap_strict
    (Wide.Band.Hom.fits_one_iff.mpr (fun k => (h.allows p k).reel J)) ?_
  intro k l
  have := h.band p k l
  rw [reel_app J (h.allows p k) (h.allows p l)]
  exact inferInstanceAs (Epi ((floorJ J).map _))

end Hom.Crest

namespace Restrict

omit [Abelian C] in
lemma mirror_crest {X Y : Restrict R S} (f : X ⟶ Y) (h : f.under.Crest) :
    IsSplitEpi ((mirror J S).map f) := by
  have := h.betti
  exact inferInstanceAs (IsSplitEpi ((flash J).map f.under.betti))

lemma waters_crest {X Y : Restrict R S} (f : X ⟶ Y) (h : f.under.Crest) :
    Epi ((waters J S).map f) :=
  h.epi_merMap J f.mem

lemma bank_crest [J.Additive] {s : Finset Nat.Primes}
    {X Y : Restrict R s} (f : X ⟶ Y) (h : f.under.Crest) :
    Epi ((bank J s).map f) := by
  let aux (p : s) : Epi (((ranges J s p).map f).laurMap) := h.epi_laurMap J p
  exact inferInstanceAs (Epi (biproduct.map (fun p => ((ranges J s p).map f).laurMap)))

end Restrict
end Shore
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
