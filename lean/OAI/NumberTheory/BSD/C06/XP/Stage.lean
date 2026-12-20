module
public import OAI.NumberTheory.BSD.AG.Pos.Setup
public import OAI.NumberTheory.BSD.FParts
public import OAI.NumberTheory.BSD.C06.XP.Density

/-!
# Product geometry of stages

For a partition of a scope the projections to the factors
are in good geometry for external products.
-/

public section
namespace OAI.NumberTheory.BSD
open AG LexMod
open RankCircuits.EC (Geo)

namespace LexMod

/-- Package inputs from geometry. -/
class XPStageAPI : Prop where
  kunneth {ι : Type} [Finite ι] {s : ι → Scope} {J : Scope} (h : FParts s J)
    (E : Geo) (K : Type) [Field K] [Smooth E K] (t : Bool) :
    HomKunneth K (fun i => stage.resize E K t J (s i))
  good (E : Geo) (A : Type) [CommRing A] [Smooth E A] (t : Bool) (s : Scope) :
    (stage.setup E A t s).Good

end LexMod

variable [XPStageAPI]

section Setup

theorem FParts.combine_good {ι : Type} {s : ι → Scope} {J : Scope} (h : FParts s J)
    (E : Geo) (A : Type) [CommRing A] [Smooth E A] (t : Bool) :
    (Line.Setup.combine (fun i => stage.resize E A t J (s i))
      (fun i => stage.setup E A t (s i))).Good := by
  refine Line.Setup.Good.of_subset (XPStageAPI.good E A t J) ?_
  rintro ⟨x, hx⟩
  obtain ⟨i, hi⟩ := (h.mem _).mp hx
  refine ⟨⟨i, x, hi⟩, ?_⟩
  rw [← stage.setup_d_resize hx hi]
  exact ⟨.refl _⟩

theorem FParts₂.combine_good {s r J : Scope} (h : FParts₂ s r J)
    (E : Geo) (A : Type) [CommRing A] [Smooth E A] (t : Bool) :
    (Line.Setup.combine₂ (stage.resize E A t J s) (stage.resize E A t J r)
      (stage.setup E A t s) (stage.setup E A t r)).Good :=
  have hh : FParts (Bool.rec s r) J := bool_iff.mpr h
  (Line.Setup.good_combine_bool ..).mp (hh.combine_good E A t)

end Setup

theorem FParts.productOK {ι : Type} [Finite ι] {s : ι → Scope} {J : Scope} (h : FParts s J)
    (E : Geo) (K : Type) [Field K] [Smooth E K] (t : Bool) :
    ProductOK K (fun i => stage.resize E K t J (s i)) where
  kunneth := XPStageAPI.kunneth h E K t
  setups := ⟨_, (fun i => stage.setup E K t (s i)), (fun _ => XPStageAPI.good E K t _),
    h.combine_good E K t⟩

theorem FParts₂.productOK {s r J : Scope} (h : FParts₂ s r J)
    (E : Geo) (K : Type) [Field K] [Smooth E K] (t : Bool) :
    ProductOK₂ K (stage.resize E K t J s) (stage.resize E K t J r) :=
  have hh : FParts (Bool.rec s r) J := bool_iff.mpr h
  (productOK_bool ..).mp (hh.productOK E K t)

end OAI.NumberTheory.BSD
