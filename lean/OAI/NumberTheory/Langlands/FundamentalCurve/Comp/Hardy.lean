module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Alloy
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Reel.Expedition
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Cyclo

/-!
# Over dyadic fields
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections
open Arith (Coherent)
open Audit
open Shutter Toric MDS
variable {B : Base} [Coherent B.R] (A C : B.R.Bundle)
open Filter

abbrev sea (n : ℕ) := (DyadRoot.cyclo n).toLField

lemma over_site (P : Site) : ∀ᶠ n in atTop, P.Over (sea n) := by
  obtain ⟨n,h⟩ := DyadRoot.site_cyclo P
  exact (eventually_ge_atTop n).mono fun _ g => h.mono (DyadRoot.cyclo_mono g)

lemma over_dyad (ζ) : ∀ᶠ n in atTop, DyadRoot.Over ζ (sea n) :=
  (over_site (.ofDyad ζ)).mono fun _ h => Site.over_ofDyad.mp h

namespace MDS

/-- Horizontal axis laws for experiments. -/
structure Ready (a : MDS A.gen) : Prop where
  fair : Fair A a
  loc : ∀ᶠ n in atTop, ∀ᶠ v : FinPlace (sea n) in cofinite, HF A a v

/-- Vertical axis laws for experiments. -/
structure Hardy (a : MDS A.gen) (b : BaseGeo A.gen) : Prop where
  fit : a.Fit b
  field : ∀ᶠ n in atTop,
    Firm A a b (sea n) ∧ ∀ᶠ v : FinPlace (sea n) in cofinite, ∃ π, Slab A a b v π

variable {A C} {a : MDS A.gen} {b : BaseGeo A.gen}

lemma Ready.rot (h : Ready A a) (ζ) : Ready A (a.rot ζ) where
  fair := h.fair.rot ζ
  loc := by
    filter_upwards [h.loc,over_dyad ζ] with _ g k
    exact g.mono fun _ u => u.rot k

variable [∀ v : B.R.Place, v.canSpec.Good] {f : RankHom A.Cut C.Cut}

lemma Ready.map (h : Ready A a) (k : Carries A C f) : Ready C (a.map f) where
  fair := h.fair.map k
  loc := h.loc.mono fun _ g => g.mono fun _ u => u.map k

lemma Hardy.map (h : Hardy A a b) (k : Carries A C f) : Hardy C (a.map f) (b.map f) where
  fit := h.fit.map f
  field := h.field.mono fun _ g => ⟨g.1.map k, g.2.mono fun _ u => u.imp fun _ z => z.map k⟩

lemma thorough [B.Regular] [B.R.Excess] [B.R.Complete] [B.R.IsDense] [NeedleAPI]
    {c : MDS C.gen} (v : Hardy A a b) (h : Ready C c) :
    (alloy A C v.fit c).reel.Thorough := by
  refine Reel.thorough_of_weather (A.tensor C) _ (fun s fin => ?_)
  have : ∀ᶠ n in atTop, ∀ P ∈ s, Station.Over P (sea n) :=
    (eventually_all_finite fin).mpr fun P _ => over_site P.s
  obtain ⟨n,g,k,r⟩ := (this.and (v.field.and h.loc)).exists
  exact ⟨_, alloy_weather A C v.fit c k.1 h.fair k.2 r,g⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.MDS
