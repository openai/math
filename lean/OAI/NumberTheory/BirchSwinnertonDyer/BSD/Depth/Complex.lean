module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Complex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.VolCost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Uplift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ComplexCost

/-!
# Complexification in depth categories

The extension of scalars functor preserves all three weight systems
(static, entire and moment), as does restriction.

Thus we have `complexify` and `forgetReal` functors for
`PropCat`, `EntCat`, `PMCat`. To transfer estimates, use
`complexify_preserves` or `forgetReal_preserves` with:

* `Delayed.map`, `DWt.map` etc.
* `DecayWt.map`, `Decays.map` (import Depth.Coeff)
* `DRuns.map` (import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Ticks)

Squares commute definitionally with `PMCat.entire` and with `head`.
For the static squares, use `complexify_static_map`, `forgetReal_static_map`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth
open _root_.CategoryTheory CategoryTheory P3.Vol
universe w

variable (𝕜 : Type) [RCLike 𝕜]
variable (P : Probe) [P.Saturated]

lemma PropCat.complexify_preserves :
    (weightSys.{w} (Ban ℝ P)).Preserves (weightSys (Ban ℂ P)) (Ban.complexify P) id where
  continuous _ _ := Ban.continuous_complex
  good h := ScaledWeight.complex h.weight

namespace PropCat

abbrev complexify : PropCat (Ban ℝ P) ⥤ PropCat (Ban ℂ P) :=
  (complexify_preserves P).lift

lemma complexify_mat {X Y : PropCat (Ban ℝ P)} (f : X ⟶ Y) :
    ((complexify P).map f).mat = f.mat.map (Ban.complexify P) := rfl

lemma delayed_complexify {X Y : PropCat (Ban ℝ P)}
    {f : X ⟶ Y} {a : ℝ} (h : Delayed a f) :
    Delayed a ((complexify P).map f) :=
  h.map (complexify_preserves P)

end PropCat

namespace EntCat

lemma complexify_preserves :
    (entireSys.{w} (Ban ℝ P)).Preserves (entireSys (Ban ℂ P))
      (Formal.map (Ban.complexify P)) id :=
  (PropCat.complexify_preserves P).pentire

abbrev complexify : EntCat (Ban ℝ P) ⥤ EntCat (Ban ℂ P) :=
  (complexify_preserves P).lift

lemma complexify_mat {X Y : EntCat (Ban ℝ P)} (f : X ⟶ Y) :
    ((complexify P).map f).mat = f.mat.map (Formal.map (Ban.complexify P)) := rfl

lemma delayed_complexify {X Y : EntCat (Ban ℝ P)}
    {f : X ⟶ Y} {a : ℝ} (h : Delayed a f) :
    Delayed a ((complexify P).map f) :=
  h.map (complexify_preserves P)

lemma complexify_static_map {X Y : PropCat (Ban ℝ P)} (f : X ⟶ Y) :
    (complexify P).map ((static (Ban ℝ P)).map f) =
      (static (Ban ℂ P)).map ((PropCat.complexify P).map f) :=
  (PropCat.complexify_preserves P).pentire_static_map f

lemma complexify_head :
    complexify P ⋙ head (Ban ℂ P) =
      head (Ban ℝ P) ⋙ PropCat.complexify P := rfl

end EntCat

namespace PMCat

lemma complexify_preserves :
    (pmSys.{w} (Ban ℝ P)).Preserves (pmSys (Ban ℂ P))
      (Formal.map (Ban.complexify P)) id :=
  (PropCat.complexify_preserves P).pmoment

abbrev complexify : PMCat (Ban ℝ P) ⥤ PMCat (Ban ℂ P) :=
  (complexify_preserves P).lift

lemma complexify_mat {X Y : PMCat (Ban ℝ P)} (f : X ⟶ Y) :
    ((complexify P).map f).mat = f.mat.map (Formal.map (Ban.complexify P)) := rfl

lemma delayed_complexify {X Y : PMCat (Ban ℝ P)}
    {f : X ⟶ Y} {a : ℝ} (h : Delayed a f) :
    Delayed a ((complexify P).map f) :=
  h.map (complexify_preserves P)

lemma complexify_static_map {X Y : PropCat (Ban ℝ P)} (f : X ⟶ Y) :
    (complexify P).map ((static (Ban ℝ P)).map f) =
      (static (Ban ℂ P)).map ((PropCat.complexify P).map f) :=
  (PropCat.complexify_preserves P).pmoment_static_map f

lemma complexify_head :
    complexify P ⋙ head (Ban ℂ P) =
      head (Ban ℝ P) ⋙ PropCat.complexify P := rfl

lemma complexify_entire :
    complexify P ⋙ entire (Ban ℂ P) =
      entire (Ban ℝ P) ⋙ EntCat.complexify P := rfl

end PMCat


lemma PropCat.forgetReal_preserves :
    (weightSys.{w} (Ban 𝕜 P)).Preserves (weightSys (Ban ℝ P)) (Ban.forgetReal 𝕜 P) id where
  continuous _ _ := Ban.continuous_real
  good h := ScaledWeight.real_iff.mpr h.weight

namespace PropCat

abbrev forgetReal : PropCat (Ban 𝕜 P) ⥤ PropCat (Ban ℝ P) :=
  (forgetReal_preserves 𝕜 P).lift

lemma forgetReal_mat {X Y : PropCat (Ban 𝕜 P)} (f : X ⟶ Y) :
    ((forgetReal 𝕜 P).map f).mat = f.mat.map (Ban.forgetReal 𝕜 P) := rfl

lemma delayed_forgetReal {X Y : PropCat (Ban 𝕜 P)}
    {f : X ⟶ Y} {a : ℝ} (h : Delayed a f) :
    Delayed a ((forgetReal 𝕜 P).map f) :=
  h.map (forgetReal_preserves 𝕜 P)

end PropCat

namespace EntCat

lemma forgetReal_preserves :
    (entireSys.{w} (Ban 𝕜 P)).Preserves (entireSys (Ban ℝ P))
      (Formal.map (Ban.forgetReal 𝕜 P)) id :=
  (PropCat.forgetReal_preserves 𝕜 P).pentire

abbrev forgetReal : EntCat (Ban 𝕜 P) ⥤ EntCat (Ban ℝ P) :=
  (forgetReal_preserves 𝕜 P).lift

lemma forgetReal_mat {X Y : EntCat (Ban 𝕜 P)} (f : X ⟶ Y) :
    ((forgetReal 𝕜 P).map f).mat = f.mat.map (Formal.map (Ban.forgetReal 𝕜 P)) := rfl

lemma delayed_forgetReal {X Y : EntCat (Ban 𝕜 P)}
    {f : X ⟶ Y} {a : ℝ} (h : Delayed a f) :
    Delayed a ((forgetReal 𝕜 P).map f) :=
  h.map (forgetReal_preserves 𝕜 P)

lemma forgetReal_static_map {X Y : PropCat (Ban 𝕜 P)} (f : X ⟶ Y) :
    (forgetReal 𝕜 P).map ((static (Ban 𝕜 P)).map f) =
      (static (Ban ℝ P)).map ((PropCat.forgetReal 𝕜 P).map f) :=
  (PropCat.forgetReal_preserves 𝕜 P).pentire_static_map f

lemma forgetReal_head :
    forgetReal 𝕜 P ⋙ head (Ban ℝ P) =
      head (Ban 𝕜 P) ⋙ PropCat.forgetReal 𝕜 P := rfl

end EntCat

namespace PMCat

lemma forgetReal_preserves :
    (pmSys.{w} (Ban 𝕜 P)).Preserves (pmSys (Ban ℝ P))
      (Formal.map (Ban.forgetReal 𝕜 P)) id :=
  (PropCat.forgetReal_preserves 𝕜 P).pmoment

abbrev forgetReal : PMCat (Ban 𝕜 P) ⥤ PMCat (Ban ℝ P) :=
  (forgetReal_preserves 𝕜 P).lift

lemma forgetReal_mat {X Y : PMCat (Ban 𝕜 P)} (f : X ⟶ Y) :
    ((forgetReal 𝕜 P).map f).mat = f.mat.map (Formal.map (Ban.forgetReal 𝕜 P)) := rfl

lemma delayed_forgetReal {X Y : PMCat (Ban 𝕜 P)}
    {f : X ⟶ Y} {a : ℝ} (h : Delayed a f) :
    Delayed a ((forgetReal 𝕜 P).map f) :=
  h.map (forgetReal_preserves 𝕜 P)

lemma forgetReal_static_map {X Y : PropCat (Ban 𝕜 P)} (f : X ⟶ Y) :
    (forgetReal 𝕜 P).map ((static (Ban 𝕜 P)).map f) =
      (static (Ban ℝ P)).map ((PropCat.forgetReal 𝕜 P).map f) :=
  (PropCat.forgetReal_preserves 𝕜 P).pmoment_static_map f

lemma forgetReal_head :
    forgetReal 𝕜 P ⋙ head (Ban ℝ P) =
      head (Ban 𝕜 P) ⋙ PropCat.forgetReal 𝕜 P := rfl

lemma forgetReal_entire :
    forgetReal 𝕜 P ⋙ entire (Ban ℝ P) =
      entire (Ban 𝕜 P) ⋙ EntCat.forgetReal 𝕜 P := rfl

end PMCat

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth
