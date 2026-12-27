module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable.Line
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphResonance
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.CircleMark.Circle

/-!
# Tate line

Using the multiplicative group relative to the unit.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable

open CategoryTheory Function

abbrev Gm : Obj := Dia.of (QP.gm ℚ)

/-- A starting Tate line, receiving a map from the multiplicative group. -/
structure Seed where
  object : Obj
  line : Line object 1 1
  proj : Gm ⟶ object
  inj : Injective (see proj)

open Mesh
open scoped Common.Analytic

private abbrev c := QP.gmMark archQ

private def wind : Coat 1 ⇒ᶜ H Gm :=
  (⟨_, Gm.inclQ 1⟩ : Gm.cordNQ 1 ⇒ᶜ H Gm) ⊚
    ⟨c.windingIso ℚ, QP.cord_gm_winding placeQ⟩

private lemma inj_wind : Injective wind :=
  Subtype.val_injective.comp (c.windingIso ℚ).injective

private lemma degree_wind (q) : Gm.BQ.Deg 1 (wind q) :=
  (c.windingIso ℚ q).prop

private abbrev e : point ⟶ᵈ Gm := Dia.ofHom (QP.gmOne ℚ)

private lemma b_one (a : ℚ) :
    e.BQ (a • (QP.gm ℚ).bqOne) = a • one := by
  rw [map_rat_smul]
  exact congrArg (a • ·) (QP.gmOne ℚ).BQ_one

private lemma b_wind (q) : e.BQ (wind q) = 0 :=
  (QP.single_trivialBQ.vanishes (by decide)) (e.BQ.graded (degree_wind q))

private lemma ker_span (y : Gm.BQ) (hy : e.BQ y = 0) : ∃ q, wind q = y := by
  have h : ∃ a : ℚ, ∃ q, a • (QP.gm ℚ).bqOne + wind q = y :=
    ⟨_,_, c.decomp_smul y⟩
  obtain ⟨a,q,rfl⟩ := h
  rw [map_add,b_wind,add_zero,b_one] at hy
  have : a = 0 := QP.trivial_bqOne.1 (hy.trans (zero_smul ℚ _).symm)
  exact ⟨q,by rw [this,zero_smul,zero_add]⟩

private lemma inj_ι : Injective (Raw.b e.ι) := by
  refine (injective_iff_map_eq_zero e.ι.BQ).mpr fun x hx => ?_
  obtain ⟨y,rfl⟩ := (e.lesBQ.right x).mp hx
  obtain ⟨a,ha⟩ := QP.trivial_bqOne.2 y
  exact (e.lesBQ.middle _).mpr ⟨_,(b_one a).trans ha⟩

private lemma seed_exists : Nonempty Seed := by
  obtain ⟨m,h⟩ := CM.factor inj_ι wind (fun q => (e.lesBQ.left _).mp (b_wind q))
  have hm q : e.ι.BQ (m q) = wind q := DFunLike.congr_fun h q
  have bi : Bijective m := by
    refine ⟨fun _ _ eq => inj_wind (by rw [← hm, ← hm,eq]), fun x => ?_⟩
    obtain ⟨q,hq⟩ := ker_span (e.ι.BQ x) ((e.lesBQ.left _).mpr ⟨x,rfl⟩)
    exact ⟨q, inj_ι ((hm q).trans hq)⟩
  have deg (q) : e.cone.BQ.Deg 1 (m q) := by
    apply inj_ι
    rw [Raw.b_apply,Raw.b_apply,← e.ι.BQ.graded.part,hm]
    exact degree_wind q
  exact ⟨⟨e.cone, ⟨m,bi,deg _⟩, put e.ι, by rw [see_put]; exact inj_ι⟩⟩

noncomputable opaque seed : Seed := Classical.choice seed_exists

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable
