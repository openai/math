module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Push
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pull
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Generated
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.SectionScalar
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pi
import OAI.NumberTheory.Transcendence.Geo.QC.BaseChangeRank
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Exact
import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.CornerCodes.Exact

/-!
# Global section evaluation
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X Y : Scheme.{0}} (f : X ⟶ Y) {M N : X.Mod}

def evaluation (M : X.Mod) : ((M.fwd f).pb f).Hom M :=
  ((M.fwd f).isBC_unit f).lift (M.counit f)

lemma evaluation_unit (x : X) (v : M.fwd f (f x)) :
    M.evaluation f x ((M.fwd f).unit f x v) = M.counit f x v :=
  Map.IsBC.lift_apply ..

lemma evaluation_comm (u : M.Hom N) (x : X) (s) :
    N.evaluation f x (((u.fwd f).pb f) x s) = u x (M.evaluation f x s) := by
  suffices (N.evaluation f).comp ((u.fwd f).pb f) = u.comp (M.evaluation f) from
    congr($(this) x s)
  refine ((M.fwd f).isBC_unit f).ext_hom fun x s ↦ ?_
  change N.evaluation f x (((u.fwd f).pb f) x _) = u x (M.evaluation f x _)
  rw [Hom.pb_unit, evaluation_unit, evaluation_unit, Hom.counit_fwd]

lemma exists_evaluation (s : M.Sections) (x : X) :
    ∃ t, M.evaluation f x t = s x () := by
  obtain ⟨s, rfl⟩ := (M.isPush_counit f).bijective_sections.surjective s
  exact ⟨_, evaluation_unit f x _⟩

lemma Generated.surjective_evaluation (hg : M.Generated) (x : X) :
    Surjective (M.evaluation f x) := by
  rw [←LinearMap.range_eq_top]
  refine top_unique ((generated_iff_sections.mp hg x).ge.trans (Submodule.span_le.mpr ?_))
  rintro _ ⟨s, rfl⟩
  exact exists_evaluation f s x

variable {k : Type} [Field k] (π : X ⟶ Sp k)

lemma sections_to_stalk_bijective [Subsingleton X] (x : X) :
    Bijective (fun s : M.Sections ↦ s x ()) := by
  constructor
  · intro s t h
    ext y _
    obtain rfl := Subsingleton.elim y x
    exact h
  · intro m
    obtain ⟨s, hs, h⟩ := M.exists_regAt m
    refine ⟨M.sheets.mkGlobal s (Sheets.global_of_regAt ?_), h⟩
    intro y
    obtain rfl := Subsingleton.elim y x
    exact hs

private lemma spStalk_surj (y : Sp k) :
    Surjective (Scheme.Hom.spStalk (𝟙 (Sp k)) y) := by
  intro v
  obtain ⟨s, hs, h⟩ := (Sp k).exists_regAt v
  obtain ⟨a, ha⟩ := Sp.exists_raw s (fun x _ ↦ Subsingleton.elim y x ▸ hs)
  exact ⟨a, by rw [Scheme.Hom.spStalk_apply, Scheme.Hom.spCoord_def, Scheme.Hom.id_rawMap, ha]; exact h⟩

private lemma basis_fwd [IsProper π] (hp : M.FP)
    {r : ℕ} (hr : M.h π 0 = r) (y : Sp k) :
    Nonempty (Module.Basis (Fin r) ((Sp k).𝒪 y) (M.fwd π y)) := by
  let i : Sp k ⟶ Sp k := 𝟙 _
  let := M.sectionScalar π
  let := (M.fwd π).sectionScalar i
  let u : (M.fwd π).Sections →ₗ[k] M.Sections :=
    { toFun := (M.counit π).sections
      map_add' := map_add _
      map_smul' := fun a s ↦ by
        rw [RingHom.id_apply]
        change (M.counit π).sections (i.spSections a • s) = π.spSections a • _
        rw [LinearMap.map_smulₛₗ]
        have h := π.comp_spSections i
        rw [show π ≫ i = π from Category.comp_id _] at h
        rw [h]; rfl }
  have := hp.finite_sections π
  let e := LinearEquiv.ofBijective u (M.isPush_counit π).bijective_sections
  let b := Module.finBasisOfFinrankEq k M.Sections ((finrank_sections _ _).trans hr)
  exact ⟨(IsBC.of_bijective ((M.fwd π).evalScalar i y) (spStalk_surj y)
    (sections_to_stalk_bijective _)).basis (b.map e.symm)⟩

lemma FP.nonempty_pbFwdEquiv [IsProper π] (hp : M.FP)
    {r : ℕ} (hr : M.h π 0 = r) :
    Nonempty (((M.fwd π).pb π).Equiv (X.𝒪.free (Fin r))) := by
  let V := (Sp k).𝒪.free (Fin r)
  let e y : M.fwd π y ≃ₗ[(Sp k).𝒪 y] V y := (basis_fwd π hp hr y).some.repr
  let u : (M.fwd π).Equiv V :=
    ⟨e, Sheets.map_of_regAt (fun y s _ ↦ by
      obtain ⟨t, ht, he⟩ := V.exists_regAt (e y (s y))
      apply ht.congr
      simpa [Filter.EventuallyEq, nhds_discrete] using he)⟩
  exact ⟨(u.pb π).trans (pbFree _ π)⟩

lemma ShortExact.fwd_stalk {P : X.Mod} {i : M.Hom N} {p : N.Hom P}
    (h : ShortExact i p) (ha : M.Acyclic) :
    ShortExact (i.fwd π) (p.fwd π) := by
  let sc (M : X.Mod) := AddEquiv.ofBijective (M.counit π).sections
    (M.isPush_counit π).bijective_sections
  let e (M : X.Mod) (y : Sp k) : M.Sections ≃+ M.fwd π y :=
    (sc M).symm.trans (AddEquiv.ofBijective
      ((M.fwd π).evalScalar (𝟙 _) y) (sections_to_stalk_bijective y))
  have H {M N : X.Mod} (u : M.Hom N) (y : Sp k) (s : M.Sections) :
      u.fwd π y (e M y s) = e N y (u.sections s) := by
    obtain ⟨s, rfl⟩ := (sc M).surjective s
    have : u.sections (sc M s) = sc N ((u.fwd π).sections s) := by
      ext; exact (Hom.counit_fwd ..).symm
    rw [this]
    simp only [e, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
    rfl
  constructor
  · intro y u v eq
    obtain ⟨u, rfl⟩ := (e M y).surjective u
    obtain ⟨v, rfl⟩ := (e M y).surjective v
    rw [H, H] at eq
    exact congrArg _ (h.inj_on_sections ((e N y).injective eq))
  · intro y s
    obtain ⟨s, rfl⟩ := (e N y).surjective s
    rw [H, map_eq_zero_iff _ (e P y).injective, h.exact_on_sections]
    rw [Set.mem_range, Set.mem_range]
    rw [(e M y).surjective.exists]
    exact exists_congr fun t ↦ by rw [H, (e N y).injective.eq_iff]
  · intro y p'
    obtain ⟨s, rfl⟩ := (e P y).surjective p'
    obtain ⟨t, rfl⟩ := h.surjective_sections ha s
    exact ⟨_, H ..⟩
end OAI.NumberTheory.Transcendence.ModSh
