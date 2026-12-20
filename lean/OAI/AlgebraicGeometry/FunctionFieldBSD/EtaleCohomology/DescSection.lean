module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import OAI.NumberTheory.Transcendence.Geo.Proj.LineScheme

import OAI.NumberTheory.Transcendence.PeriodRelations.TotalSpace.Existence

/-!
# fpqc descent for sections of lines

By representability (`OAI.NumberTheory.Transcendence.PeriodRelations.Tot`) and fpqc subcanonicity.
-/

public section

namespace AlgebraicGeometry.Scheme.Hom
open CategoryTheory Limits OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations

variable {X Y : Scheme.{0}} (f : Y ⟶ X)

lemma rawMap_unit_iff [Surjective f] (s : X.Raw) :
    IsUnit (f.rawMap s) ↔ IsUnit s := by
  rw [Pi.isUnit_iff, Pi.isUnit_iff]
  simp_rw [f.isUnit_rawMap]
  symm; exact f.surjective.forall

lemma rawMap_injective_flat [Flat f] [Surjective f] :
    Function.Injective f.rawMap := by
  intro s t h
  funext x
  obtain ⟨y,rfl⟩ := f.surjective x
  let := (f.mapOs y).toAlgebra
  let +zeta A := X.Os (f y)
  let +zeta B := Y.Os y
  have : Module.Flat A B := Flat.stalkMap f y
  have : IsLocalHom (algebraMap A B) := inferInstanceAs (IsLocalHom (f.mapOs y))
  have : Module.FaithfullyFlat A B := .of_flat_of_isLocalHom
  exact FaithfulSMul.algebraMap_injective A B (congrFun h y)

lemma rawMap_eq_of_pair {s : Y.Raw}
    (h : (pullback.fst f f).rawMap s = (pullback.snd f f).rawMap s)
    {Z : Scheme.{0}} {a b : Z ⟶ Y} (e : a ≫ f = b ≫ f) :
    a.rawMap s = b.rawMap s := by
  have hh := congrArg (pullback.lift a b e).rawMap h
  simpa only [← RingHom.comp_apply, ← comp_rawMap, pullback.lift_fst, pullback.lift_snd] using hh

variable [Flat f] [Surjective f] [QuasiCompact f] {L : X.Line}

lemma fpqc_section {s : Y.Raw} (hs : (f.lineMap L).Reg s)
    (h : (pullback.fst f f).rawMap s = (pullback.snd f f).rawMap s) :
    ∃ t : X.Raw, L.Reg t ∧ f.rawMap t = s := by
  obtain ⟨T⟩ := TotalSpace.assemblyStepTotExists (fun _ : Unit => L)
  obtain ⟨g,hg,eg⟩ := T.universal f (fun _ => s) (fun _ => hs)
  obtain ⟨j,e⟩ : ∃ j, f ≫ j = g :=
    ⟨_, EffectiveEpi.fac f g (fun a b w => T.hom_ext
      (by rw [Category.assoc, Category.assoc, hg, w])
      (fun i => by simpa only [comp_rawMap, RingHom.comp_apply, eg] using f.rawMap_eq_of_pair h w))⟩
  have r : j ≫ T.π = 𝟙 X := (cancel_epi f).mp (by rw [← Category.assoc, e, hg, Category.comp_id])
  refine ⟨j.rawMap (T.coord ()), ?_, ?_⟩
  · have k := (T.reg ()).pull j
    simpa only [← MonoidHom.comp_apply, ← comp_lineMap, r, id_lineMap, MonoidHom.id_apply] using k
  · rw [← RingHom.comp_apply, ← comp_rawMap, e, eg]

lemma fpqc_frame {u : Y.Rawˣ} (hu : (f.lineMap L).Reg u.val)
    (h : (pullback.fst f f).rawMap u = (pullback.snd f f).rawMap u) :
    ∃ w : X.Rawˣ, L.Reg w.val ∧ f.rawMap w.val = u.val := by
  obtain ⟨t,ht,e⟩ := f.fpqc_section hu h
  exact ⟨((f.rawMap_unit_iff t).mp (e.symm ▸ u.isUnit)).unit, ht,e⟩

lemma fpqc_reg_iff (t : X.Raw) :
    (f.lineMap L).Reg (f.rawMap t) ↔ L.Reg t := by
  refine ⟨fun h => ?_, fun h => h.pull f⟩
  obtain ⟨s,hs,e⟩ := f.fpqc_section h (by
    rw [← RingHom.comp_apply, ← comp_rawMap, pullback.condition]
    simp)
  exact f.rawMap_injective_flat e ▸ hs

end AlgebraicGeometry.Scheme.Hom
