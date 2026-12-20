module

public import OAI.NumberTheory.Transcendence.Deep.Et.EtGen
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbCohom
import OAI.NumberTheory.Transcendence.Geo.Topos.GodAug

/-! Acyclicity of strictly local schemes. -/

@[expose] public section
namespace OAI.NumberTheory.Transcendence.AbSh
open _root_.AlgebraicGeometry

lemma H_strict {X : Scheme.{0}} (A : AbSh (EtSite X)) {i : ℤ} (hi : i ≠ 0)
    {x : X} (hx : IsStrictCenter x) : Subsingleton (A.H i) := by
  obtain ⟨p,rfl⟩ := OverPoint.center_surjective x
  have : Subsingleton (((A.single 0).stalk p).E i) := Cx.single.subsingleton hi
  have : Subsingleton (((A.single 0).god.stalk p).H i) :=
    ((A.single 0).augment_qiso (AbSh.single.boundedBelow A 0) p i).2.subsingleton
  exact (((A.single 0).god.sectionEval (.const _ Unit) p ()).qiso_of_bijective
    (fun j => EtSite.eval_bijective_of_strict ((A.single 0).god.sheets j) hx) i).1.subsingleton

lemma H_sepClosed {K : Type} [Field K] [IsSepClosed K] (A : AbSh (EtSite (Sp K)))
    {i : ℤ} (hi : i ≠ 0) : Subsingleton (A.H i) :=
  A.H_strict hi (isStrictCenter_field default)

end OAI.NumberTheory.Transcendence.AbSh
