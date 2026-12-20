module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.TateShafarevich.Spec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.TateShafarevich.Nis
public import OAI.AlgebraicGeometry.FunctionFieldBSD.TateShafarevich.Lang
public import OAI.AlgebraicGeometry.FunctionFieldBSD.TateShafarevich.StrictPush
public import OAI.AlgebraicGeometry.FunctionFieldBSD.TateShafarevich.Strict
public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.AGpEtExtras

import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Generic
import OAI.NumberTheory.Transcendence.MixedTate.AV.BaseChange
/-!
# Sha and classes on a good-reduction open
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence.AGp

variable {S : Scheme.{0}} [IsLocallyNoetherian S] (G : AGp S) [IsProper G.alg.π]

lemma etPull_H0_valuation {R : Type} [CommRing R] [IsDomain R] [ValuationRing R]
    (s : Sp R ⟶ S) :
    let j := Sp.map (algebraMap R (FractionRing R))
    Function.Bijective ((G.etPull (s := s) j rfl).H 0) := by
  intro j
  rw [← (G.etH0 s).bijective.of_comp_iff, Function.comp_def, funext (G.etPull_H0 s _ _)]
  refine (G.etH0 _).bijective.comp ?_

  rw [Function.bijective_iff_existsUnique]
  intro b
  have h : IsProper G.alg.π := inferInstance
  rw [IsProper.eq_valuativeCriterion] at h
  obtain ⟨l⟩ := h.1.1.1 ⟨R, FractionRing R,b.hom,s,⟨b.over⟩⟩
  exact ⟨⟨l.default.l,l.default.fac_right⟩, OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods.Sec.ext l.default.fac_left, fun a e =>
    OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods.Sec.ext (congrArg CommSq.LiftStruct.l
      (l.uniq ⟨a.hom, congrArg OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods.Sec.hom e, a.over⟩))⟩

end OAI.NumberTheory.Transcendence.AGp

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Window

variable {B : Base} (w : Window B) (G : AGp w.U)

lemma generic_isPush [EtLocalBC.{0}] [IsProper G.alg.π] :
    (G.etPull w.η (Category.comp_id _)).IsPush := by

  have sq : IsPullback (𝟙 _) w.η B.η.hom w.j :=
    IsPullback.of_horiz_isIso_mono ⟨(Category.id_comp _).trans w.triangle.symm⟩
  have : Flat w.η := MorphismProperty.of_isPullback (P := @Flat) sq inferInstance
  have : Mono w.η := sq.mono_snd_of_mono
  refine AbSh.Arrow.isPush_of_strictTest rfl fun x => ?_
  obtain ⟨_,_,_⟩ := val_strict w.j x
  obtain ⟨j,pb⟩ := pb_frac w.η x
  have := StrictUniqueLift.base_change pb.flip
  refine ⟨_,_,_,pb,_,_, G.etPull j pb.w, G.etPull _ (Category.comp_id x.locMap),
    G.etPull _ rfl, G.etPull_bijective _ _, G.etPull_bijective _ _, rfl,rfl,rfl,
    ?_, .of_bijective (G.etPull_H0_valuation _)⟩
  rw [AGp.etPull_comp, AGp.etPull_comp]
  congr 1
  exact pb.w.symm


variable [EtLocalBC.{0}] [EtIntegralBC.{0}]
open EtSite

lemma mem_endKer_all (hG : G.Good) (x : (G.et (𝟙 _)).H 1) :
    x ∈ w.endKer G ↔ ∀ v : B.V, G.etRes (Sp.map v.loc ≫ w.η) x = 0 := by
  simp only [endKer, AddSubgroup.mem_iInf, AddMonoidHom.mem_ker]
  refine ⟨fun h v => ?_, fun h v _ => h v⟩
  by_cases mem : v.x ∈ Set.range w.j
  swap
  · exact h v ((w.mem_ends v).mpr mem)
  have ra : Set.range v.arcPt.hom ⊆ Set.range w.j := by
    rintro _ ⟨y,rfl⟩
    refine ((IsLocalRing.specializes_closedPoint y).map v.arcPt.hom.continuous).mem_open
      w.j.isOpenMap.isOpen_range ?_
    change v.arcPt.support ∈ Set.range w.j
    rw [← v.support_pt, ← v.cres_arcPt, Scheme.pt.support_map] at mem
    exact mem
  let a := IsOpenImmersion.lift w.j v.arcPt.hom ra
  have hv : (map a).Vanishes x := by
    have := hG.smooth
    have := AGp.subsingleton_H_one_pull (𝟙 _) (Sp.map v.cres ≫ a) (hG.baseChange _)
    exact v.arc_vanishes _ rfl (Subsingleton.elim ..)
  refine hv.apply_comp _ (map (Sp.map v.cincl)) ?_
  rw [AGp.etPull_base, ← map_comp]
  congr 1
  rw [← cancel_mono w.j, Category.assoc, Category.assoc, w.triangle,
    IsOpenImmersion.lift_fac, v.arc_square.w]


lemma sha_equiv_endKer [Resolution.Available] [Spread.BasicFacts.{0}] [EtCoherence]
    [SiteTower.Continuity.{1,1,0,0,0}]
    (h : G.Good) (proper : IsProper G.alg.π)
    (A : AGp (Sp B.K)) (c : AGp.Cart w.η A G) :
    Nonempty (B.Sha A ≃+ w.endKer G) := by
  let g := G.etPull w.η (Category.comp_id _)
  have hi := (c.et _).isPush_iff.mpr (c.et_bijective (Category.id_comp w.η))
  let u := hi.factor g (map w.η) (Geom.comp_id _).symm
  have hu : u.IsPush :=
    (hi.comp_iff _).mp (by unfold u; rw [hi.comp_factor]; exact w.generic_isPush G)
  have ker (x) : u.H 1 x ∈ B.shaKer A ↔ x ∈ w.endKer G := by
    rw [Base.mem_shaKer, mem_endKer_all _ _ h]
    refine forall_congr' fun v => ?_
    have hi' := (c.et _).isPush_iff.mpr
      (c.et_bijective (s := Sp.map v.loc) rfl)
    rw [← map_eq_zero_iff _ hi'.injective_H_one, Base.resH1,
      ← AddMonoidHom.comp_apply, ← AbSh.Arrow.comp_H,
      AGp.Cart.et, (OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods.HomRel.ofCart c).et_etPull (Category.id_comp w.η)
        _ _ rfl,
      ← AddMonoidHom.comp_apply, ← AbSh.Arrow.comp_H, AbSh.Arrow.comp_assoc]
    rw [show ((OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods.HomRel.ofCart c).et _).arrow.comp u = g from hi.comp_factor ..]
    unfold g
    rw [AGp.etPull_comp]
  refine Nonempty.map AddEquiv.symm (Base.subgroupEquiv _ hu.injective_H_one
    (fun x => (ker x).mpr) (fun y hy => ?_))
  have hs := hu.comp ((map w.j).isPush_counitAbArrow _)
  obtain ⟨z,-,hz⟩ := Base.sha_lift hs
    ((map_comp ..).symm.trans (congrArg map w.triangle)) y hy
  rw [AbSh.Arrow.comp_H, AddMonoidHom.comp_apply] at hz
  exact ⟨_, (ker _).mp (hz.symm ▸ hy), hz⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Window
