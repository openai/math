module

import OAI.NumberTheory.Transcendence.Geo.Topos.GodAug
public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.QC
public import OAI.NumberTheory.Transcendence.Deep.Et.LocalSpec

import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.QCFinite
import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.QCBinary
import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.Refine
import OAI.NumberTheory.Transcendence.Deep.Et.Slice
import OAI.NumberTheory.Transcendence.Geo.Topos.ExactTool

/-!
# Acyclicity of additive group on affines

By induction, restriction to Zariski opens detects (binary cover
Mayer–Vietoris). Restriction along a finite free cover also detects
(basis argument). These two generate a topology finer than étale;
conclude by killing cohomology classes étale locally.
-/

namespace OAI.NumberTheory.Transcendence.EtO
open CategoryTheory _root_.AlgebraicGeometry OAI.AlgebraicGeometry.FunctionFieldBSD

lemma efface {X : Scheme.{0}} {i : ℤ} (hi : 0 < i)
    (x : (ab X).H i) (z : X) :
    ∃ (V : Scheme.{0}) (f : V ⟶ X), Etale f ∧ (arrow f).H i x = 0 ∧ z ∈ Set.range f := by
  let A := (ab X).single 0
  let p := OverPoint.ofPoint z
  have zro : Subsingleton ((A.god.stalk p).H i) := by
    have : Subsingleton ((A.stalk p).E i) := Cx.single.subsingleton hi.ne'
    exact (A.augment_qiso ⟨_,AbSh.single.isGE _ _⟩ p i).2.subsingleton
  obtain ⟨U,⟨u⟩⟩ := (EtSite X).inhabited p
  let t : ((EtSite X).yon U).Hom (Sh.const _ Unit) :=
    ⟨fun _ _ => (),fun _ _ _ => Sheets.global_const _ () _⟩
  obtain ⟨V,v,j,_,eq⟩ := (A.god.chartEval_H_eq u i
    ((A.god.res t).H i x) 0).mp (zro.elim ..)
  change X.EtChart at V
  refine ⟨_,V.hom,inferInstance,?_,?_⟩
  · rw [map_zero] at eq
    have he := congrArg ((((arrow V.hom).single 0).onCochains (EtSite.tautPiece _)).H i) eq
    simp only [←AddMonoidHom.comp_apply,←Cx.Hom.comp_H,map_zero] at he
    exact he
  · simpa [p] using (p.nonempty_lift_iff V.hom).mp ⟨v⟩

variable [EtIntegralBC.{0}]

lemma sp (i : ℤ) (hi : 0 ≤ i) :
    ∀ (R : Type) [CommRing R], i ≠ 0 → Subsingleton ((ab (Sp R)).H i) := by
  induction i,hi using Int.leInduction with
  | base => exact fun _ _ h => (h rfl).elim
  | succ i hi ih =>
    intro R _ _
    rcases subsingleton_or_nontrivial R with h|h
    · exact empty_H R _
    rw [subsingleton_iff_forall_eq 0]
    intro x
    obtain ⟨S,_,_,_,_,_,loc⟩ := EtRefine.finite_free
      (fun {_} f => (arrow f).H (i+1) x = 0)
      (fun g _ v => by rw [arrow_comp,AbSh.Arrow.comp_H,AddMonoidHom.comp_apply,v,map_zero])
      (efface (by omega) x)
    apply injective_finite_free R S (i+1)
    rw [map_zero]
    refine detect rfl ih _ fun q => ?_
    obtain ⟨d,hd,v⟩ := loc q
    rw [IsScalarTower.algebraMap_eq R S _,Sp.map_comp,arrow_comp,AbSh.Arrow.comp_H] at v
    exact ⟨d,hd,v⟩

public instance proof : QCEt where
  vanish X _ i hi := by
    change Subsingleton ((ab X).H i)
    have : Subsingleton ((ab (Spec Γ(X, ⊤))).H i) := sp i hi.le _ hi.ne'
    have e := congrArg (fun f => (arrow f).H i) X.isoSpec.hom_inv_id
    rw [arrow_comp,AbSh.Arrow.comp_H,arrow_id,AbSh.Arrow.id_H] at e
    have inv : Function.LeftInverse ((arrow X.isoSpec.hom).H i) ((arrow X.isoSpec.inv).H i) :=
      DFunLike.congr_fun e
    exact inv.injective.subsingleton

end OAI.NumberTheory.Transcendence.EtO
