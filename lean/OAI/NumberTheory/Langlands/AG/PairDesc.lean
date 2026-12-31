module

public import OAI.NumberTheory.Langlands.AG.GD.SimplicialPair
public import OAI.NumberTheory.Langlands.AG.EQC.Basic
public import OAI.NumberTheory.Langlands.AG.QC.Move
public import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf
public import OAI.NumberTheory.Langlands.AG.Bund
public import OAI.NumberTheory.Langlands.AG.ZariskiDefs
import OAI.NumberTheory.Langlands.AG.Cocycle
import OAI.NumberTheory.Langlands.AG.EQC.Tensor
import OAI.NumberTheory.Langlands.HasRank.Away

/-! # Descending EQC from Čech pairs -/

public section

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [CommRing k] {U X : Space k} {c : U ⟶ X}

lemma QC.HasRank.of_cover (hc : ZarSurj c) {M : QC X} {n : ℕ}
    (h : ((QC.pull c).obj M).HasRank n) : M.HasRank n := by
  intro A x
  refine HasRank.of_principal_locus fun q => ?_
  obtain ⟨s,hs,u,hu⟩ := ((hc x) q).exists_away
  exact ⟨s,hs,HasRank.to_principal_locus s (h u) (M.isBC (toAway s) hu.symm)⟩

lemma GD.pair_edge {A} (u v : U A) (e) : (GD.pair c).Edge ⟨(u,v),e⟩ u v := ⟨rfl,rfl⟩

namespace EQC

structure PairDesc (M : EQC (GD.pair c)) where
  N : QC X
  iso : M.val ≅ (QC.pull c).obj N
  act {A} (u v : U A) (e) (m : M.val.obj u) :
    iso.hom.app v (M.act (GD.pair_edge u v e) m) = N.move e (iso.hom.app u m)

lemma PairDesc.exists (hc : ZarSurj c) (M : EQC (GD.pair c)) : Nonempty M.PairDesc := by
  let z : QC.Cocycle (fun _ : Unit => c) (fun _ => M.val) := {
    tr := fun u v e => M.act (GD.pair_edge u v e)
    refl := fun _ m => M.act_id m
    trans := fun _ _ _ _ _ _ => M.act_act _ _ _ rfl _
    naturality := fun φ _ _ => M.map_act φ _ _ rfl rfl rfl _ }
  obtain ⟨N,i,h⟩ := z.exists_glue hc.fpqc.joint
  refine ⟨⟨N,(i ()).symm,?_⟩⟩
  intro A u v e m
  apply (QC.appEquiv (i ()) v).injective
  have E := h () () u v e ((QC.appEquiv (i ()) u).symm m)
  rw [← QC.appEquiv_apply, LinearEquiv.apply_symm_apply] at E
  change QC.appEquiv _ _ ((QC.appEquiv (i ()) v).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  exact E


namespace PairDesc
variable {M : EQC (GD.pair c)} (D : PairDesc M)
  {A B : CommAlgCat.{0} k}

lemma rank (hc : ZarSurj c) {n : ℕ} (h : M.val.HasRank n) : D.N.HasRank n :=
  .of_cover hc (fun _ u => (h u).equiv (QC.appEquiv D.iso u))

@[expose] def equiv {u : U A} {x : X A} (e : c.app u = x) :
    M.val.obj u ≃ₗ[A] D.N.obj x :=
  (QC.appEquiv D.iso u).trans (D.N.moveEquiv e)

lemma map {u : U A} {v : U B} {x : X A} {y : X B} (φ : A ⟶ B)
    (ex : c.app u = x) (ey : c.app v = y)
    (eu : U.map φ u = v) (em : X.map φ x = y) (m : M.val.obj u) :
    D.equiv ey (M.val.map φ eu m) = D.N.map φ em (D.equiv ex m) := by
  subst x; subst y
  exact D.iso.hom.naturality φ eu m

lemma equiv_act {u v : U A} {x : X A} (eu : c.app u = x) (ev : c.app v = x) (m) :
    D.equiv ev (M.act (GD.pair_edge u v (eu.trans ev.symm)) m) = D.equiv eu m := by
  subst x
  change D.N.move ev (D.iso.hom.app _ _) = _
  erw [D.act,QC.move_move]
  rfl

end OAI.NumberTheory.Langlands.AG.EQC.PairDesc
