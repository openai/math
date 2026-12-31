module

public import OAI.AlgebraicGeometry.Langlands.CFF.AGAPI
public import OAI.NumberTheory.Langlands.AG.API
import OAI.NumberTheory.Langlands.AG.MorphismsBasic
import OAI.AlgebraicGeometry.Langlands.CFF.Pack
import OAI.NumberTheory.Langlands.AG.PerfectionScheme
import OAI.NumberTheory.Langlands.AG.FiniteType
import OAI.NumberTheory.Langlands.AG.ValuativeCriterion

/-! # Function-field points on perfected quasi-projective schemes -/

@[expose] public section

noncomputable section
open Set CategoryTheory OAI.NumberTheory.Langlands.AG Space

namespace OAI.AlgebraicGeometry.Langlands.CFF

variable {k : Type} [Field k] [IsAlgClosed k]

variable {X Y : Space k}

open IntermediateField in
omit [IsAlgClosed k] in
private theorem ess_curve {F : Type} [Field F] [Algebra k F] [Algebra.EssFiniteType k F]
    (h : Cardinal.toENat (Algebra.trdeg k F) = 1) : Curve k F := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis k F
  rw [Cardinal.toENat_eq_one, ← hs.cardinalMk_eq_trdeg,Cardinal.mk_set_eq_one_iff] at h
  obtain ⟨t,rfl⟩ := h
  refine ⟨t,hs.1.transcendental ⟨t,rfl⟩,?_⟩
  have : Algebra.IsAlgebraic k⟮t⟯ F := by
    have hi := hs.isAlgebraic_field
    rw [show range (Subtype.val : ({t} : Set F) → F) = {t} from Subtype.range_coe] at hi
    exact hi
  have := Algebra.EssFiniteType.of_comp k k⟮t⟯ F
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

omit [IsAlgClosed k] in
private theorem dim_curve (h : LocallyFiniteType (toPt Y)) (y : Y.Pt)
    (hy : dimCl y = 1) : Curve k (residue y) := by
  rw [h.locallyFiniteExpansion.dimCl_eq_trdeg] at hy
  have := h.residue_essFiniteType y
  exact ess_curve hy

variable (p : ℕ) [Fact p.Prime] [CharP k p]

omit [IsAlgClosed k] in
private theorem root_residue [PerfectRing k p] [IsPerfect p X] [IsScheme X] (x : X.Pt) :
    PerfectRing (residue x) p := by
  obtain ⟨A,s,hs,q,rfl⟩ := IsScheme.exists_chart x
  have : PerfectRing A p := Chart.perfectRing p ⟨A,s,hs⟩
  let e := CommAlgCat.algEquivOfIso (hs.residueIso q)
  let B := A ⧸ q.asIdeal
  have : CharP (residue (point s q)) p := charP_of_injective_algebraMap (algebraMap k _).injective p
  have : Nontrivial A := (algebraMap A q.asIdeal.ResidueField).domain_nontrivial
  have : CharP A p := charP_of_injective_algebraMap (algebraMap k _).injective p
  refine PerfectRing.ofSurjective _ _ fun y => ?_
  obtain ⟨a,b,_,h⟩ := IsFractionRing.div_surjective B (show q.asIdeal.ResidueField from e y)
  have root (z : B) : ∃ t : B, t ^ p = z := by
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨t,rfl⟩ := (frobeniusEquiv A p).surjective z
    exact ⟨_,(map_pow (Ideal.Quotient.mk q.asIdeal) t p).symm⟩
  obtain ⟨a,rfl⟩ := root a
  obtain ⟨b,rfl⟩ := root b
  rw [map_pow,map_pow, ← div_pow] at h
  let z := algebraMap B q.asIdeal.ResidueField a / algebraMap B q.asIdeal.ResidueField b
  change (z : residueAlg q)^p = e y at h
  refine ⟨e.symm z, ?_⟩
  rw [frobenius_def, ← map_pow,h,e.symm_apply_apply]

private theorem generic [IsPerfect p X] [IsScheme X] {f : X ⟶ Y} (hf : PerfectEquiv p f)
    (hy : LocallyFiniteType (toPt Y)) {K : Type} [Field K] [Algebra k K]
    (a : X (CommAlgCat.of k K)) (ha : dimCl (point a ⊥) = 1) :
    ∃ (D : FunctionField k) (gen : X D.Gen) (g : D.Gen ⟶ CommAlgCat.of k K),
      X.map g gen = a := by
  have := hy.locallyFiniteExpansion.scheme
  let x := point a ⊥
  let y := ptMap f x
  have := dim_curve hy y ((dimCl_of_homeo hf.isHomeomorph.homeomorph x).trans ha)
  let D := pack k (residue y) p
  have : PerfectRing (residue x) p := root_residue p x
  have : PerfectRing D.Gen p := inferInstanceAs (PerfectRing D.Generic p)
  let i : residue y ⟶ D.Gen := CommAlgCat.ofHom D.incl
  obtain ⟨gen,hg⟩ := (hf D.Gen).2 (Y.map i (residuePoint y))
  let u : D.F →ₐ[k] residue x := (residueMap f x y rfl).hom
  let g : D.Gen ⟶ residue x := CommAlgCat.ofHom (D.lift p (R := residue x) u)
  have he : i ≫ g = residueMap f x y rfl := by
    ext t
    exact D.lift_incl p u t
  have hg' : X.map g gen = residuePoint x := by
    apply (hf _).1
    rw [f.naturality,hg,← Y.map_comp,he,map_residueMap]
  obtain ⟨r,hr⟩ := residue_lift x a (fun q => by rw [Subsingleton.elim q ⊥])
  exact ⟨D,gen,g ≫ r,by rw [X.map_comp,hg',hr]⟩

private theorem spread_lt (hy : LocallyFiniteType (toPt Y)) (D : FunctionField k) :
    Spreads D Y := by
  have := hy.locallyFiniteExpansion.scheme
  intro w y
  obtain ⟨A,z,hz,h⟩ := IsScheme.exists_chart (point y (IsLocalRing.closedPoint _))
  let c : Chart Y := ⟨A,z,hz⟩
  obtain ⟨g,hg⟩ := c.openImm.exists_lift_localRing y (by rw [c.range_ptMap]; exact h)
  change A ⟶ D.Loc w at g
  change Y.map g z = y at hg
  let u : A →ₐ[k] D.Generic := (D.localRing w).val.comp g.hom
  let bad a := {i | u a ∉ D.localRing i}
  have hb a : (bad a).Finite := (D.finite_support (u a)).subset (fun i hi hz =>
    hi ((D.mem_localRing i).mpr hz.ge))
  obtain ⟨t,ht⟩ := (hy.finiteType_chart hz).out
  let S := ⋃ a ∈ t, bad a
  have hm : ⊤ ≤ (D.reg S).comap u := by
    rw [← ht]
    exact Algebra.adjoin_le (by
      intro a ha i hi
      by_contra h
      exact hi (mem_biUnion ha h))
  have hw : w ∉ S := by
    intro he
    obtain ⟨a,_,h⟩ := mem_iUnion₂.mp he
    exact h (g.hom a).property
  let j : A ⟶ D.Reg S := CommAlgCat.ofHom (u.codRestrict _ fun _ => hm trivial)
  have e : j ≫ D.regLoc hw = g := by ext; rfl
  refine ⟨S,t.finite_toSet.biUnion (fun a _ => hb a),hw,Y.map j z,?_⟩
  rwa [← Y.map_comp,e]

private theorem facts [QcSepScheme X] [IsPerfect p X] {f : X ⟶ Y} (hf : PerfectEquiv p f)
    (hy : LocallyFiniteType (toPt Y)) : PQPNetFacts X := by
  have lfe := hy.locallyFiniteExpansion
  have := lfe.scheme
  refine ⟨QcSepScheme.separated.valuativeUniqueness,
    fun h => h.valuativeExistence (representable _),
    fun a => ?_,fun D w z => ?_,generic p hf hy⟩
  · rw [← dimCl_of_homeo hf.isHomeomorph.homeomorph]
    change dimCl (ptMap f (point a ⊥)) = _
    rw [ptMap_point,lfe.dimCl_eq_trdeg,Cardinal.toENat_eq_zero,trdeg_eq_zero_iff]
    obtain ⟨i,_⟩ := residue_lift (point (f.app a) ⊥) (f.app a)
      (fun q => by rw [Subsingleton.elim q ⊥])
    let u : residue (point (f.app a) ⊥) →ₐ[k] k := i.hom
    exact Algebra.IsAlgebraic.of_injective u u.injective
  · obtain ⟨S,hs,hw,y,he⟩ := spread_lt hy D w (f.app z)
    have : PerfectRing (D.Reg S) p := D.perfectReg p
    have : PerfectRing (D.Loc w) p := D.perfectLocal w p
    obtain ⟨x,hx⟩ := (hf _).2 y
    exact ⟨S,hs,hw,x,(hf _).1 (by rw [f.naturality,hx,he])⟩

theorem pqpNetFacts [ChartedAPI k] (h : PerfectQP X) : PQPNetFacts X := by
  have := h.qcSepScheme
  have hc := h.charted
  obtain ⟨q,hq,hchar,hper,Y,hy,⟨e⟩⟩ := h
  have := hc.isPerfect q
  exact facts q ((PerfectEquiv.of_isIso q e.hom).comp (PerfectEquiv.proj q Y))
    (QP.finiteType Y).locallyFiniteType

end OAI.AlgebraicGeometry.Langlands.CFF
