module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.PathValue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Rel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.SmoothSpec

/-!
# Relative path readout
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

public section

namespace BSD.P5.Raw
open Plate Sing

variable {A B A' B' : Type} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace A'] [TopologicalSpace B']
  {f : A → B} {f' : A' → B'} {u : A → A'} {v : B → B'}
  {M N : Type} [AddCommGroup M] [AddCommGroup N]

variable (hf : Continuous f) (a b : A) (p : PathQ (f a) (f b))

lemma cycleLeft {c : Sing.Rel hf M} (hc : (Sing.Rel hf M).Cycle c) :
    (Co B M).Cycle c.1 := congrArg Prod.fst hc

private def fromCycles : (Sing.Rel hf M).cycles.dg →+ M where
  toFun z := evalPath p z.1.1 (cycleLeft hf z.2) + atPt a z.1.2 - atPt b z.1.2
  map_zero' := by
    change evalPath p (0 : Co B M) _ + atPt a 0 - atPt b 0 = 0
    simp
  map_add' z w := by
    change evalPath p (z.1.1 + w.1.1) _ + atPt a (z.1.2 + w.1.2) -
      atPt b (z.1.2 + w.1.2) = _
    rw [evalPath_add p (cycleLeft hf z.2) (cycleLeft hf w.2), map_add, map_add]
    abel

def evalRel : RelBetti hf M →+ M :=
  descend (Sing.Rel hf M).classMap.toAddMonoidHom (fromCycles hf a b p)
    (Sing.Rel hf M).surjective_classMap (by
      rintro ⟨z, hz⟩ h
      obtain ⟨w, rfl⟩ := (DG.classMap_eq_zero _).mp h
      change evalPath p ((Co B M).d w.1) _ +
        atPt a (pull hf M w.1 - (Co A M).d w.2) -
        atPt b (pull hf M w.1 - (Co A M).d w.2) = 0
      simp [atPt_pull])

lemma evalRel_cl (z : Sing.Rel hf M) (h) :
    evalRel hf a b p ((Sing.Rel hf M).cl z h) =
      evalPath p z.1 (cycleLeft hf h) + atPt a z.2 - atPt b z.2 :=
  descend_apply _ _ _ _ (⟨z, h⟩ : (Sing.Rel hf M).cycles.dg)

lemma evalRel_trans (c : A) (q : PathQ (f b) (f c)) (x : RelBetti hf M) :
    evalRel hf a c (p.trans q) x = evalRel hf a b p x + evalRel hf b c q x := by
  induction x using DG.H_induction
  simp only [evalRel_cl, evalPath_trans]
  abel

lemma evalRel_refl (x : RelBetti hf M) :
    evalRel hf a a (.refl _) x = 0 := by
  induction x using DG.H_induction
  simp [evalRel_cl]

lemma evalRel_in (y : Betti A M) :
    evalRel hf a b p (bRelIn hf M y) = bAtPt a y - bAtPt b y := by
  obtain ⟨z, hz, rfl⟩ := DG.exists_cl _ y
  rw [DG.Hom.H_cl, evalRel_cl, bAtPt_cl, bAtPt_cl]
  change evalPath p (0 : Co B M) _ + atPt a z - atPt b z = _
  rw [evalPath_zero, zero_add]

lemma evalRel_pull (hf' : Continuous f') (hu : Continuous u) (hv : Continuous v)
    (sq : ∀ a, v (f a) = f' (u a)) (x : RelBetti hf' M) :
    evalRel hf a b p (bRelPull hf hf' hu hv sq M x) =
      evalRel hf' (u a) (u b) ((p.push hv).cast (sq a).symm (sq b).symm) x := by
  obtain ⟨z, hz, rfl⟩ := DG.exists_cl _ x
  rw [DG.Hom.H_cl, evalRel_cl, evalRel_cl, evalPath_cast]
  change evalPath p (pull hv M z.1) _ + atPt a (pull hu M z.2) - atPt b (pull hu M z.2) = _
  rw [evalPath_pull p hv (cycleLeft hf' hz), atPt_pull, atPt_pull]

lemma evalRel_coeff (r : M →+ N) (x : RelBetti hf M) :
    evalRel hf a b p (bRelCoeff hf r x) = r (evalRel hf a b p x) := by
  obtain ⟨z, hz, rfl⟩ := DG.exists_cl _ x
  rw [DG.Hom.H_cl, evalRel_cl, evalRel_cl, map_sub, map_add]
  change evalPath p (coeff B r z.1) _ + atPt a (coeff A r z.2) - atPt b (coeff A r z.2) = _
  rw [evalPath_coeff p r (cycleLeft hf hz), atPt_coeff, atPt_coeff]

lemma evalRel_smul {R : Type} [CommRing R] [Module R M] (r : R) (x : RelBetti hf M) :
    evalRel hf a b p (r • x) = r • evalRel hf a b p x := by
  rw [← bRelCoeff_scale, evalRel_coeff]
  rfl

end BSD.P5.Raw

end

/-!
## Reading relative periods by primitives

Primitive pullback formula for `evalRel` on specified paths.
-/

@[expose] public section

open BSD.Plate Sing

namespace BSD.P5.Raw

variable {A B A' B' : Type} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace A'] [TopologicalSpace B']
  {f : A → B} {f' : A' → B'} {u : A → A'} {v : B → B'}

open Stage

variable {M : Stage A} {N : Stage B} {M' : Stage A'} {N' : Stage B'}

-- As for smooth calibration, pull back to a constant point.
private theorem eval_per (δ : M.dR) (hδ : M.dR.Cycle δ) (a) :
    bAtPt a (M.per (M.dR.cl δ hδ)) = M.scalar δ.val a := by
  have h := M.smooth_const M (c := a)
  have e : (M.dRPull M h).H (M.dR.cl δ hδ) =
      M.scalar δ.val a • M.dR.cl 1 M.dR_cycle_one := by
    rw [DG.Hom.H_cl, ← DG.cl_smul]
    exact DG.cl_congr (M.dR_ext (M.pull_const M a δ.val))
  have q := congrArg (fun z => bAtPt a (M.per z)) e
  simpa only [per_dRPull, bAtPt_bPull, per_smul, per_one, bAtPt_smul, bAtPt_bOne,
    smul_eq_mul, mul_one] using q

theorem evalRel_primitive (hf : M.Smooth N f)
    {s : M.dRRel N hf} (hs : (M.dRRel N hf).Cycle s) (hs₂ : s.2 = 0)
    (β : N.dR) (hb : N.dR.d β = s.1)
    (a b : A) (h : PathQ (f a) (f b)) :
    evalRel hf.continuous a b h (M.perRel N hf ((M.dRRel N hf).cl s hs)) =
      (N.scalar β.val (f b) - N.scalar β.val (f a)) := by
  let δ := M.dRPull N hf β
  have hδ : M.dR.Cycle δ := by
    have e := congrArg Prod.snd hs
    change M.dRPull N hf s.1 - M.dR.d s.2 = 0 at e
    rwa [hs₂, map_zero, sub_zero, ← hb, ← DG.Hom.d_apply₀] at e
  have he : (M.dRRel N hf).cl s hs =
      (M.dRPull N hf).fiberIn.H (-M.dR.cl δ hδ) := by
    rw [← DG.cl_neg, DG.Hom.H_cl, DG.cl_eq]
    refine ⟨(β, 0), Prod.ext ?_ ?_⟩
    · change N.dR.d β = s.1 - 0
      rw [hb, sub_zero]
    · change δ - M.dR.d 0 = s.2 - -δ
      simp [hs₂]
  rw [he, perRel_fiberIn]
  rw [evalRel_in]
  symm
  rw [map_neg, map_neg, map_neg, eval_per, eval_per]
  change _ = -M.scalar (M.pull N f β.val) a - -M.scalar (M.pull N f β.val) b
  rw [neg_sub_neg, scalar_pull]

theorem evalRel_pulled (hf : M.Smooth N f) (hf' : M'.Smooth N' f')
    (hu : M.Smooth M' u) (hv : N.Smooth N' v) (sq : ∀ a, v (f a) = f' (u a))
    {s : M'.dRRel N' hf'} (hs : (M'.dRRel N' hf').Cycle s) (hs₂ : s.2 = 0)
    (β : N.dR) (hb : N.d β.val = N.pull N' v s.1.val)
    (a b : A) (h : PathQ (f a) (f b)) :
    evalRel hf'.continuous (u a) (u b)
      ((h.push hv.continuous).cast (sq a).symm (sq b).symm)
      (M'.perRel N' hf' ((M'.dRRel N' hf').cl s hs)) =
      (N.scalar β.val (f b) - N.scalar β.val (f a)) := by
  rw [← evalRel_pull hf.continuous a b h _ hu.continuous hv.continuous sq]
  rw [← perRel_pull M N M' N' hf hf' hu hv, DG.Hom.H_cl]
  refine evalRel_primitive hf _ ?_ β ?_ a b h
  · change M.dRPull M' hu s.2 = 0
    rw [hs₂, map_zero]
  · exact N.dR_ext hb

/-- The difference of end values of a primitive of a pullback can be read
from the relative period, if the endpoints map into the boundary. -/
theorem evalRel_endpoints (hf' : M'.Smooth N' f') (hv : N.Smooth N' v)
    {s : M'.dRRel N' hf'} (hs : (M'.dRRel N' hf').Cycle s) (hs₂ : s.2 = 0)
    (β : N.dR) (hb : N.d β.val = N.pull N' v s.1.val)
    (a b : B) (h : PathQ a b) {a' b'} (ha : f' a' = v a) (hb' : f' b' = v b) :
    evalRel hf'.continuous a' b' ((h.push hv.continuous).cast ha hb')
      (M'.perRel N' hf' ((M'.dRRel N' hf').cl s hs)) =
      (N.scalar β.val b - N.scalar β.val a) := by
  have ht : IsLocalHomeomorph (fun _ : Bool => (0 : Fin 0 → ℝ)) := by
    rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
    intro i
    refine ⟨{i}, by simp, Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      continuous_of_discreteTopology (Function.injective_of_subsingleton _) ?_⟩
    exact fun _ _ => isOpen_discrete _
  let S := (Room _).lift ht
  let g : Bool → B := fun i => cond i b a
  let u : Bool → A' := fun i => cond i b' a'
  have hg : S.Smooth N g := fun i => (S.smoothAt_const N (c := g i)).congr
    (by simp [Filter.EventuallyEq])
  have hu : S.Smooth M' u := fun i => (S.smoothAt_const M' (c := u i)).congr
    (by simp [Filter.EventuallyEq])
  exact evalRel_pulled hg hf' hu hv (by rintro (_|_); exact ha.symm; exact hb'.symm)
    hs hs₂ β hb false true h

end BSD.P5.Raw

end

end OAI.NumberTheory.BirchSwinnertonDyer
