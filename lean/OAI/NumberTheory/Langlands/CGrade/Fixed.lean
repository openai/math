module

public import OAI.NumberTheory.Langlands.ArenaTwist

/-!
# Invariants in graded spaces
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.CGrade

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  (g : CGrade V) (h : CGrade W)
  {Γ : Type}
  (r : Γ → V →L[ℂ] V) (s : Γ → W →L[ℂ] W)

/-- Simultaneous invariants. -/
def fixed : Submodule ℂ V where
  carrier := {x | ∀ a, r a x = x}
  zero_mem' := by intro; simp
  add_mem' hx hy a := by rw [map_add,hx a,hy a]
  smul_mem' c _ hx a := by rw [map_smul,hx a]

lemma mem_fixed (x) : x ∈ fixed r ↔ ∀ a, r a x = x := .rfl

lemma isClosed_fixed : IsClosed (fixed r : Set V) := by
  change IsClosed {x | ∀ a, r a x = x}
  rw [← Set.iInter_ofPred]
  exact isClosed_iInter fun a => isClosed_eq (r a).continuous continuous_id'

instance [CompleteSpace V] : CompleteSpace (fixed r) :=
  (isClosed_fixed r).completeSpace_coe

/-- Simultaneous invariants of degree i. -/
def fixedPiece (i : ℤ) : Submodule ℂ V := g.piece i ⊓ fixed r

lemma mem_fixedPiece (i x) :
    x ∈ g.fixedPiece r i ↔ g.Homog i x ∧ x ∈ fixed r := .rfl

lemma isClosed_fixedPiece (i) :
    IsClosed (g.fixedPiece r i : Set V) :=
  (g.isClosed i).inter (isClosed_fixed r)

instance [CompleteSpace V] (i) : CompleteSpace (g.fixedPiece r i) :=
  (g.isClosed_fixedPiece r i).completeSpace_coe

/-- Invariant spaces under a coordinate identification of degree i. -/
def fixedPieceEquiv (i : ℤ)
    (e : W ≃L[ℂ] g.piece i)
    (he : ∀ a x, (e (s a x)).val = r a (e x)) :
    fixed s ≃L[ℂ] g.fixedPiece r i := by
  let f := (g.piece i).subtypeL.comp
    (e.toContinuousLinearMap.comp (fixed s).subtypeL)
  let back := e.symm.toContinuousLinearMap.comp
    ((g.fixedPiece r i).subtypeL.codRestrict (g.piece i) (fun x => x.prop.1))
  have hf (x) : f x ∈ g.fixedPiece r i := by
    refine ⟨(e x).prop, fun a => ?_⟩
    change r a (e x) = e x
    rw [← he,x.prop a]
  have hb (x) : back x ∈ fixed s := by
    let v : g.piece i := ⟨x, x.prop.1⟩
    intro a
    apply e.injective
    change e (s a (e.symm v)) = e (e.symm v)
    apply Subtype.ext
    rw [he,e.apply_symm_apply]
    exact x.prop.2 a
  exact ContinuousLinearEquiv.equivOfInverse'
    (f.codRestrict _ hf) (back.codRestrict _ hb)
    (ContinuousLinearMap.ext fun x =>
      Subtype.ext (congrArg (fun a : g.piece i => a.val) (e.apply_symm_apply ⟨x,x.prop.1⟩)))
    (ContinuousLinearMap.ext fun x =>
      Subtype.ext (e.symm_apply_apply x.val))

@[simp] lemma fixedPieceEquiv_apply (i e he x) :
    (g.fixedPieceEquiv r s i e he x).val = (e x).val := rfl

lemma proj_fixedPiece (hr : ∀ a, g.Pres g (r a)) {x} (hx : x ∈ fixed r) (i) :
    g.proj i x ∈ g.fixedPiece r i :=
  ⟨g.homog_proj _ _, fun a => by rw [← (hr a).proj,hx a]⟩

open PTensor

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ρ : Γ → E →L[ℂ] E)

/-- In particular on twists... -/
def twistedPieceEquiv (i : ℤ) (e : W ≃L[ℂ] g.piece i)
    (he : ∀ a x, (e (s a x)).val = r a (e x)) :
    fixed (fun a => map (ρ a) (s a)) ≃L[ℂ]
      (g.twist E).fixedPiece (fun a => map (ρ a) (r a)) i := by
  let c := PTensor.congr (.refl ℂ E) e
  let d := g.twistPiece E i
  refine fixedPieceEquiv _ _ _ _ (c.trans d) ?_
  intro a x
  simp only [c,d,ContinuousLinearEquiv.trans_apply,twistPiece_val]
  induction x with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | add _ _ hx hy => simp [hx,hy]
  | tmul v w => simp [he]

lemma twistedPieceEquiv_val (i e he x) :
    (g.twistedPieceEquiv r s ρ i e he x).val =
      map (.id _ _) ((g.piece i).subtypeL.comp e.toContinuousLinearMap) x.val := by
  change (g.twistPiece E i (PTensor.congr (.refl ℂ E) e x.val)).val = _
  rw [twistPiece_val, PTensor.congr_apply, ← ContinuousLinearMap.comp_apply, ← map_comp]
  rfl

end OAI.NumberTheory.Langlands.CGrade
