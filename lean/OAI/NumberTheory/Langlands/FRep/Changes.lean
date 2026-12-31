module

public import OAI.NumberTheory.Langlands.LocalConditions

/-!
# Transport along change of coefficient field

We use a pointwise criterion: the two cocycles are related by some
intertwining map, linear over a common ground field. This lets us handle
finite scalar restriction and scalar extension in a unified way, in
particular projections back from infinite scalar extensions (where
continuity must be checked at the level of individual cocycles).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FRep

open scoped TensorProduct
variable (k : Type) [Field k]

private lemma exists_mapPT
    {E L X Y A : Type} [Field E] [Field L] [Algebra k E] [Algebra k L]
    [AddCommGroup X] [Module E X] [AddCommGroup Y] [Module L Y]
    [AddCommGroup A] [Module k A]
    (f : X →+ Y)
    (hf : ∀ (a : k) x, f (algebraMap k E a • x) = algebraMap k L a • f x) :
    ∃ e : PT k E X A →+ PT k L Y A,
      ∀ x a, e (PT.tmul k E x a) = PT.tmul k L (f x) a := by
  let := Module.compHom X (algebraMap k E)
  let := Module.compHom Y (algebraMap k L)
  have : IsScalarTower k E X := ⟨fun a b x => by
    rw [Algebra.smul_def, mul_smul]; rfl⟩
  have : IsScalarTower k L Y := ⟨fun a b x => by
    rw [Algebra.smul_def, mul_smul]; rfl⟩
  let g : X →ₗ[k] Y := { f with map_smul' := hf }
  let i := PT.equivTensor k E X A
  let j := PT.equivTensor k L Y A
  refine ⟨j.symm.toLinearMap.toAddMonoidHom.comp
      ((g.rTensor A).toAddMonoidHom.comp i.toLinearMap.toAddMonoidHom), fun x a => ?_⟩
  change j.symm (g.rTensor A (i _)) = _
  rw [PT.equivTensor_tmul, LinearMap.rTensor_tmul, PT.equivTensor_symm_tmul]
  rfl

variable {E L G : Type} [Field E] [Field L] [Group G]
    [TopologicalSpace E] [TopologicalSpace L] [TopologicalSpace G]
    [IsTopologicalRing E] [IsTopologicalRing L]
    {X : FRep E G} {Y : FRep L G}

section
variable [Algebra k E] [Algebra k L]

/-- Relation via a `k`-linear intertwiner. -/
def Changes (c : X.Z1) (d : Y.Z1) : Prop :=
  ∃ f : X →+ Y, (∀ (a : k) x, f (algebraMap k E a • x) = algebraMap k L a • f x) ∧
    (∀ g x, f (X.ρ g x) = Y.ρ g (f x)) ∧ ∀ g, f (c g) = d g

variable {k} {c : X.Z1} {d : Y.Z1}

lemma Changes.res {H : Type} [Group H] [TopologicalSpace H]
    (h : Changes k c d) (i : H →* G) (hi : Continuous i) :
    Changes k (X.resZ1 i hi c) (Y.resZ1 i hi d) := by
  obtain ⟨f,hf,hg,hc⟩ := h
  exact ⟨f,hf,fun _ => hg _,fun _ => hc _⟩

lemma Changes.restrict (h : Changes k c d) (k' : Type) [Field k']
    [Algebra k' k] [Algebra k' E] [Algebra k' L] [IsScalarTower k' k E] [IsScalarTower k' k L] :
    Changes k' c d := by
  obtain ⟨f,hf,hg,hc⟩ := h
  refine ⟨f,?_,hg,hc⟩
  intro a x
  rw [IsScalarTower.algebraMap_apply k' k E, hf, ← IsScalarTower.algebraMap_apply]

lemma Changes.mkH1_eq_zero (h : Changes k c d) (hc : X.mkH1 c = 0) :
    Y.mkH1 d = 0 := by
  obtain ⟨f,-,hg,hcd⟩ := h
  rw [FRep.mkH1_eq_zero] at hc ⊢
  obtain ⟨x,hx⟩ := hc
  exact ⟨f x, fun g => by rw [← hcd, hx, map_sub, hg]⟩

lemma Changes.mem_awayCondition (h : Changes k c d) {I b}
    (hc : X.mkH1 c ∈ X.awayCondition I b) : Y.mkH1 d ∈ Y.awayCondition I b := by
  cases b with
  | e | strict => exact h.mkH1_eq_zero hc
  | f =>
    simp only [awayCondition_f, unramH1, LinearMap.mem_ker] at hc ⊢
    exact (h.res _ _).mkH1_eq_zero hc
  | g | relaxed => trivial

lemma Changes.mem_trivialized (h : Changes k c d)
    {A : Type} [AddCommGroup A] [Module k A]
    {σ : Representation k G A} {a : A} (ha : ∀ g, σ g a = a)
    (hc : X.mkH1 c ∈ X.trivialized σ a) : Y.mkH1 d ∈ Y.trivialized σ a := by
  obtain ⟨f,hf,hg,hcd⟩ := h
  obtain ⟨e,he⟩ := exists_mapPT k (A := A) f hf
  rw [mkH1_mem_trivialized _ _ ha] at hc ⊢
  obtain ⟨x,hx⟩ := hc
  refine ⟨e x, fun g => ?_⟩
  have comm (z) : e (X.diag σ g z) = Y.diag σ g (e z) := by
    induction z using PT.induction_on with
    | zero => simp
    | add _ _ ih ih' => simp only [map_add, ih, ih']
    | tmul _ _ => rw [diag_tmul, he, he, diag_tmul, hg]
  rw [← hcd, ← he, hx, map_sub, comm]

end

lemma Changes.mem_pCondition [PeriodRings] {p : ℕ} [Fact p.Prime]
    [Algebra ℚ_[p] E] [Algebra ℚ_[p] L]
    {c : X.Z1} {d : Y.Z1} (h : Changes ℚ_[p] c d)
    {i : G →* Gp p} {b}
    (hc : X.mkH1 c ∈ X.pCondition i b) : Y.mkH1 d ∈ Y.pCondition i b := by
  cases b with
  | strict => exact h.mkH1_eq_zero hc
  | relaxed => trivial
  | e | f | g => exact h.mem_trivialized (fun g => smul_one (i g)) hc

end OAI.NumberTheory.Langlands.FRep
