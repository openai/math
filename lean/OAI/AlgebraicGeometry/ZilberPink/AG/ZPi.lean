module

public import OAI.AlgebraicGeometry.ZilberPink.AG.Pi
public import OAI.AlgebraicGeometry.ZilberPink.AG.Subtype
public import OAI.AlgebraicGeometry.ZilberPink.AG.Iso

/-!
# Finite products and immersions
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

lemma Imm.of_test {X Y : Type} [Var X] [Var Y] {f : X → Y}
    (h : Morph f) (hi : Function.Injective f) (hr : ZLC (range f))
    (p : ∀ {Z : Type} [Var Z] (g : Z → X), Morph (fun x => f (g x)) → Morph g) :
    Imm f := by
  let : Fact (ZLC (range f)) := ⟨hr⟩
  let e := Equiv.ofInjective f hi
  have k : IsoMorph e := IsoMorph.mk
    (imm_val.morph_of_comp h)
    (p e.symm (morph_val.congr (fun y => congrArg Subtype.val (e.apply_symm_apply y).symm)))
    e.symm_apply_apply e.apply_symm_apply
  exact imm_val.comp k.imm

variable {ι : Type} [Finite ι] {X Y : ι → Type} [∀ i, Var (X i)] [∀ i, Var (Y i)]
  {f : ∀ i, X i → Y i}

lemma zlc_iInter {T : Type} [Var T] {α : Sort*} [Finite α] {s : α → Set T}
    (h : ∀ i, ZLC (s i)) : ZLC (⋂ i, s i) := by
  have k (i) : ∃ u v, ZO u ∧ ZC v ∧ s i = u ∩ v := h i
  choose u v hu hv e using k
  simp_rw [e]
  rw [iInter_inter_distrib]
  exact (zo_iInter hu).zlc.inter (zc_iInter hv).zlc

variable {I : Set ι} {s : ∀ i, Set (X i)}

lemma zlc_pi (h : ∀ i ∈ I, ZLC (s i)) : ZLC (I.pi s) := by
  rw [pi_def]
  exact zlc_iInter (fun i => zlc_iInter (fun hi => (h i hi).preimage (morph_apply i)))

lemma zo_pi (h : ∀ i ∈ I, ZO (s i)) : ZO (I.pi s) := by
  rw [pi_def]
  exact zo_iInter (fun i => zo_iInter (fun hi => (h i hi).preimage (morph_apply i)))

lemma zc_pi (h : ∀ i ∈ I, ZC (s i)) : ZC (I.pi s) := by
  rw [pi_def]
  exact zc_iInter (fun i => zc_iInter (fun hi => (h i hi).preimage (morph_apply i)))

lemma zk_pi (h : ∀ i ∈ I, ZK (s i)) : ZK (I.pi s) := by
  rw [pi_def]
  exact zk_iInter (fun i => zk_iInter (fun hi => (h i hi).preimage (morph_apply i)))

@[fun_prop] lemma morph_piMap (h : ∀ i, Morph (f i)) : Morph (Pi.map f) :=
  morph_pi_iff.mpr fun i => (h i).comp (morph_apply i)

@[fun_prop] lemma qmorph_piMap [∀ i, QForm (X i)] [∀ i, QForm (Y i)]
    (h : ∀ i, QMorph (f i)) : QMorph (Pi.map f) :=
  qmorph_pi_iff.mpr fun i => (h i).comp (qmorph_apply i)

lemma imm_piMap (h : ∀ i, Imm (f i)) : Imm (Pi.map f) := by
  apply Imm.of_test (morph_piMap fun i => (h i).morph) (.piMap fun i => (h i).injective)
  · rw [range_piMap]
    exact zlc_pi fun i _ => (h i).zlc_range
  · exact fun _ k => .pi fun i => (h i).morph_of_comp (k.apply i)

lemma closedImm_piMap (h : ∀ i, ClosedImm (f i)) : ClosedImm (Pi.map f) := by
  apply (imm_piMap fun i => (h i).imm).closedImm
  rw [range_piMap]
  exact zc_pi fun i _ => (h i).zc_range

lemma openImm_piMap (h : ∀ i, OpenImm (f i)) : OpenImm (Pi.map f) := by
  apply (imm_piMap fun i => (h i).imm).openImm
  rw [range_piMap]
  exact zo_pi fun i _ => (h i).zo_range

lemma IsoMorph.of_equiv {A B : Type} [Var A] [Var B] {e : A ≃ B} (h : Morph e) (k : Morph e.symm) :
    IsoMorph e :=
  mk h k e.symm_apply_apply e.apply_symm_apply

lemma isoMorph_piCurry {J : ι → Type} [∀ i, Finite (J i)] (A : ∀ i, J i → Type)
    [∀ i j, Var (A i j)] : IsoMorph (Equiv.piCurry A) :=
  .of_equiv (.pi fun i => .pi fun j => morph_apply (⟨i,j⟩ : Sigma J))
    (.pi fun p => (morph_apply p.1).apply p.2)

lemma isoMorph_sumArrow (α β γ : Type) [Finite α] [Finite β] [Var γ] :
    IsoMorph (Equiv.sumArrowEquivProdArrow α β γ) := by
  apply IsoMorph.of_equiv
  · exact .prodMk (.pi fun i => morph_apply (Sum.inl i)) (.pi fun j => morph_apply (Sum.inr j))
  · refine .pi ?_
    rintro (i|j)
    · exact morph_fst.apply i
    · exact morph_snd.apply j

end OAI.AlgebraicGeometry.ZilberPink.AG
