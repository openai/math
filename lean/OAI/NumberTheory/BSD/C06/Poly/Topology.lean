module

public import OAI.NumberTheory.BSD.C06.Poly.Tail
import Mathlib.Topology.Algebra.Module.FiniteDimension
import OAI.NumberTheory.BSD.C06.Poly.Calc
import OAI.NumberTheory.BSD.C06.Poly.Grid
import OAI.NumberTheory.BSD.AG.Widths.Cross

/-!
# Topology, continuity and reconstruction
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.EP
open scoped ComplexOrder
open Filter Topology
open FMat

variable {s t : Scope} {P Q : Poly} {U V W : Width}

variable {A : Set Width}

private def nodes (s : Scope) (A : Set Width) : space s →ₗ[ℝ] (A → ℝ) :=
  LinearMap.pi fun w => (Poly.eval w).comp (space s).subtype

private lemma inj (h : Samples s A) : Function.Injective (nodes s A) :=
  fun x y he => Subtype.ext <| h.ext x.property y.property <|
    fun W hw => congrFun he (⟨W, hw⟩ : A)

instance : FiniteDimensional ℝ (space s) := by
  obtain ⟨_, _, h⟩ := exists_finset_samples (eventually_goodWidthIn s)
  exact FiniteDimensional.of_injective _ (inj h)

lemma Samples.isClosedEmbedding (h : Samples s A) :
    IsClosedEmbedding (fun p : space s => fun w : A => p.val w) :=
  LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr (inj h))

instance : SecondCountableTopology (space s) := by
  obtain ⟨_, _, h⟩ := exists_finset_samples (eventually_goodWidthIn s)
  exact h.isClosedEmbedding.isEmbedding.secondCountableTopology

private lemma sampling_basis {E : Type} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {I : Type} (v : I → Module.Dual ℝ E)
    (h : ∀ x : E, (∀ i, v i x = 0) → x = 0) :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → I) (b : Module.Basis ι ℝ E),
      ∀ x i, (b.repr x) i = v (f i) x := by
  classical
  have hs : Submodule.span ℝ (Set.range v) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro x hx
    by_contra! he
    exact hx (h _ (fun i => he _ ⟨i, rfl⟩))
  obtain ⟨ι, f, _, hs', li⟩ := exists_linearIndependent' ℝ v
  let : Finite ι := li.finite
  let c := Module.Basis.mk li (hs'.trans hs).ge
  refine ⟨ι, Fintype.ofFinite _, f, c.dualBasis.map (Module.evalEquiv ℝ E).symm, ?_⟩
  intro x i
  rw [Module.Basis.map_repr, LinearEquiv.symm_symm, LinearEquiv.trans_apply,
    Module.Basis.dualBasis_repr, Module.evalEquiv_apply, Module.Dual.eval_apply]
  have : c i = v (f i) := congrFun (Module.Basis.coe_mk ..) i
  rw [this]

instance : TopologicalSpace.MetrizableSpace (space s) := by
  obtain ⟨_, _, h⟩ := exists_finset_samples (eventually_goodWidthIn s)
  exact h.isClosedEmbedding.isEmbedding.metrizableSpace

lemma Samples.exists_basis (h : Samples s A) :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → Width) (b : Module.Basis ι ℝ (space s)),
      (∀ i, f i ∈ A) ∧ ∀ p i, (b.repr p) i = p.val (f i) := by
  obtain ⟨ι, fin, f, b, hb⟩ :=
    sampling_basis (fun w : A => (Poly.eval w).comp (space s).subtype)
      (fun x hx => Subtype.ext (h.eq_zero x.property (fun W hw => hx ⟨W, hw⟩)))
  exact ⟨ι, fin, fun i => f i, b, fun i => (f i).property, hb⟩

lemma Samples.expansion (h : Samples s A) :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → Width) (c : ι → Poly),
      (∀ i, f i ∈ A) ∧ (∀ i, (c i).On s) ∧
      ∀ ⦃P : Poly⦄, P.On s → ∑ i, P (f i) • c i = P := by
  obtain ⟨ι, fin, f, b, hf, hb⟩ := h.exists_basis
  refine ⟨ι, fin, f, fun i => (b i).val, hf, fun i => (b i).property, ?_⟩
  intro P hp
  have e := congrArg (space s).subtype (b.sum_repr ⟨P, hp⟩)
  simp only [map_sum, map_smul, hb] at e
  exact e

lemma Samples.isCompact (h : Samples s A) {S : Set Poly}
    (hs : IsClosed S) (hon : ∀ P ∈ S, P.On s)
    (hc : ∀ W ∈ A, ∃ K : Set ℝ, IsCompact K ∧ ∀ P ∈ S, P W ∈ K) :
    IsCompact S := by
  choose K hk hmem using (fun W : A => hc W W.property)
  apply ((h.isClosedEmbedding.isCompact_preimage (isCompact_pi_infinite hk)).image
    continuous_subtype_val).of_isClosed_subset hs
  exact fun P hp => ⟨⟨P, hon P hp⟩, fun w => hmem w P hp, rfl⟩

variable {ι : Type*} {l : Filter ι} {f : ι → Poly}

lemma Samples.tendsto (h : Samples s A) (hp : P.On s) (hf : ∀ᶠ i in l, (f i).On s)
    (ht : ∀ W ∈ A, Tendsto (fun i => f i W) l (𝓝 (P W))) :
    Tendsto f l (𝓝 P) := by
  obtain ⟨κ, fin, v, c, hv, _, e⟩ := h.expansion
  rw [← e hp]
  exact (tendsto_finsetSum _ (fun k _ =>
    (ht _ (hv k)).smul (tendsto_const_nhds (x := c k)))).congr' (hf.mono (fun _ hi => e hi))

lemma tendsto_of_tail (hp : P.On s) (hf : ∀ᶠ i in l, (f i).On s)
    (ht : ∀ᶠ W in tail s, Tendsto (fun i => f i W) l (𝓝 (P W))) :
    Tendsto f l (𝓝 P) :=
  (samples_of_tail ht).tendsto hp hf (fun _ ht => ht)

lemma tendsto_interpolate (hf : ∀ᶠ i in l, (f i).On s) {g : Width → ℝ}
    (ht : ∀ᶠ W in tail s, Tendsto (fun i => f i W) l (𝓝 (g W))) :
    Tendsto f l (𝓝 (interpolate s g)) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  obtain ⟨κ, fin, v, c, hv, hc, e⟩ := (samples_of_tail ht).expansion
  let P := ∑ k, g (v k) • c k
  have hP : P.On s := .sum (fun k _ => (hc k).smul _)
  have hv' (k) : Tendsto (fun i => f i (v k)) l (𝓝 (g (v k))) := hv k
  have h : Tendsto f l (𝓝 P) :=
    (tendsto_finsetSum _ (fun k _ =>
      (hv' k).smul (tendsto_const_nhds (x := c k)))).congr' (hf.mono (fun _ hi => e hi))
  rwa [interpolate_eq hP (ht.mono (fun W hw => tendsto_nhds_unique (Poly.tendsto_iff.mp h W) hw))]

/-! ## Joint continuity (entrywise convergence) -/

variable {X Y : ι → Width}

private structure Joint (l : Filter ι) (X : ι → Width) (U : Width) : Prop where
  tr : ∀ {f : ι → Poly} {P}, Tendsto f l (𝓝 P) →
    Tendsto (fun i => shift (X i) • f i) l (𝓝 (shift U • P))
  diff : ∀ {f : ι → Poly} {P}, Tendsto f l (𝓝 P) →
    Tendsto (fun i => D (X i) • f i) l (𝓝 (D U • P))

private lemma Joint.add (h : Joint l X U) (g : Joint l Y V) :
    Joint l (fun i => X i + Y i) (U + V) where
  tr hf := by simp only [shift_add, mul_smul]; exact h.tr (g.tr hf)
  diff hf := by simp only [map_add, add_smul]; exact (h.diff hf).add (g.diff hf)

private lemma Joint.const (U : Width) : Joint l (fun _ => U) U where
  tr hf := hf.const_smul _
  diff hf := hf.const_smul _

private lemma Joint.congr (h : Joint l X U) (e : X =ᶠ[l] Y) (e' : U = V) : Joint l Y V where
  tr hf := e' ▸ (h.tr hf).congr' (e.mono (by intro i hi; rw [hi]))
  diff hf := e' ▸ (h.diff hf).congr' (e.mono (by intro i hi; rw [hi]))

private lemma Joint.line {r : ι → ℝ} {t : ℝ} (hr : Tendsto r l (𝓝 t)) (W : Width) :
    Joint l (fun i => r i • W) (t • W) where
  diff hf := by simp only [map_smul, smul_assoc]; exact hr.smul (hf.const_smul _)
  tr := by
    intro f P hf
    have proj (r : ℝ) : shift (r • W) = shift (r • projectWidth W) := by
      rw [← map_smul, shift_project]
    simp only [proj]
    refine square_induction (p := fun W => Tendsto (fun i => shift (r i • W) • f i) l
        (𝓝 (shift (t • W) • P))) ?_ ?_ (realWidth_projectWidth W)
    · simpa only [smul_zero, shift_zero, one_smul] using hf
    · intro W x a hx ih
      rw [add_comm W]
      have e (r : ℝ) (Q : Poly) :
          shift (r • (a • outer x + W)) • Q =
          shift (r • W) • Q + (r*a) • u x • shift (r • W) • Q := by
        rw [smul_add, smul_smul, shift_add, shift_smul_outer hx]
        rw [mul_smul, add_smul, one_smul, smul_assoc]
      simp only [e]
      exact ih.add ((hr.mul_const a).smul (ih.const_smul _))

private lemma Joint.single (i j : Axis) {r : ι → ℂ} {t : ℂ} (hr : Tendsto r l (𝓝 t)) :
    Joint l (fun n => FMat.single i j (r n)) (FMat.single i j t) := by
  have e (z : ℂ) : z.re • FMat.single i j 1 + z.im • FMat.single i j Complex.I =
      FMat.single i j z := by
    ext a b : 1
    simp only [FMat.add_apply, FMat.smul_apply, FMat.single_apply]
    split <;> simp [Complex.real_smul]
  exact ((Joint.line ((Complex.continuous_re.tendsto t).comp hr) _).add
    (Joint.line ((Complex.continuous_im.tendsto t).comp hr) _)).congr
    (Eventually.of_forall fun _ => e _) (e _)

private lemma Joint.sum {κ : Type*} {u : Finset κ} {X : κ → ι → Width} {U : κ → Width}
    (h : ∀ k ∈ u, Joint l (X k) (U k)) :
    Joint l (fun i => ∑ k ∈ u, X k i) (∑ k ∈ u, U k) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Joint.const _
  | @insert k u hk ih =>
    simp only [Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self ..)).add
      (ih (fun _ hm => h _ (Finset.mem_insert_of_mem hm)))

private lemma Joint.restrict (h : ∀ i ∈ s, ∀ j ∈ s,
    Tendsto (fun k => X k i j) l (𝓝 (U i j))) :
    Joint l (fun k => (X k).restrict s s) (U.restrict s s) := by
  refine (Joint.sum (u := s) (X := fun i k =>
    ∑ j ∈ s, FMat.single i j ((X k).restrict s s i j))
    (U := fun i => ∑ j ∈ s, FMat.single i j (U.restrict s s i j)) ?_).congr
    (Eventually.of_forall (fun _ => On.restrict.sum_single)) On.restrict.sum_single
  intro i hi
  apply Joint.sum
  intro j hj
  apply Joint.single
  simpa only [restrict_apply, ite_eq_left (And.intro hi hj)] using h i hi j hj

private lemma Joint.inScope (hU : U.In s) (hX : ∀ᶠ k in l, (X k).In s)
    (h : ∀ i ∈ s, ∀ j ∈ s, Tendsto (fun k => X k i j) l (𝓝 (U i j))) : Joint l X U :=
  (Joint.restrict h).congr (hX.mono (fun _ => On.restrict_eq)) hU.restrict_eq

namespace Poly

section inScope

variable (hf : Tendsto f l (𝓝 P)) (hU : U.In s) (hX : ∀ᶠ k in l, (X k).In s)
    (h : ∀ i ∈ s, ∀ j ∈ s, Tendsto (fun k => X k i j) l (𝓝 (U i j)))
include hf hU hX h

theorem tendsto_shift :
    Tendsto (fun i => shift (X i) • f i) l (𝓝 (shift U • P)) :=
  (Joint.inScope hU hX h).tr hf

theorem tendsto_D :
    Tendsto (fun i => D (X i) • f i) l (𝓝 (D U • P)) :=
  (Joint.inScope hU hX h).diff hf

theorem tendsto_eval : Tendsto (fun i => f i (X i)) l (𝓝 (P U)) := by
  simpa only [shift_apply, add_zero] using tendsto_iff.mp (tendsto_shift hf hU hX h) 0

end inScope

section on

variable (hp : P.On s) (hf : Tendsto f l (𝓝 P)) (hon : ∀ᶠ k in l, (f k).On s)
    (h : ∀ i ∈ s, ∀ j ∈ s, Tendsto (fun k => X k i j) l (𝓝 (U i j)))
include hp hf hon h

theorem On.tendsto_shift :
    Tendsto (fun i => shift (X i) • f i) l (𝓝 (shift U • P)) := by
  rw [← hp.restrict_shift]
  exact ((Joint.restrict h).tr hf).congr' (hon.mono (fun _ hi => hi.restrict_shift _))

theorem On.tendsto_D :
    Tendsto (fun i => D (X i) • f i) l (𝓝 (D U • P)) := by
  rw [← hp.restrict_D]
  exact ((Joint.restrict h).diff hf).congr' (hon.mono (fun _ hi => hi.restrict_D _))

theorem On.tendsto_eval : Tendsto (fun i => f i (X i)) l (𝓝 (P U)) := by
  simpa only [shift_apply, add_zero] using tendsto_iff.mp (hp.tendsto_shift hf hon h) 0

end on

variable {x y : ι → MarkRow} {a b : MarkRow}

theorem tendsto_u (hf : Tendsto f l (𝓝 P))
    (ha : a.support ⊆ s) (hx : ∀ᶠ k in l, (x k).support ⊆ s)
    (h : ∀ i ∈ s, Tendsto (fun k => x k i) l (𝓝 (a i))) :
    Tendsto (fun i => u (x i) • f i) l (𝓝 (u a • P)) := by
  unfold u
  refine tendsto_D hf (.outer ha) (hx.mono (fun _ => In.outer)) ?_
  intro i hi j hj
  simp only [outer_apply]
  exact (h i hi).star.mul (h j hj)

theorem On.tendsto_u (hp : P.On s) (hf : Tendsto f l (𝓝 P)) (hon : ∀ᶠ k in l, (f k).On s)
    (h : ∀ i ∈ s, Tendsto (fun k => x k i) l (𝓝 (a i))) :
    Tendsto (fun i => u (x i) • f i) l (𝓝 (u a • P)) := by
  unfold u
  apply hp.tendsto_D hf hon
  intro i hi j hj
  simp only [outer_apply]
  exact (h i hi).star.mul (h j hj)

theorem tendsto_e (hf : Tendsto f l (𝓝 P))
    (ha : a.support ⊆ s) (hb : b.support ⊆ s)
    (hx : ∀ᶠ k in l, (x k).support ⊆ s) (hy : ∀ᶠ k in l, (y k).support ⊆ s)
    (h : ∀ i ∈ s, Tendsto (fun k => x k i) l (𝓝 (a i)))
    (g : ∀ i ∈ s, Tendsto (fun k => y k i) l (𝓝 (b i))) :
    Tendsto (fun i => e (x i) (y i) • f i) l (𝓝 (e a b • P)) := by
  simp only [e, neg_smul]
  refine Tendsto.neg ?_
  refine tendsto_D hf (.crossW ha hb) ((hx.and hy).mono (fun _ h => In.crossW h.1 h.2)) ?_
  intro i hi j hj
  simp only [crossW_apply]
  exact ((h i hi).star.mul (g j hj)).add ((g i hi).star.mul (h j hj))

theorem On.tendsto_e (hp : P.On s) (hf : Tendsto f l (𝓝 P)) (hon : ∀ᶠ k in l, (f k).On s)
    (h : ∀ i ∈ s, Tendsto (fun k => x k i) l (𝓝 (a i)))
    (g : ∀ i ∈ s, Tendsto (fun k => y k i) l (𝓝 (b i))) :
    Tendsto (fun i => e (x i) (y i) • f i) l (𝓝 (e a b • P)) := by
  simp only [e, neg_smul]
  refine Tendsto.neg ?_
  apply hp.tendsto_D hf hon
  intro i hi j hj
  simp only [crossW_apply]
  exact ((h i hi).star.mul (g j hj)).add ((g i hi).star.mul (h j hj))

end Poly
end OAI.NumberTheory.BSD.EP
