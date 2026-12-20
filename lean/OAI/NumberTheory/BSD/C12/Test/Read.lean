module
public import OAI.NumberTheory.BSD.C06.Poly.Tests
public import OAI.NumberTheory.BSD.AG.Widths.Sq

import OAI.NumberTheory.BSD.C06.Poly.Calc
import OAI.NumberTheory.BSD.C12.QBasis

/-!
# Reading quaternionic forms: linearity and continuity

The reading via fresh probes is unique if it exists. Since it is a linear
construction, we can extend it (noncanonically) to be defined everywhere.

Though the formula only works on a subspace and can lose a finite set of
markers, this loss is enough for extension without ambiguity on valid
inputs. With that set fixed, we have continuity in the reading data.
-/

public noncomputable section

open Filter Topology
open scoped Quaternion

namespace OAI.NumberTheory.BSD

namespace QPair

variable {ι : Type*} {l : Filter ι} {f : ι → QPair} {g : QPair}

theorem tendsto_iff :
    Tendsto f l (𝓝 g) ↔ ∀ x y, Tendsto (fun i => f i x y) l (𝓝 (g x y)) := by
  rw [isEmbedding.tendsto_nhds_iff]
  simp only [tendsto_pi_nhds, Function.comp_apply]

theorem tendsto_iff_entry :
    Tendsto f l (𝓝 g) ↔ ∀ x y, Tendsto (fun i => (f i).entry x y) l (𝓝 (g.entry x y)) := by
  rw [tendsto_iff]
  refine ⟨fun h x y => h _ _, fun h x y => ?_⟩
  simp only [apply_eq_sum _ (Finset.Subset.refl x.support) (Finset.Subset.refl y.support)]
  exact tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ fun j _ =>
    ((h i j).mul_const _).const_mul _)

theorem continuous_iff_entry [TopologicalSpace ι] :
    Continuous f ↔ ∀ x y, Continuous (fun i => (f i).entry x y) := by
  simp only [continuous_iff_continuousAt, ContinuousAt, tendsto_iff_entry]
  exact ⟨fun h x y i => h i x y, fun h i x y => h x y i⟩

theorem On.entry_zero {s : Scope} (hg : g.On s) {i j : Axis} (h : ¬ (i ∈ s ∧ j ∈ s)) :
    g.entry i j = 0 := by
  by_cases hi : i ∈ s
  · have : j ∉ s := fun hj => h ⟨hi,hj⟩
    have e : star (g.entry j i) = g.entry i j := g.herm ..
    rw [← e, hg this i, star_zero]
  exact hg hi j

theorem On.zero (s : Scope) : (0 : QPair).On s :=
  fun _ _ _ => zero_apply ..

theorem On.add {s : Scope} {g' : QPair} (hg : g.On s) (hg' : g'.On s) : (g+g').On s := by
  intro i hi j
  calc
    _ = g.entry i j + g'.entry i j := add_apply ..
    _ = _ := by rw [hg hi, hg' hi, add_zero]

theorem On.smul {s : Scope} (hg : g.On s) (r : ℝ) : (r • g).On s := by
  intro i hi j
  calc
    _ = r • g.entry i j := smul_apply ..
    _ = _ := by rw [hg hi, smul_zero]

namespace On
variable {s t : Scope}

theorem mono (hg : g.On s) (h : s ⊆ t) : g.On t :=
  fun _ hi => hg (fun his => hi (h his))

theorem right (hg : g.On s) {j} (hj : j ∉ s) (i) : g.entry i j = 0 :=
  hg.entry_zero (fun h => hj h.2)

theorem apply_eq_sum (hg : g.On s) (x y : QRow) :
    g x y = ∑ i ∈ s, ∑ j ∈ s, x i * (g.entry i j * star (y j)) := by
  rw [g.apply_eq_sum (Finset.subset_union_left (s₂ := s))
    (Finset.subset_union_left (s₂ := s))]
  trans ∑ i ∈ s, ∑ j ∈ y.support ∪ s, x i * (g.entry i j * star (y j))
  · symm
    apply Finset.sum_subset Finset.subset_union_right
    intro i _ hi
    simp only [hg hi, zero_mul, mul_zero, Finset.sum_const_zero]
  · apply Finset.sum_congr rfl
    intro i _
    symm
    apply Finset.sum_subset Finset.subset_union_right
    intro j _ hj
    rw [hg.right hj i, zero_mul, mul_zero]

theorem congr (hg : g.On s) {x y x' y' : QRow} (hx : ∀ i ∈ s, x i = x' i)
    (hy : ∀ j ∈ s, y j = y' j) : g x y = g x' y' := by
  rw [hg.apply_eq_sum, hg.apply_eq_sum]
  refine Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => ?_))
  rw [hx i hi, hy j hj]

theorem ext (hg : g.On s) {g' : QPair} (hg' : g'.On s)
    (h : ∀ i ∈ s, ∀ j ∈ s, g.entry i j = g'.entry i j) : g = g' := by
  apply QPair.ext_entry
  intro i j
  by_cases hij : i ∈ s ∧ j ∈ s
  · exact h i hij.1 j hij.2
  · rw [hg.entry_zero hij, hg'.entry_zero hij]

end On
end QPair
namespace EP

variable {s b b' : Scope} {f f' : Test → Poly} {W : Width} {g g' : QPair}

namespace ReadsOn

theorem mono (h : ReadsOn b s f W g) (hb : b ⊆ b') : ReadsOn b' s f W g :=
  ⟨h.supp, fun t d => h.spec t (d.mono_left hb)⟩

theorem congr (h : ReadsOn b s f W g) (e : ∀ t : Test, Disjoint b t.scope → f t = f' t) :
    ReadsOn b s f' W g :=
  ⟨h.supp, fun t d => by rw [← e t d]; exact h.spec t d⟩

theorem zero (b s : Scope) (W : Width) : ReadsOn b s 0 W 0 where
  supp := QPair.On.zero _
  spec _ _ _ _ _ _ := by
    rw [QPair.zero_apply, mul_zero, Quaternion.re_zero, mul_zero, Pi.zero_apply,
      smul_zero, Poly.zero_apply]

theorem add (h : ReadsOn b s f W g) (h' : ReadsOn b s f' W g') :
    ReadsOn b s (f+f') W (g+g') where
  supp := h.supp.add h'.supp
  spec t d _ _ hx hy := by
    rw [Pi.add_apply, smul_add, Poly.add_apply, QPair.add_apply, mul_add, Quaternion.re_add,
      mul_add, h.spec t d hx hy, h'.spec t d hx hy]

theorem smul (h : ReadsOn b s f W g) (r : ℝ) : ReadsOn b s (r • f) W (r • g) where
  supp := h.supp.smul r
  spec t d _ _ hx hy := by
    rw [Pi.smul_apply, smul_comm, Poly.smul_apply, QPair.smul_apply, mul_smul_comm,
      Quaternion.re_smul, smul_eq_mul, ← h.spec t d hx hy]
    ring

theorem entry (h : ReadsOn b s f W g)
    {i j : Axis} (hi : i ∈ s.filter (fun i => i.div = true))
    (hj : j ∈ s.filter (fun i => i.div = true)) (t : Test) (d : Disjoint b t.scope)
    (ci : t.a.color = i.color) (cj : t.b.color = j.color) :
    -2 * ((t.q : ℍ) * g.entry i j).re = (t.op i.row j.row • f t) (W.restrict s s) := by
  rw [Finset.mem_filter] at hi hj
  simpa only [Axis.toQ_row, QPair.entry] using h.spec t d
    (RealRowIn.axis hi.1 ci.symm hi.2) (RealRowIn.axis hj.1 cj.symm hj.2)

theorem uniq (h : ReadsOn b s f W g) (h' : ReadsOn b s f W g') : g = g' := by
  apply QPair.ext_entry
  intro i j
  by_cases hij : i ∈ s.filter (fun i => i.div = true) ∧ j ∈ s.filter (fun i => i.div = true)
  · apply qb_re_ext
    intro k
    obtain ⟨t,d,ci,cj,q⟩ := fresh i.color j.color (UQuat.mk _ (qb.norm_eq_one k)) b
    have e := (h.entry hij.1 hij.2 t d ci cj).trans (h'.entry hij.1 hij.2 t d ci cj).symm
    rw [q, UQuat.coe_mk] at e
    exact mul_left_cancel₀ (by norm_num) e
  · rw [h.supp.entry_zero hij, h'.supp.entry_zero hij]

theorem reads (h : ReadsOn b s f W g) : Reads s f W g := ⟨b,h⟩

private lemma tendsto_qb {ι : Type*} {l : Filter ι} (x : ι → ℍ) (y : ℍ)
    (h : ∀ k, Tendsto (fun i => -2 * (qb k * x i).re) l (𝓝 (-2 * (qb k * y).re))) :
    Tendsto x l (𝓝 y) := by
  have exp (a : ℍ) : a = star (∑ k, (qb k * a).re • qb k) := by
    have e := qb.sum_repr' (star a)
    simp only [Quaternion.inner_def, star_star] at e
    rw [e, star_star]
  rw [exp y, show x = _ from funext (fun i => exp (x i))]
  apply Tendsto.star
  apply tendsto_finsetSum; intro k _
  apply Tendsto.smul _ tendsto_const_nhds
  simpa only [inv_mul_cancel_left₀ (by norm_num : (-2:ℝ) ≠ 0)] using (h k).const_mul (-2)⁻¹

theorem tendsto {ι : Type*} {l : Filter ι} {F : ι → Test → Poly} {G : ι → QPair}
    (h : ReadsOn b s f W g) (hG : ∀ᶠ z in l, ReadsOn b s (F z) W (G z))
    (tend : ∀ t : Test, Disjoint b t.scope → Tendsto (F · t) l (𝓝 (f t))) :
    Tendsto G l (𝓝 g) := by
  apply QPair.tendsto_iff_entry.mpr
  intro i j
  by_cases hij : i ∈ s.filter (fun i => i.div = true) ∧ j ∈ s.filter (fun i => i.div = true)
  · apply tendsto_qb; intro k
    obtain ⟨t,d,ci,cj,q⟩ := fresh i.color j.color (UQuat.mk _ (qb.norm_eq_one k)) b
    rw [show qb k = _ from ((congrArg UQuat.val q).trans (UQuat.coe_mk ..)).symm,
      h.entry hij.1 hij.2 t d ci cj]
    have H := Poly.tendsto_iff.mp ((tend t d).const_smul (t.op i.row j.row)) (W.restrict s s)
    exact H.congr' (hG.mono fun z hz => (hz.entry hij.1 hij.2 t d ci cj).symm)
  · rw [h.supp.entry_zero hij]
    exact tendsto_const_nhds.congr' (hG.mono fun z hz => (hz.supp.entry_zero hij).symm)

end ReadsOn

namespace Reads

theorem zero (s : Scope) (W : Width) : Reads s 0 W 0 := (ReadsOn.zero s s W).reads

theorem add (h : Reads s f W g) (h' : Reads s f' W g') : Reads s (f+f') W (g+g') := by
  obtain ⟨b,h⟩ := h
  obtain ⟨b',h'⟩ := h'
  exact ⟨b ∪ b', (h.mono Finset.subset_union_left).add (h'.mono Finset.subset_union_right)⟩

theorem smul (h : Reads s f W g) (r : ℝ) : Reads s (r • f) W (r • g) := by
  obtain ⟨b,h⟩ := h
  exact (h.smul r).reads

theorem uniq (h : Reads s f W g) (h' : Reads s f W g') : g = g' := by
  obtain ⟨b,h⟩ := h
  obtain ⟨b',h'⟩ := h'
  exact (h.mono Finset.subset_union_left).uniq (h'.mono Finset.subset_union_right)

end Reads

theorem readH_spec (s : Scope) : Reading s (readH s) := by
  have aux (W : Width) : ∃ L : (Test → Poly) →ₗ[ℝ] QPair,
      ∀ f g, Reads s f W g → L f = g := by
    let U : Submodule ℝ (Test → Poly) :=
      { carrier := {f | ∃ g, Reads s f W g}
        zero_mem' := ⟨0, .zero ..⟩
        add_mem' := by
          rintro _ _ ⟨g,h⟩ ⟨g',h'⟩
          exact ⟨_, h.add h'⟩
        smul_mem' := by
          rintro c _ ⟨g,h⟩
          exact ⟨_, h.smul c⟩ }
    choose g hg using (show ∀ f : U, ∃ g, Reads s f.val W g from fun f => f.property)
    let l : U →ₗ[ℝ] QPair :=
      { toFun := g
        map_add' := fun x y => (hg _).uniq ((hg x).add (hg y))
        map_smul' := fun c x => (hg _).uniq ((hg x).smul c) }
    obtain ⟨L,hL⟩ := l.exists_extend
    refine ⟨L, fun f k h => ?_⟩
    exact (DFunLike.congr_fun hL (⟨f,k,h⟩ : U)).trans ((hg _).uniq h)
  choose L hL using aux
  exact readH_spec_of_exists ⟨LinearMap.pi L, fun f W => hL W f⟩

theorem Reads.readH_eq (h : Reads s f W g) : readH s f W = g := readH_spec s _ _ _ h

theorem ReadsOn.readH_eq (h : ReadsOn b s f W g) : readH s f W = g := h.reads.readH_eq


namespace ReadsOn

theorem neg (h : ReadsOn b s f W g) : ReadsOn b s (-f) W (-g) := by
  simpa only [neg_one_smul] using h.smul (-1)

theorem sub (h : ReadsOn b s f W g) (h' : ReadsOn b s f' W g') :
    ReadsOn b s (f-f') W (g-g') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem sum {ι : Type*} {F : ι → Test → Poly} {G : ι → QPair} {u : Finset ι}
    (h : ∀ i ∈ u, ReadsOn b s (F i) W (G i)) :
    ReadsOn b s (∑ i ∈ u, F i) W (∑ i ∈ u, G i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using ReadsOn.zero b s W
  | insert i u hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add
      (ih fun _ hm => h _ (Finset.mem_insert_of_mem hm))

open FMat (outer)

/-- The pairing with x is unaffected by shifting at x. -/
theorem add_sq (h : ReadsOn b s f W g) {r : ℝ} {x y : MarkRow} {c d}
    (h' : ReadsOn b s f (W + r • outer x) g')
    (hx : RealRowIn s c x) (hy : RealRowIn s d y) :
    g' x.toQ y.toQ = g x.toQ y.toQ := by
  apply qb_re_ext
  intro k
  obtain ⟨t,u,rfl,rfl,q⟩ := fresh c d (UQuat.mk _ (qb.norm_eq_one k)) b
  rw [show qb k = _ from ((congrArg UQuat.val q).trans (UQuat.coe_mk ..)).symm]
  apply mul_left_cancel₀ (by norm_num : (-2:ℝ) ≠ 0)
  have e : (W + r • outer x).restrict s s = W.restrict s s + r • outer x := by
    trans W.restrict s s + (r • outer x).restrict s s
    · simp only [FMat.restrict, mul_add, add_mul]
    · rw [(hx.outer.2.smul r).restrict_eq]
  rw [h.spec t u hx hy, h'.spec t u hx hy, e, ← shift_apply', ← mul_smul, Test.op,
    ← mul_assoc, mul_comm (shift _), e_mul_shift hx.1 (t.a.goodRow t.div_a).toRealRow]

theorem add_sq_entry (h : ReadsOn b s f W g) {r : ℝ} {i : Axis}
    (h' : ReadsOn b s f (W + r • i.sq) g') (j) :
    g'.entry i j = g.entry i j := by
  by_cases hij : i ∈ s.filter (fun i => i.div = true) ∧ j ∈ s.filter (fun i => i.div = true)
  · simp only [Finset.mem_filter] at hij
    simpa only [Axis.toQ_row, QPair.entry] using h.add_sq h'
      (RealRowIn.axis hij.1.1 rfl hij.1.2) (RealRowIn.axis hij.2.1 rfl hij.2.2)
  · rw [h.supp.entry_zero hij, h'.supp.entry_zero hij]

theorem add_sq_entry_right (h : ReadsOn b s f W g) {r : ℝ} {j : Axis}
    (h' : ReadsOn b s f (W + r • j.sq) g') (i) :
    g'.entry i j = g.entry i j := by
  have herm (p : QPair) : p.entry i j = star (p.entry j i) := (p.herm ..).symm
  rw [herm g, herm g', h.add_sq_entry h']

theorem spectator (h : ReadsOn b s f W g) (hW : W.In s)
    {s' : Scope} (hs : s ⊆ s') {V : Width} (hV : V.In s')
    (h' : ReadsOn b s' f' (W+V) g')
    (he : ∀ t : Test, Disjoint b t.scope → ∀ ⦃U : Width⦄, U.In (s ∪ t.scope) →
      f t U = f' t (U+V))
    {i j} (hi : i ∈ s) (hj : j ∈ s) :
    g.entry i j = g'.entry i j := by
  by_cases hi' : i.div = true
  · by_cases hj' : j.div = true
    · apply qb_re_ext
      intro k
      obtain ⟨t,d,ci,cj,q⟩ := fresh i.color j.color (UQuat.mk _ (qb.norm_eq_one k)) b
      rw [show qb k = _ from ((congrArg UQuat.val q).trans (UQuat.coe_mk ..)).symm]
      apply mul_left_cancel₀ (by norm_num : (-2:ℝ) ≠ 0)
      rw [h.entry (Finset.mem_filter.mpr ⟨hi,hi'⟩) (Finset.mem_filter.mpr ⟨hj,hj'⟩) t d ci cj,
        h'.entry (Finset.mem_filter.mpr ⟨hs hi,hi'⟩)
          (Finset.mem_filter.mpr ⟨hs hj,hj'⟩) t d ci cj,
        hW.restrict_eq, ((hW.mono hs).add hV).restrict_eq]
      have hon : (t.op i.row j.row).On (s ∪ t.scope) :=
        .mul (.e (Axis.support_row_subset (Finset.mem_union_left _ hi))
              (Axis.support_row_subset (Finset.mem_union_right _ t.a_mem)))
          (.e (Axis.support_row_subset (Finset.mem_union_right _ t.b_mem))
              (Axis.support_row_subset (Finset.mem_union_left _ hj)))
      apply hon.congr
      intro U hU
      rw [he t d ((hW.mono Finset.subset_union_left).add hU), add_right_comm]
    · rw [h.supp.right (by simp [hj']), h'.supp.right (by simp [hj'])]
  · rw [h.supp (by simp [hi']), h'.supp (by simp [hi'])]

end ReadsOn

/-! ## Closedness of test conditions -/

private lemma eval_of_freq {P : Poly} {W : Width} {x : ℝ}
    (h : ∃ᶠ Q in 𝓝 P, Q W = x) : P W = x :=
  isClosed_iff_frequently.mp (isClosed_eq (Poly.continuous_eval W) continuous_const) P h

private lemma op_eval_of_freq {P : Poly} {a : Op} {W : Width} {x : ℝ}
    (h : ∃ᶠ Q in 𝓝 P, (a • Q) W = x) : (a • P) W = x := by
  have c : Continuous fun Q : Poly => (a • Q) W :=
    (Poly.continuous_eval W).comp (continuous_const_smul a)
  exact isClosed_iff_frequently.mp (isClosed_eq c continuous_const) P h

theorem isClosed_single (t : Test) : IsClosed {P : Poly | Single t P} := by
  apply isClosed_iff_frequently.mpr
  intro P h
  change ∃ᶠ Q in 𝓝 P, Single t Q at h
  exact ⟨fun x y => eval_of_freq (h.mono fun _ g => g.diag x y),
    fun i => op_eval_of_freq (h.mono fun _ g => g.tr i),
    fun i j => op_eval_of_freq (h.mono fun _ g => g.cm i j)⟩

theorem isClosed_cycle₂ (t u : Test) : IsClosed {P : Poly | Cycle₂ t u P} := by
  apply isClosed_iff_frequently.mpr
  intro P h
  change ∃ᶠ Q in 𝓝 P, Cycle₂ t u Q at h
  exact ⟨fun i j => op_eval_of_freq (h.mono fun _ g => g.tr i j),
    fun i j => op_eval_of_freq (h.mono fun _ g => g.aligned i j)⟩

theorem isClosed_cycle₃ (t u v : Test) : IsClosed {P : Poly | Cycle₃ t u v P} :=
  isClosed_iff_frequently.mpr fun _ h i j k => op_eval_of_freq (h.mono fun _ g => g i j k)

end EP
end OAI.NumberTheory.BSD
