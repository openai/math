module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Intersection.Linear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Intersection.Cells.Cells
public import Mathlib.Data.Finsupp.MonomialOrder
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
Standard monomials for products of linear systems.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Function
open Cardinal hiding mk

namespace BSD.Common.Intersection

open Cells

variable {K F : Type} [Field K] [Field F] [Algebra K F]

private theorem independent {α β M : Type} [AddCommGroup M] [Module K M]
    [LinearOrder β] {o : α → β} (ho : Injective o)
    {v : α → M} (h : ∀ i, v i ∉ Submodule.span K (v '' {j | o j < o i})) :
    LinearIndependent K v := by
  classical
  rw [linearIndependent_iff]
  intro f hf
  by_contra hne
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image _ o (Finsupp.support_nonempty_iff.mpr hne)
  apply h i
  rw [Finsupp.linearCombination_apply, Finsupp.sum,
    ← Finset.add_sum_erase _ _ hi, add_eq_zero_iff_eq_neg] at hf
  rw [← inv_smul_smul₀ (Finsupp.mem_support_iff.mp hi) (v i), hf]
  apply Submodule.smul_mem
  apply neg_mem
  apply Submodule.sum_mem
  intro j hj
  obtain ⟨ne,hj⟩ := Finset.mem_erase.mp hj
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,
    (hmax j hj).lt_of_ne (fun hji => ne (ho hji)), rfl⟩)

open MvPolynomial in
theorem algIndep_iff_lin {σ A : Type} [Fintype σ] [CommRing A] [Algebra K A]
    (y : σ → A) :
    AlgebraicIndependent K y ↔ LinearIndependent K (fun e : σ → ℕ => ∏ j, y j ^ e j) := by
  let f := (aeval y (R := K)).toLinearMap
  let b := basisMonomials σ K
  rw [← linearIndependent_equiv Finsupp.equivFunOnFinite]
  have h : f ∘ b = (fun e => ∏ j, y j ^ e j) ∘ Finsupp.equivFunOnFinite := by
    funext e
    simp [b, coe_basisMonomials, f, aeval_monomial, Finsupp.prod_fintype]
  rw [← h]
  change Injective f ↔ _
  refine ⟨fun hf => b.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr hf), fun H => ?_⟩
  have h' : b.constr K (f ∘ b) = f := b.constr_eq K (fun _ => rfl)
  rw [← h']
  exact b.injective_constr_of_linearIndependent H

private theorem exists_standard {σ A : Type} [Fintype σ] [CommRing A] [Algebra K A]
    (m : (σ → ℕ) → A) (h : ∀ a b, m (a+b) = m a * m b) :
    ∃ S : Set (σ → ℕ), IsLowerSet S ∧ LinearIndepOn K m S ∧
      ∀ a, m a ∈ Submodule.span K (m '' S) := by
  let := LinearOrder.lift' _ (Fintype.equivFin σ).injective
  let O : MonomialOrder σ := MonomialOrder.lex
  let o := Finsupp.addEquivFunOnFinite.symm.trans O.toSyn
  let T a := Submodule.span K (m '' {b | o b < o a})
  let S := {a | m a ∉ T a}
  refine ⟨S, ?_, ?_, ?_⟩
  · intro x y le hx hy
    obtain ⟨c,rfl⟩ := exists_add_of_le le
    apply hx
    rw [h]
    have le : T y ≤ (T (y+c)).comap (LinearMap.mulRight K (m c)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨b,hb,rfl⟩
      change m b * m c ∈ T (y+c)
      rw [← h]
      have : o (b+c) < o (y+c) := by rwa [map_add, map_add, add_lt_add_iff_right]
      exact Submodule.subset_span ⟨_, this, rfl⟩
    exact le hy
  · refine independent (o.injective.comp Subtype.val_injective) ?_
    rintro ⟨a,ha⟩ hm
    exact ha (Submodule.span_mono (by rintro _ ⟨b,hb,rfl⟩; exact ⟨_,hb,rfl⟩) hm)
  · intro a
    induction a using (InvImage.wf o wellFounded_lt).induction with
    | h a ih =>
      by_cases ha : m a ∈ T a
      · refine Submodule.span_le.mpr ?_ ha
        rintro _ ⟨b,hb,rfl⟩
        exact ih b hb
      exact Submodule.subset_span ⟨a,ha,rfl⟩

private theorem card_bound {σ A γ : Type} [CommRing A] [Algebra K A] [Fintype γ]
    {m : (σ → ℕ) → A} (h : ∀ a b, m (a+b) = m a * m b) (h0 : m 0 = 1)
    {S : Set (σ → ℕ)} (hi : LinearIndepOn K m S)
    (v : γ → σ) (hv : Injective v) (hs : ∀ a, (∀ i ∉ Set.range v, a i = 0) → a ∈ S) :
    (Fintype.card γ : Cardinal) ≤ Algebra.trdeg K A := by
  classical
  let w i : σ → ℕ := Pi.single (v i) 1
  let x (a : γ → ℕ) := ∑ i, a i • w i
  have hx (a) (j) : x a (v j) = a j := by
    simp [x, w, Finset.sum_apply, Pi.single_apply, hv.eq_iff]
  have mx (a) : x a ∈ S := by
    refine hs _ fun i hi => ?_
    have ne j : i ≠ v j := by rintro rfl; exact hi ⟨j,rfl⟩
    simp [x, w, Finset.sum_apply, ne]
  have xa (a) : (∏ i, m (w i) ^ a i) = m (x a) := by
    have mw i (n : ℕ) : m (n • w i) = m (w i) ^ n := by
      induction n with
      | zero => simpa
      | succ n ih => rw [succ_nsmul, h, ih, pow_succ]
    unfold x
    induction (Finset.univ : Finset γ) using Finset.cons_induction with
    | empty => simp [h0]
    | cons i s _ ih => rw [Finset.prod_cons, Finset.sum_cons, h, mw, ih]
  have ha : AlgebraicIndependent K (fun i => m (w i)) := by
    rw [algIndep_iff_lin, funext xa]
    refine LinearIndependent.comp hi (fun a => ⟨_, mx a⟩) ?_
    intro a b e
    have : x a = x b := congrArg Subtype.val e
    funext j; rw [← hx a j, ← hx b j, this]
  simpa using ha.cardinalMk_le_trdeg

private theorem exp_induction {σ : Type} [Fintype σ] [DecidableEq σ]
    (P : (σ → ℕ) → Prop) (h0 : P 0) (h1 : ∀ i, P (Pi.single i 1))
    (ha : ∀ a b, P a → P b → P (a+b)) (a : σ → ℕ) : P a := by
  have e : a = ∑ i, a i • (Pi.single i 1 : σ → ℕ) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [e]
  induction (Finset.univ : Finset σ) using Finset.cons_induction with
  | empty => simpa
  | cons i s _ ih =>
    rw [Finset.sum_cons]
    refine ha _ _ ?_ ih
    induction a i with
    | zero => simpa
    | succ n hn => rw [succ_nsmul]; exact ha _ _ hn (h1 i)

namespace Standard

variable {ι : Type} {κ : ι → Type} [Fintype ι] [∀ i, Fintype (κ i)]

omit [Fintype ι] in
lemma deg_single [DecidableEq ι] [∀ i, DecidableEq (κ i)] (v : Sigma κ) :
    deg (Pi.single v 1) = Pi.single v.1 1 := by
  obtain ⟨i,j⟩ := v
  funext i'
  by_cases e : i' = i
  · subst i'
    simp [deg_apply, Pi.single_apply]
  · simp [deg_apply, e]

variable (y : Sigma κ → F)

def m (a : Exps κ) := ∏ v, y v ^ a v

lemma m_zero : m y 0 = 1 := by simp [m]

lemma m_add (a b : Exps κ) : m y (a+b) = m y a * m y b := by
  simp [m, pow_add, Finset.prod_mul_distrib]

lemma m_single [DecidableEq (Sigma κ)] (v : Sigma κ) : m y (Pi.single v 1) = y v := by
  simp [m, Pi.single_apply]

lemma span_piece (V : ι → LinSys K F)
    (hv : ∀ i, (V i).space = Submodule.span K (Set.range fun j => y ⟨i,j⟩))
    (n : ι → ℕ) :
    (∏ i, V i ^ n i).space = Submodule.span K (m y '' {a | deg a = n}) := by
  classical
  let W (n : ι → ℕ) := (∏ i, V i ^ n i).space
  have W0 : W 0 = 1 := by simp [W]
  have W1 (i) : W (Pi.single i 1) = (V i).space := by simp [W, Pi.single_apply]
  have Wa (a b) : W (a+b) = W a * W b := by simp [W, pow_add, Finset.prod_mul_distrib]
  change W n = _
  apply le_antisymm
  · refine exp_induction (fun n => W n ≤ Submodule.span K (m y '' {a | deg a = n})) ?_ ?_ ?_ n
    · rw [W0, Submodule.one_le]
      exact Submodule.subset_span ⟨0, map_zero _, m_zero _⟩
    · intro i
      rw [W1, hv]
      refine Submodule.span_mono ?_
      rintro _ ⟨j,rfl⟩
      exact ⟨Pi.single ⟨i,j⟩ 1, deg_single _, m_single _ _⟩
    · intro a b ha hb
      rw [Wa]
      refine (mul_le_mul' ha hb).trans ?_
      rw [Submodule.span_mul_span]
      apply Submodule.span_mono
      rintro _ ⟨_, ⟨i,hi,rfl⟩, _, ⟨j,hj,rfl⟩, rfl⟩
      exact ⟨i+j, show deg (i+j) = _ by rw [map_add, show deg i = _ from hi, show deg j = _ from hj], m_add _ _ _⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, (ha : deg a = n), rfl⟩
    subst n
    refine exp_induction (fun a => m y a ∈ W (deg a)) ?_ ?_ ?_ a
    · rw [m_zero, map_zero, W0]
      exact Submodule.one_le.mp le_rfl
    · rintro ⟨i,j⟩
      rw [m_single, deg_single, W1, hv]
      exact Submodule.subset_span ⟨j,rfl⟩
    · intro a b ha hb
      rw [m_add, map_add, Wa]
      exact Submodule.mul_mem_mul ha hb

open MvPolynomial

/-- Homogenized. -/
def hom (a : Exps κ) : MvPolynomial ι F :=
  monomial (Finsupp.addEquivFunOnFinite.symm (deg a)) (m y a)

lemma hom_zero : hom y 0 = 1 := by simp [hom, m_zero]

lemma hom_add (a b : Exps κ) : hom y (a+b) = hom y a * hom y b := by
  simp [hom, m_add]

lemma dim_eq (V : ι → LinSys K F)
    (hv : ∀ i, (V i).space = Submodule.span K (Set.range fun j => y ⟨i,j⟩))
    {S : Set (Exps κ)}
    (hi : LinearIndepOn K (hom y) S) (hm : ∀ a, hom y a ∈ Submodule.span K (hom y '' S))
    (n : ι → ℕ) :
    (∏ i, V i ^ n i).dim = Nat.card {a : Exps κ // deg a = n ∧ a ∈ S} := by
  classical
  let D := {a : Exps κ // deg a = n ∧ a ∈ S}
  have : Fintype D := ((finite_deg n).subset (fun _ h => h.1)).fintype
  let z : D → F := fun a => m y a
  let E := Finsupp.addEquivFunOnFinite.symm n
  have hi' : LinearIndependent K z := by
    apply LinearIndependent.of_comp ((monomial E).restrictScalars K)
    let i : D → S := fun a => ⟨_, a.prop.2⟩
    have ii : Injective i := fun _ _ h => Subtype.ext (congrArg (Subtype.val (p := (· ∈ S))) h)
    convert LinearIndependent.comp hi i ii using 1
    funext a
    symm
    change hom y a.1 = _
    rw [hom, a.prop.1]
    rfl
  let P := (lcoeff F E).restrictScalars K
  have hp (a) : P (hom y a) = if deg a = n then m y a else 0 := by
    change AddMonoidAlgebra.coeff (hom y a) E = _
    unfold E hom
    rw [coeff_monomial]
    simp only [EmbeddingLike.apply_eq_iff_eq]
  have le : Submodule.span K (hom y '' S) ≤ (Submodule.span K (Set.range z)).comap P := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a,ha,rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, hp]
    split
    · exact Submodule.subset_span ⟨⟨a,‹deg a = n›,ha⟩,rfl⟩
    exact zero_mem _
  have eq : (∏ i, V i ^ n i).space = Submodule.span K (Set.range z) := by
    rw [span_piece y V hv]
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨a,ha,rfl⟩
      change deg a = n at ha
      have := le (hm a)
      rwa [Submodule.mem_comap, hp, _root_.ite_eq_left ha] at this
    · refine Submodule.span_mono ?_
      rintro _ ⟨a,rfl⟩
      exact ⟨_,a.prop.1,rfl⟩
  rw [LinSys.dim, eq, finrank_span_eq_card hi', Nat.card_eq_fintype_card]

lemma bound {S : Set (Exps κ)} (hs : IsLowerSet S)
    (hi : LinearIndepOn K (hom y) S)
    {N : ℕ} (h : Clips S N)
    {d : ℕ} (hd : Algebra.trdeg K F = d)
    (c : Cell S N) (hc : c.Active) :
    ∑ i, c.power i ≤ d := by
  let v : (Σ i, c.free i) → Sigma κ := fun j => ⟨j.1, j.2⟩
  have hv : Injective v := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ he
    obtain ⟨rfl,hj⟩ := Sigma.mk.inj he
    congr
    exact Subtype.ext (eq_of_heq hj)
  have sub (a : Exps κ) (ha : ∀ i ∉ Set.range v, a i = 0) : a ∈ S := by
    refine c.mem_of_supported hs h a fun i hi => ha _ ?_
    rintro ⟨⟨i,j⟩, rfl⟩
    exact hi ((Finset.mem_filter.mp j.prop).2)
  have le := card_bound (hom_add y) (hom_zero y) hi v hv sub
  rw [← trdeg_add_eq K F, trdeg_of_isDomain, hd, Fintype.card_sigma] at le
  simp only [Fintype.card_coe, ← hc.power_self, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    mk_fintype, lift_id] at le
  norm_cast at le
  omega

open Filter Topology

theorem buffered (V : ι → LinSys K F)
    (hv : ∀ i, (V i).space = Submodule.span K (Set.range fun j => y ⟨i,j⟩))
    (d : ℕ) (hd : Algebra.trdeg K F = d) :
    ∃ (C : Type) (_ : Fintype C) (k : C → ι → ℕ),
      (∀ c, ∑ i, k c i = d) ∧ (∀ c i, k c i < Fintype.card (κ i)) ∧
      ∀ a : ι → ℕ, ∀ᶠ z : ℕ in atTop,
        Tendsto (fun n : ℕ =>
            ((∏ i, V i ^ (z + n*a i)).dim : ℚ) / (n:ℚ)^d)
          atTop (𝓝 (∑ c, ∏ i, (a i:ℚ)^(k c i) / (k c i).factorial)) := by
  classical
  obtain ⟨S,hs,hi,hm⟩ := exists_standard (K := K) (hom y) (hom_add y)
  obtain ⟨N,h⟩ := exists_clips hs
  refine ⟨{c : Cell S N // c.Active ∧ ∑ i, c.power i = d}, inferInstance,
    fun c => c.val.power, fun c => c.prop.2, fun c => c.prop.1.power_lt, fun a => ?_⟩
  simp_rw [dim_eq y V hv hi hm]
  exact tendsto_total hs h d (bound y hs hi h hd) a

end Standard
end BSD.Common.Intersection

end OAI.NumberTheory.BirchSwinnertonDyer
