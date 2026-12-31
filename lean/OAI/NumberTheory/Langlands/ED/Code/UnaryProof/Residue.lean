module

public import OAI.NumberTheory.Langlands.ED.Code.UnaryProof.Dimension
public import OAI.NumberTheory.Langlands.ED.Code.Unary

/-!
# Finite evaluations, divisors and residue weights
-/

@[expose] public section

noncomputable section

/-!
## Dividing out distinct zeros

For one point this follows by dimension: if the expected dimension
of the evaluation kernel is smaller, then there exists a product not
vanishing. Iterate. Thus we get a uniform formula for evaluation
ranks.
-/

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix hiding zpow_mul one_zpow
open Filter

namespace UnaryProof

variable [Phases] [PhaseLaws] [Division] [TorsionData] [TorsionLaws] [Compatible]
variable {ι : Type}

attribute [local instance] finite

section
variable [Fintype ι]

def intoKer (d u) (t : ι → P) :
    code (d - Fintype.card ι) (u + ∑ i, t i) →ₗ[K0] (eval d u t).ker where
  toFun g := by
    have hm : g.val * thetaProd (-t) ∈ code d u := by
      have ht : ∑ i, (-t) i = -(∑ i, t i) := Finset.sum_neg_distrib t
      simpa using UnaryProof.mul g.property (thetaProd_mem ht)
    refine ⟨⟨_,hm⟩, LinearMap.mem_ker.mpr (funext fun i => ?_)⟩
    have hz : thetaProd (-t) (t i) = 0 := thetaProd_zero_iff.mpr ⟨i,by simp⟩
    change _ * thetaProd (-t) (t i) = 0
    rw [hz,mul_zero]
  map_add' _ _ := Subtype.ext (Subtype.ext (add_mul ..))
  map_smul' _ _ := Subtype.ext (Subtype.ext (smul_mul_assoc ..))

lemma intoKer_injective (d u) (t : ι → P) : Function.Injective (intoKer d u t) := by
  intro f g e
  have he : f.val * thetaProd (-t) = g.val * thetaProd (-t) :=
    congrArg (fun x => x.val.val) e
  refine Subtype.ext (eq_of_gen f.property g.property ?_)
  filter_upwards [thetaProd_not_zero_gen (-t)] with x hx
  exact mul_right_cancel₀ hx (congrFun he x)
end

lemma exists_nonvanishing {d : ℤ} (hd : 1 < d) (u t : P) :
    ∃ f ∈ code d u, f t ≠ 0 := by
  let κ := Fin (d-1).toNat
  have : NeZero (d-1).toNat := ⟨by omega⟩
  obtain ⟨v,-,hv,hs⟩ := exists_generic κ ((gen_add' t).eventually gen_not_period)
    ((gen_sub' (t+u)).eventually gen_not_period)
  let a := u - ∑ i, v i
  refine ⟨thetaProd v * (fun x => thetaFn (x+a)), ?_,mul_ne_zero ?_ ?_⟩
  · have hc : (Fintype.card κ:ℤ) + 1 = d := by rw [Fintype.card_fin]; omega
    have h := UnaryProof.mul (thetaProd_mem (s := v) rfl) (theta_shift a)
    rwa [hc,show (∑ i, v i) + a = u from add_sub_cancel ..] at h
  · simpa only [ne_eq,thetaProd_zero_iff,not_exists] using hv
  · apply mt theta_zero_iff.mp
    simpa only [a,add_sub_assoc] using hs

lemma exists_of_drop {d u t} (h : Module.finrank K0 (code (d-1) (u+t)) <
    Module.finrank K0 (code d u)) : ∃ f ∈ code d u, f t ≠ 0 := by
  classical
  rw [finrank,finrank] at h
  by_cases hd : 1 < d
  · exact exists_nonvanishing hd u t
  have hv : (d = 0 ∧ Period u) ∨ (d = 1 ∧ ¬Period (u+t)) := by
    by_cases h₁ : Period u <;> by_cases h₂ : Period (u+t) <;>
      simp only [h₁,h₂,↓reduceIte,and_true,and_false,not_true_eq_false,not_false_eq_true] at h ⊢ <;>
      (try split_ifs at h) <;> omega
  rcases hv with ⟨rfl,hu⟩ | ⟨rfl,hu⟩
  · exact ⟨_,phase_mem hu,phase_ne _ _⟩
  · exact ⟨_,theta_shift u, mt theta_zero_iff.mp (by simpa only [add_comm t] using hu)⟩

lemma intoKer_unit_surj (d u) (t : Unit → P) : Function.Surjective (intoKer d u t) := by
  classical
  have hi := intoKer_injective d u t
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := K0)
    (V := code (d-Fintype.card Unit) (u+∑ i,t i)) (V₂ := (eval d u t).ker) (f := intoKer d u t) ?_).mp hi
  apply le_antisymm (LinearMap.finrank_le_finrank_of_injective hi)
  rw [Fintype.card_unit,Nat.cast_one,Fintype.sum_unique]
  have hr := (eval d u t).finrank_range_add_finrank_ker
  by_contra! h
  have hd : Module.finrank K0 (code (d-1) (u+t ())) < Module.finrank K0 (code d u) := by
    exact lt_of_lt_of_le h (by omega)
  obtain ⟨f,hf,hf'⟩ := exists_of_drop hd
  have hle : Module.finrank K0 (code d u) ≤ Module.finrank K0 (code (d-1) (u+t default)) + 1 := by
    rw [finrank,finrank]
    split_ifs <;> omega
  have hz : (eval d u t).range = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have hm : eval d u t ⟨f,hf⟩ ∈ (eval d u t).range := LinearMap.mem_range_self _ _
  rw [hz,Submodule.mem_bot] at hm
  exact hf' (congrFun hm ())

lemma divide_one {d u f} (hf : f ∈ code d u) {t} (hv : f t = 0) :
    ∃ g ∈ code (d-1) (u+t), ∀ x, f x = g x * thetaFn (x-t) := by
  let t' : Unit → P := fun _ => t
  obtain ⟨⟨g,hg⟩,e⟩ := intoKer_unit_surj d u t'
    ⟨⟨f,hf⟩, LinearMap.mem_ker.mpr (funext fun _ => hv)⟩
  have he : g * thetaProd (-t') = f := congrArg (fun z => z.val.val) e
  exact ⟨g,by simpa [t'] using hg, fun x => by simp [← he,thetaProd,t',sub_eq_add_neg]⟩

lemma divide_finset {d u f} (hf : f ∈ code d u) {t : ι → P}
    (ht : Function.Injective (red ∘ t)) (s : Finset ι) (hv : ∀ i ∈ s, f (t i) = 0) :
    ∃ g ∈ code (d - s.card) (u + ∑ i ∈ s, t i),
      ∀ x, f x = g x * ∏ i ∈ s, thetaFn (x-t i) := by
  classical
  induction s using Finset.induction_on generalizing d u f with
  | empty => exact ⟨f,by simpa,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨g,hg,e⟩ := divide_one hf (hv i (by simp))
    have hw (j) (hj : j ∈ s) : g (t j) = 0 := by
      have hj' := hv j (by simp [hj])
      rw [e,mul_eq_zero,theta_zero_iff,← red_eq_iff] at hj'
      exact hj'.resolve_right (fun h => hi (ht h ▸ hj))
    obtain ⟨k,hk,ek⟩ := ih hg hw
    rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_comm _ (1:ℤ),
      ← sub_sub,Finset.sum_insert hi,← add_assoc]
    exact ⟨k,hk,fun x => by rw [e,ek,Finset.prod_insert hi]; ring⟩

variable [Fintype ι]

lemma divide {d u f} (hf : f ∈ code d u) {t : ι → P}
    (ht : Function.Injective (red ∘ t)) (hv : ∀ i, f (t i) = 0) :
    ∃! g, g ∈ code (d - Fintype.card ι) (u + ∑ i, t i) ∧
      ∀ x, f x = g x * ∏ i, thetaFn (x - t i) := by
  have h := divide_finset hf ht Finset.univ (fun i _ => hv i)
  rw [Finset.card_univ] at h
  obtain ⟨g,hg,e⟩ := h
  refine ⟨g,⟨hg,e⟩,?_⟩
  rintro k ⟨hk,ek⟩
  refine eq_of_gen hk hg ?_
  filter_upwards [thetaProd_not_zero_gen (-t)] with x hx
  simp only [thetaProd,Pi.neg_apply, ← sub_eq_add_neg] at hx
  exact mul_right_cancel₀ hx ((ek x).symm.trans (e x))

lemma eval_ker_dim (d u) {t : ι → P} (ht : Function.Injective (red ∘ t)) :
    Module.finrank K0 (eval d u t).ker =
      Module.finrank K0 (code (d - Fintype.card ι) (u + ∑ i, t i)) := by
  have hs : Function.Surjective (intoKer d u t) := by
    rintro ⟨⟨f,hf⟩,hv⟩
    obtain ⟨g,⟨hg,e⟩,-⟩ := divide hf ht (fun i => congrFun (LinearMap.mem_ker.mp hv) i)
    refine ⟨⟨g,hg⟩,Subtype.ext (Subtype.ext ?_)⟩
    change g * thetaProd (-t) = f
    funext x
    simpa [thetaProd,sub_eq_add_neg] using (e x).symm
  exact (LinearEquiv.ofBijective _ ⟨intoKer_injective d u t,hs⟩).finrank_eq.symm

lemma eval_rank (d u) {t : ι → P} (ht : Function.Injective (red ∘ t)) :
    Module.finrank K0 (eval d u t).range +
      Module.finrank K0 (code (d - Fintype.card ι) (u + ∑ i, t i)) =
        Module.finrank K0 (code d u) := by
  rw [← eval_ker_dim d u ht]
  exact (eval d u t).finrank_range_add_finrank_ker

lemma eval_inj {d : ℤ} (u) {t : ι → P} (ht : Function.Injective (red ∘ t))
    (h : d < Fintype.card ι) : Function.Injective (eval d u t) := by
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero, eval_ker_dim _ _ ht,
    neg (sub_neg_of_lt h)]
  simp

lemma eval_surj {d : ℤ} (u) {t : ι → P} (ht : Function.Injective (red ∘ t))
    (h : Fintype.card ι < d) : Function.Surjective (eval d u t) := by
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_fintype_fun_eq_card]
  have hr := eval_rank d u ht
  have hp : 0 < d := by omega
  rw [(full hp u).finrank,(full (sub_pos.mpr h) _).finrank] at hr
  omega

lemma eval_iff {d : ℤ} (u) {t : ι → P} (ht : Function.Injective (red ∘ t))
    (h : d = Fintype.card ι) :
    Function.Injective (eval d u t) ↔ ¬ Period (u + ∑ i, t i) := by
  classical
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero, eval_ker_dim _ _ ht,
    h,sub_self,finrank]
  split_ifs with hp <;> simp_all

lemma eval_rank_dual (d u) {t : ι → P} (ht : Function.Injective (red ∘ t)) :
    Module.finrank K0 (eval d u t).range +
      Module.finrank K0 (eval (Fintype.card ι - d) (-(∑ i, t i)-u) t).range =
        Fintype.card ι := by
  have h := eval_rank d u ht
  have k := eval_rank (Fintype.card ι - d) (-(∑ i, t i)-u) ht
  rw [show (Fintype.card ι : ℤ)-d-Fintype.card ι = -d by omega,
    show -(∑ i, t i)-u+(∑ i, t i) = -u by abel] at k
  have e := euler d u
  have e' := euler (Fintype.card ι - d) (-(∑ i, t i)-u)
  rw [neg_sub,neg_sub,sub_neg_eq_add] at e'
  omega

end UnaryProof

end OAI.NumberTheory.Langlands.ED.Code

/-!
## Residue weights

On any reduced list of points, the evaluation in the special twist
has one relation. It has full support since the evaluations on any
proper sublist are independent. Orthogonality in complementary degrees
follows by multiplication, then dimension.
-/

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix hiding zpow_mul one_zpow
open Filter

namespace UnaryProof

variable {ι : Type} [Fintype ι]

section

variable {K : Type} [Field K]

lemma exists_weights_aux {U : Submodule K (ι → K)} (h : U ≠ ⊤)
    (hs : ∀ (i : ι) (x : ι → K), ∃ y ∈ U, ∀ j, j ≠ i → y j = x j) :
    ∃ w : ι → K, (∀ i, w i ≠ 0) ∧ ∀ x ∈ U, ∑ i, w i * x i = 0 := by
  classical
  obtain ⟨L,hL,hU⟩ := U.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr h)
  let w i := L (Pi.single i 1)
  have e (x) : ∑ i, w i * x i = L x := by
    calc
      _ = ∑ i, L (x i • Pi.single i 1) := Finset.sum_congr rfl fun i _ => by
        rw [map_smul,mul_comm]; rfl
      _ = _ := by
        rw [← map_sum]
        congr 1
        funext j
        simp [Finset.sum_apply,Pi.single_apply]
  have hv (x) (hx : x ∈ U) : ∑ i, w i * x i = 0 := (e _).trans (LinearMap.mem_ker.mp (hU hx))
  refine ⟨w,fun i hi => hL ?_,hv⟩
  apply LinearMap.ext
  intro x
  obtain ⟨y,hy,he⟩ := hs i x
  rw [← e,LinearMap.zero_apply,← hv y hy]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j=i
  · rw [hj,hi,zero_mul,zero_mul]
  · rw [he _ hj]

def weighted (w : ι → K) : (ι → K) →ₗ[K] Module.Dual K (ι → K) where
  toFun x :=
    { toFun := fun y => ∑ i, w i * x i * y i
      map_add' := by intros; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c y
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => by ring) }
  map_add' x y := LinearMap.ext fun z => by simp [mul_add,add_mul,Finset.sum_add_distrib]
  map_smul' c x := LinearMap.ext fun z => by
    simp [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)

lemma mem_weighted {w : ι → K} (hw : ∀ i, w i ≠ 0) {U V : Submodule K (ι → K)}
    (h : ∀ x ∈ U, ∀ y ∈ V, ∑ i, w i * x i * y i = 0)
    (hd : Module.finrank K U + Module.finrank K V = Fintype.card ι)
    (x) : x ∈ U ↔ ∀ y ∈ V, ∑ i, w i * x i * y i = 0 := by
  classical
  have hi : Function.Injective (weighted w) := by
    intro x y e
    funext i
    have e' := LinearMap.congr_fun e (Pi.single i 1)
    apply mul_left_cancel₀ (hw i)
    simpa [weighted,Pi.single_apply] using e'
  let L : U →ₗ[K] V.dualAnnihilator :=
    ((weighted w).comp U.subtype).codRestrict _ fun x =>
      (Submodule.mem_dualAnnihilator _).mpr (h _ x.property)
  have hi' : Function.Injective L := fun _ _ e => Subtype.ext (hi (congrArg Subtype.val e))
  have hs : Function.Surjective L := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (K := K) (V := U) (V₂ := V.dualAnnihilator) (f := L) ?_).mp hi'
    have ha := Subspace.finrank_add_finrank_dualAnnihilator_eq V
    rw [Module.finrank_fintype_fun_eq_card] at ha
    omega
  refine ⟨h x,fun hx => ?_⟩
  obtain ⟨y,e⟩ := hs ⟨weighted w x,(Submodule.mem_dualAnnihilator _).mpr hx⟩
  have : y.val = x := hi (congrArg Subtype.val e)
  exact this ▸ y.property

end

variable [Phases] [PhaseLaws] [Division] [TorsionData] [TorsionLaws] [Compatible]

attribute [local instance] finite

lemma exists_weights {t : ι → P} (ht : Function.Injective (red ∘ t)) :
    ∃ w : ι → K0, (∀ i, w i ≠ 0) ∧
      (∀ f ∈ code (Fintype.card ι) (-(∑ i, t i)), ∑ i, w i * f (t i) = 0) := by
  classical
  cases isEmpty_or_nonempty ι
  · exact ⟨1,by simp⟩
  let n : ℤ := Fintype.card ι
  let u := -(∑ i, t i)
  have hn : 0 < n := Int.natCast_pos.mpr Fintype.card_pos
  have h : (eval n u t).range ≠ ⊤ := by
    intro e
    have r := eval_rank n u ht
    rw [e, (full hn u).finrank, show n - (Fintype.card ι:ℤ) = 0 from sub_self _,
      show u + ∑ i, t i = 0 from neg_add_cancel _, finrank_zero period_zero] at r
    simp [n] at r
  have hs (i : ι) (x : ι → K0) : ∃ y ∈ (eval n u t).range, ∀ j, j ≠ i → y j = x j := by
    let t' : {j // j ≠ i} → P := fun j => t j
    have ht' : Function.Injective (red ∘ t') := ht.comp Subtype.val_injective
    have hc : (Fintype.card {j // j ≠ i}:ℤ) < n :=
      Int.ofNat_lt.mpr (Fintype.card_subtype_lt (x := i) (by simp))
    obtain ⟨f,hf⟩ := eval_surj u ht' hc (fun j => x j)
    exact ⟨_, ⟨f,rfl⟩,fun j hj => congrFun hf ⟨j,hj⟩⟩
  obtain ⟨w,hw,he⟩ := exists_weights_aux h hs
  exact ⟨w,hw,fun f hf => he _ ⟨⟨f,hf⟩,rfl⟩⟩

lemma residue {t : ι → P} (ht : Function.Injective (red ∘ t)) :
    ∃ w : ι → K0, (∀ i, w i ≠ 0) ∧
      (∀ f ∈ code (Fintype.card ι) (-(∑ i, t i)), ∑ i, w i * f (t i) = 0) ∧
      ∀ d u x, x ∈ LinearMap.range (eval d u t) ↔
        ∀ g ∈ code (Fintype.card ι - d) (-(∑ i, t i) - u),
          ∑ i, w i * x i * g (t i) = 0 := by
  obtain ⟨w,hw,he⟩ := exists_weights ht
  refine ⟨w,hw,he,fun d u x => ?_⟩
  rw [mem_weighted hw _ (eval_rank_dual d u ht)]
  · refine ⟨fun h g hg => h _ ⟨⟨g,hg⟩,rfl⟩, ?_⟩
    rintro h _ ⟨g,rfl⟩
    exact h _ g.property
  · rintro _ ⟨f,rfl⟩ _ ⟨g,rfl⟩
    have p := UnaryProof.mul f.property g.property
    rw [add_sub_cancel,add_sub_cancel] at p
    simpa only [eval_apply,mul_assoc,Pi.mul_apply] using he _ p

end UnaryProof

end OAI.NumberTheory.Langlands.ED.Code
