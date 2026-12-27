module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Curves
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Descent.Signs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Two.Hub

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CM23.Pattern

/-! # One simultaneous descent -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Descent
open Common.Cubic Star.Two IntermediateField

variable (d : ℤ)

def r : ℚ := if d = -2 then -1 else if d = -4 then -2 else 1/2

variable {F : Type} [Field F] [CharZero F]

lemma poly (x : F) :
    let s : F := r d
    rhs ((W d).map (algebraMap ℚ F)) x = x^3 + 2*s*x^2 - 8*s^2*x + 2*s^3 := by
  rw [map_model]
  unfold model r rhs
  split_ifs <;> norm_num [coeff0,coeff1,coeff2] <;> ring

def hub : Hub (W d) K where
  r := ⟨r d * θ, by
    rw [poly]
    linear_combination (r d:K)^3 * rel⟩
  degree := finrank
  gen := by
    let M := ℚ⟮(r d:K)*θ⟯
    have ht : θ ∈ M := by
      have : (r d:K) ≠ 0 := by unfold r; split_ifs <;> norm_num
      rw [← mul_div_cancel_left₀ θ this]
      exact div_mem (mem_adjoin_simple_self ℚ _) (M.algebraMap_mem _)
    refine top_unique ?_
    intro x _
    rw [coords x]
    exact add_mem (add_mem (M.algebraMap_mem _) (mul_mem (M.algebraMap_mem _) ht))
      (mul_mem (M.algebraMap_mem _) (pow_mem ht _))

lemma root : (hub d).r.a = r d * θ := rfl

lemma sel_le : (hub d).sel ≤ Sq.badge K := by
  intro ξ h
  apply focus ξ ((hub d).norm_sel h)
  intro p hp
  obtain ⟨x,y,e,-,g⟩ := (hub d).padic p h
  rw [poly] at e
  refine ⟨x,y,r d, ?_,e, fun v i => ?_⟩
  · have h2 : ‖(2:ℚ_[p])‖ = 1 := by
      simpa using Padic.norm_natCast_eq_one_iff.mpr
        ((Nat.coprime_primes p.prop Nat.prime_two).mpr hp)
    unfold r
    split_ifs <;> simp [h2]
  · simpa [root] using (g i.toRatAlgHom (algebraMap K v.Completion).toRatAlgHom).2

lemma four_classes :
    ((hub 1).image : Set (Sq K)) = four ∧
    (hub 1).image = (hub 1).sel ∧
    ((Sq.badge K) : Set (Sq K)) = four := by
  have hp : a ∈ (hub 1).image := by
    convert! (hub 1).mem_image_of_rhs 0 (1/2) (by norm_num [rhs,coeff0,coeff1,coeff2,W,model]) using 1
    norm_num [a,root,r,one_div,div_eq_mul_inv,mul_comm]
  have hq : b ∈ (hub 1).image := by
    convert! (hub 1).mem_image_of_rhs 1 (1/2) (by norm_num [rhs,coeff0,coeff1,coeff2,W,model]) using 1
    norm_num [b,root,r,one_div,div_eq_mul_inv,mul_comm]
  have incl := (hub 1).image_le_sel
  have incl' := incl.trans (sel_le 1)
  have e := full _ incl' hp hq
  refine ⟨e, SetLike.coe_injective ?_, full _ le_rfl (incl' hp) (incl' hq)⟩
  rw [e,full _ (sel_le 1) (incl hp) (incl hq)]

lemma twist {ξ} (h : ξ ∈ (hub d).sel) (hr : r d < 0) :
    ξ = 0 ∨ ξ = b := by
  obtain ⟨x,y,-,-,e⟩ := (hub d).real h
  refine real_test ξ (by rw [← four_classes.2.2]; exact sel_le d h)
    (r d) x (by exact_mod_cast hr) fun s => ?_
  simpa [root] using (e (AlgHom.id ℚ ℝ) s.toRatAlgHom).2

lemma half_classes :
    ((hub (-4)).image : Set (Sq K)) = {b,0} ∧
    (hub (-4)).image = (hub (-4)).sel := by
  have hr : b ∈ (hub (-4)).image := by
    convert! (hub (-4)).mem_image_of_rhs 13 33
      (by norm_num [rhs,coeff0,coeff1,coeff2,W,model]) using 1
    norm_num [root,r,← r_eq]
  have sub : ((hub (-4)).sel : Set (Sq K)) ⊆ {b,0} :=
    fun ξ h => (twist _ h (by norm_num [r])).symm
  have rev : ({b,0} : Set (Sq K)) ⊆ (hub (-4)).image :=
    Set.insert_subset_iff.mpr ⟨hr,Set.singleton_subset_iff.mpr (AddSubgroup.zero_mem _)⟩
  have incl : ((hub (-4)).image : Set (Sq K)) ⊆ (hub (-4)).sel := (hub (-4)).image_le_sel
  exact ⟨(incl.trans sub).antisymm rev, SetLike.coe_injective (incl.antisymm (sub.trans rev))⟩

private lemma not_three {G : Type} [AddCommGroup G] (M : AddSubgroup G)
    (card : Finite M ∧ Nat.card M ≤ 2) {u v : G}
    (ne : u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v) (hu : u ∈ M) (hv : v ∈ M) : False := by
  have sub : ({u,v,0} : Set G) ⊆ M := by simp [Set.insert_subset_iff, hu,hv]
  have le := Set.ncard_le_ncard sub (Set.finite_coe_iff.mp card.1)
  rw [← Nat.card_coe_set_eq (M : Set G),SetLike.coe_sort_coe] at le
  have := le.trans card.2
  simp [Set.ncard_insert_of_notMem,ne] at this

lemma excluded : b ∉ (hub (-2)).sel := by
  intro h
  obtain ⟨v,hv⟩ := above_two
  let p : Nat.Primes := ⟨2,by decide⟩
  let bridge (q : Nat.Primes) (e : q = v.p) : ℚ_[q] →ₐ[ℚ] v.Completion := by
    rw [e]
    exact (algebraMap _ _).toRatAlgHom
  let i := bridge p (Subtype.ext hv.symm)
  let j := (algebraMap K v.Completion).toRatAlgHom
  refine not_three _ ((hub (-2)).card_localImage j p i ?_)
    (local_signs v hv) (((hub (-2)).padic p h).mem i j) ?_
  · intro x e
    rw [poly] at e
    norm_num [r] at e
    apply no_root (-x)
    linear_combination -e
  · obtain ⟨y,hy⟩ : IsSquare (33:ℚ_[p]) := by simpa using CM23.square_dyad 33 (by decide)
    have hy' : y ≠ 0 := by rintro rfl; norm_num at hy
    convert! (hub (-2)).mem_localImage_of_rhs i j 5 y ?_ hy' using 1
    · norm_num [root,r,j,map_ofNat]
    · rw [sq,← hy,poly]; norm_num [r]

lemma single_class :
    ((hub (-2)).image : Set (Sq K)) = {0} ∧
    (hub (-2)).image = (hub (-2)).sel := by
  have e : (hub (-2)).sel = ⊥ := by
    refine bot_unique (fun ξ h => ?_)
    rcases twist _ h (by norm_num [r]) with rfl|rfl
    · exact AddSubgroup.zero_mem _
    · exact (excluded h).elim
  have sub := (hub (-2)).image_le_sel
  rw [e] at sub
  rw [bot_unique sub,e]
  exact ⟨rfl,rfl⟩

open Common
def Done (X : EC ℚ) (n : ℕ) : Prop :=
  X.rank = n ∧ ∀ x : X.Sha, 2 • x = 0 → x = 0

lemma done_all : Done E 2 ∧ Done F0 0 ∧ Done F1 1 := by
  refine ⟨(hub 1).clear four_classes.2.1 _ ?_,
    (hub (-2)).clear single_class.2 _ ?_,
    (hub (-4)).clear half_classes.2 _ ?_⟩
  all_goals rw [← SetLike.coe_sort_coe,Nat.card_coe_set_eq]
  · rw [four_classes.1,four_card]; rfl
  · rw [single_class.1,Set.ncard_singleton]; rfl
  · rw [half_classes.1,Set.ncard_pair b_ne]; rfl

lemma no_half (x : E.pts ℚ) (h : 2 • x = 0) : x = 0 :=
  congrArg Subtype.val ((hub 1).wheel.tors_eq_zero ⟨x,h⟩)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Descent
