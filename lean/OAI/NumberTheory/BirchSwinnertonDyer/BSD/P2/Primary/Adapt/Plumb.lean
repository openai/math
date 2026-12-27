module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Adapt.Shire
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Adapt.Base

/-!
# Local reduction

Use sup norms at **all** places. Pivots via complementary minors
filled in with coordinate rows.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Adapt

open Matrix Real
open scoped Classical

section
variable {F : IntermediateField ℚ Qbar} {v : AbsPlace} {I : Type} [DecidableEq I] [Fintype I]

def Defined (F : IntermediateField ℚ Qbar) (A : Matrix I I Qbar) : Prop :=
  ∀ i j, A i j ∈ F

variable {A B : Matrix I I Qbar}

omit [DecidableEq I] in
lemma Defined.mul (h : Defined F A) (k : Defined F B) : Defined F (A*B) := by
  intro i j; rw [mul_apply]
  exact sum_mem fun _ _ ↦ mul_mem (h ..) (k ..)

lemma Defined.det (h : Defined F A) : A.det ∈ F := by
  rw [det_apply']
  exact sum_mem fun _ _ ↦ mul_mem (intCast_mem ..) (prod_mem fun _ _ ↦ h ..)

lemma Defined.inv (h : Defined F A) : Defined F A⁻¹ := by
  intro i j
  rw [inv_apply]
  refine div_mem (Defined.det fun k l ↦ ?_) h.det
  rw [updateRow_apply,Pi.single_apply]
  split_ifs
  · exact one_mem _
  · exact zero_mem _
  · exact h ..

end

variable {F : Shire} {v : AbsPlace} {I : Type} [DecidableEq I] [Fintype I]
variable (A : Matrix I I Qbar) (key : I → ℕ)

private def extend (P : I → Prop) (f : I → I) : Matrix I I Qbar :=
  of fun i ↦ if P i then A i else Pi.single (f i) 1


variable {A}

private lemma extend_ne (P : I → Prop) (hd : A.det ≠ 0) : ∃ f, (extend A P f).det ≠ 0 := by
  let u (i j) := if P i then (if j = i then 1 else 0) else A i j
  let g i j := u i j • extend A P (fun _ ↦ j) i
  have e : (fun i ↦ A i) = fun i ↦ ∑ j, g i j := by
    ext i k
    by_cases h : P i <;> simp [g,u,extend,h,Pi.single_apply,ite_apply]
  change detRowAlternating.toMultilinearMap (fun i ↦ A i) ≠ 0 at hd
  rw [e, MultilinearMap.map_sum] at hd
  obtain ⟨f,_,hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  rw [show (fun i ↦ g i (f i)) = fun i ↦ u i (f i) • extend A P f i by rfl,
    MultilinearMap.map_smul_univ (c := fun i ↦ u i (f i))] at hf
  exact ⟨f,right_ne_zero_of_smul hf⟩

private lemma extend_max (v : AbsPlace) (P : I → Prop) (hd : A.det ≠ 0) :
    ∃ f, (extend A P f).det ≠ 0 ∧ ∀ i, ¬ P i → ∀ k, v.abs ((extend A P f)⁻¹ k i) ≤ 1 := by
  obtain ⟨g,hg⟩ := extend_ne P hd
  have : Nonempty (I → I) := ⟨id⟩
  obtain ⟨f,h⟩ := Finite.exists_max (fun f ↦ v.abs (extend A P f).det)
  have pos := (v.abs.pos hg).trans_le (h g)
  refine ⟨f, v.abs.pos_iff.mp pos, fun i hi k ↦ ?_⟩
  rw [inv_apply,map_div₀,div_le_one pos, show
    (extend A P f).updateRow i (Pi.single k 1) = extend A P (Function.update f i k) from ?_]
  · exact h _
  ext j l
  by_cases e : j = i <;> simp [extend,updateRow_apply,e,hi]


private lemma project {P : I → Prop} {f : I → I} {B : Matrix I I Qbar}
    (eq : ∀ i, P i → A i = B i) (fill : ∀ i, ¬ P i → B i = Pi.single (f i) 1)
    (hd : B.det ≠ 0) (h : ∀ i, ¬ P i → ∀ k, v.abs (B⁻¹ k i) ≤ 1)
    (k j : I) [DecidablePred P] :
    v.abs (((fun i ↦ if P i then B⁻¹ k i else 0) ᵥ* A) j) ≤ 1 := by
  let t (i : I) := if P i then B⁻¹ k i else 0
  let g i := if P i ∨ j ≠ f i then 0 else B⁻¹ k i
  have e : (t ᵥ* A) j = (if k = j then 1 else 0) - ∑ i, g i := by
    rw [eq_sub_iff_add_eq, ← one_apply, ← nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hd)]
    unfold vecMul dotProduct
    rw [← Finset.sum_add_distrib, mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : P i
    · simp [eq i hi,hi,t,g]
    by_cases hj : j = f i <;> simp [fill i hi,t,g,hi,hj]
  rw [e]
  have row i (hi : ¬ P i) l : B⁻¹ (f i) l = if i = l then 1 else 0 := by
    rw [← one_apply, ← mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hd), mul_apply,fill i hi]
    simp [Pi.single_apply]
  by_cases hc : ∃ i, ¬ P i ∧ j = f i
  · obtain ⟨i,hi,rfl⟩ := hc
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _), show g i = B⁻¹ k i by simp [g,hi]]
    · split
      · subst k; simp [row i hi]
      · simpa using h i hi k
    · intro l _ hn
      unfold g
      rw [_root_.ite_eq_left]
      by_contra! he
      obtain ⟨hl,he⟩ := he
      have := row i hi i
      rw [he,row l hl] at this
      simp [hn] at this
  · have z (i) : g i = 0 := _root_.ite_eq_left (or_iff_not_imp_left.mpr (fun h e ↦ hc ⟨i,h,e⟩))
    rw [Finset.sum_eq_zero (fun i _ ↦ z i)]
    split <;> simp


variable (A)

structure Tip (F : Shire) (w : Place F) (i : I) (t : I → Qbar) : Prop where
  mem (j) : t j ∈ F.K
  low (j) : key i < key j → t j = 0
  ne : t i ≠ 0
  bound (v : AbsPlace) (hv : F.sub v = w) (j) : v.abs ((t ᵥ* A) j) ≤ 1
  pivot (v : AbsPlace) (hv : F.sub v = w) : ∃ c : I → Qbar,
    (∀ j, v.abs (c j) ≤ 1) ∧ (∀ j, key j < key i → (A *ᵥ c) j = 0) ∧ (A *ᵥ c) i = (t i)⁻¹

variable {A}

private lemma fiber_abs {v' : AbsPlace} (e : F.sub v = F.sub v')
    {x} (h : x ∈ F.K) : v.abs x = v'.abs x := by
  change v.abs ((⟨x,h⟩:F):Qbar) = v'.abs ((⟨x,h⟩:F):Qbar)
  rw [F.abs v,F.abs v',e]

private lemma tip (ho : Defined F.K A) (hd : A.det ≠ 0) (i : I) :
    ∃ s, Set.Finite s ∧ ∀ w : Place F, ∃ t ∈ s, Tip A key F w i t := by
  let P j := key j ≤ key i
  let pick (p : (I → I) × I) j := if P j then (extend A P p.1)⁻¹ p.2 j else 0
  refine ⟨_, Set.finite_range pick, fun w ↦ ?_⟩
  obtain ⟨v,ev⟩ := F.onto w
  obtain ⟨f,d,h⟩ := extend_max v P hd
  let B := extend A P f
  have eq j (hj : P j) : A j = B j := by ext; simp [B,extend,hj]
  have fill j (hj : ¬ P j) : B j = Pi.single (f j) 1 := by ext; simp [B,extend,hj]
  have ov : Defined F.K B := by
    intro j k
    by_cases hj : P j
    · rw [← eq j hj]; exact ho ..
    rw [fill j hj,Pi.single_apply]; split <;> simp

  let : Nonempty I := ⟨i⟩
  obtain ⟨k,hk⟩ := Finite.exists_max (fun k ↦ v.abs (B⁻¹ k i))
  let a := B⁻¹ k i
  have col (j) : (B *ᵥ fun l ↦ B⁻¹ l i) j = (1 : Matrix I I Qbar) j i := by
    change (B * B⁻¹) j i = _
    rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr d)]
  have ne : a ≠ 0 := by
    intro hn
    have z : (fun l ↦ B⁻¹ l i) = 0 := funext fun j ↦ by
      have hj : v.abs (B⁻¹ j i) ≤ v.abs a := hk j
      rw [hn,map_zero] at hj
      exact (v.abs.eq_zero.mp (le_antisymm hj (v.abs.nonneg _)))
    simpa [z] using col i
  let c := a⁻¹ • (fun l ↦ B⁻¹ l i)
  let t j := if P j then B⁻¹ k j else 0
  have ti : t i = a := _root_.ite_eq_left le_rfl
  have vf {v' : AbsPlace} (e : F.sub v' = w) : F.sub v' = F.sub v :=
    e.trans ev.symm
  have mem j : t j ∈ F.K := by
    unfold t
    split
    · exact ov.inv ..
    · exact zero_mem _
  refine ⟨t,⟨(f,k),rfl⟩, mem, fun j hj ↦ _root_.ite_eq_right hj.not_ge, ti.symm ▸ ne,
    fun v' e j ↦ ?_, fun v' e ↦ ?_⟩
  · rw [fiber_abs (vf e) (by exact sum_mem fun _ _ ↦ mul_mem (mem _) (ho ..))]
    exact project eq fill d h k j
  · have cg j (hj : P j) : (A *ᵥ c) j = if j = i then a⁻¹ else 0 := by
      change A j ⬝ᵥ c = _
      rw [eq j hj]
      change (B *ᵥ c) j = _
      simp [c,mulVec_smul,col,one_apply]
    refine ⟨c, fun j ↦ ?_, fun j hj ↦ (cg _ hj.le).trans
      (_root_.ite_eq_right (fun h ↦ hj.ne (congrArg _ h))), by rw [cg _ le_rfl,ti,_root_.ite_eq_left rfl]⟩
    rw [show c j = a⁻¹ * B⁻¹ j i by rfl, ← div_eq_inv_mul,
      fiber_abs (vf e) (div_mem (ov.inv ..) (ov.inv ..)),map_div₀,div_le_one (v.abs.pos ne)]
    exact hk _

variable (A)

def Settle (F : Shire) (w : Place F) (T : Matrix I I Qbar) : Prop :=
  ∀ i, Tip A key F w i (T i)

variable {A}

lemma settle (ho : Defined F.K A) (hd : A.det ≠ 0) :
    ∃ T, (Set.range T).Finite ∧ ∀ w, Settle A key F w (T w) := by
  choose s fin ht using tip key ho hd
  choose t mem h using ht
  refine ⟨fun w ↦ of fun i ↦ t i w, ((Set.Finite.pi' fin).image of).subset ?_, fun w i ↦ h i w⟩
  rintro _ ⟨w,rfl⟩
  exact ⟨fun i ↦ t i w, fun i ↦ mem i w, rfl⟩

variable {key} {T : Matrix I I Qbar}

omit [DecidableEq I] in
lemma Settle.whole (h : Settle A key F (F.sub v) T) : Whole v (T * A) :=
  fun i j ↦ (h i).bound v rfl j

lemma Settle.det (h : Settle A key F (F.sub v) T) (hk : Function.Injective key)
    (hv : ¬v.IsArch) : v.abs (T * A).det = 1 := by
  choose c bound van lead using (fun i ↦ (h i).pivot v rfl)
  let C := (of c)ᵀ
  have lt : Lower key T := fun i ↦ (h i).low
  have lc : Lower key (A * C) := fun i j ↦ van j i
  have wc : Whole v C := fun i j ↦ bound j i
  have e : (T * A * C).det = 1 := by
    rw [Matrix.mul_assoc,det_mul,lt.det hk,lc.det hk, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [show (A * C) i i = _ from lead i]
    exact mul_inv_cancel₀ (h i).ne
  refine le_antisymm (h.whole.det hv) ?_
  rw [← v.abs.map_one, ← e, det_mul, map_mul]
  exact mul_le_of_le_one_right (v.abs.nonneg _) (wc.det hv)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Adapt
