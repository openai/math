module

public import OAI.NumberTheory.Langlands.AG.RealCoeff

/-!
# Rational inequalities on a real coefficient module
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.RealCoeff

variable {M : Type*} [AddCommGroup M]

def Generated (C : RealCoeff M → Prop) :=
  ∀ P : RealCoeff M → Prop,
    (∀ ⦃x⦄, C x → Rational x → P x) →
    (∀ ⦃x y⦄, P x → P y → P (x+y)) →
    (∀ ⦃a : ℝ⦄ ⦃x⦄, 0 ≤ a → P x → P (a • x)) →
    ∀ ⦃x⦄, C x → P x

lemma generated_true : Generated (fun _ : RealCoeff M => True) := by
  intro P rat add mul x _
  suffices P x ∧ P (-x) from this.1
  induction x using RealCoeff.inductionOn with
  | of' x => exact ⟨rat trivial (rational_of x), rat trivial (rational_of x).neg⟩
  | add x y u v => exact ⟨add u.1 v.1,by rw [neg_add]; exact add u.2 v.2⟩
  | smul r x u =>
      rcases le_total 0 r with h|h
      · exact ⟨mul h u.1,by rw [← smul_neg]; exact mul h u.2⟩
      · simpa using And.intro (mul (neg_nonneg.mpr h) u.2) (mul (neg_nonneg.mpr h) u.1)

variable {ι : Type*} (f : ι → RealCoeff M →ₗ[ℝ] ℝ)
  (hf : ∀ i x, Rational x → ∃ q : ℚ, (q : ℝ) = f i x)

include hf in
lemma generated_eqs (l : List ι) : Generated (fun x => ∀ i ∈ l, f i x = 0) := by
  induction l with
  | nil => simpa using (generated_true (M := M))
  | cons i l ih =>
      simp only [List.forall_mem_cons]
      intro P rat add mul x hx
      by_cases e : ∀ y, (∀ j ∈ l, f j y = 0) → Rational y → f i y = 0
      · exact ih P (fun {y} h g => rat ⟨e y h g,h⟩ g) add mul hx.2
      push Not at e
      obtain ⟨y,h,hy,ne⟩ := e
      let g := (LinearMap.id : RealCoeff M →ₗ[ℝ] _) -
        (((f i y)⁻¹ • f i).smulRight y)
      have formula z : g z = z - (f i z / f i y) • y := by
        exact congrArg (fun a : ℝ => z - a • y) (by rw [div_eq_inv_mul];rfl)
      rw [show x = g x by simp [formula,hx.1]]
      refine ih (fun z => P (g z)) ?_ ?_ ?_ hx.2
      · intro z h' hz
        apply rat
        · constructor
          · rw [formula,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ ne,sub_self]
          · intro j hj
            rw [formula,map_sub,map_smul,h j hj,h' j hj,smul_zero,sub_self]
        · obtain ⟨a,ea⟩ := hf i z hz
          obtain ⟨b,eb⟩ := hf i y hy
          rw [formula,← ea, ← eb,← Rat.cast_div,Rat.cast_smul_eq_qsmul]
          exact hz.sub (hy.smul _)
      · simp only [map_add]; exact fun _ _ h => add h
      · simp only [map_smul]; exact fun _ _ h t => mul h t

lemma Generated.cut {C : RealCoeff M → Prop} (g : Generated C)
    (ca : ∀ ⦃x y⦄, C x → C y → C (x+y))
    (cm : ∀ ⦃a : ℝ⦄ ⦃x⦄, 0 ≤ a → C x → C (a • x))
    (f : RealCoeff M →ₗ[ℝ] ℝ) (b : Generated (fun x => f x = 0 ∧ C x)) :
    Generated (fun x => 0 ≤ f x ∧ C x) := by
  intro P rat add mul x hx
  let Q y := C y ∧ (0 ≤ f y → P y)
  have wall {y} (cy : C y) (hy : f y = 0) : P y :=
    b P (fun _ h r => rat ⟨h.1.ge,h.2⟩ r) add mul ⟨hy,cy⟩
  have cross {y z} (qy : Q y) (qz : Q z) (hy : f y < 0) (h : 0 ≤ f (y+z)) : P (y+z) := by
    rw [map_add, add_comm] at h
    have hz : 0 < f z := lt_of_lt_of_le (neg_pos.mpr hy) (neg_le_iff_add_nonneg.mpr h)
    let r := -f y / f z
    have hr : 0 < r := div_pos (neg_pos.mpr hy) hz
    have hr1 : r ≤ 1 := (div_le_one hz).mpr (neg_le_iff_add_nonneg.mpr h)
    rw [show y+z = (y + r • z) + (1-r) • z by
      rw [add_assoc,← add_smul,add_sub_cancel,one_smul]]
    refine add (wall (ca qy.1 (cm hr.le qz.1)) ?_)
      (mul (sub_nonneg.mpr hr1) (qz.2 hz.le))
    rw [map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ hz.ne',add_neg_cancel]
  refine (g Q (fun _ c r => ⟨c,fun h => rat ⟨h,c⟩ r⟩) ?_ ?_ hx.2).2 hx.1
  · intro y z u v
    refine ⟨ca u.1 v.1, fun h => ?_⟩
    rcases lt_or_ge (f y) 0 with a|a
    · exact cross u v a h
    rcases lt_or_ge (f z) 0 with d|d
    · rw [add_comm] at h ⊢
      exact cross v u d h
    exact add (u.2 a) (v.2 d)
  · intro a y h u
    refine ⟨cm h u.1, fun t => ?_⟩
    rcases h.eq_or_lt with rfl|i
    · exact wall (cm h u.1) (by simp)
    rw [map_smul,smul_eq_mul,mul_nonneg_iff_of_pos_left i] at t
    exact mul h (u.2 t)

include hf

lemma generated_system (m l : List ι) :
    Generated (fun x => (∀ i ∈ m, 0 ≤ f i x) ∧ ∀ i ∈ l, f i x = 0) := by
  induction m generalizing l with
  | nil => simpa using generated_eqs f hf l
  | cons i m ih =>
      simp only [List.forall_mem_cons,and_assoc]
      apply (ih l).cut
      · exact fun _ _ u v =>
          ⟨fun j h => by rw [map_add]; exact add_nonneg (u.1 j h) (v.1 j h),
           fun j h => by rw [map_add,u.2 j h,v.2 j h,zero_add]⟩
      · exact fun _ _ t u =>
          ⟨fun j h => by rw [map_smul]; exact mul_nonneg t (u.1 j h),
           fun j h => by rw [map_smul,u.2 j h,smul_zero]⟩
      · simpa only [List.forall_mem_cons,and_left_comm] using ih (i :: l)

lemma generated_nn [Finite ι] :
    Generated (fun x => ∀ i, 0 ≤ f i x) := by
  classical
  let := Fintype.ofFinite ι
  simpa using generated_system f hf Finset.univ.toList []

end OAI.NumberTheory.Langlands.AG.RealCoeff
