module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CY.Scalar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Frame

/-!
# Laurent levels
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

namespace CY
open Common.Hodge

variable {p : Nat.Primes} {I J K : Band}

namespace S

variable (p J)

abbrev polSpan (n : ℕ) :=
  Submodule.span ℚ_[p] (Set.range (mon p J n))


def polAlg (n : ℕ) : Subalgebra ℚ_[p] (S p J) where
  __ := polSpan p J n
  algebraMap_mem' x := by
    rw [Algebra.algebraMap_eq_smul_one, ← mon_zero (p:=p) (J:=J) n]
    exact (polSpan p J n).smul_mem x (Submodule.subset_span (Set.mem_range_self _))
  mul_mem' {x y} hx hy := by
    change x*y ∈ polSpan p J n
    induction hx,hy using Submodule.span_induction₂ with
    | mem_mem _ _ hx hy =>
      obtain ⟨i,rfl⟩ := hx
      obtain ⟨j,rfl⟩ := hy
      exact Submodule.subset_span ⟨_,mon_add n i j⟩
    | add_left _ _ _ _ _ _ a b => rw [add_mul]; exact add_mem a b
    | add_right _ _ _ _ _ _ a b => rw [mul_add]; exact add_mem a b
    | smul_left _ _ _ _ _ a => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ a
    | smul_right _ _ _ _ _ a => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ a
    | _ => simp

def level (n : ℕ) : Subalgebra ℚ_[p] (S p J) :=
  (polAlg p J n).topologicalClosure

variable {p J} {n m : ℕ}

lemma level_closed : IsClosed (level p J n : Set (S p J)) :=
  isClosed_closure

theorem mon_mem (n : ℕ) (i) : mon p J n i ∈ level p J n :=
  subset_closure (s := (polSpan p J n : Set (S p J))) (Submodule.subset_span (Set.mem_range_self _))

def lm (p : Nat.Primes) (J : Band) (n) (i : ℤ) : level p J n :=
  ⟨_,mon_mem n i⟩

instance : CompleteSpace (level p J n) := level_closed.completeSpace_coe

@[simp] lemma coe_lm (i : ℤ) : (lm p J n i).val = mon p J n i := rfl

lemma X_mem (h : Ready p J n) : X p J n ∈ level p J n := mon_one h ▸ mon_mem n _

@[elab_as_elim] lemma level_ind (x : S p J) (hx : x ∈ level p J n)
    {P : S p J → Prop} (closed : IsClosed {x | P x})
    (mon : ∀ i, P (mon p J n i))
    (add : ∀ x y, P x → P y → P (x+y))
    (smul : ∀ (r : ℚ_[p]) x, P x → P (r • x)) : P x := by
  change x ∈ closure (polSpan p J n : Set (S p J)) at hx
  refine closure_minimal ?_ closed hx
  intro y hy
  exact Submodule.span_induction (p := fun x _ => P x)
    (by rintro _ ⟨i,rfl⟩; exact mon i)
    (by simpa using smul 0 _ (mon 0))
    (fun _ _ _ _ => add _ _) (fun _ _ _ => smul _ _) hy

lemma lm_dense :
    Dense (Submodule.span ℚ_[p] (Set.range (lm p J n)) : Set (level p J n)) := by
  intro x
  rw [Topology.IsInducing.closure_eq_preimage_closure_image Topology.IsInducing.subtypeVal]
  change x.val ∈ closure (((Submodule.span ℚ_[p] (Set.range (lm p J n))).map
    (level p J n).val.toLinearMap : Set (S p J)))
  rw [Submodule.map_span,← Set.range_comp]
  exact x.property

lemma level_frame (h : Ready p J n) : Frame p 1 (lm p J n) where
  one_le := le_rfl
  dense := lm_dense
  ne i := by
    apply norm_pos_iff.mp
    change 0 < ‖mon p J n i‖
    rw [norm_mon h]
    exact (zpow_pos (Ready.rad_pos p J.lo n) _).trans_le (le_max_left ..)
  le F a i hi := by
    change _ ≤ 1 * ‖(level p J n).val _‖
    rw [one_mul,map_sum]
    simp_rw [map_smul]
    exact ((gauss h F a _).mp le_rfl).2 i hi

lemma res_mem (h : Ready p I n) (e : J ≤ I) {x} (hx : x ∈ level p I n) :
    res e x ∈ level p J n := by
  refine level_ind x hx (level_closed.preimage (continuous_res e)) ?_ ?_ ?_
  · intro i; rw [res_mon h]; apply mon_mem
  · intro _ _ a b; rw [map_add]; exact add_mem a b
  · intro _ _ a; rw [map_smul]; exact Subalgebra.smul_mem _ a _


open IsUltrametricDist

lemma norm_X_lt (h : Ready p J n) : ‖X p J n‖ < 1 := by
  rw [← mon_one h, norm_mon h,zpow_one,zpow_one]
  exact max_lt (Ready.rad_lt_one ..) (Ready.rad_lt_one ..)

instance : NormOneClass (S p J) where norm_one := norm_one (α := B p J)

lemma norm_natCast_le (n : ℕ) : ‖(n:S p J)‖ ≤ 1 := by
  induction n with
  | zero => simp
  | succ _ ih => rw [Nat.cast_succ]; exact (norm_add_le_max ..).trans (max_le ih (by simp))

lemma diff_pow_p (x : S p J) (hx : ‖x‖ ≤ 1) :
    ‖(1+x)^p.val - 1 - x^p.val‖ ≤ (p.val : ℝ)⁻¹ := by
  rw [add_pow_prime_eq p.2]
  simp only [one_pow,mul_one,one_mul]
  rw [← sub_add_eq_sub_sub, add_sub_cancel_left, mul_assoc, ← nsmul_eq_mul,
    ← Nat.cast_smul_eq_nsmul ℚ_[p], norm_smul,Padic.norm_p]
  apply mul_le_of_le_one_right (by positivity)
  refine (norm_mul_le ..).trans (_root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) hx) ?_)
  refine norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  exact (norm_mul_le ..).trans <|
    (mul_le_of_le_one_left (norm_nonneg _) <|
      (_root_.norm_pow_le ..).trans (pow_le_one₀ (norm_nonneg _) hx)).trans (norm_natCast_le _)

lemma inv_mem (A : Subalgebra ℚ_[p] (S p J)) [CompleteSpace A]
    (x : (S p J)ˣ) (hx : x.val ∈ A)
    (y : S p J) (hy : y ∈ A) (e : ‖1-x.val*y‖ < 1) :
    (x⁻¹).val ∈ A := by
  let z : A := ⟨x.val*y,mul_mem hx hy⟩
  let u : Aˣ := Units.oneSub (1-z) e
  have : x.val * (y * (u⁻¹).val.val) = 1 := by
    rw [←mul_assoc]
    change z.val * _ = _
    rw [show z = u.val from (sub_sub_cancel 1 z).symm]
    exact congrArg Subtype.val (Units.mul_inv u)
  rw [show (x⁻¹).val=y*(u⁻¹).val.val from Units.mul_right_inj x |>.mp
    ((Units.mul_inv x).trans this.symm)]
  exact mul_mem hy (u⁻¹).val.property


lemma rad_pow_step (s : Rad) (n : ℕ) : B.radX p s (n+1)^p.val = B.radX p s n := by
  have : 0 < (p.val : ℝ) := one_pos.trans (Ready.p1 p)
  unfold B.radX B.valX
  rw [← Real.rpow_mul_natCast this.le,pow_succ]
  congr 1
  field_simp

lemma norm_neg_one_lt (h : Ready p J n) : ‖mon p J n (-1)‖ < p.val := by
  have aux (s : Rad) (e : Band.pt s ≤ J) : (B.radX p s n)⁻¹ < p.val := by
    dsimp [B.radX]
    rw [Real.rpow_neg (by positivity), inv_inv]
    nth_rw 2 [← Real.rpow_one (p.val : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (Ready.p1 p) (h.sub e).lt
  rw [norm_mon h,zpow_neg_one,zpow_neg_one]
  exact max_lt (aux _ J.pt_lo) (aux _ J.pt_hi)

lemma unit_zpow_mem (A : Subalgebra ℚ_[p] (S p J))
    {u : (S p J)ˣ} (hu : u.val ∈ A) (inv : (u⁻¹).val ∈ A) (i : ℤ) :
    (u^i).val ∈ A := by
  cases i with
  | ofNat n => simpa using pow_mem hu n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
    exact pow_mem inv _

lemma level_step (h : Ready p J n) : level p J n ≤ level p J (n+1) := by
  have H := h.mono (Nat.le_succ _)
  have e := X_step (p:=p) (J:=J) n
  have u : (U p J n).val ∈ level p J (n+1) := by
    rw [U_eq h,show X p J n = (1+X p J (n+1))^p.val - 1 by rw [e, add_sub_cancel_left]]
    exact sub_mem (pow_mem (add_mem (one_mem _) (X_mem H)) _) (one_mem _)
  have t : ((U p J n)⁻¹).val ∈ level p J (n+1) := by
    refine inv_mem _ _ u _ (mon_mem _ (-(p.val:ℤ))) ?_
    have d : ‖mon p J (n+1) (-(p.val:ℤ))‖ < p.val := by
      simpa [norm_mon H, norm_mon h, rad_pow_step] using norm_neg_one_lt h
    have a := diff_pow_p _ (norm_X_lt H).le
    rw [e,add_sub_cancel_left, norm_sub_rev, ← mon_nat H] at a
    rw [U_eq h]
    conv_lhs => arg 1; lhs; rw [← mon_zero (n+1), ← add_neg_cancel (p.val:ℤ), mon_add]
    rw [← sub_mul]
    exact (norm_mul_le ..).trans_lt ((mul_le_mul_of_nonneg_right a (norm_nonneg _)).trans_lt
      ((inv_mul_lt_iff₀ (one_pos.trans (Ready.p1 p))).mpr (by simpa)))
  intro x hx
  exact level_ind x hx level_closed (unit_zpow_mem _ u t)
    (fun _ _ => add_mem) (fun _ _ a => Subalgebra.smul_mem _ a _)

lemma level_mono (h : Ready p J n) (e : n ≤ m) : level p J n ≤ level p J m := by
  induction e with
  | refl => rfl
  | step a ih => exact ih.trans (level_step (h.mono a))

open Classical in
def Y (p : Nat.Primes) (J : Band) (n : ℕ) : (S p J)ˣ :=
  if h : Ready p J n then Units.oneSub (-X p J n) (by simpa using norm_X_lt h) else 1

lemma Y_eq (h : Ready p J n) : (Y p J n).val = 1 + X p J n := by
  unfold Y
  rw [_root_.dite_eq_left h]
  exact sub_neg_eq_add ..

def ypow (p : Nat.Primes) (J : Band) (n : ℕ) (i : ℤ) : S p J :=
  ((Y p J n)^i).val

@[simp] lemma ypow_zero : ypow p J n 0 = 1 := by simp [ypow]

lemma ypow_add (i j : ℤ) : ypow p J n (i+j) = ypow p J n i * ypow p J n j := by
  simp [ypow,zpow_add]

lemma ypow_nat (h : Ready p J n) (i : ℕ) : ypow p J n i = (1+X p J n)^i := by
  simp [ypow,Y_eq h]

lemma res_ypow (h : Ready p I n) (e : J ≤ I) (i : ℤ) :
    res e (ypow p I n i) = ypow p J n i :=
  map_unit_pow (res e).toMonoidHom _ _ (by
    change res _ _ = _
    rw [Y_eq h, Y_eq (h.sub e),map_add,map_one,res_X]) _

lemma ypow_mem (h : Ready p J n) (i : ℤ) : ypow p J n i ∈ level p J n := by
  have : (Y p J n).val ∈ level p J n := by rw [Y_eq h]; exact add_mem (one_mem _) (X_mem h)
  exact unit_zpow_mem _ this (inv_mem _ _ this 1 (one_mem _) (by
    simpa [Y_eq h] using norm_X_lt h)) _

lemma ypow_step (h : Ready p J n) (i : ℤ) :
    ypow p J (n+1) (p.val*i) = ypow p J n i := by
  have e : Y p J (n+1)^p.val = Y p J n :=
    Units.ext (by rw [Units.val_pow_eq_pow_val,Y_eq h,Y_eq (h.mono (Nat.le_succ _)),X_step])
  rw [ypow, zpow_mul,zpow_natCast,e]; rfl

lemma gal_ypow (h : Ready p J n) (i : ℤ) (g : Gp p) (k : ℕ) (e : chiQp p g = k) :
    gal g (ypow p J n i) = ypow p J n (k*i) := by
  rw [ypow,ypow,zpow_mul,zpow_natCast]
  exact map_unit_pow (gal g).toMonoidHom _ _
    (by rw [Y_eq h,Units.val_pow_eq_pow_val,Y_eq h]; exact gal_X _ k e _) _

lemma norm_Y_mul (h : Ready p J n) (x : S p J) : ‖(Y p J n).val*x‖ = ‖x‖ := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  rw [Y_eq h,add_mul,one_mul]
  have t := (norm_mul_le (X p J n) x).trans_lt
    (mul_lt_of_lt_one_left (norm_pos_iff.mpr hx) (norm_X_lt h))
  rw [norm_add_eq_max_of_norm_ne_norm t.ne',max_eq_left t.le]

lemma norm_ypow_mul (h : Ready p J n) (i : ℤ) (x : S p J) :
    ‖ypow p J n i * x‖ = ‖x‖ := by
  have step (j : ℤ) : ‖ypow p J n (j+1)*x‖ = ‖ypow p J n j*x‖ := by
    rw [add_comm,ypow_add, mul_assoc,ypow,zpow_one,norm_Y_mul h]
  induction i using Int.induction_on with
  | zero => simp
  | succ _ ih => rw [step, ih]
  | pred _ ih => rw [← step, sub_add_cancel, ih]

lemma norm_ypow (h : Ready p J n) (i : ℤ) : ‖ypow p J n i‖ = 1 := by
  simpa using norm_ypow_mul h i 1

end S
end CY
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
