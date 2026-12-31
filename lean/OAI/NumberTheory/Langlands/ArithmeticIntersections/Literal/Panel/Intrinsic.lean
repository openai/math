module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Panel.JetLemmas

/-!
# Taylor coefficients on a panel are intrinsic

Uniqueness of pure-negative-power expressions prescribing principal parts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Panel

open Study Polynomial

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Cp p
variable {P : Panel p}

namespace Pin

local notation "D" => diskArena K
variable {b c : Pin p} {x : Pt P} {f g : Pt P → Cp p}

lemma on_const (a : K) : b.On x (fun _ => a) := (D).const a

lemma on_z : b.On x Pt.z := (b.reg_ball x).1

lemma on_u : b.On x Pt.u := (b.reg_ball x).2

lemma On.sub (hf : b.On x f) (hg : b.On x g) :
    b.On x (fun w => f w - g w) :=
  (D).sub hf hg

lemma On.mul (hf : b.On x f) (hg : b.On x g) :
    b.On x (fun w => f w * g w) :=
  (D).mul hf hg

lemma On.pow (hf : b.On x f) (n : ℕ) : b.On x (fun w => f w ^ n) := (D).pow hf n

lemma On.poly (hf : b.On x f) (q : Polynomial K) : b.On x (fun w => q.eval (f w)) :=
  (D).poly_eval hf q

lemma on_sum {ι : Type*} {s : Finset ι} {F : ι → Pt P → K}
    (hf : ∀ i ∈ s, b.On x (F i)) : b.On x (fun w => ∑ i ∈ s, F i w) :=
  (D).sum (f := fun i t => F i (b.ball x t)) hf

lemma On.small (hf : b.On x f) : ∃ M, b.Small x f M := by
  obtain ⟨M,hM⟩ := (D).bdd hf
  refine ⟨M,hf,fun y hy => ?_⟩
  obtain ⟨t,rfl⟩ := b.exists_ball hy
  exact hM t

lemma coef_initial (hf : b.On x f) : b.coef x f 0 = f x := by
  obtain ⟨M,hM⟩ := hf.small
  obtain ⟨t,ht⟩ := b.exists_ball (show dist x x ≤ ‖b.a‖ by simp)
  have h := b.dist_ball x t
  rw [ht,dist_self] at h
  have ht' : ‖t.val‖ = 0 := (mul_eq_zero.mp h.symm).resolve_left b.pos.ne'
  have d := hM.tail t 1
  rw [ht,ht'] at d
  symm
  simpa using d

private lemma coef_thinner (hf : b.On x f) (hg : c.On x f) (h : ‖b.a‖ ≤ ‖c.a‖)
    (i : ℕ) : b.coef x f i = c.coef x f i := by
  obtain ⟨M,hM⟩ := hg.small
  let G (j : ℕ) (w : Pt P) := (w.z-x.z)^j * c.coef x f j
  have h0 (j : ℕ) : b.On x (fun w => (w.z-x.z)^j) :=
    (on_z.sub (on_const _)).pow j
  have h1 (j : ℕ) : b.On x (G j) := (h0 j).mul (on_const _)
  let g (w : Pt P) := ∑ j ∈ Finset.range (i+1), G j w
  have h2 : b.On x g := on_sum (fun j _ => h1 j)
  calc
    _ = b.coef x g i := coef_eq (M:=M) hf h2 (fun t => ?_) (Nat.lt_succ_self i)
    _ = _ := by
      rw [coef_sum (fun j _ => h1 j)]
      simp [G,coef_mul_const (h0 _),coef_power,shiftCoeff_zero]
  obtain ⟨s,hs⟩ := c.exists_ball ((b.ball_mem x t).trans h)
  have hst : ‖s.val‖ ≤ ‖t.val‖ := by
    apply le_of_mul_le_mul_left _ c.pos
    rw [← c.dist_ball x s,hs,b.dist_ball]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  rw [← hs]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hst (i+1)) hM.nonneg)
  simpa [g,G,mul_comm] using hM.tail s (i+1)

/-- Intrinsic Taylor coefficients in the `z` parameter; independent of disk size. -/
lemma coef_intrinsic (hf : b.On x f) (hg : c.On x f) : b.coef x f = c.coef x f := by
  funext i
  rcases le_total ‖b.a‖ ‖c.a‖ with h|h
  · exact coef_thinner hf hg h _
  · exact (coef_thinner hg hf h _).symm

lemma coef_tpow (hf : b.On x f) (n i : ℕ) :
    b.coef x (fun w => f w * (w.z-x.z)^n) i =
      if n ≤ i then b.coef x f (i-n) else 0 := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    simp_rw [pow_succ,← mul_assoc]
    rw [coef_tmul (hf.mul ((on_z.sub (on_const _)).pow _)),ih]
    split_ifs <;> first | omega | rfl | congr 1; omega

lemma coef_zmul (hf : b.On x f) (a : K) (i : ℕ) :
    b.coef x (fun w => f w * (w.z-a)) i =
      (if 0 < i then b.coef x f (i-1) else 0) - b.coef x f i * (a-x.z) := by
  have : (fun w => f w * (w.z-a)) =
      fun w => f w * (w.z-x.z) - f w * (a-x.z) := by ext; ring
  rw [this,coef_sub (hf.mul (on_z.sub (on_const _))) (hf.mul (on_const _)),
    coef_tmul hf,coef_mul_const hf]

private lemma coef_zmul_cancel (hf : b.On x f) (hg : c.On x g) (a : K)
    (h : b.coef x (fun w => f w * (w.z-a)) = c.coef x (fun w => g w * (w.z-a))) :
    b.coef x f = c.coef x g := by
  funext i
  have H := congrFun h
  simp_rw [coef_zmul hf,coef_zmul hg] at H
  by_cases ha : a = x.z
  · simpa [ha] using H (i+1)
  induction i with
  | zero =>
    apply mul_right_cancel₀ (sub_ne_zero.mpr ha)
    simpa using H 0
  | succ i ih =>
    apply mul_right_cancel₀ (sub_ne_zero.mpr ha)
    simpa [ih] using H (i+1)

lemma coef_cancel (hf : b.On x f) (hg : c.On x g) (a : K) (n : ℕ)
    (h : b.coef x (fun w => f w * (w.z-a)^n) = c.coef x (fun w => g w * (w.z-a)^n)) :
    b.coef x f = c.coef x g := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    simp_rw [pow_succ,← mul_assoc] at h
    exact ih (coef_zmul_cancel (hf.mul ((on_z.sub (on_const _)).pow _))
      (hg.mul ((on_z.sub (on_const _)).pow _)) a h)

end Pin

namespace Parts

open Pin

/-- Enough sheets over a point for polynomials of degree < the equation degree. -/
def FullFiber (x : Pt P) : Prop :=
  ∀ q ∈ degreeLT K P.F.natDegree, (∀ y : Pt P, y.z = x.z → q.eval y.u = 0) → q = 0

/-- `f/(z-x.z)^n` pure negative powers in the power basis. -/
def PureNum (x : Pt P) (n : ℕ) (f : Pt P → K) : Prop :=
  ∃ q : ℕ → Polynomial K, (∀ i, q i ∈ degreeLT K P.F.natDegree) ∧
    f = fun w => ∑ i ∈ Finset.range n, (q i).eval w.u * (w.z-x.z)^i

namespace PureNum

variable {x : Pt P} {n : ℕ} {f g : Pt P → Cp p}

lemma zero : PureNum x n (fun _ => 0) :=
  ⟨fun _ => 0,fun _ => Submodule.zero_mem _,by simp⟩

lemma add (hf : PureNum x n f) (hg : PureNum x n g) :
    PureNum x n (fun w => f w + g w) := by
  obtain ⟨q,hq,rfl⟩ := hf
  obtain ⟨r,hr,rfl⟩ := hg
  exact ⟨fun i => q i + r i,fun i => Submodule.add_mem _ (hq i) (hr i),
    by simp [add_mul,Finset.sum_add_distrib]⟩

lemma sum {ι : Type*} {s : Finset ι} {F : ι → Pt P → K}
    (h : ∀ i ∈ s, PureNum x n (F i)) : PureNum x n (fun w => ∑ i ∈ s, F i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (x:=x) (n:=n))
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact add (h a (by simp)) (ih (fun i hi => h i (by simp [hi])))

lemma mul_const (hf : PureNum x n f) (a : K) : PureNum x n (fun w => f w * a) := by
  obtain ⟨q,hq,rfl⟩ := hf
  refine ⟨fun i => a • q i,fun i => Submodule.smul_mem _ _ (hq i),?_⟩
  simp only [Finset.sum_mul,eval_smul,smul_eq_mul]
  simp [mul_comm,mul_left_comm]

lemma term {i j : ℕ} (hi : i < n) (hj : j < P.F.natDegree) (a : K) :
    PureNum x n (fun w => a * w.u^j * (w.z-x.z)^i) := by
  refine ⟨fun k => if i = k then a • (Polynomial.X ^ j) else 0,fun k => ?_,?_⟩
  · dsimp only
    split
    · exact Submodule.smul_mem _ _ (by simpa [mem_degreeLT] using hj)
    · exact Submodule.zero_mem _
  · ext w
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
    · simp
    · intro k _ h
      simp [Ne.symm h]

lemma on_disk (hf : PureNum x n f) (b : Pin p) (y : Pt P) : b.On y f := by
  obtain ⟨q,_,rfl⟩ := hf
  exact on_sum (fun i _ => (on_u.poly _).mul ((on_z.sub (on_const _)).pow _))

lemma coeffs_zero (hx : FullFiber x) (q : ℕ → Polynomial K)
    (hq : ∀ i, q i ∈ degreeLT K P.F.natDegree) (b : Pin p)
    (h : ∀ y : Pt P, y.z = x.z → ∀ i, i < n →
      b.coef y (fun w => ∑ j ∈ Finset.range n, (q j).eval w.u * (w.z-x.z)^j) i = 0) :
    ∀ i, i < n → q i = 0 := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    apply hx (q i) (hq i)
    intro y hy
    specialize h y hy i hi
    rw [coef_sum,Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)] at h
    · rw [← hy,coef_tpow (on_u.poly _),ite_eq_left le_rfl, Nat.sub_self,
        coef_initial (on_u.poly _)] at h
      exact h
    · intro j _ hji
      rcases hji.lt_or_gt with hji|hij
      · rw [ih _ hji (hji.trans hi)]
        simpa using (coef_zero (b:=b) (x:=y) i)
      · rw [← hy,coef_tpow (on_u.poly _),ite_eq_right (not_le.mpr hij)]
    · exact fun j _ => (on_u.poly _).mul ((on_z.sub (on_const _)).pow _)

lemma unique (hf : PureNum x n f) (hg : PureNum x n g) (hx : FullFiber x) (b : Pin p)
    (h : ∀ y : Pt P, y.z = x.z → ∀ i, i < n → b.coef y f i = b.coef y g i) : f = g := by
  obtain ⟨q,hq,hsub⟩ : PureNum x n (fun w => f w - g w) := by
    simpa [sub_eq_add_neg] using add hf (hg.mul_const (-1))
  have hz := coeffs_zero (n:=n) hx q hq b (fun y hy i hi => by
    rw [← hsub,coef_sub (hf.on_disk ..) (hg.on_disk ..),h y hy i hi,sub_self])
  ext w
  apply sub_eq_zero.mp
  rw [congrFun hsub w]
  exact Finset.sum_eq_zero (fun i hi => by simp [hz i (Finset.mem_range.mp hi)])

end PureNum
end Parts

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Panel
