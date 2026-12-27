module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Arith
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesGrowth

/-!
# Exponential growth calculus at all places

`ExpFamily w f` means that a family of algebraic numbers admits exponential
bounds of finite support in terms of the weights w. In particular
`SeriesGrowth` for a formal series is this condition on coefficients with
weight the index.

We give closure properties, including sums of linear (or exponential)
length. Also, for a single series of such growth, the nth powers form
a family with weights n + coefficient index.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

/-- Exponential growth in weight w. -/
def ExpFamily {ι : Type*} (w : ι → ℕ) (f : ι → Qbar) : Prop :=
  ∃ p : Pole, p.IsPin ∧ 0 ≤ p ∧
    ∀ (v : AbsPlace) (i : ι), v.abs (f i) ≤ Real.exp ((w i + 1) * p (.inl v))

namespace ExpFamily

variable {ι κ : Type*} {w : ι → ℕ} {f g : ι → Qbar}

theorem congr (hf : ExpFamily w f) (h : ∀ i, f i = g i) : ExpFamily w g :=
  funext h ▸ hf

theorem comp (hf : ExpFamily w f) (j : κ → ι) :
    ExpFamily (fun i => w (j i)) (fun i => f (j i)) := by
  obtain ⟨p,h,hp,hb⟩ := hf
  exact ⟨p,h,hp,fun v i => hb v _⟩

theorem mono (hf : ExpFamily w f) {w' : ι → ℕ} (h : ∀ i, w i ≤ w' i) :
    ExpFamily w' f := by
  obtain ⟨p,hp,h0,hb⟩ := hf
  exact ⟨p,hp,h0,fun v i => (hb v i).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ (h i)) (h0 _)))⟩

theorem scale (hf : ExpFamily w f) {w' : ι → ℕ}
    (c : ℕ) (h : ∀ i, w i ≤ c * (w' i + 1)) : ExpFamily w' f := by
  obtain ⟨p,hp,h0,hb⟩ := hf
  refine ⟨((c:ℝ)+1) • p,hp.smul _,smul_nonneg (by positivity) h0,
    fun v i => (hb v i).trans (Real.exp_le_exp.mpr ?_)⟩
  rw [Pole.smul_apply, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (h0 _)
  norm_cast
  rw [mul_comm, add_mul, one_mul]
  exact Nat.add_le_add (h i) (Nat.succ_pos _)

theorem const (x : Qbar) : ExpFamily w (fun _ => x) := by
  refine ⟨(Pole.growth x)⁺, fun z => by simp, posPart_nonneg _, fun v i => ?_⟩
  rw [Pole.posPart_apply,Pole.growth_inl]
  rcases (v.abs.nonneg x).eq_or_lt with h|h
  · exact h.ge.trans (Real.exp_pos _).le
  rw [← Real.log_le_iff_le_exp h]
  exact (le_posPart _).trans (le_mul_of_one_le_left (posPart_nonneg _) (by simp))

/-- Choose among finitely many growth bounds at each index. -/
theorem split [Finite κ] (c : ι → κ)
    (h : ∀ k, ExpFamily (fun i : {i // c i = k} => w i) (fun i => f i)) :
    ExpFamily w f := by
  let := Fintype.ofFinite κ
  choose p hp h0 hb using h
  refine ⟨∑ k, p k, Pole.IsPin.sum (fun k _ => hp k),
    Finset.sum_nonneg (fun k _ => h0 k), fun v i => ?_⟩
  have hle : p (c i) ≤ ∑ k, p k :=
    Finset.single_le_sum (fun k _ => h0 k) (Finset.mem_univ _)
  exact (hb (c i) v ⟨i,rfl⟩).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (hle _) (by positivity)))

theorem choose [Finite κ] (c : ι → κ)
    {g : κ → ι → Qbar} (h : ∀ k, ExpFamily w (g k)) :
    ExpFamily w (fun i => g (c i) i) :=
  split c fun k => ((h k).comp Subtype.val).congr (fun i => by rw [i.property])

theorem mul (hf : ExpFamily w f) (hg : ExpFamily w g) :
    ExpFamily w (fun i => f i * g i) := by
  obtain ⟨p,hp,hp0,hpb⟩ := hf
  obtain ⟨q,hq,hq0,hqb⟩ := hg
  refine ⟨p+q,hp.add hq,add_nonneg hp0 hq0,fun v i => ?_⟩
  rw [map_mul, Pole.add_apply, mul_add, Real.exp_add]
  exact mul_le_mul (hpb v i) (hqb v i) (v.abs.nonneg _) (Real.exp_pos _).le

theorem neg (hf : ExpFamily w f) : ExpFamily w (fun i => -f i) :=
  ((const (-1)).mul hf).congr (fun _ => neg_one_mul _)

theorem sum_exp {J : ι → Type*} [∀ i, Fintype (J i)] {f : ∀ i, J i → Qbar}
    {c : ℝ} (hc : 0 ≤ c)
    (hlen : ∀ i, Fintype.card (J i) ≤ Real.exp ((w i + 1)*c))
    (h : ExpFamily (fun x : Sigma J => w x.1) (fun x => f x.1 x.2)) :
    ExpFamily w (fun i => ∑ j, f i j) := by
  obtain ⟨p,hp,h0,hb⟩ := h
  refine ⟨c • Pole.H + p,(Pole.isPin_H.smul _).add hp,
    add_nonneg (smul_nonneg hc Pole.H_nonneg) h0,fun v i => ?_⟩
  rw [Pole.add_apply,Pole.smul_apply,Pole.H_inl]
  split_ifs with hv
  · rw [mul_one,mul_add,Real.exp_add]
    calc
      _ ≤ _ := v.abs.sum_le _ _
      _ ≤ ∑ _j : J i, Real.exp ((w i + 1)*p (.inl v)) :=
        Finset.sum_le_sum (fun j _ => hb v ⟨i,j⟩)
      _ ≤ _ := by simpa using
        mul_le_mul_of_nonneg_right (hlen i) (Real.exp_pos ((w i + 1)*p (.inl v))).le
  · rw [mul_zero,zero_add]
    exact AbsPlace.abs_sum_le_of_not_isArch hv (Real.exp_pos _).le
      (fun j _ => hb v ⟨i,j⟩)

theorem sum {J : ι → Type*} [∀ i, Fintype (J i)] {f : ∀ i, J i → Qbar}
    (c : ℕ) (hlen : ∀ i, Fintype.card (J i) ≤ c * (w i + 1))
    (h : ExpFamily (fun x : Sigma J => w x.1) (fun x => f x.1 x.2)) :
    ExpFamily w (fun i => ∑ j, f i j) := by
  refine sum_exp (Nat.cast_nonneg c) (fun i => ?_) h
  rw [mul_comm]
  exact (show (Fintype.card (J i):ℝ) ≤ (c:ℝ)*(w i + 1) by exact_mod_cast hlen i).trans
    (Real.add_one_le_exp _ |>.trans' (le_add_of_nonneg_right zero_le_one))

theorem add (hf : ExpFamily w f) (hg : ExpFamily w g) :
    ExpFamily w (fun i => f i + g i) := by
  have h : ExpFamily w (fun i => ∑ b : Bool, if b then f i else g i) := by
    refine sum 2 (fun i => by simp) ?_
    exact choose (fun x : Σ _ : ι, Bool => x.2) (g := fun b x => if b then f x.1 else g x.1)
      (fun | true => hf.comp _ | false => hg.comp _)
  simpa using h

end ExpFamily

open PowerSeries

/-- Families of series with coefficients bounded exponentially in w + index. -/
def SeriesFamily {ι : Type*} (w : ι → ℕ) (f : ι → Qbar⟦X⟧) : Prop :=
  ExpFamily (fun x : ι × ℕ => w x.1 + x.2) (fun x => (f x.1).coeff x.2)

theorem seriesGrowth_iff (f : Qbar⟦X⟧) :
    SeriesGrowth f ↔ ExpFamily id (fun i => f.coeff i) := Iff.rfl

namespace SeriesFamily

variable {ι κ : Type*} {w : ι → ℕ} {f g : ι → Qbar⟦X⟧}

theorem const {f : Qbar⟦X⟧} (hf : SeriesGrowth f) : SeriesFamily w (fun _ => f) :=
  (((seriesGrowth_iff _).mp hf).comp Prod.snd).mono (fun _ => Nat.le_add_left _ _)

theorem coeff (hf : SeriesFamily w f) (c : ι → ℕ) :
    ExpFamily (fun i => w i + c i) (fun i => (f i).coeff (c i)) :=
  ExpFamily.comp hf (fun i => (i,c i))

theorem comp (hf : SeriesFamily w f) (j : κ → ι) :
    SeriesFamily (fun i => w (j i)) (fun i => f (j i)) :=
  ExpFamily.comp hf (fun x : κ × ℕ => (j x.1,x.2))

theorem growth (hf : SeriesFamily w f) (i : ι) : SeriesGrowth (f i) :=
  (ExpFamily.comp hf (fun n => (i,n))).scale (w i + 1) (fun n => by
    change w i + n ≤ (w i + 1)*(n+1)
    rw [mul_add,mul_one,add_mul,one_mul]; omega)

theorem mono (hf : SeriesFamily w f) {w' : ι → ℕ} (h : ∀ i, w i ≤ w' i) :
    SeriesFamily w' f :=
  ExpFamily.mono hf (fun i => Nat.add_le_add_right (h i.1) i.2)

theorem choose [Finite κ] (c : ι → κ)
    {g : κ → ι → Qbar⟦X⟧} (h : ∀ k, SeriesFamily w (g k)) :
    SeriesFamily w (fun i => g (c i) i) :=
  ExpFamily.choose (fun x : ι × ℕ => c x.1) h

theorem mul (hf : SeriesFamily w f) (hg : SeriesFamily w g) :
    SeriesFamily w (fun i => f i * g i) := by
  unfold SeriesFamily
  have e (x : ι × ℕ) : (f x.1 * g x.1).coeff x.2 =
      ∑ p : Finset.antidiagonal x.2,
        (f x.1).coeff p.1.1 * (g x.1).coeff p.1.2 := by
    rw [coeff_mul, ← Finset.sum_coe_sort]
  simp_rw [e]
  let A := Σ x : ι × ℕ, Finset.antidiagonal x.2
  refine ExpFamily.sum 1 (fun x => by simp) ?_
  apply ExpFamily.mul
  · refine ((hf.comp (fun i : A => i.1.1)).coeff (fun i => i.2.1.1)).mono ?_
    intro i
    have := Finset.mem_antidiagonal.mp i.2.2
    omega
  · refine ((hg.comp (fun i : A => i.1.1)).coeff (fun i => i.2.1.2)).mono ?_
    intro i
    have := Finset.mem_antidiagonal.mp i.2.2
    omega

private theorem geom (n : ℕ) (A : ℝ) :
    ∑ i ∈ Finset.range n, Real.exp (A - (i + 1)) ≤ Real.exp A := by
  induction n generalizing A with
  | zero => simp [(Real.exp_pos A).le]
  | succ n ih =>
    rw [Finset.sum_range_succ',Nat.cast_zero,zero_add]
    simp_rw [Nat.cast_add,Nat.cast_one, show ∀ i : ℝ, A - (i+1+1) = A - 1 - (i+1) from
      fun i => by ring]
    refine (add_le_add (ih _) le_rfl).trans ?_
    calc
      _ ≤ Real.exp (A - 1) * Real.exp 1 := by
        rw [← mul_two]
        gcongr
        simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1
      _ = _ := by rw [← Real.exp_add, sub_add_cancel]

/-- Powers of a single series have exponential growth by exponent plus index. -/
theorem powers {s : Qbar⟦X⟧} (hs : SeriesGrowth s) :
    SeriesFamily id (fun n : ℕ => s ^ n) := by
  obtain ⟨p,hp,h0,hb⟩ := hs
  refine ⟨p+Pole.H,hp.add Pole.isPin_H,add_nonneg h0 Pole.H_nonneg,?_⟩
  rintro v ⟨n,j⟩
  let c := (p+Pole.H) (.inl v)
  have hc : 0 ≤ c := add_nonneg (h0 _) (Pole.H_nonneg _)
  change v.abs ((s^n).coeff j) ≤ Real.exp ((↑(n+j) + 1) * c)
  rw [Nat.cast_add]
  induction n generalizing j with
  | zero =>
    apply le_trans _ (Real.one_le_exp (by positivity))
    rw [pow_zero,coeff_one]
    split_ifs <;> simp
  | succ n ih =>
    rw [pow_succ',coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i l => s.coeff i * (s^n).coeff l)]
    let A := ((n.succ : ℝ) + j + 1) * c
    have he (i : ℕ) (hi : i ∈ Finset.range j.succ) :
        v.abs (s.coeff i * (s^n).coeff (j-i)) ≤
          Real.exp (A - (i + 1) * Pole.H (.inl v)) := by
      rw [map_mul]
      refine (mul_le_mul (hb v _) (ih _) (v.abs.nonneg _) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
      apply Real.exp_le_exp.mpr
      unfold A c
      rw [Nat.cast_succ, Pole.add_apply]
      exact le_of_eq (by ring)
    simp_rw [Pole.H_inl] at he
    by_cases hv : v.IsArch
    · simp only [hv,_root_.ite_true,mul_one] at he
      exact (v.abs.sum_le _ _).trans ((Finset.sum_le_sum he).trans (geom _ A))
    · simp only [hv,_root_.ite_false,mul_zero,sub_zero] at he
      exact AbsPlace.abs_sum_le_of_not_isArch hv (Real.exp_pos _).le he

end SeriesFamily

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
