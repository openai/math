module
public import OAI.NumberTheory.BSD.C02.Angle.Rail
import OAI.NumberTheory.RankCircuits.Cash

namespace OAI.NumberTheory.BSD.C02.Angle

noncomputable section
open Real Filter

/-- Angular projection factor. -/
@[expose] public def sech (x : ℝ) : ℝ := (cosh x)⁻¹

public lemma sech_pos (x : ℝ) : 0 < sech x := inv_pos.mpr (cosh_pos x)

public lemma sech_le_one (x : ℝ) : sech x ≤ 1 :=
  inv_le_one_of_one_le₀ <| by rw [cosh_eq]; cash only [add_one_le_exp x, add_one_le_exp (-x)]

public lemma sech_ge {x R : ℝ} (h : |x| ≤ R) : exp (-R) ≤ sech x := by
  rw [exp_neg]
  apply inv_anti₀ (cosh_pos _)
  have a := exp_le_exp.mpr (show x ≤ R by cash)
  have b := exp_le_exp.mpr (show -x ≤ R by cash)
  rw [cosh_eq]
  cash only [a,b]

namespace Rail

private lemma tanh_diff (x h : ℝ) :
    tanh (x+h) - tanh x = sinh h / (cosh x * cosh (x+h)) := by
  rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh]
  have H : sinh (x+h) * cosh x - cosh (x+h) * sinh x = sinh h := by
    rw [← sinh_sub, add_sub_cancel_left]
  have a := cosh_pos x
  have b := cosh_pos (x+h)
  rw [← H]
  field_simp

private lemma tanh_step (x : ℝ) {h : ℝ} (h0 : 0 ≤ h) (h1 : 2*h < 1) :
    tanh (x+h) - tanh x ≤ (h/(1-2*h)) * sech x ^ 2 := by
  have a := cosh_pos x
  have b := cosh_pos (x+h)
  have bnd : cosh x ≤ cosh (x+h) * exp h := by
    rw [cosh_eq, cosh_eq, div_mul_eq_mul_div, add_mul, ← exp_add, ← exp_add]
    have p := exp_le_exp.mpr (show x ≤ x+h+h by cash)
    have q := exp_le_exp.mpr (show -x ≤ -(x+h)+h by cash)
    cash only [p,q]
  rw [tanh_diff]
  have s1 : sinh h * exp h ≤ h/(1-2*h) := by
    rw [sinh_eq, div_mul_eq_mul_div, sub_mul, ← exp_add, ← exp_add,
      neg_add_cancel, exp_zero, ← two_mul]
    cash only [h0, h1, exp_bound_div_one_sub_of_interval (by cash) h1]
  calc
    _ = sinh h * sech x * sech (x+h) := by rw [sech, sech, div_mul_eq_div_div, div_eq_mul_inv, div_eq_mul_inv]
    _ ≤ sinh h * sech x * (exp h * sech x) := by
      have hs : 0 ≤ sinh h := by rw [sinh_eq]; cash [exp_le_exp.mpr (show -h ≤ h by cash)]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hs (sech_pos x).le)
      unfold sech
      rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ b a]
      simpa only [one_mul, mul_comm (exp h)] using bnd
    _ = (sinh h * exp h) * sech x ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right s1 (sq_nonneg _)

variable (G : Rail) {S : Type*} (F : Filter S)

/-- Step length for a track or panel of n points. -/
@[expose] public def step (n : ℕ) : ℝ := 2 * G.R / n

public lemma step_pos {n : ℕ} (hn : 0 < n) : 0 < G.step n :=
  div_pos (by cash only [G.wide]) (by positivity)

private def pt (n i : ℕ) : ℝ := -G.R + G.step n * i

private lemma span (n i : ℕ) (hi : i < n) : |G.pt n i| ≤ G.R := by
  unfold pt step
  have : (i : ℝ) < n := by exact_mod_cast hi
  cash only [G.wide, this, Nat.cast_nonneg (α := ℝ) i]

private lemma edge : 1 - G.R⁻¹ ≤ tanh G.R := by
  rw [tanh_eq, exp_neg]
  cash only [G.wide, add_one_le_exp G.R]

private lemma panel_mass (n : ℕ) (hn : 0 < n) (tight : 2 * G.step n ≤ G.R⁻¹) :
    2 * (1 - 2 * G.R⁻¹) ≤ G.step n * ∑ i : Fin n, sech (G.pt n i) ^ 2 := by
  have t1 : 2 * G.step n < 1 := by cash only [tight, G.wide]
  have h := Finset.sum_range_sub (fun i => tanh (G.pt n i)) n
  rw [show G.pt n n = G.R by unfold pt step; cash only [show (0:ℝ) < n by positivity],
      show G.pt n 0 = -G.R by simp [pt], tanh_neg] at h
  calc
    _ ≤ (tanh G.R - -tanh G.R) * (1 - 2 * G.step n) := by
      cash only [G.edge, tight, t1, G.wide, (1-G.R⁻¹)^2]
    _ ≤ _ := by
      rw [← h, Fin.sum_univ_eq_sum_range (fun i => sech (G.pt n i)^2),
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [show G.pt n (i+1) = G.pt n i + G.step n by unfold pt; push_cast; ring]
      refine (mul_le_mul_of_nonneg_right (tanh_step _ (G.step_pos hn).le t1)
        (sub_nonneg.mpr t1.le)).trans ?_
      rw [mul_right_comm, div_mul_cancel₀ _ (sub_ne_zero.mpr t1.ne')]

/-- A quote budget on tracks at some spacing. Every track, wherever based,
can get quotes with total weighted expense times spacing at most `bill`.
More precisely, for each track this should be available eventually along
a common filter; this lets us extract finitely many quotes simultaneously
while still allowing a common choice (e.g. packet length) to depend on the
finite set of requests we call on. -/
@[expose] public def OnTrack (offer : S → ℝ → ℝ → Prop) (weight bill : ℝ) (p : ℕ+) : Prop :=
  ∀ z : ℝ, ∀ᶠ s in F, ∃ q : Fin p → ℝ,
    (∀ i, 0 ≤ q i ∧ offer s (z + G.step p * (i : ℕ)) (q i)) ∧
    G.step p * ∑ i, weight * q i ≤ bill

variable {G F} in
private lemma panelize {offer : S → ℝ → ℝ → Prop} {weight bill : ℝ} {p : ℕ+}
    (track : G.OnTrack F offer weight bill p)
    (n : ℕ) (hn : 0 < n) (dv : (p : ℕ) ∣ n) :
    ∀ᶠ s in F, ∃ q : Fin n → ℝ, (∀ i, 0 ≤ q i ∧ offer s (G.pt n i) (q i)) ∧
      G.step n * ∑ i, weight * q i ≤ bill := by
  obtain ⟨k,rfl⟩ := dv
  let e : Fin p × Fin k ≃ Fin (p * k) := finProdFinEquiv
  have hk : 0 < (k : ℝ) := by
    exact_mod_cast Nat.pos_of_mul_pos_left hn
  have rate : G.step (p*k) = G.step p / k := by
    unfold step
    rw [Nat.cast_mul, div_mul_eq_div_div]
  filter_upwards [eventually_all.mpr (fun i : Fin k => track (G.pt (p*k) i))] with s T
  choose Q f total using T
  refine ⟨fun i => Q (e.symm i).2 (e.symm i).1, ?_, ?_⟩
  · intro i
    obtain ⟨⟨a,b⟩,rfl⟩ := e.surjective i
    simp only [Equiv.symm_apply_apply]
    have pe : G.pt (p*k) (e (a,b)) = G.pt (p*k) b + G.step p * a.val := by
      rw [show (e (a,b)).val = b.val + k*a.val from rfl]
      unfold pt
      rw [rate, Nat.cast_add, Nat.cast_mul]
      field_simp
      ring
    rw [pe]
    exact f b a
  · rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right, rate]
    simp only [Equiv.symm_apply_apply]
    rw [div_mul_eq_mul_div, div_le_iff₀ hk, mul_comm bill,
      Finset.mul_sum]
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => total i)

private lemma joint_track {ι : Type*} [Fintype ι] (offer : ι → S → ℝ → ℝ → Prop)
    (weight bill : ι → ℝ) (wb : ∀ i, 0 ≤ bill i)
    (h : ∀ i, ∃ p, G.OnTrack F (offer i) (weight i) (bill i) p) :
    ∀ᶠ s in F, ∃ x, |x| ≤ G.R ∧ ∃ q : ι → ℝ, (∀ i, 0 ≤ q i ∧ offer i s x (q i)) ∧
      ∑ i, weight i * q i ≤ sech x ^ 2 * ((∑ i, bill i) / (2 * (1 - 2 * G.R⁻¹))) := by
  classical
  choose p hp using h
  obtain ⟨n,hn,dv,tight⟩ : ∃ n : ℕ, 0 < n ∧ (∀ i, ((p i : ℕ) ∣ n)) ∧
      2 * G.step n ≤ G.R⁻¹ := by
    let P : ℕ := ∏ i, (p i : ℕ)
    have pos : 0 < P := Finset.prod_pos fun i _ => (p i).pos
    obtain ⟨m, hm⟩ := exists_nat_gt (4 * G.R^2)
    have mp : 0 < m := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hm)
    refine ⟨m*P, Nat.mul_pos mp pos, (fun i =>
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _), ?_⟩
    have le : m ≤ (↑(m*P : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right m pos
    cash only [G.wide, hm, le] unfold [step]
  filter_upwards [eventually_all.mpr (fun i => panelize (hp i) n hn (dv i))] with s T
  choose q f price using T
  let B := ∑ i, bill i
  have Bn : 0 ≤ B := Finset.sum_nonneg fun i _ => wb i
  let A := 2 * (1 - 2 * G.R⁻¹)
  have Ap : 0 < A := by cash only [G.wide]
  have many : ∑ k, ∑ i, weight i * q i k ≤
      ∑ k : Fin n, sech (G.pt n k) ^ 2 * (B/A) := by
    apply le_of_mul_le_mul_left _ (G.step_pos hn)
    calc
      _ ≤ B := by
        rw [Finset.sum_comm, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => price i
      _ = A * (B/A) := (mul_div_cancel₀ B Ap.ne').symm
      _ ≤ _ := by
        rw [← Finset.sum_mul, ← mul_assoc (G.step n)]
        exact mul_le_mul_of_nonneg_right (G.panel_mass n hn tight)
          (div_nonneg Bn Ap.le)
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨k,-,hk⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty many
  exact ⟨_, G.span _ _ k.isLt, (fun i => q i k), (fun i => f i k), hk⟩

/-- Common panel normalization, including source-layer overhead. -/
@[expose] public def coeff : ℝ :=
  (1 + G.R⁻¹) / (2 * (1 - 2 * G.R⁻¹))

/-- Selector for costs with d² repeats. Take offerings indexed by a request
and a source car j. Suppose along suitable tracks there are quotes with
bounded expense, after weighting by L² and multiplying by track step.
One common rotation coordinate x and one snapping into the source layer
work jointly, for all requests and target cars. We pay at most the per-car
bound times a factor tending to 1/2. -/
public theorem select {ι : Type*} [Fintype ι] (offer : ι → G.J → S → ℝ → ℝ → Prop)
    (bill : ι → ℝ) (wb : ∀ r, 0 ≤ bill r)
    (h : ∀ r j, ∃ p, G.OnTrack F (offer r j) ((G.L j : ℝ)^2) (bill r) p) :
    ∀ᶠ s in F, ∃ x, |x| ≤ G.R ∧ ∃ f : G.I ↪ G.J,
      (∀ i, sech x * G.d i ≤ G.L (f i) ∧
        G.L (f i) ≤ (1 + G.R⁻¹) * (sech x * G.d i)) ∧
      ∃ q : ι → G.I → ℝ, (∀ r i, 0 ≤ q r i ∧ offer r (f i) s x (q r i)) ∧
        ∑ r, ∑ i, (G.d i : ℝ)^2 * q r i ≤
        ∑ r, Fintype.card G.I * (G.coeff * bill r) := by
  have joint := G.joint_track F
    (fun s : ι × G.J => offer s.1 s.2) (fun s => (G.L s.2 : ℝ)^2)
    (fun s => bill s.1) (fun s => wb s.1) (fun s => h s.1 s.2)
  filter_upwards [joint] with s T
  obtain ⟨x,hx,q,pos,price⟩ := T
  obtain ⟨f,snap⟩ := G.shift (sech x) (sech_ge hx) (sech_le_one _)
  refine ⟨x,hx,f,snap,(fun r i => q (r,f i)), (fun r i => pos (r,f i)),?_⟩
  apply le_of_mul_le_mul_left _ (pow_pos (sech_pos x) 2)
  calc
    _ ≤ ∑ s : ι × G.J, (G.L s.2 : ℝ)^2 * q s := by
      rw [Finset.mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun r _ => ?_
      rw [Finset.mul_sum]
      apply le_trans _ (Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.map f)
        (fun j => mul_nonneg (sq_nonneg (G.L j : ℝ)) (pos (r,j)).1))
      rw [Finset.sum_map]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg (sech_pos _).le (by positivity)) (snap i).1 2)
        (pos (r,f i)).1
    _ ≤ _ := price.trans (by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [Fintype.sum_prod_type, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_le_sum fun r _ => ?_
      rw [← div_eq_mul_inv]
      dsimp only
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      calc
        _ ≤ (1 + G.R⁻¹) * Fintype.card G.I * bill r / (2 * (1 - 2 * G.R⁻¹)) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right G.overhead (wb r))
            (by cash only [G.wide])
        _ = _ := by unfold coeff; ring)

end Rail

end

end OAI.NumberTheory.BSD.C02.Angle
