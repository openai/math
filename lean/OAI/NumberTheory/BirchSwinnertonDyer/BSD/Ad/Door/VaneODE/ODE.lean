module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Plume
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Soft
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal

/-!
# D-finite implies vaned

Use coefficient recurrence. Leading polynomial has bounded number of
conjugates at all n; inversion costs O(log n). Over all n ≤ N, apportion
step costs with weights 1/(n+1).
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.VaneODE
open PowerSeries Filter Topology
local notation "Ω" => AlgebraicClosure ℚ

lemma coeff_iterate (P : Ω⟦X⟧) (n k : ℕ) :
    coeff n ((derivative (R := Ω))^[k] P) =
      ((n+k).descFactorial k : Ω) * coeff (n+k) P := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', coeff_derivative, ih, Nat.descFactorial_succ,
      show n+(k+1)-k=n+1 by omega, show n+(k+1)=n+1+k by omega]
    push_cast; ring

abbrev Ix (d : ℕ) := Fin d × Fin d
variable {d : ℕ}

def edge (i : Ix d) : ℤ := ↑i.2.val - ↑i.1.val
def node (c : Ix d → Ω) (i : Ix d) (n : ℕ) :=
  c i * ↑(n.descFactorial i.2.val)
def front (c : Ix d → Ω) (t : Finset (Ix d)) (n : ℕ) :=
  ∑ i ∈ t, node c i n

structure Recurs (P : Ω⟦X⟧) (c : Ix d → Ω) (t s : Finset (Ix d))
    (M : ℕ) (w : ℕ → Ix d → ℕ) : Prop where
  lt : ∀ n ≥ M, ∀ i ∈ s, w n i < n
  eqn : ∀ n ≥ M, coeff n P = (front c t n)⁻¹ *
    -(∑ i ∈ s, node c i (w n i) * coeff (w n i) P)

lemma front_ne {c : Ix d → Ω} {t : Finset (Ix d)} {e : ℤ}
    (ht : t.Nonempty) (he : ∀ i ∈ t, c i ≠ 0 ∧ edge i = e) :
    ∀ᶠ n in atTop, front c t n ≠ 0 := by
  let p := ∑ i ∈ t, Polynomial.C (c i) * descPochhammer Ω i.2.val
  have hp (n : ℕ) : p.eval (n:Ω) = front c t n := by
    simp [p,Polynomial.eval_finsetSum,descPochhammer_eval_eq_descFactorial,front,node]
  have hp0 : p ≠ 0 := by
    obtain ⟨i,hi,hm⟩ := t.exists_min_image (fun j => j.2.val) ht
    have hv : p.eval (i.2.val:Ω) ≠ 0 := by
      rw [hp,front,Finset.sum_eq_single_of_mem i hi, node, Nat.descFactorial_self]
      · exact mul_ne_zero (he i hi).1 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      · intro j hj hne
        have hed := (he j hj).2.trans (he i hi).2.symm
        unfold edge at hed
        have hlt : i.2.val < j.2.val := (hm j hj).lt_of_ne (fun h => hne (Prod.ext
          (Fin.ext (by omega)) (Fin.ext h.symm)))
        rw [node, Nat.descFactorial_of_lt hlt, Nat.cast_zero,mul_zero]
    exact fun h => hv (by rw [h,Polynomial.eval_zero])
  obtain ⟨N,hN⟩ := ((_root_.Polynomial.finite_setOfPred_isRoot hp0).preimage Nat.cast_injective.injOn).bddAbove
  filter_upwards [eventually_gt_atTop N] with n hn
  rw [← hp]
  exact fun h => hn.not_ge (hN h)

lemma exists_rec {P : Ω⟦X⟧} {c : Ix d → Ω} (hc : c ≠ 0)
    (eqn : (∑ i, c i • X ^ i.1.val * (derivative (R := Ω))^[i.2.val] P) = 0) :
    ∃ t s M w, Recurs P c t s M w := by
  classical
  let a := Finset.univ.filter fun i => c i ≠ 0
  have ha : a.Nonempty := by
    by_contra hn
    exact hc (funext fun i => by
      by_contra hi; exact hn ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩)
  obtain ⟨k,hk,hmax⟩ := a.exists_max_image edge ha
  let t := a.filter (fun i => edge i = edge k)
  let s := a.filter (fun i => ¬ edge i = edge k)
  have ht : t.Nonempty := ⟨k,Finset.mem_filter.mpr ⟨hk,rfl⟩⟩
  have he : ∀ i ∈ t, c i ≠ 0 ∧ edge i = edge k := by simp [t,a]
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (2*d)).and (front_ne ht he))
  let m (n : ℕ) := ((n : ℤ) - edge k).toNat
  let w (n : ℕ) (i : Ix d) := m n - i.1.val + i.2.val
  refine ⟨t,s,M,w, ?_,?_⟩
  · intro n hn i hi
    obtain ⟨hi,hne⟩ := Finset.mem_filter.mp hi
    have := (hmax i hi).lt_of_ne hne
    have := (hM n hn).1
    simp only [w,m,edge] at *
    omega
  · intro n hn
    obtain ⟨hn,hf⟩ := hM n hn
    rw [eq_inv_mul_iff_mul_eq₀ hf, ← add_eq_zero_iff_eq_neg]
    have h := congrArg (coeff (m n)) eqn
    rw [map_sum,map_zero] at h
    let f (i : Ix d) := node c i (w n i) * coeff (w n i) P
    calc
      _ = ∑ i ∈ t, f i + ∑ i ∈ s, f i := by
        rw [front, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have := (he i hi).2
        have hwi : w n i = n := by
          unfold edge at this
          unfold w m edge; omega
        simp [f,hwi]
      _ = ∑ i ∈ a, f i := Finset.sum_filter_add_sum_filter_not ..
      _ = ∑ i, f i := Finset.sum_filter_of_ne fun i _ h hc' =>
        h (by simp [f,node,hc'])
      _ = 0 := by
        refine Eq.trans ?_ h
        refine Finset.sum_congr rfl fun i _ => ?_
        have hmi : i.1.val ≤ m n := by unfold m edge; omega
        rw [smul_mul_assoc, map_smul, coeff_X_pow_mul', _root_.ite_eq_left hmi,
          coeff_iterate, smul_eq_mul, ← mul_assoc]
        rfl

variable {P : Ω⟦X⟧} {c : Ix d → Ω} {t s : Finset (Ix d)}
  {M : ℕ} {w : ℕ → Ix d → ℕ}

lemma fixed (r : Recurs P c t s M w) :
    ∀ᶠ g in 𝓝 1, σact g P = P := by
  have hc : ∀ᶠ g : GalAbs ℚ in 𝓝 1, ∀ i, g (c i) = c i :=
    eventually_all.mpr fun i => gal_eventually_eq (1 : GalAbs ℚ) _
  have hp : ∀ᶠ g : GalAbs ℚ in 𝓝 1, ∀ n : Fin M, g (coeff n.val P) = coeff n.val P :=
    eventually_all.mpr fun n => gal_eventually_eq (1 : GalAbs ℚ) _
  filter_upwards [hc,hp] with g hc hp
  ext n; rw [σact,coeff_map]
  change g (coeff n P) = _
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_or_ge n M with h | h
    · exact hp ⟨_,h⟩
    have hnd (i : Ix d) (m : ℕ) : g (node c i m) = node c i m := by simp [node,hc]
    rw [r.eqn n h,map_mul,map_inv₀,map_neg,map_sum]
    congr 2
    · simp [front,hnd]
    · exact Finset.sum_congr rfl fun i hi => by rw [map_mul,hnd,ih _ (r.lt n h i hi)]

lemma card_conj (c : Ix d → Ω) (t : Finset (Ix d)) :
    ∃ D : ℕ, ∀ n, (conjugates (front c t n)).card ≤ D := by
  classical
  have hf := finite_range_gal (f := fun g i => g (c i))
    fun g => (eventually_all.mpr (fun i => gal_eventually_eq g (c i))).mono fun _ => funext
  refine ⟨hf.toFinset.card, fun n => le_trans (Finset.card_le_card ?_)
    (Finset.card_image_le (f := fun c' => front c' t n))⟩
  intro x hx
  obtain ⟨g,rfl⟩ := mem_conjugates.mp hx
  refine Finset.mem_image.mpr ⟨_,hf.mem_toFinset.mpr (Set.mem_range_self g),?_⟩
  simp [front,node]

def Step (P : Ω⟦X⟧) (n : ℕ) (h : Bill) : Prop :=
  ∀ b : Bill, 0 ≤ b → (∀ m < n, Covered (coeff m P) b) → Covered (coeff n P) (h+b)

lemma node_cost (c : Ix d → Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∃ h : Bill,
      0 ≤ h ∧ fee h ≤ C * Real.log (n+2) ∧ ∀ i, ∀ m ≤ n, Covered (node c i m) h := by
  obtain ⟨b,hb,hc⟩ := exists_cover_many c
  have hb0 := fee_nonneg hb
  refine ⟨2*fee b+d, by positivity, fun n =>
    ⟨b + (d * Real.log (n+2)) • spike, ?_, ?_, fun i m hm => (hc i).mul (.natCast ?_)⟩⟩
  · exact add_nonneg hb (smul_nonneg (mul_nonneg (by positivity) (by linarith [log_half n])) spike_nonneg)
  · simp; nlinarith [log_half n]
  · rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
    exact_mod_cast (Nat.descFactorial_le_pow m i.2.val).trans
      (show m ^ i.2.val ≤ (n+2)^d by gcongr <;> omega)

lemma step_cost (r : Recurs P c t s M w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∃ h : Bill,
      0 ≤ h ∧ fee h ≤ C * Real.log (n+2) ∧ Step P n h := by
  obtain ⟨D,hD⟩ := card_conj c t
  obtain ⟨C,hC,hn⟩ := node_cost c
  obtain ⟨a,ha,hp⟩ := exists_cover_many (fun i : Fin M => coeff i.val P)
  let L : ℝ := Fintype.card (Ix d)
  have hL : 0 ≤ L := by unfold L; positivity
  have hsum (u : Finset (Ix d)) : (u.card : ℝ) ≤ Real.exp L :=
    le_trans (show (u.card : ℝ) ≤ L by unfold L; exact_mod_cast u.card_le_univ)
      (by linarith [Real.add_one_le_exp L])
  have ha0 := fee_nonneg ha
  refine ⟨max (2*fee a) ((D+1)*(C+2*L)), by positivity, fun n => ?_⟩
  have hl : 0 ≤ Real.log (n+2) := by linarith [log_half n]
  rcases lt_or_ge n M with hn' | hn'
  · exact ⟨a,ha, le_trans (show _ ≤ 2*fee a * Real.log (n+2) by nlinarith [log_half n])
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hl),
      fun _ hb _ => (hp ⟨_,hn'⟩).mono (le_add_of_nonneg_right hb)⟩
  obtain ⟨h,hh,hfee,hnd⟩ := hn n
  have hh' : 0 ≤ h + L • spike := add_nonneg hh (smul_nonneg hL spike_nonneg)
  have hf : Covered (front c t n) (h+L • spike) :=
    Covered.sum (fun i _ => hnd i _ le_rfl) (hsum _)
  obtain ⟨j,hj,hi,hji⟩ := hf.inverse hh'
  refine ⟨j + (h + L • spike), add_nonneg hj hh', ?_, fun b _ hb => ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hl)
    rw [map_add, mul_assoc,add_one_mul]
    have hfee' : fee (h + L • spike) ≤ (C + 2*L)*Real.log (n+2) := by
      simp; nlinarith [log_half n]
    exact add_le_add (hji.trans (mul_le_mul (by exact_mod_cast hD n)
      hfee' (fee_nonneg hh') (by positivity))) hfee'
  · rw [r.eqn n hn',add_assoc,add_right_comm h]
    exact hi.mul (Covered.sum (fun i hi' => (hnd i _ (r.lt n hn' i hi').le).mul
      (hb _ (r.lt n hn' i hi'))) (hsum _)).neg

lemma harmonic (N : ℕ) :
    ∑ n ∈ Finset.range N, ((n:ℝ)+1)⁻¹ ≤ 2 * Real.log (N+1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    refine (add_le_add_left ih _).trans ?_
    have h := Real.one_sub_inv_le_log_of_pos (by positivity :
      (0:ℝ) < ((n:ℝ)+1+1)/((n:ℝ)+1))
    rw [Real.log_div (by positivity) (by positivity), inv_div] at h
    have h' : ((n:ℝ)+1)⁻¹ ≤ 2 * (1 - (n+1)/(n+1+1:ℝ)) := by
      field_simp; linarith
    push_cast; linarith

def soften (h : ℕ → Bill) (N : ℕ) :=
  ∑ n ∈ Finset.range (N+1), ((n:ℝ)+1)⁻¹ • h n

lemma soft {h : ℕ → Bill} (hh : 0 ≤ h) {C : ℝ} (hc : 0 ≤ C)
    (hfee : ∀ n : ℕ, fee (h n) ≤ C * Real.log (n+2)) :
    Soft (soften h) := by
  refine ⟨fun N => Finset.sum_nonneg fun n _ => smul_nonneg (by positivity) (hh n),
    2*C, fun N => ?_⟩
  rw [soften,map_sum]
  calc
    _ ≤ ∑ n ∈ Finset.range (N+1), ((n:ℝ)+1)⁻¹ * (C * Real.log (N+2)) :=
      Finset.sum_le_sum fun n hn => by
        rw [Finset.mem_range] at hn
        rw [map_smul,smul_eq_mul]
        exact mul_le_mul_of_nonneg_left ((hfee n).trans (by gcongr; omega)) (by positivity)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      refine (mul_le_mul_of_nonneg_right (harmonic (N+1))
        (mul_nonneg hc (by linarith [log_half N]))).trans ?_
      rw [show (↑(N+1):ℝ)+1=N+2 by push_cast; ring]
      exact le_of_eq (by ring)

lemma step_funds {h : ℕ → Bill} (hh : 0 ≤ h) (hs : ∀ n, Step P n (h n)) :
    Funds P (soften h) := by
  have accum (n : ℕ) : Covered (coeff n P) (∑ m ∈ Finset.range (n+1), h m) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rw [Finset.sum_range_succ,add_comm]
      exact hs n _ (Finset.sum_nonneg fun m _ => hh m) fun m hm =>
        (ih m hm).mono (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono hm) (fun i _ _ => hh i))
  intro N v g n hn
  have he : ∑ m ∈ Finset.range (n+1), h m ≤ ((n:ℝ)+1) • soften h N := by
    rw [soften,Finset.smul_sum]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.succ_le_succ hn)) (fun m _ _ =>
        smul_nonneg (by positivity) (smul_nonneg (by positivity) (hh m))))
    exact Finset.sum_le_sum fun m hm => by
      rw [Finset.mem_range] at hm
      rw [smul_smul, ← div_eq_mul_inv]
      exact le_smul_of_one_le_left (hh m) ((le_div_iff₀ (by positivity)).mpr (by
        rw [one_mul]; gcongr; omega))
  rw [← add_one_mul]
  exact (accum n).mono he v g

public lemma of_ode (P : Ω⟦X⟧) {n : ℕ} (c : Fin n → Fin n → Ω)
    (hc : c ≠ 0)
    (eqn : (∑ j, ∑ k, c j k • X ^ j.val * (derivative (R := Ω))^[k] P) = 0) :
    Vaned P := by
  have hc' : Function.uncurry c ≠ 0 :=
    fun h => hc (funext fun j => funext fun k => congrFun h (j,k))
  obtain ⟨_,_,_,_,r⟩ := exists_rec (P := P) hc' (by rw [Fintype.sum_prod_type]; exact eqn)
  obtain ⟨_,hc,hs⟩ := step_cost r
  choose h hh hfee hs using hs
  exact funded (soft hh hc hfee) (fixed r) (step_funds hh hs)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.VaneODE
