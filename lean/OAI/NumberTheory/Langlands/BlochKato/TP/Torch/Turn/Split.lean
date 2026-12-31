module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Turn.Pay

/-!
# Mesh splitting by the entropy payment

Allocate binomial indices to cells. Each cell leaves a residual
multiplier of small degree. Its mass is controlled by exponential tilt
and exactly fits the stated charge.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Turn

open Filter MPoly Twist
open scoped Topology

open MvPolynomial

namespace Split

variable {μ : Type} {r : ℚ}

/-- Sum of binomial weights to the left of a cut,
bounded using exponential tilt. -/
lemma discount (w : Weights) (m b : ℕ) (s : Finset ℕ)
    (hs : s ⊆ Finset.range (m+1)) (hb : ∀ i ∈ s, i ≤ b) :
    ∑ i ∈ s, (m.choose i : ℝ) ≤ Real.exp (m * w.l + b * w.k) := by
  have h : (∑ i ∈ s, (m.choose i : ℝ)) * Real.exp (-(b * w.k)) ≤ Real.exp (m*w.l) := by
    rw [Finset.sum_mul,Real.exp_nat_mul]
    have enough : Real.exp (-w.k) + 1 ≤ Real.exp w.l := by rw [add_comm]; exact w.enough
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) enough m)
    rw [add_pow]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs (by intros; positivity))
    apply Finset.sum_le_sum
    intro i hi
    rw [one_pow,mul_one,mul_comm _ (m.choose i : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [← Real.exp_nat_mul,mul_neg]
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (hb i hi)) w.k_nonneg))
  rw [Real.exp_neg,← div_eq_mul_inv] at h
  rw [Real.exp_add]
  exact (div_le_iff₀ (Real.exp_pos _)).mp h

def bit (f g : Poly μ) (m a b i : ℕ) : Poly μ :=
  f ^ (i-a) * g ^ (b-i) * (m.choose i : Poly μ)

lemma bit_mass (f g : Poly μ) (m : ℕ) {a b i : ℕ} (ha : a ≤ i) (hb : i ≤ b) (σ : Emb) :
    mass (bit f g m a b i) σ ≤ Real.exp (((b:ℝ)-a)* max (h f) (h g)) * m.choose i := by
  apply (mass_mul_le ..).trans
  rw [mass_natCast]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  let H := max (h f) (h g)
  have hf : mass f σ ≤ Real.exp H := (mass_exp ..).trans (Real.exp_le_exp.mpr (le_max_left ..))
  have hg : mass g σ ≤ Real.exp H := (mass_exp ..).trans (Real.exp_le_exp.mpr (le_max_right ..))
  apply mass_rate (mass_pow_exp hf _) (mass_pow_exp hg _)
  rw [← add_mul, Nat.cast_sub ha,Nat.cast_sub hb, add_comm ((i:ℝ)-a), sub_add_sub_cancel]

lemma bit_width (f g : Poly μ) (m : ℕ) {a b i : ℕ} (ha : a ≤ i) (hb : i ≤ b) (j : μ) :
    width (bit f g m a b i) j ≤ ((b:ℝ)-a)* max (width f j) (width g j) := by
  apply (width_mul_le _ _ j).trans
  rw [width_natCast,add_zero]
  apply (width_mul_le _ _ j).trans
  rw [Pi.add_apply,width_pow,width_pow]
  have e : (b:ℝ)-a = ↑(i-a) + ↑(b-i) := by rw [Nat.cast_sub ha,Nat.cast_sub hb]; ring
  rw [e,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left (le_max_right ..) (Nat.cast_nonneg _))

variable {f g : Poly μ} {F : GField}

lemma ticket (w : Weights) (hf : Good f) (hg : Good g) (fo : overAt F f) (go : overAt F g)
    (s : Finset ℕ) {n m a b : ℕ} {x y : ℚ} (hab : a ≤ b)
    (hs : s ⊆ Finset.range (m+1)) (hi : ∀ i ∈ s, a ≤ i ∧ i ≤ b)
    (em : (m:ℝ) = n.factorial * (r:ℝ))
    (ea : (a:ℝ) = n.factorial * (x:ℝ))
    (eb : (b:ℝ) = n.factorial * (y:ℝ)) :
    Ticket n F (chargeCell w f g r x y) (∑ i ∈ s, bit f g m a b i) := by
  apply ticketFee
  · refine over_sum _ _ (fun i _ => ((fo.pow _).mul (go.pow _)).mul ?_)
    rw [← map_natCast (C : K →+* Poly μ)]
    exact overAt_C (natCast_mem _ _)
  · exact integral_sum _ _ fun i _ => ((hf.1.pow _).mul (hg.1.pow _)).mul (integral_natCast _)
  · intro j
    rw [Pi.smul_apply,smul_eq_mul,← mul_assoc,mul_sub,← ea,← eb]
    refine width_sum _ _ ?_ fun i h => bit_width f g _ (hi i h).1 (hi i h).2 j
    exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hab))
      (le_max_of_le_left (width_nonneg f j))
  · intro σ
    refine (mass_sum_le ..).trans ((Finset.sum_le_sum fun i h => bit_mass f g m (hi i h).1 (hi i h).2 σ).trans ?_)
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (discount w m b s hs (fun i h => (hi i h).2))
      (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,ea,eb,em]
    apply le_of_eq; congr 1; ring

lemma cell_cover (b : ℕ → ℕ) {n : ℕ} (hn : 0 < n) (hz : b 0 = 0)
    {i : ℕ} (hi : i ≤ b n) : ∃ j : Fin n, b j ≤ i ∧ i ≤ b (j+1 : ℕ) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases le_or_gt (b n) i with h|h
    · exact ⟨Fin.last n,h,hi⟩
    · have : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; omega)
      obtain ⟨j,hj⟩ := ih this h.le
      exact ⟨j.castSucc,hj⟩

lemma slot_exists (s : Partition r) (n i : ℕ) :
    ∃ j : Fin s.n, i ∈ Finset.range (copies n r + 1) →
      copies n (s.time j) ≤ i ∧ i ≤ copies n (s.time (j+1 : ℕ)) := by
  by_cases hi : i ∈ Finset.range (copies n r + 1)
  · obtain ⟨j,hj⟩ := cell_cover (fun j => copies n (s.time j)) s.pos
      (by simp [s.zero,copies]) (i:=i) (by rw [s.last]; simpa [Nat.lt_succ_iff] using hi)
    exact ⟨j,fun _ => hj⟩
  · exact ⟨⟨0,s.pos⟩,fun h => (hi h).elim⟩

variable (s : Partition r)

def slot (n i : ℕ) := (slot_exists s n i).choose

def selected (n : ℕ) (j : Fin s.n) :=
  (Finset.range (copies n r + 1)).filter fun i => slot s n i = j

lemma selected_ok (n : ℕ) (j : Fin s.n) (i : ℕ) (h : i ∈ selected s n j) :
    copies n (s.time j) ≤ i ∧ i ≤ copies n (s.time (j+1 : ℕ)) := by
  obtain ⟨hi,rfl⟩ := Finset.mem_filter.mp h
  exact (slot_exists s n i).choose_spec hi

def residual (f g : Poly μ) (j : Fin s.n) (n : ℕ) : Poly μ :=
  ∑ i ∈ selected s n j, bit f g (copies n r) (copies n (s.time j)) (copies n (s.time (j+1 : ℕ))) i

def badge (f g : Poly μ) (j : Fin s.n) : Tw μ :=
  marks f g r (s.time j) (s.time (j+1 : ℕ))

lemma early (j : ℕ) : 0 ≤ s.time j :=
  s.zero.ge.trans (s.mono (Nat.zero_le _))

lemma tickets (w : Weights) (hf : Good f) (hg : Good g) (fo : overAt F f) (go : overAt F g)
    (hr : 0 ≤ r) (j : Fin s.n) :
    ∀ᶠ n in atTop, Ticket n F (chargeCell w f g r (s.time j) (s.time (j+1 : ℕ)))
      (residual s f g j n) := by
  filter_upwards [copies_cast hr,copies_cast (early s j),copies_cast (early s (j+1 : ℕ))]
    with n em ea eb
  refine ticket w hf hg fo go _ ?_ (Finset.filter_subset ..) (selected_ok s n j) em ea eb
  rw [← Nat.cast_le (α := ℝ),ea,eb]
  exact mul_le_mul_of_nonneg_left
    (Rat.cast_le.mpr (s.mono (Nat.le_succ _))) (fac_pos n).le

lemma split_cell (hf : Good f) (hg : Good g) (j : Fin s.n) :
    ∀ᶠ n in atTop, rope n (badge s f g j) * residual s f g j n =
      ∑ i ∈ selected s n j, f ^ i * g ^ (copies n r - i) * ((copies n r).choose i : Poly μ) := by
  have hy : 0 ≤ r - s.time (j+1 : ℕ) :=
    sub_nonneg.mpr ((s.mono j.isLt).trans s.last.le)
  filter_upwards [copies_add hy (early s _)] with n e
  rw [sub_add_cancel] at e
  rw [residual,Finset.mul_sum,badge,marks,rope_add,rope_atom hf (early s _),rope_atom hg hy]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨ha,hb⟩ := selected_ok s n j i hi
  rw [bit,← mul_assoc,mul_mul_mul_comm _ (g^_),← pow_add,← pow_add]
  congr 2
  · congr 1; omega
  · congr 1; omega

lemma expand (hf : Good f) (hg : Good g) (hn : f+g ≠ 0) (hr : 0 ≤ r) :
    ∀ᶠ n in atTop, rope n (atom (f+g) r) =
      ∑ j, rope n (badge s f g j) * residual s f g j n := by
  have h : Good (f+g) := ⟨hf.1.add hg.1,hn⟩
  filter_upwards [eventually_all.mpr (split_cell s hf hg)] with n e
  rw [rope_atom h hr,add_pow, Finset.sum_congr rfl (fun j _ => e j)]
  exact (Finset.sum_fiberwise _ (slot s n) _).symm

end Split

variable {μ : Type} {u : Ultrafilter ℕ}

lemma coe_sum_raw {ι : Type*} (s : Finset ι) (f : ι → ℕ → Poly μ) :
    (↑(fun n => ∑ i ∈ s, f i n) : Raw μ u) = ∑ i ∈ s, (↑(f i) : Raw μ u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rfl
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [← ih]; rfl

open Split

lemma mesh [Finite μ] (hu : (u : Filter ℕ) ≤ atTop) (p : Base μ) (t : Tw μ) (w : Weights)
    {f g : Poly μ} (hf : Good f) (hg : Good g) (hn : f+g ≠ 0)
    {r : ℚ} (hr : 0 ≤ r) (s : Partition r) :
    ∀ᶠ F in atTop, parcel u p (t + atom (f+g) r) F ≤
      ⨆ j : Fin s.n, let x := s.time j; let y := s.time (j+1 : ℕ)
        parcel u (p + chargeCell w f g r x y) (t + marks f g r x y) F := by
  have e : twist u (atom (f+g) r) =
      ∑ j, twist u (badge s f g j) * (↑(residual s f g j) : Raw μ u) := by
    refine Eq.trans ?_ (coe_sum_raw Finset.univ
      (fun j n => rope n (badge s f g j) * residual s f g j n))
    exact Germ.coe_eq.mpr ((expand s hf hg hn hr).filter_mono hu)
  filter_upwards [over_eventually_poly f,over_eventually_poly g] with F fo go
  rintro _ ⟨x,hx,rfl⟩
  change twist u (t + atom (f+g) r) * x ∈ _
  rw [twist_add,e,Finset.mul_sum,Finset.sum_mul]
  refine sum_mem fun j _ => ?_
  refine (le_iSup _ j : (_ : Word μ u) ≤ _) ?_
  rw [← mul_assoc (twist u t), ← twist_add, mul_assoc]
  exact ⟨_, ride ((tickets s w hf hg fo go hr j).filter_mono hu) hx, rfl⟩

end Turn
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
