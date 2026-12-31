module

public import OAI.ArithmeticGeometry.Langlands.FF.Build.Mu

/-!
# Factoring t in finite windows

Proof strategy for the annular divisor formula. To divide x by t assuming
vanishing at the nodes, reduce to compact windows. After a finite Frobenius
shift to large radii, t is associated to μ; then peel off ξ factors
recursively, shifting back, until the radii are so small that the
remaining μ-factor is a unit.
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.FF.Build

open NumberTheory.Langlands

open Filter Topology

open B

section Shift

variable (I : Region) (p : ℕ) [Fact p.Prime] (n : ℤ)

def shift : Region where
  carrier := {s | s * (p : ℝ)^n ∈ I}
  plus := I.plus
  nonempty := by
    obtain ⟨s, hs⟩ := I.nonempty
    refine ⟨s / (p : ℝ)^n, ?_⟩
    rw [Set.mem_ofPred_eq, div_mul_cancel₀ _ (zpow_pos (p_pos p) n).ne']
    exact hs
  pos' _ hs := pos_of_mul_pos_left (I.pos hs) (zpow_pos (p_pos p) n).le
  ordConnected := by
    refine ⟨fun a ha b hb s hs => I.ordConnected.out ha hb ⟨?_, ?_⟩⟩
    · exact mul_le_mul_of_nonneg_right hs.1 (zpow_pos (p_pos p) n).le
    · exact mul_le_mul_of_nonneg_right hs.2 (zpow_pos (p_pos p) n).le

lemma fits_shift : Region.Fits ((p : ℝ)^n) I (shift I p n) := ⟨fun _ => id, id⟩

lemma fits_unshift : Region.Fits ((p : ℝ)^(-n)) (shift I p n) I := by
  refine ⟨fun s hs => ?_, id⟩
  change s * _ * (p : ℝ)^n ∈ I
  rwa [zpow_neg, inv_mul_cancel_right₀ (zpow_pos (p_pos p) n).ne']

end Shift

variable [Theory] {p : ℕ} [Fact p.Prime]
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℚ_[p] A]
  [IsUltrametricDist A] [NormOneClass A] [NormPowClass A] [CompleteSpace A]
variable [NormedAlgebra (Cp p) A]
variable {I J : Region}
variable {s : ℝ}

omit [NormedAlgebra (Cp p) A] in
lemma unshift (x : Bt p A I) (n : ℤ) :
    phi p _ (-n) (fits_unshift ..) (phi p _ n (fits_shift ..) x) = x := by
  have aux (m : ℤ) (e : m = 0) (hm : Region.Fits ((p : ℝ)^m) I I) :
      phi p _ m hm x = x := by subst m; exact phi_zero x
  exact (phi_phi x).trans (aux _ (neg_add_cancel n) _)

lemma res_rho (h : J ≤ I) :
    res p _ h (rho p A I) = rho p A J := by
  rw [rho, map_sub, map_one, res_teich _ (fun _ => root_le)]
  rfl

variable [Estimates] [WittData]

lemma isUnit_rho (hp : ¬ I.plus) (h : ∀ s ∈ I, s < p) : IsUnit (rho p A I) := by
  rw [← phi_mu (fits_unshift I p 1)]
  refine IsUnit.map _ (isUnit_mu (I := shift I p 1) hp (fun s hs => ?_))
  have := h (s * (p : ℝ)^(1 : ℤ)) hs
  rw [zpow_one] at this
  exact lt_of_mul_lt_mul_right (by rwa [one_mul]) (p_pos p).le

lemma associated_single (hp : ¬ I.plus)
    (low : ∀ s ∈ I, (p : ℝ)⁻¹ < s) (high : ∀ s ∈ I, s < p) :
    Associated (xiP p A I) (t p A I) := by
  refine associated_xi_xiP.symm.trans (Associated.trans ?_ (associated_mu_t low))
  have hu := isUnit_rho (A := A) hp high
  exact ⟨hu.unit, by rw [hu.unit_spec, ← mu_eq]⟩

lemma rho_unit : IsUnit (rho p A .unit) :=
  isUnit_rho not_false (fun _ hs => hs.2.trans_lt (one_lt_p p))

lemma assoc_unit : Associated (xiP p A .unit) (t p A .unit) :=
  associated_single not_false (fun _ hs => (inv_lt_one_p p).trans_le hs.1)
    (fun _ hs => hs.2.trans_lt (one_lt_p p))

section Vanishes

variable [Theta] [Perfectoid p A]

lemma theta_kernel (x : Bt p A .unit) :
    theta p A x = 0 ↔ t p A .unit ∣ x := by
  rw [← assoc_unit.dvd_iff_dvd_left, xiP_dvd_iff (by simp), res_self]

def Vanishes (x : Bt p A I) : Prop :=
  ∀ i : ℤ, ∀ h : (p : ℝ)^i ∈ I,
    theta p A (phi p _ i (Region.fits_unit h) x) = 0

variable {x : Bt p A I}

omit [Estimates] [WittData] [NormedAlgebra (Cp p) A] in
lemma Vanishes.res (hx : Vanishes x) (h : J ≤ I) : Vanishes (res p _ h x) := by
  intro i hi
  rw [phi_res]
  exact hx i (h.1 hi)

omit [Estimates] [WittData] [NormedAlgebra (Cp p) A] in
lemma Vanishes.phi (hx : Vanishes x) (n : ℤ) (h : Region.Fits ((p : ℝ)^n) I J) :
    Vanishes (phi p _ n h x) := by
  intro i hi
  rw [phi_phi]
  exact hx _ (by rw [zpow_add₀ (p_pos p).ne']; exact h.1 _ hi)

lemma peel (hx : Vanishes x) (hp : ¬ I.plus) (dvd : rho p A I ∣ x) :
    mu p A I ∣ x := by
  obtain ⟨y, rfl⟩ := dvd
  rw [mu_eq, mul_comm]
  refine mul_dvd_mul dvd_rfl (associated_xi_xiP.dvd.trans ?_)
  by_cases h : (1 : ℝ) ∈ I
  · have hz := hx 0 (by rwa [zpow_zero])
    rw [phi_zero_apply _ (Region.unit_le h), map_mul, res_rho, map_mul] at hz
    exact (xiP_dvd_iff h _).mpr (((rho_unit.map (theta p A)).mul_right_eq_zero).mp hz)
  exact (isUnit_xiP (Region.full hp) h).dvd

lemma Vanishes.mu_dvd (hx : Vanishes x) (hp : ¬ I.plus) (k : ℕ)
    (h : ∀ s ∈ I, s < (p : ℝ)^k) : mu p A I ∣ x := by
  induction k generalizing I with
  | zero => exact (isUnit_mu hp (by simpa using h)).dvd
  | succ k ih =>
    have hi : ∀ s ∈ shift I p 1, s < (p : ℝ)^k := by
      intro s hs
      have hs' := h (s * (p : ℝ)^(1 : ℤ)) hs
      rw [zpow_one, pow_succ] at hs'
      exact lt_of_mul_lt_mul_right hs' (p_pos p).le
    have hd := ih (hx.phi _ (fits_shift ..)) hp hi
    have hd' := map_dvd (B.phi p _ _ (fits_unshift ..)) hd
    rw [phi_mu, unshift] at hd'
    exact peel hx hp hd'

lemma vanishes_t_dvd_bounded (hx : Vanishes x) (hp : ¬ I.plus)
    {a b : ℝ} (ha : 0 < a) (h : ∀ s ∈ I, a ≤ s ∧ s ≤ b) :
    t p A I ∣ x := by
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one ha (inv_lt_one_p p)
  let n := -(m : ℤ)
  let J := shift I p n
  have hn : (p : ℝ)^n < a := by simpa [n] using hm
  have hp' := zpow_pos (p_pos p) n
  have low : ∀ s ∈ J, (p : ℝ)⁻¹ < s := by
    intro s hs
    have ht := hn.trans_le (h _ hs).1
    exact (inv_lt_one_p p).trans (lt_of_mul_lt_mul_right (by rwa [one_mul]) hp'.le)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (b/(p : ℝ)^n) (one_lt_p p)
  have high : ∀ s ∈ J, s < (p : ℝ)^k := by
    intro s hs
    exact ((le_div_iff₀ hp').mpr (h _ hs).2).trans_lt hk
  have hd := (associated_mu_t low).symm.dvd.trans
    ((hx.phi _ (fits_shift ..)).mu_dvd hp k high)
  have hd' := map_dvd (phi p _ _ (fits_unshift ..)) hd
  rw [unshift, phi_t', Algebra.smul_def] at hd'
  exact dvd_of_mul_left_dvd hd'

lemma vanishes_t_dvd (hx : Vanishes x) (hp : ¬ I.plus) : t p A I ∣ x :=
  dvd_of_dvd_restrict hp strict_t (fun a ha b hb hab => by
    dsimp only
    rw [res_t']
    exact vanishes_t_dvd_bounded (hx.res _) not_false (I.pos ha)
      (b := b) (fun _ hs => hs))

end Vanishes

variable [Theta]

lemma isUnit_t (full : I.Full) (h : ∀ i : ℤ, (p : ℝ)^i ∉ I) :
    IsUnit (t p A I) := by
  have hp : ¬ I.plus := by
    intro hp
    obtain ⟨s, hs⟩ := I.nonempty
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt s (one_lt_p p)
    exact h n (by rw [zpow_natCast]; exact full hp s hs _ hn.le)
  rw [← ofCp_t]
  apply IsUnit.map
  rw [isUnit_iff_dvd_one]
  exact vanishes_t_dvd (fun i hi => (h i hi).elim) hp

lemma associated_xiP_t (full : I.Full)
    (only : ∀ i : ℤ, (p : ℝ)^i ∈ I → i = 0) :
    Associated (xiP p A I) (t p A I) := by
  by_cases h : (1 : ℝ) ∈ I
  · have hp : (p : ℝ) ∉ I := fun hs => one_ne_zero (only 1 (by simpa))
    have hp' : (p : ℝ)⁻¹ ∉ I := fun hs => (by decide : (-1 : ℤ) ≠ 0) (only _ (by simpa))
    exact associated_single (fun plus => hp (full plus 1 h _ (one_lt_p p).le))
      (fun s hs => lt_of_not_ge fun e => hp' (I.ordConnected.out hs h ⟨e, (inv_lt_one_p p).le⟩))
      (fun s hs => lt_of_not_ge fun e => hp (I.ordConnected.out h hs ⟨(one_lt_p p).le, e⟩))
  have hall : ∀ i : ℤ, (p : ℝ)^i ∉ I := by
    intro i hi
    obtain rfl := only i hi
    exact h (by simpa using hi)
  exact (associated_one_iff_isUnit.mpr (isUnit_xiP full h)).trans
    (associated_one_iff_isUnit.mpr (isUnit_t full hall)).symm

end OAI.ArithmeticGeometry.Langlands.FF.Build
