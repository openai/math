module

public import OAI.NumberTheory.BSD.C04.B.Complete.Roots
public import OAI.NumberTheory.BSD.AG.Metric.Unary
public import OAI.NumberTheory.RankCircuits.EC.Disk
import OAI.NumberTheory.RankCircuits.EC.DiskMax

/-!
# Gauss norm on disks

Section sup norm restricted to a disk. At good finite primes,
product formula from root multiset.
-/

noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness Filter Topology

namespace OAI.NumberTheory.BSD.AG
variable {E : Geo} {n : ℕ}

public section

def gaussS (w : World) (P : Pt) (r : ℝ) (f : Sects E 1 n) : ℝ :=
  ⨆ Q : {Q // E.rho w (Q - P) ≤ r}, feeS E 1 n w f Q

variable (w : World) (P : Pt) (r : ℝ) (f g : Sects E 1 n)

lemma gaussS_nonneg : 0 ≤ gaussS w P r f :=
  Real.iSup_nonneg fun _ => feeS_nonneg ..

lemma gaussS_smul (a : ℂ) : gaussS w P r (a • f) = w.v a * gaussS w P r f := by
  unfold gaussS
  simp_rw [Submodule.coe_smul_of_tower, feeS_smul]
  rw [Real.mul_iSup_of_nonneg (w.v.nonneg a)]

lemma gaussS_zero : gaussS w P r (0 : Sects E 1 n) = 0 := by
  simpa using (gaussS_smul w P r (0 : Sects E 1 n) 0)

lemma gaussS_neg : gaussS w P r (-f) = gaussS w P r f := by
  rw [← neg_one_smul ℂ f, gaussS_smul]
  simp

variable {w P r f g}

lemma gaussS_le {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ Q, E.rho w (Q - P) ≤ r → feeS E 1 n w f Q ≤ b) :
    gaussS w P r f ≤ b :=
  Real.iSup_le (fun Q => h _ Q.property) hb

lemma feeS_le_gaussS {Q : Pt} (h : E.rho w (Q - P) ≤ r) :
    feeS E 1 n w f Q ≤ gaussS w P r f := by
  unfold gaussS
  refine le_ciSup (f := fun Q => feeS E 1 n w f (Subtype.val Q)) ?_ (⟨Q, h⟩ : {Q // E.rho w (Q - P) ≤ r})
  apply (bddAbove_feeS w f.property).mono
  rintro _ ⟨Q,rfl⟩
  exact ⟨_,rfl⟩

variable (w P r f g)

lemma gaussS_le_supS : gaussS w P r f ≤ supS E n w f :=
  gaussS_le (supS_nonneg ..) fun _ _ => feeS_le_supS w f.property _

lemma gaussS_one : gaussS w P 1 f = supS E n w f :=
  le_antisymm (gaussS_le_supS ..) <| supS_le fun _ => feeS_le_gaussS (E.rho_le_one ..)

variable [Mist.Ultra w.v]

lemma gaussS_sub :
    gaussS w P r (f-g) ≤ max (gaussS w P r f) (gaussS w P r g) :=
  gaussS_le (le_max_of_le_left (gaussS_nonneg ..)) fun Q h =>
    (feeS_ultra E 1 n w f g Q).2.2.trans
      (max_le_max (feeS_le_gaussS h) (feeS_le_gaussS h))

lemma gaussS_add :
    gaussS w P r (f+g) ≤ max (gaussS w P r f) (gaussS w P r g) := by
  rw [← sub_neg_eq_add, ← gaussS_neg w P r g]
  exact gaussS_sub ..

variable {w P r f g}

lemma gaussS_sub_eq (h : gaussS w P r g < gaussS w P r f) :
    gaussS w P r (f-g) = gaussS w P r f := by
  refine le_antisymm ((gaussS_sub ..).trans (max_le le_rfl h.le)) ?_
  have := gaussS_add w P r (f-g) g
  rw [sub_add_cancel] at this
  exact (le_max_iff.mp this).resolve_right h.not_ge

lemma gaussS_center {Q : Pt} (h : E.rho w (P - Q) ≤ r) :
    gaussS w P r f = gaussS w Q r f := by
  have one {P Q : Pt} (h : E.rho w (P - Q) ≤ r) : gaussS w P r f ≤ gaussS w Q r f := by
    refine gaussS_le (gaussS_nonneg ..) fun R hr => feeS_le_gaussS ?_
    rw [← sub_add_sub_cancel R P Q]
    exact (E.rho_ultra ..).trans (max_le hr h)
  exact le_antisymm (one h) (one (by rwa [E.rho_sub_swap]))

lemma gaussS_sum_le {ι : Type*} {s : Finset ι} {a : ι → Sects E 1 n} {b : ℝ}
    (hb : 0 ≤ b) (h : ∀ i ∈ s, gaussS w P r (a i) ≤ b) :
    gaussS w P r (∑ i ∈ s, a i) ≤ b := by
  classical
  induction s using Finset.induction with
  | empty => simpa [gaussS_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact (gaussS_add ..).trans (max_le h.1 (ih h.2))

end

namespace Gauss

variable {p : Nat.Primes} (e : ℂ ≃+* Cp p)
local notation "w" => World.fin e

private lemma tendsto_rho (r : ℝ) (T : Pt) :
    Tendsto (fun x => E.rho w (pr x + T)) (E.rim w r) (𝓝 (max r (E.rho w T))) := by
  rcases lt_or_ge (E.rho w T) r with h|h
  · rw [max_eq_left h.le]
    refine (E.rim_lim w r).congr' ?_
    filter_upwards [E.rim_gt w h] with x hx
    mist only [hx]
  · rw [max_eq_right h]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [E.rim_lt w r] with x hx
    mist only [hx,h]

public def radial (E : Geo) (e : ℂ ≃+* Cp p) (s : Multiset Pt) (P : Pt) (r : ℝ) : ℝ :=
  (s.map fun R => max r (E.rho (World.fin e) (P - R))).prod

private lemma radial_lim (r : ℝ) (P : Pt) (s : Multiset Pt) :
    Tendsto (fun x => (s.map fun R => E.rho w (pr x + P - R)).prod)
      (E.rim w r) (𝓝 (radial E e s P r)) := by
  induction s using Multiset.induction with
  | empty => simp [radial, tendsto_const_nhds]
  | @cons Q s ih =>
    simp only [radial, Multiset.map_cons, Multiset.prod_cons]
    exact Tendsto.mul (by simpa only [add_sub_assoc] using tendsto_rho (E := E) e r (P - Q)) ih

public lemma radial_one (P : Pt) (s : Multiset Pt) : radial E e s P 1 = 1 := by
  simp [radial, max_eq_left (E.rho_le_one ..)]

public lemma radial_nonneg (P : Pt) (r : ℝ) (s : Multiset Pt) :
    0 ≤ radial E e s P r :=
  Multiset.prod_map_nonneg fun _ _ => le_max_of_le_right (E.rho_nonneg ..)

private lemma gauss_of_factor {f : Sects E 1 n} {s : Multiset Pt} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ Q, feeS E 1 n w f Q = c * (s.map fun R => E.rho w (Q - R)).prod)
    (P : Pt) {r : ℝ} (hr : r ∈ Set.Ioc 0 1) :
    gaussS w P r f = c * radial E e s P r := by
  refine le_antisymm ?_ ?_
  · apply gaussS_le (mul_nonneg hc (radial_nonneg ..))
    intro Q h
    rw [hf]
    refine mul_le_mul_of_nonneg_left
      (Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => E.rho_nonneg ..) fun R _ => ?_) hc
    rw [← sub_add_sub_cancel Q P R]
    exact (E.rho_ultra ..).trans (max_le_max h le_rfl)
  · have := E.rim_neBot w hr.1 hr.2
    apply le_of_tendsto ((radial_lim e r P s).const_mul c)
    filter_upwards [E.rim_lt w r] with x hx
    rw [←hf]
    exact feeS_le_gaussS (by simpa using hx.le)

public lemma factor (good : E.Good p) {f : Sects E 1 n} {s : Multiset Pt}
    (hs : UnaryRoots f s) (P : Pt) {r : ℝ} (hr : r ∈ Set.Ioc 0 1) :
    gaussS w P r f = supS E n w f * radial E e s P r := by
  obtain ⟨c, hc, hf⟩ := hs.factor w
  simp_rw [E.delta_good e good] at hf
  rw [gauss_of_factor e hc.le hf P hr, ← gaussS_one w P f,
    gauss_of_factor e hc.le hf P ⟨zero_lt_one, le_rfl⟩, radial_one, mul_one]

@[expose] public def openCount (E : Geo) (e : ℂ ≃+* Cp p) (s : Multiset Pt)
    (P : Pt) (r : ℝ) : ℕ :=
  (s.filter fun Q => E.rho (.fin e) (P - Q) < r).card

@[expose] public def closedCount (E : Geo) (e : ℂ ≃+* Cp p) (s : Multiset Pt)
    (P : Pt) (r : ℝ) : ℕ :=
  (s.filter fun Q => E.rho (.fin e) (P - Q) ≤ r).card

variable {f : Sects E 1 n} {s : Multiset Pt} {P Q : Pt} {a r : ℝ} {k : ℕ}

private lemma radial_cons : radial E e (Q ::ₘ s) P r =
    max r (E.rho w (P-Q)) * radial E e s P r := by simp [radial]

private lemma open_bound (ha : a ∈ Set.Ioc 0 1) :
    a^openCount E e s P r * radial E e s P r ≤ radial E e s P (a*r) := by
  induction s using Multiset.induction with
  | empty => simp [openCount, radial]
  | @cons Q s ih =>
    rw [radial_cons, radial_cons]
    unfold openCount
    rw [Multiset.filter_cons]
    split
    next h =>
      rw [Multiset.singleton_add, Multiset.card_cons, pow_succ', mul_mul_mul_comm]
      apply mul_le_mul _ ih (mul_nonneg (pow_nonneg ha.1.le _) (radial_nonneg ..))
        (le_max_of_le_right (E.rho_nonneg ..))
      rw [max_eq_left h.le]
      exact le_max_left ..
    next h =>
      rw [zero_add, mul_left_comm]
      apply mul_le_mul _ ih (mul_nonneg (pow_nonneg ha.1.le _) (radial_nonneg ..))
        (le_max_of_le_right (E.rho_nonneg ..))
      rw [max_eq_right (le_of_not_gt h)]
      exact le_max_right ..

private lemma closed_bound (hr : 0 ≤ r) (ha : a ∈ Set.Ioc 0 1) :
    radial E e s P (a*r) ≤ a^closedCount E e s P (a*r) * radial E e s P r := by
  induction s using Multiset.induction with
  | empty => simp [closedCount, radial]
  | @cons Q s ih =>
    rw [radial_cons, radial_cons]
    unfold closedCount
    rw [Multiset.filter_cons]
    split
    next h =>
      rw [Multiset.singleton_add, Multiset.card_cons, pow_succ', mul_mul_mul_comm a]
      refine mul_le_mul ?_ ih (radial_nonneg ..)
        (mul_nonneg ha.1.le (le_max_of_le_left hr))
      rw [max_eq_left h]
      exact mul_le_mul_of_nonneg_left (le_max_left ..) ha.1.le
    next h =>
      rw [zero_add, mul_left_comm (a ^ _)]
      exact mul_le_mul (max_le_max (mul_le_of_le_one_left hr ha.2) le_rfl)
        ih (radial_nonneg ..) (le_max_of_le_left hr)

private lemma mulI (ha : a ∈ Set.Ioc 0 1) (hr : r ∈ Set.Ioc 0 1) :
    a*r ∈ Set.Ioc (0:ℝ) 1 :=
  ⟨mul_pos ha.1 hr.1, (mul_le_of_le_one_left hr.1.le ha.2).trans hr.2⟩

variable (good : E.Good p)
include good

private lemma lower (hs : UnaryRoots f s) (P : Pt) (hr : r ∈ Set.Ioc 0 1)
    (ha : a ∈ Set.Ioc 0 1) :
    a^openCount E e s P r * gaussS w P r f ≤ gaussS w P (a*r) f := by
  rw [factor e good hs P hr, factor e good hs P (mulI ha hr), mul_left_comm]
  exact mul_le_mul_of_nonneg_left (open_bound e ha) (supS_nonneg ..)

private lemma upper (hs : UnaryRoots f s) (hr : r ∈ Set.Ioc 0 1)
    (ha : a ∈ Set.Ioc 0 1) (hk : k ≤ closedCount E e s P (a*r)) :
    gaussS w P (a*r) f ≤ a^k * gaussS w P r f := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one ha.1.le ha.2 hk) (gaussS_nonneg ..))
  rw [factor e good hs P hr, factor e good hs P (mulI ha hr), mul_left_comm (a ^ _)]
  exact mul_le_mul_of_nonneg_left (closed_bound e hr.1.le ha) (supS_nonneg ..)

public lemma lower_n (f : Sects E 1 n) (P : Pt) (hr : r ∈ Set.Ioc 0 1) :
    r^n * supS E n w f ≤ gaussS w P r f := by
  rcases eq_or_ne f 0 with rfl|h
  · simp [gaussS_zero]
  obtain ⟨s,hs⟩ := exists_unaryRoots h
  have hc : openCount E e s P 1 ≤ n :=
    (Multiset.card_le_card (Multiset.filter_le ..)).trans hs.card.le
  have h := lower e good hs P ⟨zero_lt_one, le_rfl⟩ hr
  rw [mul_one, gaussS_one] at h
  exact le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hr.1.le hr.2 hc) (supS_nonneg ..)) h

public lemma upper_closed (hs : UnaryRoots f s) (hr : r ∈ Set.Ioc 0 1)
    (hk : k ≤ closedCount E e s P r) :
    gaussS w P r f ≤ r^k * supS E n w f := by
  simpa only [mul_one, gaussS_one] using
    upper e good hs ⟨zero_lt_one, le_rfl⟩ hr
      (show k ≤ closedCount E e s P (r*1) by simpa)

public lemma upper_order_ratio (hr : r ∈ Set.Ioc 0 1) (ha : a ∈ Set.Ioc 0 1)
    (h : (k : ℕ∞) ≤ unaryOrder E n P f) :
    gaussS w P (a*r) f ≤ a^k * gaussS w P r f := by
  rcases eq_or_ne f 0 with rfl|hf
  · simp [gaussS_zero]
  obtain ⟨s,hs⟩ := exists_unaryRoots hf
  apply upper e good hs hr ha
  classical
  rw [hs.order] at h
  refine (show k ≤ s.count P by exact_mod_cast h).trans ?_
  have hp : 0 ≤ a*r := (mulI ha hr).1.le
  unfold closedCount
  refine le_trans ?_ (Multiset.count_le_card P _)
  simp [hp]

public lemma upper_order (hr : r ∈ Set.Ioc 0 1)
    (h : (k : ℕ∞) ≤ unaryOrder E n P f) :
    gaussS w P r f ≤ r^k * supS E n w f := by
  simpa only [mul_one, gaussS_one] using
    upper_order_ratio e good ⟨zero_lt_one, le_rfl⟩ hr h

/-- If a perturbation smaller than the disk norm raises the order to at
least `k`, then at least `k` roots are strictly inside the disk. -/
public lemma count_perturb (hs : UnaryRoots f s) (hr : r ∈ Set.Ioc 0 1)
    {g : Sects E 1 n} (h : supS E n w g < gaussS w P r f)
    (hk : (k : ℕ∞) ≤ unaryOrder E n P (f - g : Sects E 1 n)) :
    k ≤ openCount E e s P r := by
  let m := openCount E e s P r
  have hlim : Tendsto (fun a : ℝ => a^m * gaussS w P r f)
      (𝓝[<] 1) (𝓝 (gaussS w P r f)) := by
    have hi : Tendsto (fun a : ℝ => a) (𝓝[<] 1) (𝓝 1) :=
      tendsto_id.mono_right nhdsWithin_le_nhds
    simpa using (hi.pow m).mul_const (gaussS w P r f)
  obtain ⟨a, ha, ha', h'⟩ : ∃ a : ℝ, 0 < a ∧ a < 1 ∧
      supS E n w g < a^m * gaussS w P r f := by
    apply Filter.Eventually.exists (f := 𝓝[<] (1 : ℝ))
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one, hlim.eventually (lt_mem_nhds h)]
      with a ha ha' using ⟨ha.1, ha.2, ha'⟩
  have l := lower e good hs P hr ⟨ha,ha'.le⟩
  have u := upper_order_ratio e good hr ⟨ha,ha'.le⟩ hk
  rw [gaussS_sub_eq ((gaussS_le_supS ..).trans_lt (h'.trans_le l)),
    gaussS_sub_eq ((gaussS_le_supS ..).trans_lt h)] at u
  by_contra! bad
  exact (l.trans u).not_gt (mul_lt_mul_of_pos_right
    (pow_lt_pow_right_of_lt_one₀ ha ha' bad) ((supS_nonneg ..).trans_lt h))

omit good in
private lemma sum_open_le_closed {ι : Type*} [Fintype ι] (Q : ι → Pt)
    (near : ∀ i, E.rho w (P - Q i) ≤ r)
    (sep : Pairwise fun i j => r ≤ E.rho w (Q i - Q j)) :
    ∑ i, openCount E e s (Q i) r ≤ closedCount E e s P r := by
  unfold openCount closedCount
  induction s using Multiset.induction with
  | empty => simp
  | @cons T s ih =>
    simp only [Multiset.filter_cons, Multiset.card_add, Finset.sum_add_distrib]
    refine add_le_add ?_ ih
    by_cases h : ∃ i, E.rho w (Q i - T) < r
    · obtain ⟨i, hi⟩ := h
      have hT : E.rho w (P - T) ≤ r := by
        rw [← sub_add_sub_cancel P (Q i) T]
        exact (E.rho_ultra ..).trans (max_le (near i) hi.le)
      rw [Finset.sum_eq_single i, ite_eq_left hi, ite_eq_left hT]
      · intro j _ hji
        have hj : ¬ E.rho w (Q j - T) < r := by
          intro hj
          refine (sep hji).not_gt ?_
          rw [← sub_add_sub_cancel (Q j) T (Q i)]
          exact (E.rho_ultra ..).trans_lt (max_lt hj (by rwa [E.rho_sub_swap]))
        simp [hj]
      · simp
    · have : ∀ i, ¬ E.rho w (Q i - T) < r := fun i hi => h ⟨i,hi⟩
      simp [this]

/-- Interpolation principle. -/
public lemma perturb_bound {ι : Type*} [Fintype ι] (Q : ι → Pt)
    (hr : r ∈ Set.Ioc 0 1)
    (near : ∀ i, E.rho w (P - Q i) ≤ r)
    (sep : Pairwise fun i j => r ≤ E.rho w (Q i - Q j)) (d : ι → ℕ)
    (h : ∀ i, ∃ g : Sects E 1 n, supS E n w g < gaussS w P r f ∧
      (d i : ℕ∞) ≤ unaryOrder E n (Q i) (f - g : Sects E 1 n)) :
    gaussS w P r f ≤ r^(∑ i, d i) * supS E n w f := by
  rcases eq_or_ne f 0 with rfl|hf
  · simp [gaussS_zero]
  obtain ⟨s,hs⟩ := exists_unaryRoots hf
  apply upper_closed e good hs hr
  refine le_trans (Finset.sum_le_sum ?_) (sum_open_le_closed e Q near sep)
  intro i _
  obtain ⟨g,hg,hk⟩ := h i
  rw [gaussS_center (near i)] at hg
  exact count_perturb e good hs hr hg hk

omit good in
private lemma pair_far (P y : Pt) :
    ∃ x, E.rho w (P - x) = 1 ∧ E.rho w (P - (y-x)) = 1 := by
  obtain ⟨m,rfl⟩ : ∃ m, m + m = y := ⟨DivisibleBy.div y (2:ℕ), by
    simpa only [two_smul] using DivisibleBy.div_cancel y (show (2:ℕ) ≠ 0 by decide)⟩
  rcases (E.rho_le_one w (P-m)).eq_or_lt with h|h
  · exact ⟨m, h, by simpa⟩
  obtain ⟨z,nz,hz⟩ := E.T.x_surj 0
  have hz' := (E.rho_eq_one w z).mpr ⟨nz, by simp [hz]⟩
  refine ⟨m + z, ?_, ?_⟩
  · rw [show P - (m+z) = P - m - z by abel]
    mist only [h,hz']
  · rw [show P - (m + m - (m+z)) = P - m + z by abel]
    mist only [h,hz']

open scoped Classical

/-- A section of exact order, with prescribed distant roots;
Gauss norm exactly `r^k` times global norm. -/
public lemma witness (P : Pt) (k : ℕ) (s : Multiset Pt)
    (h : k + s.card + 2 ≤ n) (far : ∀ Q ∈ s, E.rho w (P - Q) = 1) :
    ∃ f : Sects E 1 n, f ≠ 0 ∧ unaryOrder E n P f = k ∧
      (∀ Q, (s.count Q : ℕ∞) ≤ unaryOrder E n Q f) ∧
      ∀ r ∈ Set.Ioc (0 : ℝ) 1, gaussS w P r f = r^k * supS E n w f := by
  obtain ⟨f, t, hf, ht⟩ := pad_unaryRoots E
    (show (Multiset.replicate k P + s).card + 2 ≤ n by simpa)
    (pair_far (E := E) e P)
  have hd : ∀ Q ∈ s+t, E.rho w (P - Q) = 1 := fun Q hQ =>
    (Multiset.mem_add.mp hQ).elim (far Q) (ht Q)
  rw [add_assoc] at hf
  refine ⟨f, hf.ne, ?_, fun Q => ?_, fun r hr => ?_⟩
  · have hz : (s+t).count P = 0 := Multiset.count_eq_zero.mpr fun h => by simpa using hd P h
    rw [hf.order, Multiset.count_add, hz]
    simp
  · rw [hf.order, Multiset.count_add, Multiset.count_add]
    exact_mod_cast (show s.count Q ≤ (Multiset.replicate k P).count Q +
      (s.count Q + t.count Q) by omega)
  · have hm : ((s+t).map fun Q => max r (E.rho w (P-Q))).prod = 1 := by
      apply Multiset.prod_eq_one
      intro x hx
      obtain ⟨Q,hQ,rfl⟩ := Multiset.mem_map.mp hx
      rw [hd Q hQ, max_eq_right hr.2]
    rw [factor e good hf P hr, radial, Multiset.map_add, Multiset.prod_add, hm, mul_one]
    simp [max_eq_left hr.1.le, mul_comm]

end Gauss
end OAI.NumberTheory.BSD.AG
