module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Shoal.Lantern

/-!
# Integral gluing and the order test
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Shoal
open Polynomial

variable {p : Nat.Primes} {m n : ℕ} {J K : Ideal (RingOf p)} {θ f : RingOf p}

def Saturated (J : Ideal (RingOf p)) : Prop := ∀ f : RingOf p, p.val * f ∈ J → f ∈ J

structure Match (n : ℕ) (J : Ideal (RingOf p)) (θ : RingOf p) : Prop where
  pp : PP p n
  t : T p n ∈ J
  prim (d : ℕ) (hd : d ∣ n) : ad J (fac p d) = both (fac p d) θ

theorem Saturated.pow_step (h : Saturated J) (k : ℕ) (hg : p.val ^ k * f ∈ J) : f ∈ J := by
  induction k with
  | zero => simpa using hg
  | succ k ih => rw [pow_succ', mul_assoc] at hg; exact ih (h _ hg)

theorem Match.lower (h : Match n J θ) (hd : m ∣ n) : Match m (ad J (T p m)) θ := by
  have hm := h.pp.of_dvd hd
  refine ⟨hm, ad_in, fun d d' => ?_⟩
  rw [ad_ad ((fac_dvd (hm.of_dvd d')).trans (T_dvd d')), h.prim d (d'.trans hd)]

theorem ad_both {x y z : RingOf p} (h : z ∣ x) : ad (both x y) z = both z y := by
  refine le_antisymm (ad_le.mpr ⟨both_le.mpr ⟨Ideal.mem_of_dvd _ h both_fst, both_snd⟩, both_fst⟩)
    (both_le.mpr ⟨ad_in, le_ad both_snd⟩)

theorem match_self (hn : PP p n) : Match n (both (T p n) θ) θ :=
  ⟨hn, both_fst, fun _ hd => ad_both ((fac_dvd (hn.of_dvd hd)).trans (T_dvd hd))⟩

theorem T_prod (h : PP p n) : ∏ d ∈ n.divisors, fac p d = T p n :=
  prod_cyclotomic_eq_X_pow_sub_one h.pos _

theorem facs_dvd {s : Finset ℕ} (h : ∀ d ∈ s, PP p d ∧ fac p d ∣ f) :
    ∏ d ∈ s, fac p d ∣ f := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    simp only [Finset.forall_mem_insert] at h
    obtain ⟨⟨pi, a, rfl⟩, h⟩ := h
    refine mul_dvd_mul_left _ (ih fun d hd => ?_)
    obtain ⟨pd, d'⟩ := h d hd
    refine ⟨pd, ((fac_prime pd).dvd_or_dvd d').resolve_left (fun hdi => ?_)⟩
    exact hi (fac_distinct pd pi hdi ▸ hd)

theorem Match.fac_iff (h : Match n J θ) (hd : m ∣ n) : J ≤ line (fac p m) ↔ fac p m ∣ θ := by
  have : fac p m ∈ line (fac p m) := line_le.mp le_rfl
  have e : ad J (fac p m) ≤ line (fac p m) ↔ J ≤ line (fac p m) :=
    ad_le.trans (and_iff_left this)
  rw [← e, h.prim m hd, both_le, and_iff_right this, mem_line]

theorem Match.line_iff (h : Match n J θ) (hd : m ∣ n) :
    J ≤ line (T p m) ↔ T p m ∣ θ := by
  have hm := h.pp.of_dvd hd
  constructor
  · intro le
    rw [← T_prod hm]
    apply facs_dvd
    intro d hd'
    have d' := (Nat.mem_divisors.mp hd').1
    have pd := hm.of_dvd d'
    exact ⟨pd, (h.fac_iff (d'.trans hd)).mp (le.trans
      (line_le.mpr (mem_line.mpr ((fac_dvd pd).trans (T_dvd d')))))⟩
  · intro le f hf
    rw [mem_line, ← T_prod hm]
    apply facs_dvd
    intro d hd'
    have d' := (Nat.mem_divisors.mp hd').1
    have pd := hm.of_dvd d'
    exact ⟨pd, mem_line.mp ((h.fac_iff (d'.trans hd)).mpr
      ((fac_dvd pd).trans ((T_dvd d').trans le)) hf)⟩

theorem saturated_T (h : PP p n) : Saturated (line (T p n)) := by
  intro f hf
  rw [mem_line, ← T_prod h]
  apply facs_dvd
  intro d hd'
  have d' := (Nat.mem_divisors.mp hd').1
  have pd := h.of_dvd d'
  exact ⟨pd, ((fac_prime pd).dvd_or_dvd
    ((fac_dvd pd).trans ((T_dvd d').trans (mem_line.mp hf)))).resolve_left (not_fac_p pd)⟩

private theorem strip (h : Match n J θ) (hs : Saturated J) {s : Finset ℕ}
    (hh : ∀ d ∈ s, d ∣ n ∧ ¬fac p d ∣ θ)
    (hf : (∏ d ∈ s, fac p d) * f ∈ J) : f ∈ J := by
  induction s using Finset.induction_on with
  | empty => simpa using hf
  | @insert d s hd ih =>
    rw [Finset.prod_insert hd, mul_assoc] at hf
    simp only [Finset.forall_mem_insert] at hh
    obtain ⟨⟨d', hn⟩, hh⟩ := hh
    obtain ⟨k, c⟩ := cuts (h.pp.of_dvd d') hn
    have hp : (p.val : RingOf p) ^ k ∈ ad J (fac p d) := by
      have pd := h.pp.of_dvd d'
      rw [h.prim d d', c.both_eq pd]
      exact p_pow_mem_rod pd _
    apply ih hh
    apply hs.pow_step k
    obtain ⟨w, hw, b, e⟩ := mem_ad.mp hp
    rw [← e, add_mul, mul_comm _ b, mul_assoc]
    exact J.add_mem (Ideal.mul_mem_right _ _ hw) (Ideal.mul_mem_left _ _ hf)

/-- If confined to multiples of `f`, attaining full size at a single
component already detects generation. -/
theorem Match.attains (h : Match n J θ) (hf : J ≤ line f)
    (d : m ∣ n) (nz : ¬ fac p m ∣ f)
    {z : PadicAlgCl p} (hz : IsPrimitiveRoot z m) :
    J = line f ↔ size m z θ = size m z f := by
  have hm := h.pp.of_dvd d
  constructor
  · intro e
    have hi : both (fac p m) θ = both (fac p m) f := by
      rw [← h.prim m d, e]
      exact sup_comm _ _
    rw [← inv_inj, ← index_size hm hz, ← index_size hm hz, hi]
  · intro e
    have hθ : θ ∈ ad J (fac p m) := by rw [h.prim m d]; exact both_snd
    obtain ⟨w, hw, b, ew⟩ := mem_ad.mp hθ
    obtain ⟨u, rfl⟩ := mem_line.mp (hf hw)
    rw [← ew, add_comm, size_drop hm hz, size_mul] at e
    have hn : size m z f ≠ 0 := mt (size_zero hm hz).mp nz
    have hu : res p u ≠ 0 := (size_one hm hz).mp
      (mul_left_cancel₀ hn (e.trans (mul_one _).symm))
    exact le_antisymm hf (line_le.mpr (cancel h.pp h.t hu (by rwa [mul_comm])))

theorem Match.saturated (h : Match n J θ) (hs : Saturated J) : J = both (T p n) θ := by
  classical
  -- All components vanish: both are the line of T itself.
  have hs' := match_self (θ := θ) h.pp
  by_cases dz : T p n ∣ θ
  · exact le_antisymm (le_trans ((h.line_iff dvd_rfl).mpr dz) (line_le.mpr both_fst))
      (((hs'.line_iff dvd_rfl).mpr dz).trans (line_le.mpr h.t))
  -- Take the product of the factors at which they vanish.
  let s := n.divisors.filter (fun d => fac p d ∣ θ)
  let F := ∏ d ∈ s, fac p d
  let t := n.divisors.filter (fun d => ¬fac p d ∣ θ)
  have e : (∏ d ∈ t, fac p d) * F = T p n :=
    (Finset.prod_filter_not_mul_prod_filter _ _ _).trans (T_prod h.pp)
  have low {K} (g : Match n K θ) : K ≤ line F := by
    intro f hf
    rw [mem_line]
    apply facs_dvd
    intro d hd
    obtain ⟨hd, dz⟩ := Finset.mem_filter.mp hd
    have d' := (Nat.mem_divisors.mp hd).1
    exact ⟨g.pp.of_dvd d', mem_line.mp ((g.fac_iff d').mpr dz hf)⟩
  -- Saturation ensures J is exactly cut out by these factors.
  have hj : J = line F := by
    refine le_antisymm (low h) (line_le.mpr ?_)
    apply strip (s := t) h hs _ (by rw [e]; exact h.t)
    intro d hd
    obtain ⟨hd, dz⟩ := Finset.mem_filter.mp hd
    exact ⟨(Nat.mem_divisors.mp hd).1, dz⟩
  -- Then transfer generation at one component.
  have : ∃ d ∈ n.divisors, ¬fac p d ∣ θ := by
    by_contra! ha
    apply dz
    rw [← T_prod h.pp]
    exact facs_dvd (fun d hd => ⟨h.pp.of_dvd (Nat.mem_divisors.mp hd).1, ha d hd⟩)
  obtain ⟨d, hd, nd⟩ := this
  have d' := (Nat.mem_divisors.mp hd).1
  have nz : ¬fac p d ∣ F := fun w => nd (w.trans (mem_line.mp (low hs' both_snd)))
  obtain ⟨z, hz⟩ := (h.pp.of_dvd d').root
  exact hj.trans ((hs'.attains (low hs') d' nz hz).mpr ((h.attains (low h) d' nz hz).mp hj)).symm

theorem fac_reduce (h : PP p m) : T p m ∣ fac p (m * p.val) - p.val := by
  have : (p.val : RingOf p) = ∑ _i ∈ Finset.range p.val, (1 : RingOf p) := by simp
  rw [fac_mul h, this, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum (fun _ _ => sub_one_dvd_pow_sub_one _ _)

private theorem splice_aux (h : PP p m) (hn : n = m * p.val)
    (ht : T p n ∈ K)
    (hs : Saturated (ad K (T p m)))
    (tle : J ≤ ad K (T p m))
    (ple : J ≤ ad K (fac p n)) : J ≤ K := by
  intro f hf
  obtain ⟨g, hg, b, rfl⟩ := mem_ad.mp (ple hf)
  let L := ad K (T p m)
  have w : fac p n * b ∈ L := by
    simpa using L.sub_mem (tle hf) (le_ad hg)
  have hb : b ∈ L := by
    apply hs
    have : fac p n - p.val ∈ L :=
      Ideal.mem_of_dvd _ (hn.symm ▸ fac_reduce h) ad_in
    simpa [sub_mul] using L.sub_mem w (Ideal.mul_mem_right b _ this)
  obtain ⟨k, hk, c, rfl⟩ := mem_ad.mp hb
  have t : T p n = fac p n * T p m := by rw [hn, T_mul h]
  rw [mul_add, ← mul_assoc, ← t]
  exact K.add_mem hg (K.add_mem (Ideal.mul_mem_left _ _ hk) (Ideal.mul_mem_right _ _ ht))

theorem Match.splice (h : Match n J θ) (hn : n = m * p.val)
    (hs : Saturated (ad J (T p m))) :
    J = both (T p n) θ := by
  have d : m ∣ n := ⟨_, hn⟩
  have hm := h.pp.of_dvd d
  have h' := match_self (θ := θ) h.pp
  have eq : ad (both (T p n) θ) (T p m) = ad J (T p m) := by
    rw [(h.lower d).saturated hs, ad_both (T_dvd d)]
  have eq' : ad (both (T p n) θ) (fac p n) = ad J (fac p n) := by
    rw [h'.prim n dvd_rfl, h.prim n dvd_rfl]
  apply le_antisymm
  · apply splice_aux hm hn h'.t
    · rwa [eq]
    · rw [eq]; exact le_ad
    · rw [eq']; exact le_ad
  · apply splice_aux hm hn h.t hs
    · rw [← eq]; exact le_ad
    · rw [← eq']; exact le_ad

theorem Match.test (h : Match n J θ) (low : J ≤ line (T p m)) {d : ℕ}
    (hd : d ∣ n) (hm : m ∣ d) (lt : m < d)
    {z : PadicAlgCl p} (hz : IsPrimitiveRoot z d) :
    J = line (T p m) ↔ size d z θ = (p.val : ℝ)⁻¹ ^ m := by
  have pd := h.pp.of_dvd hd
  have nz : ¬fac p d ∣ T p m := by
    rw [← size_zero pd hz, size_T pd hz hm lt]
    have := p.2.pos
    positivity
  rw [h.attains low hd nz hz, size_T pd hz hm lt]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Shoal
