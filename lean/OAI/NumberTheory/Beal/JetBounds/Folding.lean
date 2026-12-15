module

public import OAI.NumberTheory.Beal.JetBounds.Strip
public import OAI.NumberTheory.Beal.Spectral.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets

open Filter MeasureTheory Spectral Profile

variable {p : Nat.Primes} {I D : Band} {m : ℕ} {r : ℝ}

/-- Frequency shift factor. -/
def factor (p : Nat.Primes) (m : ℕ) : ℝ := p.val ^ m

theorem factor_pos (p : Nat.Primes) (m : ℕ) : 0 < factor p m := by
  exact pow_pos (zero_lt_one.trans (prime_gt p)) _

def tile (p : Nat.Primes) (D : Band) (m : ℕ) : Band := D.scale (factor p m) (factor_pos p m)

def base (p : Nat.Primes) (I : Band) : Band := Strip.period p I.lo I.pos

structure Fold (p : Nat.Primes) (I : Band) where
  parts : Finset Band
  sub : ∀ D ∈ parts, D ≤ base p I
  cover : ∀ r ∈ base p I, ∃ D ∈ parts, r ∈ D
  disjoint : (parts : Set Band).PairwiseDisjoint (fun D => (D : Set ℝ))
  shifts : Band → Finset ℕ
  iff_mem : ∀ D ∈ parts, ∀ r ∈ D, ∀ m, factor p m * r ∈ I ↔ m ∈ shifts D

namespace Fold

private theorem small (h : I.hi ≤ p.val * I.lo) : Nonempty (Fold p I) := by
  have le : I ≤ base p I := Band.le_iff.mpr ⟨le_rfl, h⟩
  have iff {r} (hr : r ∈ base p I) (m) : factor p m * r ∈ I ↔ m = 0 ∧ r ∈ I := by
    cases m with
    | zero => simp [factor]
    | succ m =>
      simp
      have low : (p.val : ℝ) ≤ factor p (m+1) :=
        le_self_pow₀ (prime_gt _).le (by simp)
      exact fun he => he.2.not_ge (h.trans (mul_le_mul low hr.1 I.pos.le (factor_pos ..).le))
  rcases h.eq_or_lt with h' | h'
  · have ge : base p I ≤ I := Band.le_iff.mpr ⟨le_rfl, h'.ge⟩
    exact ⟨⟨{I}, by simpa, fun _ hr => ⟨I, by simp, ge hr⟩, by simp, fun _ => {0}, by
      simp only [Finset.mem_singleton, forall_eq]
      intro r hr m
      rw [iff (le hr), and_iff_left hr]⟩⟩
  classical
  let J : Band := ⟨I.hi, _, I.hi_pos, h'⟩
  have sub : J ≤ base p I := Band.le_iff.mpr ⟨I.lt.le, le_rfl⟩
  have dis : Disjoint (I : Set ℝ) (J : Set ℝ) :=
    Set.disjoint_left.mpr fun _ hi hj => hi.2.not_ge hj.1
  have ne : J ≠ I := fun he => I.lt.ne' (congrArg Band.lo he)
  refine ⟨⟨{I, J}, by simp [le, sub], ?_, ?_, (fun D => if D = I then {0} else ∅), ?_⟩⟩
  · intro r hr
    rcases lt_or_ge r I.hi with hl | hl
    · exact ⟨I, by simp, hr.1, hl⟩
    · exact ⟨J, by simp, hl, hr.2⟩
  · simp [Set.pairwiseDisjoint_insert, dis]
  · simp
    exact ⟨fun r hr m => by rw [iff (le hr), and_iff_left hr],
      fun r hr m => by
        simp [iff (sub hr), show r ∉ I from Set.disjoint_right.mp dis hr, ne]⟩

theorem exists_fold (p : Nat.Primes) (I : Band) : Nonempty (Fold p I) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (I.hi / I.lo) (prime_gt p)
  rw [div_lt_iff₀ I.pos] at hn
  induction n generalizing I with
  | zero =>
    rw [pow_zero, one_mul] at hn
    exact (lt_asymm I.lt hn).elim
  | succ n ih =>
    rcases le_or_gt I.hi (p.val * I.lo) with h | h
    · exact small h
    have hp := zero_lt_one.trans (prime_gt p)
    let J : Band := ⟨I.lo, I.hi / p.val, I.pos, (lt_div_iff₀' hp).mpr h⟩
    obtain ⟨F⟩ := ih J ((div_lt_iff₀' hp).mpr (by rwa [pow_succ', mul_assoc] at hn))
    refine ⟨⟨_, F.sub, F.cover, F.disjoint, fun D => insert 0 ((F.shifts D).image Nat.succ), ?_⟩⟩
    intro D hd r hr m
    have he : r ∈ I := (F.sub D hd hr).imp_right (fun he => he.trans h)
    have low m : I.lo ≤ factor p m * r :=
      he.1.trans (le_mul_of_one_le_left (D.mem_pos hr).le (one_le_pow₀ (prime_gt p).le))
    cases m with
    | zero => simp [factor, he]
    | succ m =>
      simp
      rw [← F.iff_mem D hd r hr, Band.mem_iff, and_iff_right (low _), Band.mem_iff,
        and_iff_right (show J.lo ≤ _ from low _)]
      unfold factor
      rw [pow_succ', mul_assoc, ← lt_div_iff₀' hp]

variable (F : Fold p I)

theorem tile_le (hd : D ∈ F.parts) (hm : m ∈ F.shifts D) :
    tile p D m ≤ I := by
  intro r hr
  change r ∈ tile p D m at hr
  rw [tile, Band.mem_scale] at hr
  have := (F.iff_mem D hd _ hr m).mpr hm
  rwa [mul_div_cancel₀ _ (factor_pos ..).ne'] at this

theorem tile_cover (hr : r ∈ I) :
    ∃ D ∈ F.parts, ∃ m ∈ F.shifts D, r ∈ tile p D m := by
  obtain ⟨m, h, h'⟩ := exists_nat_pow_near ((one_le_div I.pos).mpr hr.1) (prime_gt p)
  have hp := factor_pos p m
  have he : r / factor p m ∈ base p I := by
    rw [le_div_iff₀ I.pos] at h
    rw [div_lt_iff₀ I.pos, pow_succ, mul_assoc] at h'
    exact ⟨(le_div_iff₀' hp).mpr h, (div_lt_iff₀' hp).mpr h'⟩
  obtain ⟨D, hd, hx⟩ := F.cover _ he
  refine ⟨D, hd, m, (F.iff_mem D hd _ hx m).mp ?_, (Band.mem_scale ..).mpr hx⟩
  rwa [mul_div_cancel₀ _ hp.ne']

theorem tile_unique {E : Band} {n : ℕ} (hd : D ∈ F.parts) (he : E ∈ F.parts)
    (h : r ∈ tile p D m) (k : r ∈ tile p E n) : D = E ∧ m = n := by
  rw [tile, Band.mem_scale] at h k
  have aux {m n} (x : r / factor p m ∈ base p I) (y : r / factor p n ∈ base p I) :
      n ≤ m := by
    by_contra! hl
    apply (div_lt_iff₀' (factor_pos ..)).mp x.2 |>.not_ge
    refine le_trans ?_ ((le_div_iff₀' (factor_pos ..)).mp y.1)
    change p.val ^ m * ((p.val : ℝ) * I.lo) ≤ p.val ^ n * I.lo
    rw [← mul_assoc, ← pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (prime_gt p).le hl) I.pos.le
  have x := F.sub D hd h
  have y := F.sub E he k
  obtain rfl := (aux y x).antisymm (aux x y)
  exact ⟨by_contra fun hn => Set.disjoint_left.mp (F.disjoint hd he hn) h k, rfl⟩

theorem sum_integral {f : ℝ → ℝ} (h : ∀ D : Band, IntegrableOn f D logHaar) :
    ∑ D ∈ F.parts, ∑ m ∈ F.shifts D, ∫ r in tile p D m, f r ∂logHaar =
      ∫ r in I, f r ∂logHaar := by
  have e : (I : Set ℝ) = ⋃ i ∈ F.parts.sigma F.shifts, (tile p i.1 i.2 : Set ℝ) := by
    ext r
    rw [Set.mem_iUnion₂]
    constructor
    · intro hr
      obtain ⟨D, hd, m, hm, hx⟩ := F.tile_cover hr
      exact ⟨⟨D, m⟩, Finset.mem_sigma.mpr ⟨hd, hm⟩, hx⟩
    · rintro ⟨i, hi, hx⟩
      obtain ⟨hd, hm⟩ := Finset.mem_sigma.mp hi
      exact F.tile_le hd hm hx
  rw [Finset.sum_sigma', e, integral_biUnion_finset _ (fun _ _ => Band.measurableSet _) ?_
      (fun _ _ => h _)]
  rintro ⟨D, m⟩ hi ⟨E, n⟩ hj hn
  refine Set.disjoint_left.mpr fun r x y => hn ?_
  have he : D = E ∧ m = n :=
    F.tile_unique (Finset.mem_sigma.mp hi).1 (Finset.mem_sigma.mp hj).1 x y
  rw [he.1, he.2]

theorem sum_len :
    ∑ D ∈ F.parts, ∑ m ∈ F.shifts D, (tile p D m).len = I.len := by
  simpa only [setIntegral_const, Band.logHaar_real, smul_eq_mul, mul_one] using
    F.sum_integral (f := fun _ => 1) (fun D => integrableOn_const D.logHaar_lt_top.ne)

theorem sum_len' :
    ∑ D ∈ F.parts, (F.shifts D).card * D.len = I.len := by
  simpa [tile] using F.sum_len

theorem sum_width :
    ∑ D ∈ F.parts, ∑ m ∈ F.shifts D, (tile p D m).width = I.width := by
  simpa only [Band.integral_inv] using F.sum_integral Band.integrable_inv

end Fold

def density (f : Flag) (u : ℝ) : ℝ :=
  min f.w (min (2 * f.c / u - f.w) (f.d / u))

theorem density_integrable (f : Flag) (D : Band) : IntegrableOn (density f) D logHaar := by
  have c (x : ℝ) : IntegrableOn (fun _ => x) D logHaar :=
    integrableOn_const D.logHaar_lt_top.ne
  unfold density
  simp only [div_eq_mul_inv]
  exact (c _).inf (((D.integrable_inv.const_mul _).sub (c _)).inf (D.integrable_inv.const_mul _))

theorem Fold.sum_psi (F : Fold p I) (f : Flag) :
    ∑ D ∈ F.parts, ∑ m ∈ F.shifts D, f.psi (tile p D m) = f.psi I :=
  F.sum_integral (density_integrable f)

theorem psi_scale (f : Flag) (D : Band) {q : ℝ} (hq : 0 < q) :
    f.psi (D.scale q hq) = ∫ r in D, density f (q*r) ∂logHaar := by
  change (∫ r in D.scale q hq, density f r ∂logHaar) = _
  conv_lhs => rw [← (logHaar_mul hq).map_eq, (mul_me hq).setIntegral_map]
  rw [show (fun r => q * r) ⁻¹' (D.scale q hq : Set ℝ) = D
    from Set.ext fun _ => D.mul_mem_scale ..]

end OAI.NumberTheory.Beal.Jets
