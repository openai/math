module

public import OAI.NumberTheory.Beal.Calibration.SweepInstantiate
public import OAI.NumberTheory.Beal.SectorTap.SweepDefinitions

public section
noncomputable section
set_option autoImplicit false

open NumberField Real Module Matrix
open scoped BigOperators

namespace OAI.NumberTheory.Beal.Calibration
open Cone ProbeCalculus

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A J : Type}

namespace SweepData

open OAI.NumberTheory.Transcendence.Arith Sweep SectorTap Filter

variable [Fintype A] [DecidableEq A] [Fintype J]
variable {s : SweepData K q A J} {g : Rate}
variable {ι : Type} {u : Ultrafilter ι} [Fact (¬ CountableInterFilter u.toFilter)]
variable (L : Series u) {v : FinPlace K}

private def residual (hs : s.Valid g) :
    Residual s.B s.depth (fun a => 2 * (s.P.leaf a).width) s.len where
  rank := s.rank
  lo := s.lo
  diag := hs.diag
  tri := by
    intro σ a b h
    exact (hs.tri σ a b h).imp_right fun ⟨hr, hd⟩ => ⟨hr, max_le_max_left _ hd⟩
  nonneg := fun σ a => (hs.len σ a).1
  norm_sq := hs.norm_sq

omit [DecidableEq A] [Fintype J] [Fact (¬ CountableInterFilter u.toFilter)] in
private theorem basal_supply (n : Noise K) {f : s.Assign n → 𝓞 K} :
    Read.tapMod s.P.angle.cut s.base 0 f ≤ s.jointBasal n L := by
  refine (Read.tapMod_le_tap (s.context_typed n f)).trans (Read.le_iff.mpr ?_)
  intro W y hy
  rw [jointBasal, World.sees_tap] at hy
  exact World.sees_tap.mpr ⟨hy.1, hy.2.map (fun _ => f)⟩

private theorem resPrime_ne (v : FinPlace K) : NeZero v.resPrime.val :=
  ⟨v.resPrime.property.ne_zero⟩

attribute [local instance] resPrime_ne

private theorem testPrice (hs : s.Valid g) (hp : PrimeOK g v)
    (d R : ℝ) (hd : g.r 10 + 1 ≤ d) (hdr : d ≤ R) (hr : 2 * g.r 510000 ≤ R)
    (hEnt : SweepEntropy K d) :
    s.NoiseBound (tile v) L (d^2) (d * g.r 12000 * R * exp (-d/4)) where
  taps h i a := by
    rw [noisy, World.sees_finset_sup] at h
    obtain ⟨_, ha⟩ := World.sees_finset_sup.mp (h.2 i (Finset.mem_univ _))
    exact ((World.sees_tapMod (s.context_typed _ _)).mp (ha a (Finset.mem_univ _))).2
  bound := by
    let e := d * g.r 12000 * R * exp (-d/4)
    have he : s.entropy (d^2) e =
        ∑ _i : Fin q, (s.P.angle.ω *
          (∑ a, (s.depth a - s.base) * (s.vol a + d^2)) + Fintype.card A * e) := by
      simp [entropy, mul_add, mul_assoc]
    rw [he, map_sum]
    let B (i : Fin q) : s.OnBoth (tile v) L := Finset.univ.sup fun a =>
      Read.tapMod s.P.angle.cut s.base 0 (fun y => s.mix (tile v) i y a)
    refine (Read.bound_finset_sup (S := B) ?_).mono le_rfl
      (Finset.sup_le fun _ _ => Finset.sup_le fun _ _ => basal_supply L _)
    intro i _
    rw [← s.P.angle.mass_mid]
    refine hEnt L (residual hs) (c := s.P.angle.cut) ?_
      hs.base_nonneg hs.base.2 (fun a => ⟨s.base_le_depth a, hs.depth_le a⟩)
      hdr ?_ _ (fun _ => s.context_typed _ _) ?_
    · change s.P.angle.all.hi - s.P.angle.all.lo ≤ 2
      linarith only [s.P.angle.all_hi, s.P.angle.all_lo]
    · intro a
      obtain ⟨ha, hb⟩ := hs.width a
      constructor
      · linarith only [ha, g.r_pos 490000]
      · linarith only [hb, hr]
    · exact fun σ a x => (hs.mix_norm hp σ i x a).trans
        (exp_le_exp.mpr (add_le_add le_rfl hd))

private theorem hundred (g : Rate) : 100 ≤ g.r 1 :=
  (by norm_num : (100 : ℝ) ≤ 10^30).trans g.big.le

private theorem twice (g : Rate) (k : ℤ) : 2 * g.r k ≤ g.r (1 + k) := by
  rw [g.r_add]
  gcongr
  exact (by norm_num : (2 : ℝ) ≤ 100).trans (hundred g)

private theorem slack (g : Rate) : g.r 10 + 1 ≤ g.r 11 := by
  refine le_trans ?_ (twice g 10)
  rw [two_mul, add_le_add_iff_left, ← g.r_zero]
  exact g.r_strictMono.monotone (by decide)

/-- Exponential slack fee is minute. -/
private theorem tiny (g : Rate) : exp (-g.r 11 / 4) ≤ g.r (-3_000_000_000) := by
  rw [← le_log_iff_exp_le (g.r_pos _), g.log_r]
  norm_num
  have h : 12_000_000_000 * log (g.r 1) ≤ g.r 10 * g.r 1 := by
    grw [log_le_self (g.r_pos _).le]
    gcongr
    exact (by norm_num : (12_000_000_000 : ℝ) ≤ 10^30).trans
      (g.big.le.trans (g.r_strictMono.monotone (by decide)))
  rw [← g.r_add, show (10 : ℤ) + 1 = 11 from rfl] at h
  linarith only [h]

private theorem budget (hs : s.Valid g) (hK : (finrank ℚ K : ℝ) ≤ g.r 1) :
    s.error g ((g.r 11)^2)
        (g.r 11 * g.r 12000 * g.r 510001 * exp (-g.r 11 / 4)) ≤
      g.r 7500 := by
  have h : g.r 7000 + g.r 7000 + g.r 7000 + g.r 7000 ≤ g.r 7500 := by
    rw [show ∀ x : ℝ, x + x + x + x = 2 * (2 * x) from fun _ => by ring]
    grw [twice, twice]
    exact g.r_strictMono.monotone (by decide)
  refine le_trans (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) h
  · grw [hK]
    simp only [← g.r_add]
    exact g.r_strictMono.monotone (by decide)
  · grw [show g.r (-9_000_000) ≤ g.r 6000 from g.r_strictMono.monotone (by decide)]
    rw [← two_mul]
    grw [twice]
    rw [g.r_pow, ← g.r_add]
    exact g.r_strictMono.monotone (by decide)
  · rw [hs.angle, hs.top]
    have h8 : 8 ≤ g.r 1 := (by norm_num : (8 : ℝ) ≤ 100).trans (hundred g)
    grw [sub_le_self _ hs.base_nonneg, h8, Nat.cast_le.mpr hs.count]
    simp only [Rate.cast_n, ← g.r_add]
    exact g.r_strictMono.monotone (by decide)
  · rw [s.P.angle.omega_eq, hs.angle, div_div_eq_mul_div]
    grw [tiny, hundred g]
    rw [Rate.r_pow]
    simp only [← g.r_add, ← g.r_sub]
    exact g.r_strictMono.monotone (by decide)

/-- Eventual noise estimate from sweep entropy inequality. -/
theorem noiseEstimate (K : Type) [Field K] [NumberField K]
    (hEnt : ∀ᶠ d in atTop, SweepEntropy K d) :
    ∀ᶠ g in atTop, NoiseEstimate K g := by
  filter_upwards [Rate.big_r (finrank ℚ K),
    (Rate.tendsto_atTop (by decide : (0 : ℤ) < 11)).eventually hEnt] with g hK hent
  intro q A J _ _ _ s hs v hp ι u _ L
  exact ⟨_, _, sq_nonneg _, budget hs hK,
    testPrice L hs hp _ _ (slack g) (g.r_strictMono.monotone (by decide)) (twice g 510000) hent⟩

end SweepData
end OAI.NumberTheory.Beal.Calibration
