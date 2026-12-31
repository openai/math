module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid.More
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobFourierGauge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTest
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierRoll
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobFourierCompactDecay
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.SobFourierRegT
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra

-- end internal

/-!
# Local Euclidean Gabor analysis and powers

We also analyze fields on the inner cube without periodizing the field globally.
On power-capped fields supported in the cube, a truncation to finitely many
tiles reconstructs up to negligible error.

* `bump_sym` and `euAtom_band`: derivative bounds.
* `card_cell_mag` and `card_through_bd`: power estimates for cardinalities.
* `euCoeff_bd` and `euCoeff_far`: power estimates for coefficients.
* `through_null`: reconstruction with negligible remainder.

Mechanism: coefficients are Fourier samples after multiplication by the bump window
(`clip`); use transform decay. For reconstruction, periodize each clip (`roll`),
truncate its Fourier series (the tail is negligible by rapid coefficient bounds),
synthesize and sum. Exact support matters: a window box fits one period, so aliases
disappear upon restricting back.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid

set_option autoImplicit false

open MeasureTheory
open scoped Accelerate FastAdditive
open scoped ContDiff

open Torus
open scoped Real ComplexConjugate

section

variable {d : ℕ} (g : Grid d)

-- begin internal

private def clip (c : g.Cell) (f : X d → ℂ) (x : X d) := f x * g.bump c x

private lemma clip_supp (c : g.Cell) (f : X d → ℂ) :
    tsupport (g.clip c f) ⊆ g.box (g.center c) 1 :=
  (closure_mono (show Function.support (g.clip c f) ⊆ Function.support (g.bump c)
    from fun x h hx => h (by simp [clip, hx]))).trans (g.bump_tsupp c)

private lemma clip_compact (c : g.Cell) (f : X d → ℂ) : HasCompactSupport (g.clip c f) :=
  (g.isCompact_box ..).of_isClosed_subset (isClosed_tsupport _) (g.clip_supp c f)

private lemma continuous_clip (c : g.Cell) {f : X d → ℂ} (hf : Continuous f) :
    Continuous (g.clip c f) :=
  hf.mul (Complex.continuous_ofReal.comp (g.bump_smooth c).continuous)

private lemma coeff_ft (f : X d → ℂ) (t : g.Idx) :
    g.euCoeff t f = cvol d • ft (g.clip t.1 f) (lat t.2) := by
  simp [euCoeff, euAtom, clip, ft, conj_wave, mul_assoc, mul_comm]

private lemma coeff_roll {f : X d → ℂ} (hf : Continuous f) (t : g.Idx) :
    g.euCoeff t f = fc (roll (g.clip t.1 f)) t.2 := by
  rw [fc_roll, coeff_ft]
  exact (g.continuous_clip _ hf).integrable_of_hasCompactSupport
    (g.clip_compact ..)

private lemma roll_at {E : Type} [NormedAddCommGroup E] {f : X d → E}
    {c x : X d} (hf : Function.support f ⊆ g.box c 1) (hx : x ∈ g.box c 1) :
    roll f x = f x := by
  rw [roll, tsum_eq_single 0]
  · simp
  · intro k hk
    by_contra h
    exact hk (g.box_one_no_alias _ hx (hf h))

private lemma roll_clip_mul (c : g.Cell) (f : X d → ℂ) (x : X d) :
    roll (g.clip c f) x * g.bump c x = ((g.bump c x) ^ 2) • f x := by
  by_cases h : g.bump c x = 0
  · simp [h]
  · rw [g.roll_at ((subset_tsupport _).trans (g.clip_supp c f))
      (g.bump_tsupp c (subset_tsupport _ h)), clip, Complex.real_smul, Complex.ofReal_pow]
    ring

-- end internal

end

open scoped Dominance

variable {d : ℕ} (g : ℋ (Grid d)) (G : Gauge) {K : Scale} {m : ℝ}

theorem bump_sym (c : ℋ g.Cell) (x : ℋ (X d)) :
    G.Sym ⊤ (g.bump c) x g.res 1 := /-impl-/ by
  refine ⟨.of_ev (.all (g.bump_smooth _).contDiffAt), fun w _ _ => ?_⟩
  obtain ⟨C, hC, h⟩ := bump_pds_le w
  apply Gauge.Dom.of_const (C := C)
  apply Ev.all
  intro
  rw [one_mul]
  exact (h ..).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hC.le)

theorem bump_band (hg : ∀ i : Fin d, K.Bd m (g.res i)) (c : ℋ g.Cell) :
    (View.all K (X d)).Band 0 m 0 (g.bump c) := /-impl-/ by
  refine View.Band.of_sym fun y _ => ?_
  apply Gauge.Sym.mono ((bump_sym g K.g c y).cost (c' := fun _ => K.val ^ m) (fun i => (hg i).dom))
  change K.g.Dom (1 : ℋ ℝ) (1 * K.val ^ (0 : ℝ))
  dominance

theorem euAtom_band (hg : ∀ i : Fin d, K.Bd m (g.res i)) (t : ℋ g.Idx)
    (ht : K.Bd m (lat t.2)) : (View.all K (X d)).Band 0 m 0 (g.euAtom t) := /-impl-/ by
  refine View.Band.of_sym fun y _ => ?_
  have ht' (i) : K.g.Dom (lat t.2 i) (K.val ^ m) :=
    Gauge.Dom.mono_left ht.dom (Ev.all (norm_le_pi_norm _ _))
  apply Gauge.Sym.mono (((K.g.sym_wave (lat t.2) y).cost (c' := fun _ => K.val ^ m) ht').mul
    (((bump_sym g K.g t.1 y).cost (c' := fun _ => K.val ^ m) (fun i => (hg i).dom)).clm
      Complex.ofRealCLM))
  change K.g.Dom (1 * 1 : ℋ ℝ) (1 * K.val ^ (0 : ℝ))
  dominance

theorem of_mag {r : ℋ (X d)} (i : Fin d) (hm : 0 ≤ m)
    (hp : Ev (0 ≤ r i)) (hr : K.Mag m (r i)) : K.Mag m ((of r).res i) := /-impl-/ by
  have hl : Ev (r i ≤ (of r).res i) := .all (of_N_ge ..)
  have hu : Ev ((of r).res i ≤ max 4 (r i + 1)) := .all (of_N_le ..)
  dominance only [hl, hu, hp, hr, hm]

-- begin internal

private lemma price [Cur] :
    K.val ^ ((d : ℝ) * m) = (K.val ^ m) ^ d := by
  rw [mul_comm, Real.rpow_mul_natCast K.pos.le]

private lemma card_bd (hg : ∀ i, K.Bd m (g.res i)) :
    K.Bd (d * m) (Nat.cast (Fintype.card g.Cell) : ℋ ℝ) := by
  rw [Scale.bd_iff_dom]
  simpa +unfoldPartialApp [card_cell, res, price, Finset.prod_map_toList] using
    Gauge.Dom.list_prod Finset.univ.toList (fun i _ => (hg i).dom)

-- end internal

theorem card_cell_mag (hg : ∀ i, K.Mag m (g.res i)) :
    K.Mag (d * m) (Nat.cast (Fintype.card g.Cell) : ℋ ℝ) := /-impl-/ by
  refine ⟨card_bd g (fun i => (hg i).bd), ?_⟩
  rw [Scale.lo_iff_dom]
  simpa +unfoldPartialApp [card_cell, res, price, Finset.prod_map_toList] using
    Gauge.Dom.list_prod Finset.univ.toList (fun i _ => (hg i).lo.dom)

theorem card_through_bd {R : ℋ ℝ} {r : ℝ} (hg : ∀ i, K.Bd m (g.res i))
    (hr : 0 ≤ r) (hR : K.Bd r R) :
    K.Bd (d * (m + r)) (Nat.cast (g.through R).card : ℋ ℝ) := /-impl-/ by
  have hu : Ev ((Nat.cast (g.through R).card : ℝ) ≤
      Fintype.card g.Cell * (1 + 2 * |R|) ^ d) := by
    apply Ev.all
    intro
    refine le_trans ?_ (g.card_through (abs_nonneg R))
    refine Nat.cast_le.mpr (Finset.card_le_card ?_)
    intro t ht
    rw [mem_through] at ht ⊢
    exact ht.trans (le_abs_self _)
  have hb : K.Bd r (1 + 2 * |R|) := by dominance only [hr, hR]
  rw [mul_add, mul_comm _ r]
  refine ((card_bd g hg).mul (hb.pow d)).mono_left (hu.mono fun h => ?_)
  rwa [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]

variable {f : ℋ (X d → ℂ)} {x b : ℝ}

-- begin internal

private lemma ev_cont {n : ℕ∞} {u : ℋ (X d → ℂ)} (h : ∀ y : ℋ (X d), UCAt n u y) :
    Ev (Continuous u) :=
  (Ev.forall_iff.mpr fun y => (h y).continuous).mono continuous_iff_continuousAt.mpr

private lemma decay (t : ℋ g.Idx) {n : ℕ}
    (hf : (View.all K (X d)).Low n b (g.clip t.1 f)) :
    K.g.Dom (‖g.euCoeff t f‖ * (1 + len (lat t.2)) ^ n)
      (K.val ^ b / Fintype.card g.Cell) := by
  have h := Gauge.dom_ft_compact (View.low_all.mp hf)
    (s := g.box (g.center t.1) 1) (by evt []; exact g.isCompact_box ..)
    (by evt []; exact (subset_tsupport _).trans (g.clip_supp ..)) (lat t.2)
  simp only [volume_real_box _ _ zero_le_one] at h
  simp only [coeff_ft]
  have hl : K.g.Dom (1 + len (lat t.2)) (br (lat t.2)) := by
    dominance only [show Ev (1 ≤ br (lat t.2)) from .all (one_le_br _),
      show Ev (0 ≤ len (lat t.2)) from .all (len_nonneg _),
      show Ev (len (lat t.2) ≤ br (lat t.2)) from .all (len_le_br _)]
  dominance only [hl.pow n, h]

-- end internal

/-- Polynomial weight coefficient estimate, including the volume factor. -/
theorem euCoeff_bd {n : ℕ} (hf : (View.all K (X d)).Low n b f)
    (hg : ∀ i, K.Bd m (g.res i)) (hm : 0 ≤ m) (t : ℋ g.Idx) :
    K.g.Dom (‖g.euCoeff t f‖ * (1 + len (lat t.2)) ^ n)
      (K.val ^ (b + n * m) / Fintype.card g.Cell) := /-impl-/ by
  apply decay
  simpa only [zero_add, Nat.sub_zero, max_eq_left hm] using!
    ((bump_band g hg t.1).complex n).mul_left hf

/-- For a capped field and no higher grid resolution, coefficients above the
cap are negligible even with polynomial frequency weights. -/
theorem euCoeff_far {t : ℋ g.Idx} (hf : (View.all K (X d)).Cap x f)
    (hg : ∀ i, K.Bd x (g.res i)) (hx : 0 ≤ x) (ht : ¬ K.Bd x (lat t.2)) (n : ℕ) :
    K.Negl (‖g.euCoeff t f‖ * (1 + len (lat t.2)) ^ n) := /-impl-/ by
  obtain ⟨b, hb⟩ := hf
  obtain ⟨c, hc, hl⟩ := Scale.not_bd_iff.mp ht
  have hl' : K.Lo c (1 + len (lat t.2)) := by
    dominance only [hl, show Ev (‖lat t.2‖ ≤ len (lat t.2)) from .all (norm_le_len _)]
  intro a
  obtain ⟨N, hN⟩ := exists_nat_gt ((b + n * x - a) / (c - x))
  have hn : b + ((n + N : ℕ) : ℝ) * x ≤ a + c * N := by
    rw [div_lt_iff₀ (sub_pos.mpr hc)] at hN
    push_cast
    linarith only [hN]
  have h := decay g t (((bump_band g hg t.1).complex.mul_left hb) (n + N))
  simp only [add_zero, Nat.sub_zero, max_eq_left hx] at h
  simp only [pow_add, ← mul_assoc] at h
  have he : Ev ((1 : ℝ) ≤ Fintype.card g.Cell) := .all (by
    exact_mod_cast (Fintype.card_pos (α := g.Cell)))
  dominance only [hn, h, hl'.pow N, he]

-- begin internal

private lemma null_spectral {u : ℋ (X d → ℂ)} (hc : Ev (Per u ∧ Continuous u))
    (hf : ∀ k : ℋ (Z d), ∀ n : ℕ, K.Negl (‖fc u k‖ * (1 + len (lat k)) ^ n)) :
    (View.all K (X d)).Null u := by
  have hr : K.RegT u := by
    have hm (s : ℝ) (k : ℋ (Z d)) : K.Modt (wt k ^ s * ‖fc u k‖) := by
      obtain ⟨n, hn⟩ := exists_nat_gt s
      have h := hf k n
      simp only [← Real.rpow_natCast] at h
      dominance only [hn, h, show Ev (1 ≤ wt k) from .all (one_le_wt _),
        show Ev (wt k ≤ 1 + len (lat k)) from .all (br_le _)]
    obtain ⟨hr, hs⟩ := Scale.RegT.of_coeff hm
    exact hr.congr (by evt [hc, hs]; exact syn_fc hc.1 hc.2 hs.1)
  have h := hr.negl_iff_fc.mpr fun k => by dominance only [hf k 0]
  intro n a
  rw [View.low_all]
  refine fun y => ⟨(hr.uc y).lower le_top, fun w _ _ => ?_⟩
  simpa using (hr.negl_pds h w y a).dom

private def modes (g : Grid d) (R : ℝ) := (g.through R).image Prod.snd

private lemma mem_modes (g : Grid d) (R : ℝ) (k : Z d) :
    k ∈ g.modes R ↔ len (lat k) ≤ R := by
  rw [modes, Finset.mem_image]
  constructor
  · rintro ⟨t, h, rfl⟩
    exact (g.mem_through ..).mp h
  · exact fun h => ⟨(0, k), (g.mem_through ..).mpr h, rfl⟩

private def tail (g : Grid d) (R : ℝ) (f : X d → ℂ) (c : g.Cell) (y : X d) :=
  roll (g.clip c f) y -
    ∑ k ∈ g.modes R, g.euCoeff (c, k) f * wave (lat k) y

private lemma tail_fc (g : Grid d) (R : ℝ) {f : X d → ℂ} (c : g.Cell) (hf : Continuous f) :
    (Per (g.tail R f c) ∧ Continuous (g.tail R f c)) ∧
    ∀ k, fc (g.tail R f c) k = if len (lat k) ≤ R then 0 else g.euCoeff (c, k) f := by
  let p k y := g.euCoeff (c, k) f * wave (lat k) y
  have hp k : Test (p k) := (Test.const _).mul (test_wave k)
  have hq := Test.sum (g.modes R) (fun k _ => hp k)
  have hc := continuous_roll (g.clip_compact c f) (g.continuous_clip c hf)
  refine ⟨⟨(per_roll _).sub hq.per, hc.sub hq.continuous⟩, fun k => ?_⟩
  change fc (fun y => roll (g.clip c f) y - ∑ k ∈ g.modes R, p k y) k = _
  rw [fc_sub (integrable_μ hc) hq.integrable, Pi.sub_apply, ← g.coeff_roll hf (c, k),
    fc_sum _ (fun i _ => (hp i).integrable), Finset.sum_apply]
  simp only [p, fc_const_mul, fc_wave, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, mem_modes]
  split <;> simp

private lemma null_tail {R : ℋ ℝ}
    (hf : (View.all K (X d)).Cap x f)
    (hx : 0 ≤ x) (hg : ∀ i, K.Bd x (g.res i))
    (hR : Ev (0 ≤ R)) (hRx : ¬ K.Bd x R) (c : ℋ g.Cell) :
    (View.all K (X d)).Null (g.tail R f c) := by
  have h := (ev_cont (fun y => hf.uc y trivial)).mono fun h => g.tail_fc R c h
  apply null_spectral (h.mono fun h => h.1)
  intro k n
  by_cases hk : Ev (len (lat k) ≤ R)
  · refine Scale.Negl.zero.congr ((h.and hk).mono fun hh => ?_)
    rw [hh.1.2 k, ite_eq_left hh.2, norm_zero, zero_mul]
  have hk' := Ev.not_iff.mpr hk
  have ht : ¬ K.Bd x (lat k) := by
    have he : Ev (R ≤ √↑(Fintype.card (Fin d)) * ‖lat k‖) :=
      hk'.mono fun h => (lt_of_not_ge h).le.trans (len_le _)
    dominance only [hR, hRx, he]
  exact (euCoeff_far g (t := (c, k)) hf hg hx ht n).congr (by
    evt [h, hk']; rw [h.2 k, ite_eq_right hk'])

/-- Reindex cells by a fixed type to use View's hyperfinite summation. -/
private lemma cell_null_sum (a : ℋ (g.Cell → X d → ℂ))
    (hc : K.Modt (Nat.cast (Fintype.card g.Cell) : ℋ ℝ))
    (h : ∀ c : ℋ g.Cell, (View.all K (X d)).Null (a c)) :
    (View.all K (X d)).Null (fun y => ∑ c, a c y) := by
  let e : ℋ (g.Cell ↪ (Fin d → ℕ)) :=
    ⟨fun c i => c i, fun _ _ h => funext fun i => Fin.ext (congrFun h i)⟩
  have hm : K.Modt (Nat.cast (Finset.univ.map e).card : ℋ ℝ) := by simpa using hc
  refine (View.Null.hsum (a := fun i => a (Function.invFun e i)) hm (fun i _ => h _)).congr ?_
  apply Ev.all
  intro
  funext y
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Function.leftInverse_invFun e.injective c]

-- end internal

/-- Reconstruction from the finite set through frequency `R`.
Window resolution and field are capped at `x ≥ 0`. Windows are narrow enough
for the square partition to work on the field support. Cut off above `x` by any
positive exponent margin. -/
theorem through_null {R : ℋ ℝ}
    (hf : (View.all K (X d)).Cap x f) (hs : Ev (∀ y ∈ tsupport f, ‖y‖ ≤ 3))
    (hx : 0 ≤ x) (hg : ∀ i, K.Bd x (g.res i)) (hg' : Ev (∀ i, 32 ≤ g.N i))
    (hR : Ev (0 ≤ R)) (hRx : ¬ K.Bd x R) :
    (View.all K (X d)).Null (fun y =>
      f y - ∑ t ∈ g.through R, g.euCoeff t f * g.euAtom t y) := /-impl-/ by
  refine (cell_null_sum g (fun c y => (g.bump c y : ℂ) * g.tail R f c y)
    (card_bd g hg).modt (fun c => (null_tail g hf hx hg hR hRx c).mul_left
      (bump_band g hg c).complex.cap)).congr ?_
  refine (hs.and hg').mono fun hh => ?_
  funext y
  have he : g.through R = Finset.univ ×ˢ g.modes R := by
    ext t
    simp [mem_modes]
  unfold tail
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  congr 1
  · have he' (c : g.Cell) := (mul_comm _ _).trans (g.roll_clip_mul c f y)
    simp_rw [he']
    rw [← Finset.sum_smul]
    by_cases hy : f y = 0
    · simp [hy]
    · rw [sum_bump_sq _ hh.2 (hh.1 y (subset_tsupport _ hy)), one_smul]
  · rw [he, Finset.sum_product]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by simp only [euAtom]; ring

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid
