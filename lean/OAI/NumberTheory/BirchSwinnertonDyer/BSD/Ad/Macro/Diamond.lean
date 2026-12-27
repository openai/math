module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.GridDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.FrameDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.Passes

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Maxwell.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Roll.Activation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell.Seed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Tune
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Test
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Roll.Step
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.ApiLength

/-!
Complementary activation diamond and quantitative detection (F.8).

* A marker roll M from Maxwell sampling at the zero probe.
* A roll A lit by the complex probe, again from sampling,
  now starting with an elliptic seed.
* M ≤ A, with length gain at most 1.
* Joining A and its conjugate gives **two real tunes** (phase tests).
* This forces length gain 2, the valuation diamond and detection.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro
open _root_.Filter Filter Topology World Maxwell _root_.Matrix Matrix
variable {ι : Type} {e : Macro ι}

private abbrev Line (e : Macro ι) := e.Roll .unit (Fin 2)

/-- A macroscopic marker and activation with lit estimates. -/
public structure Lit (M A : e.Roll .unit (Fin 2)) : Prop where
  nodeM : M.Node
  nodeA : A.Node
  bar : M.bar = M
  passes : ∀ K : Set (Matrix (Fin 2) (Fin 2) ℝ), IsCompact K →
    (∀ g ∈ K, |g.det| = 1) → ∃ B, ∀ᶠ i in e.filter,
      (A.p i).Passes (ell UpperHalfPlane.I).toLinearMap K (e.s i).r B
  step : M.Step
  warm : A.Warm 0
  cool : A.Cool (fun i => -64 * (e.s i).k)
  len_le : A.len ≤ 1

private abbrev probe := (ell UpperHalfPlane.I).toLinearMap

private lemma probe_eq (v) : probe v = v 0 + Complex.I * v 1 :=
  ell_apply _ _

private lemma probe_mul (z : ℂ) (v) :
    probe (rMul z *ᵥ v) = z * probe v := by
  apply Complex.ext <;>
    simp [probe_eq, rMul, dotProduct, Fin.sum_univ_two] <;> ring

private lemma ortho {z : ℂ} (h : ‖z‖ = 1) : rMul z ∈ orthogonalGroup (Fin 2) ℝ := by
  rw [mem_orthogonalGroup_iff, ← rMul_conj, ← rMul_mul, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, h]
  simp

private lemma probe_frac (R : ℕ) (v : Bottom (Fin 2) R) :
    ‖probe (Labels.frac _ v)‖ ≤ 2 := by
  rw [probe_eq]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Labels.frac_nonneg ..), Real.norm_of_nonneg (Labels.frac_nonneg ..)]
  linarith [Labels.frac_lt_one _ v 0, Labels.frac_lt_one _ v 1]

private lemma marker (e : Macro ι) :
    ∃ M : Line e, M.Node ∧ M.bar = M ∧ M.Step := by
  let sampler := sampler (α := Fin 2) 0
  let m (i : ι) := sampler.sample _
    ((e.s i).read_mem_hull (fun _ : Bottom (Fin 2) 0 => ()))
  let M : Line e :=
    { p i := (m i).y
      round i := (m i).round
      loc i := Pad.local_of_rates (m i).cool (m i).warm }
  refine ⟨M, (fun i => ⟨M.round i, ?_⟩), Roll.ext (fun i => ?_), ?_, ?_⟩
  · exact fun _ h => (m i).rot (ortho h) (norm_one (α := ℂ)) (by simp)
  · have ort : rConj ∈ orthogonalGroup (Fin 2) ℝ := by
      rw [mem_orthogonalGroup_iff, show rConjᵀ = rConj by simp [rConj], rConj_sq]
    exact (m i).rot ort (norm_one (α := ℂ)) (by simp)
  · exact ⟨sampler.c, .of_forall fun i => by simpa using (m i).cool⟩
  · exact ⟨_, .of_forall fun i => (m i).warm⟩

public theorem exists_lit (e : Macro ι) : ∃ M A : e.Roll .unit (Fin 2), Lit M A := by
  obtain ⟨M, hM, bar, step⟩ := marker e
  obtain ⟨B, _, k₀, seed⟩ := Ell.seed 2
  let R (i : ι) := 32 * (e.s i).k
  have pick (i : ι) :
      ∃ u ∈ (e.s i).readHull (Bottom (Fin 2) (R i)),
        k₀ ≤ (e.s i).k →
          u.len ≤ (e.s i).r ∧
          u.test (fun x => probe (Labels.frac _ x)) ≤ B := by
    by_cases hk : k₀ ≤ (e.s i).k
    · obtain ⟨u, hu, l, t⟩ := seed (e.s i) hk _ _ (probe_frac (R i))
      exact ⟨u, hu, fun _ => ⟨l.trans (le_max_right ..), t⟩⟩
    · exact ⟨_, (e.s i).read_mem_hull (fun _ => ()), fun h => (hk h).elim⟩
  choose u hu good using pick
  let sm := sampler probe
  let a i := sm.sample (u i) (hu i)
  let A : e.Roll .unit (Fin 2) :=
    { p i := (a i).y
      round i := (a i).round
      loc i := Pad.local_of_rates (a i).cool (a i).warm }
  refine ⟨M, A, hM, (fun i => ⟨A.round i, ?_⟩), bar, ?_, step, ?_, ?_, ?_⟩
  · exact fun z h => (a i).rot (ortho h) h (probe_mul z)
  · intro K hK hd
    obtain ⟨C, k₁, h⟩ := sm.passes B K hK hd
    refine ⟨C, ?_⟩
    filter_upwards [e.large.eventually (eventually_ge_atTop k₀),
      e.large.eventually (eventually_ge_atTop k₁)] with i h₀ h₁
    exact (h (u i) (hu i) h₁ le_rfl (good i h₀).2).mono le_rfl (good i h₀).1 le_rfl
  · exact ⟨_, .of_forall fun i => (a i).warm⟩
  · refine ⟨sm.c, .of_forall fun i => ?_⟩
    dsimp only
    rw [show -64 * ((e.s i).k : ℝ) = -2 * R i by simp [R]; ring]
    exact (a i).cool
  · unfold Roll.len
    ddense
    filter_upwards [e.large.eventually (eventually_ge_atTop k₀)] with i h
    exact (a i).len_le.trans (good i h).1


namespace Lit
variable {M A : e.Roll .unit (Fin 2)}
variable (h : Lit M A)
include h

private theorem le : M.full ≤ A.full :=
  h.warm.ge h.step.cool h.step.warm

private theorem gain : A.full.len - M.full.len ≤ 1 := by
  rw [Roll.len_full_sub]
  exact (sub_le_self _ h.step.warm.len_nonneg).trans h.len_le

public theorem dist_le :
    ∀ᶠ i in e.filter, dist (M.p i) (A.p i) ≤ 2 * √(e.s i).r := by
  have hd : M.full.d2 A.full ≤ e.dense (fun i => (e.s i).r) := by
    refine (Obj.d2_bound_ord h.le (M.caps_full.gap A.caps_full)).trans ?_
    simpa [Span.unit] using h.gain
  rw [Roll.d2_full, dense_le] at hd
  filter_upwards [hd 3 (by norm_num)] with i hi
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (e.s i).r_pos.le]
  linarith

public theorem cool_high :
    (A.high A.bar).Cool (fun i => -64 * (e.s i).k) := by
  refine h.cool.high (h.cool.act (C := 1) (.of_forall fun _ => ?_))
  rw [inv_rConj]
  have : ∀ r s, |rConj r s| ≤ 1 := by
    intro r s
    fin_cases r <;> fin_cases s <;> simp [rConj]
  exact ⟨this, this⟩

private theorem tunes (g : Matrix (Fin 2) (Fin 2) ℝ) (hg : |g.det| = 1) :
    (A.act (fun _ => g)).Tuned (fun v => probe (g⁻¹ *ᵥ v)) := by
  obtain ⟨B, hB⟩ := h.passes {g} isCompact_singleton (by simpa)
  refine (Soft.const _ B).of_le (fun _ => Sky.test_nonneg ..) ?_
  apply e.eventually_full
  filter_upwards [hB] with i hi
  filter_upwards [hi] with n hn
  exact (hn g (Set.mem_singleton _)).1

private theorem heard : (A.high A.bar).Heard := by
  have tf : A.Tuned probe := by
    have := h.tunes 1 (by simp)
    rw [show A.act (fun _ => 1) = A from A.act_one] at this
    simpa using this
  let p (v : Fin 2 → ℝ) := probe (rConj *ᵥ v)
  have tg : A.bar.Tuned p := by
    simpa only [inv_rConj, p, Roll.bar] using h.tunes rConj (by simp [rConj, Fin.prod_univ_two])
  have f : (A.high A.bar).Tuned probe :=
    tf.mono (by simp) (by rw [Roll.full_high]; exact le_sup_left)
  have g : (A.high A.bar).Tuned p :=
    tg.mono (by simp [p, mulVec_add]) (by rw [Roll.full_high]; exact le_sup_right)
  have pv (v) : p v = v 0 - Complex.I * v 1 := by
    simp [p, probe_eq, rConj, sub_eq_add_neg, mulVec_diagonal]
  intro i
  fin_cases i
  · convert (f.add g).scale (1/2) using 1
    funext v
    rw [pv, probe_eq]
    change (v 0 : ℂ) = _
    ring
  · convert (f.add (g.scale (-1))).scale (-Complex.I/2) using 1
    funext v
    rw [pv, probe_eq]
    change (v 1 : ℂ) = _
    linear_combination (v 1 : ℂ) * Complex.I_sq

end Lit

namespace Roll

private theorem near {y : Line e} (k : ι → ℤ)
    (hc : y.Cool fun i => k i) (hw : y.Warm fun i => k i) :
    e.full.Soft fun j => dist (y.shot j) ((e.full.s j).stepBand .unit _ (k j.1)) := by
  obtain ⟨C, hc⟩ := hc
  obtain ⟨D, hw⟩ := hw
  let B := 8 * max 1 (decay.total (max C D)) * √(Nat.card (Fin 2))
  refine (Soft.const _ B).of_le (fun _ => dist_nonneg) ?_
  filter_upwards [e.eventually_fst.mpr (hc.and hw)] with j hj
  exact Sky.dist_step (caps_shot _) ((hj.1.mono (le_max_left C D) le_rfl) _)
    ((hj.2.mono (le_max_right C D) le_rfl) _)

private theorem amplify {x M : Line e} (hx : x.Heard) (hm : M.Step) :
    Amplify 2 x M := by
  intro d b _ ht
  rw [← M.dilate_zero, D_dilate_sub]
  let q (i : ι) : ℝ := (-(d i : ℤ) : ℤ)
  rw [show 0 - (fun i => d i * Real.log 2) =
    (fun i => Real.log 2 * (q i - 0)) from funext fun i => by simp [q, mul_comm]]
  rw [show 2 - 2*b = Nat.card (Fin 2) * (1-b) by simp; ring]
  apply hx.detect d b
  · apply (dense_eq_ofReal _).mpr
    simpa only [add_comm] using ht
  · exact near (fun i => -(d i : ℤ)) (hm.cool.dilate_to q) (hm.warm.dilate_to q)

private theorem hot {x : Line e} (h : x.Heard) (dy : e.Dy) :
    x.restrict e.active = e.full.anchor _ 1 := by
  refine Obj.eq_of_len (x.caps_peek e.active.outer).hi ?_
  let p i := Nat.log 2 (e.s i).k
  have hk : ∀ᶠ i in e.filter, (e.s i).k = 2 ^ p i := by
    filter_upwards [dy] with i hi
    obtain ⟨d, eq⟩ := hi
    unfold p
    rw [eq, ← pow_mul, Nat.log_pow (by decide : 1 < 2)]
  refine le_trans ?_ (h.residue p hk)
  rw [Obj.len_anchor]
  have s := e.full.span_band (Fin 2) (fun j => Band.bottom (p j.1))
  change e.full.span e.active.outer.L = _ at s
  change (1 : ℝ) • e.full.span e.active.outer.L ≤ _
  rw [s]
  norm_num
  dscale
  filter_upwards [e.eventually_fst.mpr hk] with j hj
  have logs : p j.1 * Real.log 2 ≤ (e.full.s j).r := by
    refine le_trans ?_ (le_max_right ..)
    change _ ≤ Real.log (e.s j.1).k
    rw [hj, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  simpa using logs

private theorem growth {x M : Line e} (amp : Amplify 2 x M) :
    2 ≤ x.full.D M.full := by
  have a := amp (fun _ => 0) 0 (by norm_num) (by simp)
  rw [show (fun _ : ι => ((0 : ℕ) : ℝ) * Real.log 2) = 0 by ext; simp, dilate_zero] at a
  simpa using a

end Roll

/-- Complementary activation diamond on the active band and in full,
with deep-band detection. -/
public theorem Lit.diamond {M A : e.Roll .unit (Fin 2)} (h : Lit M A) (dy : e.Dy) :
    GermDiamond e M A A.bar (A.high A.bar) := by
  have lower : M.full ≤ A.full ⊓ A.bar.full := by
    refine le_inf h.le ?_
    rw [← h.bar]
    exact (Roll.act_full_le ..).mpr h.le
  have same : A.bar.full.len = A.full.len := by
    rw [Roll.bar, Roll.len_full_act, dense_const, smul_zero, sub_zero]
  have amp := Roll.amplify h.heard h.step
  have gain := Roll.growth amp
  rw [Roll.full_high, Obj.D_len_sup, sup_eq_left.mpr (h.le.trans le_sup_left)] at gain
  have meet : M.full = A.full ⊓ A.bar.full := by
    refine Obj.eq_of_len lower ?_
    dlinarith [gain, h.gain, same, Obj.valuation A.full A.bar.full]
  have left : A.full.len = M.full.len + 1 := by
    dlinarith [gain, h.gain, same, Obj.len_mono lower, Obj.valuation A.full A.bar.full]
  exact ⟨h.step, meet, Roll.full_high .., left, same.trans left, Roll.hot h.heard dy, amp⟩

public theorem Lit.primer :
    ∃ P > (0 : ℝ), ∀ {I : Type} (e : Macro I),
      e.Dy → ∃ M A J, e.Primer P M A J := by
  refine ⟨64, by norm_num, ?_⟩
  intro I x dy
  obtain ⟨M, A, h⟩ := x.exists_lit
  exact ⟨M, A, _, h.diamond dy, h.nodeM, h.nodeA, h.bar, h.cool_high,
    Roll.activation dy h.nodeM h.bar h.nodeA ⟨2, h.dist_le⟩ h.passes⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro
