module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Tone
public import OAI.Analysis.AsymptoticField.Comparison
public import OAI.Analysis.AsymptoticField.Flow.Definition
import OAI.Analysis.AsymptoticField.Flow.Peano

/-!
# A one-parameter family of symmetrizers (Paper III)

We estimate the two-edge ODE by an elliptical energy. In gauge coordinates,
mass and the two coherence variables `re`, `im` form a closed system of moments
(a Lorentz generator plus scalar damping). The tilt r is free in this file.

* In elliptic regions choose r to cancel the large driver (Paper III);
  see Stable. In transverse crossings use r=0 (simple Euclidean bound suffices,
  paid by fog for high frequencies).
* In the central fundamental window choose r for *optimal growth cost*;
  sharpness uses the dual estimate on im. See Central.

The dynamics is given on material coordinates; gauge with the actual phase.
-/

open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier

open Analysis.AsymptoticField Set
open Grazing
open scoped FastCol Estimates
variable [Scale]

namespace Energy

/-- Rephase the second edge. -/
def gauge (φ : 𝓡) (z : Edge) : Edge :=
  (z.1, wave (-φ) * z.2)

lemma norm_gauge (φ z) : ‖gauge φ z‖ = ‖z‖ := by simp [Prod.norm_def, gauge]

/-- Gauged system. -/
def rhs (b c g F : 𝓡) (z : Edge) : Edge :=
  (-cI * (b • z.1 - g • z.2) - F • z.1,
   -cI * (g • z.1 - c • z.2) - F • z.2)

def mass (z : Edge) :=
  ((cre z.1) ^ 2 + (cim z.1) ^ 2) + ((cre z.2) ^ 2 + (cim z.2) ^ 2)

def re (z : Edge) := 2 * (cre z.1 * cre z.2 + cim z.1 * cim z.2)

def im (z : Edge) := 2 * (cim z.1 * cre z.2 - cre z.1 * cim z.2)

def E (r : 𝓡) (z : Edge) := mass z - r * re z

lemma mass_nonneg (z) : 0 ≤ mass z := by unfold mass; positivity

lemma norm_mass (z) : ‖mass z‖ = ‖z‖ ^ 2 := by
  rw [mass, ← cabs_sq, ← cabs_sq, norm_add_of_nonneg (sq_nonneg _) (sq_nonneg _),
    norm_pow, norm_pow, norm_cabs, norm_cabs, Prod.norm_def]
  trop []

lemma cone (z : Edge) : re z ^ 2 + im z ^ 2 ≤ mass z ^ 2 := by
  unfold re im mass
  linear_combination sq_nonneg ((cre z.1 ^ 2 + cim z.1 ^ 2) - (cre z.2 ^ 2 + cim z.2 ^ 2))

lemma abs_re (z) : |re z| ≤ mass z := abs_le_of_sq_le_sq
  ((le_add_of_nonneg_right (sq_nonneg _)).trans (cone z)) (mass_nonneg z)

lemma abs_im (z) : |im z| ≤ mass z := abs_le_of_sq_le_sq
  ((le_add_of_nonneg_left (sq_nonneg _)).trans (cone z)) (mass_nonneg z)

lemma low (r z) : (1 - |r|) * mass z ≤ E r z := by
  rw [sub_mul, one_mul]
  refine sub_le_sub le_rfl ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_re _) (abs_nonneg _)

section
variable [Params]

lemma room {r} (hr : |r| ≤ cut) : lip ≤ 1 - |r| := by
  unfold cut at hr; tiny_linarith

lemma classifies {r} (hr : |r| ≤ cut) (z) : 0 ≤ E r z ∧ ‖E r z‖ = ‖z‖ ^ 2 := by
  have h₀ := mul_nonneg lip_pos.le (mass_nonneg z)
  have h₁ := (mul_le_mul_of_nonneg_right (room hr) (mass_nonneg z)).trans (low r z)
  refine ⟨h₀.trans h₁, le_antisymm ?_ ?_⟩
  · unfold E
    trop [norm_le_of_abs_le hr, norm_le_of_abs_le (abs_re z), norm_mass z]
  · trop [norm_mono h₀ h₁, norm_mass z]

lemma coherence {r d} (hr : |r| ≤ cut) (hd : d ^ 2 = 1 - r ^ 2) (z) :
    |d * im z| ≤ E r z := by
  refine abs_le_of_sq_le_sq ?_ (classifies hr z).1
  rw [mul_pow]; unfold E
  linear_combination
    d ^ 2 * (cone z) + sq_nonneg (r * mass z - re z) +
      (mass z ^ 2 - re z ^ 2) * hd

end

lemma ni_E {z : 𝓡 → Edge} {r : 𝓡 → 𝓡} {I} (hr : NearlyInternalOn r I) (hz : NearlyInternalOn z I) :
    NearlyInternalOn (fun t => E (r t) (z t)) I :=
  have a := hz.fst.cre
  have b := hz.fst.cim
  have c := hz.snd.cre
  have d := hz.snd.cim
  (((a.pow 2).add (b.pow 2)).add ((c.pow 2).add (d.pow 2))).sub
    (hr.mul ((NearlyInternalOn.const _).mul ((a.mul c).add (b.mul d))))

variable {z : 𝓡 → Edge} {t : 𝓡}

lemma d_fst {v} (h : HasDerivAt z v t) : HasDerivAt (fun t => (z t).1) v.1 t :=
  (ContinuousLinearMap.fst 𝓡 𝓒 𝓒).hasFDerivAt.comp_hasDerivAt t h

lemma d_snd {v} (h : HasDerivAt z v t) : HasDerivAt (fun t => (z t).2) v.2 t :=
  (ContinuousLinearMap.snd 𝓡 𝓒 𝓒).hasFDerivAt.comp_hasDerivAt t h

variable {b c g F : 𝓡}

private lemma d_cplx {a : 𝓡 → 𝓒} {x y : 𝓒}
    (h : HasDerivAt a (-cI * (b • x - g • y) - F • a t) t) :
    HasDerivAt (fun t => cre (a t)) (b * cim x - g * cim y - F * cre (a t)) t ∧
    HasDerivAt (fun t => cim (a t)) (-(b * cre x - g * cre y) - F * cim (a t)) t := by
  refine ⟨(cre.hasFDerivAt.comp_hasDerivAt t h).congr_deriv ?_,
    (cim.hasFDerivAt.comp_hasDerivAt t h).congr_deriv ?_⟩ <;>
      simp only [cre.map_sub, cim.map_sub, cre.map_neg, cim.map_neg, cim_mul, cre_mul, cre_cI,
        cre.map_smul, cim.map_smul, smul_eq_mul, zero_mul,
        cim_cI, neg_zero, neg_one_mul, zero_add, zero_sub, neg_neg]

lemma moments (hz : HasDerivAt z (rhs b c g F (z t)) t) :
    HasDerivAt (fun t => mass (z t)) (2 * g * im (z t) - 2 * F * mass (z t)) t ∧
    HasDerivAt (fun t => re (z t)) ((b + c) * im (z t) - 2 * F * re (z t)) t ∧
    HasDerivAt (fun t => im (z t))
      (2 * g * mass (z t) - (b + c) * re (z t) - 2 * F * im (z t)) t := by
  obtain ⟨dx, dy⟩ := d_cplx (d_fst hz)
  obtain ⟨du, dv⟩ := d_cplx (d_snd hz)
  unfold mass re im
  refine ⟨(((dx.pow 2).add (dy.pow 2)).add ((du.pow 2).add (dv.pow 2))).congr_deriv ?_,
    (((dx.mul du).add (dy.mul dv)).const_mul _).congr_deriv ?_,
    (((dy.mul du).sub (dx.mul dv)).const_mul _).congr_deriv ?_⟩
  · norm_num; ring
  · ring
  · ring

lemma d_E {r : 𝓡 → 𝓡} {r'} (hz : HasDerivAt z (rhs b c g F (z t)) t)
    (hr : HasDerivAt r r' t) :
    HasDerivAt (fun t => E (r t) (z t))
      ((2 * g - r t * (b + c)) * im (z t) - r' * re (z t) - 2 * F * E (r t) (z t)) t := by
  obtain ⟨dn, dr, -⟩ := moments hz
  unfold E
  exact (dn.sub (hr.mul dr)).congr_deriv (by ring)

variable [p : Params]

private lemma d_gauge_aux (A k φ φ' F : 𝓡) (z : Edge) :
    let w := (-cI) • matrix A k φ z - F • z
    rhs (A * a₁) (A * a₂ - φ') (A * off k) F (gauge φ z)
      = (w.1, (-φ') • (cI * wave (-φ)) * z.2 + wave (-φ) * w.2) := by
  dsimp only
  unfold rhs matrix gauge
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul,
    Prod.mk.injEq]
  simp only [Algebra.smul_def, map_mul, map_neg, map_sub]
  constructor
  · ring
  · have h : wave (-φ) * wave φ = 1 := by rw [← wave_add]; simp
    linear_combination
      cI * algebraMap 𝓡 𝓒 A * algebraMap 𝓡 𝓒 (off k) * z.1 * h

lemma d_gauge {A k φ'} {φ : 𝓡 → 𝓡} (hd : HasDerivAt φ φ' t)
    (hz : HasDerivAt z ((-cI) • matrix A k (φ t) (z t) - F • z t) t) :
    HasDerivAt (fun t => gauge (φ t) (z t))
      (rhs (A * a₁) (A * a₂ - φ') (A * off k) F (gauge (φ t) (z t))) t := by
  rw [d_gauge_aux]
  exact (d_fst hz).prodMk (((hasDerivAt_wave _).scomp t hd.neg).mul (d_snd hz))

/-! ### Price criterion -/

def Priced (r a δ B : 𝓡) := ∀ z, |δ * im z - a * re z| ≤ B * E r z

omit [Params] in
lemma error {r a δ B x : 𝓡} {z : Edge} (h : |a| + |δ| ≤ B * (1 - |r|))
    (hr : |r| < 1) (hx : |x| ≤ mass z) :
    |δ * x - a * re z| ≤ B * E r z := calc
  _ ≤ |δ * x| + |a * re z| := abs_sub _ _
  _ ≤ (|a| + |δ|) * mass z := by
    rw [add_comm, abs_mul, abs_mul, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (abs_re z) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
  _ ≤ _ := by
    refine (mul_le_mul_of_nonneg_right h (mass_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (low r z)
      (nonneg_of_mul_nonneg_left ((add_nonneg (abs_nonneg _) (abs_nonneg _)).trans h)
        (sub_pos.mpr hr))

lemma Priced.coarse {r a δ B} (hr : |r| ≤ cut) (h : |a| + |δ| ≤ B * (1 - |r|)) :
    Priced r a δ B := fun z => error h (hr.trans_lt cut_lt_one) (abs_im z)

/-- Pay sharp price for a principal component of δ. -/
lemma Priced.main {r a δ B H d} (hr : |r| ≤ cut) (hd : d ^ 2 = 1 - r ^ 2)
    (h : Priced r a (δ - H * d) (B - |H|)) : Priced r a δ B := by
  intro z
  rw [show δ * im z - a * re z = ((δ - H * d) * im z - a * re z) + H * (d * im z) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul H]
  exact (add_le_add (h z)
    (mul_le_mul_of_nonneg_left (coherence hr hd z) (abs_nonneg H))).trans_eq (by ring)

lemma square : lip ^ 2 * Λ = 1 := by
  rw [lip, inv_pow, sq_csqrt Λ_pos.le, inv_mul_cancel₀ Λ_pos.ne']

/-- Allow a loss of O(1/lip) in log-cost: subpower. -/
lemma subcost {x} (h : x * lip ≤ 1000000) : ExpOK x ∧ ‖cexp x‖ ≤ 1 := by
  have b : 0 < fixed (p.B 900) := by simpa using fixed_lt.mpr (p.B_pos 900)
  have le s (hs : 0 < s) : x ≤ clog (cpowN s) := calc
    _ = (x * lip) * lip * Λ := by
      rw [mul_assoc, mul_assoc, ← mul_assoc lip, ← sq, square, mul_one]
    _ ≤ fixed (s / p.B 900) * Λ := by
      refine mul_le_mul_of_nonneg_right ?_ Λ_pos.le
      refine (mul_le_mul_of_nonneg_right h lip_pos.le).trans ?_
      have t := lip_lt_fixed
        (div_pos (div_pos hs (p.B_pos 900)) (show (0 : ℝ) < 1000000 by norm_num))
      rw [fixed_div, show fixed (1000000 : ℝ) = 1000000 from map_ofNat fixedHom 1000000] at t
      tiny_linarith (α := 𝓡)
    _ = _ := by
      rw [fixed_div, Λ, gain, clog_cpowN, ← mul_assoc, div_mul_cancel₀ _ b.ne', ← clog_cpowN]
  have k := (expOK_clog _).mono (le 1 one_pos)
  exact ⟨k, (Real.exp_zero ▸ (norm_cexp_le_exp_iff k).mpr le)⟩

end Energy

variable [p : Params]
namespace Tone

structure Path (d : Tone) (s : 𝓡 → State) (fog : 𝓡 → 𝓡)
    (z : 𝓡 → Edge) (a b : 𝓡) : Prop where
  le : a ≤ b
  ok : d.OK
  profile : Profile d.f s (Icc a b)
  foggy : d.Fog fog
  short : b - a ≤ 10000
  traj : CTraj (d.gen s fog) z (Icc a b)

/-- Sharp two-sided bound when unfogged, one-sided otherwise. -/
def Step (d : Tone) (fog : 𝓡 → 𝓡) (z : 𝓡 → Edge) (a b : 𝓡) :=
  ‖z b‖ ≤ d.cost a b * ‖z a‖ ∧ (fog = 0 → ‖z a‖ ≤ d.cost a b * ‖z b‖)

/-- Twice coupling. -/
def couple (d : Tone) (s : State) := 2 * (d.amp s * off (d.k s))

/-- Twice detuning (the second term includes phase derivative).
Y is a small offset contributing to chirp. -/
def detune (d : Tone) (s : State) (Y : 𝓡) :=
  (1 - d.k s) * (2 * d.amp s) - d.k s * Y

/-- Phase derivative. -/
def beat (d : Tone) (s : State) (Y) := d.k s * (2 * d.amp s + Y)

structure Close (d : Tone) (s : State) (x k' Y : 𝓡) : Prop where
  tune : ‖(1 + x ^ 2) * d.k s - d.m‖ ≤ ‖sp (-0.07)‖ * ‖d.m‖
  shape : ‖s.D / d.f.D - 1‖ ≤ ‖sp (-0.07)‖
  sign : sp (-0.5) ≤ |x| → x * k' ≤ 0
  rate : |Y| ≤ 100 * S / (1 + x ^ 2) + sp 0.05

lemma phase_eq {u : State} (h : u.1.Pos) (d : Tone) (η') :
    d.eff / d.f.r * (η' + (d.χ * J d.f - d.f.L) * u.Q) =
      d.beat u (η' / u.r - u.D * d.f.L) := by
  unfold beat k height amp
  rw [← state_mul_r h]
  linear_combination
    -(d.eff / d.f.r) * mul_div_cancel₀ η' (state_r_pos h).ne'

/-- Information on an instantaneous rate of k, with offset Y. -/
structure Info (d : Tone) (s : 𝓡 → State) (I : Set 𝓡) (t k' Y : 𝓡) : Prop where
  phase : HasDerivWithinAt (fun t => d.phase (s t)) (d.beat (s t) Y) I t
  slope : HasDerivWithinAt (fun t => d.k (s t)) k' I t
  near : |u d.f.time t| ≤ sp 0.9 → d.Close (s t) (u d.f.time t) k' Y
  far : sp 0.9 ≤ |u d.f.time t| →
        ‖d.k (s t)‖ ≤ ‖sp (-0.34)‖ ∧ ‖k'‖ ≤ ‖sp (-0.1)‖ ∧ ‖Y‖ ≤ ‖sp 0.2‖

open Energy
def adjusted (d : Tone) (s : 𝓡 → State) (z : 𝓡 → Edge) (t : 𝓡) :=
  gauge (d.phase (s t)) (z t)

variable {d : Tone} {s : 𝓡 → State} {fog : 𝓡 → 𝓡} {z : 𝓡 → Edge} {a b : 𝓡}

lemma Step.cat {c} (hab : a ≤ b) (hbc : b ≤ c)
    (h : d.Step fog z a b) (k : d.Step fog z b c) : d.Step fog z a c := by
  constructor
  · trop [k.1, h.1, d.cost_comp (mem_uIcc.mpr (.inl ⟨hab, hbc⟩))]
  intro e
  trop [h.2 e, k.2 e, d.cost_comp (mem_uIcc.mpr (.inl ⟨hab, hbc⟩))]

namespace Path
variable (p₀ : Path d s fog z a b)
include p₀

lemma sub {i j} (l : i ≤ j) (h : Icc i j ⊆ Icc a b) : Path d s fog z i j :=
  ⟨l, p₀.ok, p₀.profile.mono h, p₀.foggy,
    (sub_le_sub (h (right_mem_Icc.mpr l)).2 (h (left_mem_Icc.mpr l)).1).trans p₀.short,
    p₀.traj.mono h⟩

lemma split (x)
    (left : ∀ i j, Path d s fog z i j → Icc i j ⊆ Icc a b →
      (∀ t ∈ Icc i j, u d.f.time t ≤ x) → d.Step fog z i j)
    (right : ∀ i j, Path d s fog z i j → Icc i j ⊆ Icc a b →
      (∀ t ∈ Icc i j, x ≤ u d.f.time t) → d.Step fog z i j) :
    d.Step fog z a b :=
  splitAt d.f.time x _ (fun _ _ _ => Step.cat) p₀.le
    (fun i j l h => left i j (p₀.sub l h) h)
    (fun i j l h => right i j (p₀.sub l h) h)

lemma ni_phase : NearlyInternalOn (fun t => d.phase (s t)) (Icc a b) :=
  Tone.ni_phase (.const _) p₀.profile.ni (fun _ _ => p₀.ok)

lemma ni_k : NearlyInternalOn (fun t => d.k (s t)) (Icc a b) :=
  Tone.ni_k (.const _) p₀.profile.ni (fun _ _ => p₀.ok)
    (fun t h => (p₀.profile.late t h).pos)

lemma ni_adjusted : NearlyInternalOn (d.adjusted s z) (Icc a b) :=
  p₀.traj.ni.fst.prod (p₀.ni_phase.neg.wave.mul p₀.traj.ni.snd)

lemma adjusted_rhs {t k' Y} (ht : t ∈ Ioo a b) (i : d.Info s (Icc a b) t k' Y) :
    ∃ b₀ c g, b₀ + c = d.detune (s t) Y ∧ 2 * g = d.couple (s t) ∧
      HasDerivAt (d.adjusted s z) (rhs b₀ c g (fog t) (d.adjusted s z t)) t := by
  have nh := Icc_mem_nhds ht.1 ht.2
  refine ⟨_, _, _, ?_, ?_, d_gauge (A := d.amp (s t)) (k := d.k (s t)) (i.phase.hasDerivAt nh)
    ((p₀.traj.deriv t (Ioo_subset_Icc_self ht)).hasDerivAt nh)⟩
  · rw [← add_sub_assoc, ← mul_add, a₁_add_a₂, beat, detune]
    ring
  · rfl

variable [Separated p]

lemma rates {t} (ht : t ∈ Icc a b) : ∃ k' Y, d.Info s (Icc a b) t k' Y := by
  have h := p₀.profile
  have ok := p₀.ok
  obtain ⟨_, η', dh, de, n, f⟩ := h.rates t ht
  refine ⟨_, η' / (s t).r - (s t).D * d.f.L, ?_, dh.const_mul _, ?_, ?_⟩
  · rw [← phase_eq (h.late t ht).pos]
    exact (de.add ((h.clock t ht).const_mul _)).const_mul _
  · intro lo
    have g := n lo
    refine ⟨?_, g.D_shape, ?_, g.rate⟩
    · rw [k, mul_left_comm, show ∀ y, d.eff * y - d.m =
        d.eff * (y - 1) + (d.eff - d.m) by intros; ring]
      trop [g.height_shape, ok.tune, ok.norm_freq]
    · intro x
      rw [mul_left_comm]
      exact mul_nonpos_of_nonneg_of_nonpos ok.eff_pos.le (g.height_sign x)
  · intro hi
    have g := f hi
    refine ⟨?_, ?_, g.eta_rate⟩
    · unfold k; trop [ok.norm_freq, g.height_small]
    · trop [ok.norm_freq, g.height_rate]

/-- Energy-price criterion. G is an energy log-budget; the only
size constraint is that it fits under twice the log-tariff (in valuation).
Deduct damping directly. -/
lemma energy {r G : 𝓡 → 𝓡}
    (nr : NearlyInternalOn r (Icc a b)) (ng : NearlyInternalOn G (Icc a b))
    (hr : ∀ t ∈ Icc a b, |r t| ≤ cut)
    (cost : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      ExpOK (G y - G x) ∧ ‖cexp (G y - G x)‖ ≤ d.cost x y ^ 2)
    (pay : ∀ t ∈ Icc a b, ∀ k' Y, d.Info s (Icc a b) t k' Y →
      ∃ r' G', HasDerivWithinAt r r' (Icc a b) t ∧ HasDerivWithinAt G G' (Icc a b) t ∧
        Priced (r t) r' (d.couple (s t) - r t * d.detune (s t) Y) (G' + 2 * fog t)) :
    d.Step fog z a b := by
  let M t := E (r t) (d.adjusted s z t)
  have nm : NearlyInternalOn M (Icc a b) := ni_E nr p₀.ni_adjusted
  have rate (t) (ht : t ∈ Ioo a b) : ∃ m v, HasDerivAt M m t ∧ HasDerivAt G v t ∧
      m ≤ v * M t ∧ (fog = 0 → |m| ≤ v * M t) := by
    have l := Ioo_subset_Icc_self ht
    have nh := Icc_mem_nhds ht.1 ht.2
    obtain ⟨_, _, i⟩ := p₀.rates l
    obtain ⟨_, _, dr, dG, h⟩ := pay t l _ _ i
    obtain ⟨_, _, _, q, g, dz⟩ := p₀.adjusted_rhs ht i
    refine ⟨_, _, d_E dz (dr.hasDerivAt nh), dG.hasDerivAt nh, ?_⟩
    unfold M
    rw [g, q]
    constructor
    · rw [sub_le_iff_le_add, ← add_mul]
      exact (le_abs_self _).trans (h _)
    · rintro rfl
      simpa using h (d.adjusted s z t)
  have la := left_mem_Icc.mpr p₀.le
  have rb := right_mem_Icc.mpr p₀.le
  have val (t) (ht : t ∈ Icc a b) : 0 ≤ M t ∧ ‖M t‖ = ‖z t‖ ^ 2 := by
    unfold M; rw [← norm_gauge (d.phase (s t)) (z t)]
    exact classifies (hr t ht) _
  constructor
  · have h := nm.exp_compare p₀.le ng (fun x hx => (cost x hx b rb hx.2).1)
      (fun t ht =>
        let ⟨_, _, dm, dg, k, _⟩ := rate t ht
        ⟨_, _, dm, dg, k⟩)
    trop [norm_mono (val b rb).1 h, (val a la).2, (val b rb).2, (cost a la b rb p₀.le).2]
  · intro e
    have h := (nm.exp_compare_both p₀.le ng (fun x hx y hy l => (cost x hx y hy l).1) (by
      intro t ht
      obtain ⟨_, _, dm, dg, _, k⟩ := rate t ht
      exact ⟨_, _, dm, dg, k e⟩)).2
    trop [norm_mono (val a la).1 h, (val a la).2, (val b rb).2, (cost a la b rb p₀.le).2]

end Path
end Tone
end PressureFeedback.ShearAmplifier

end

end OAI.MathematicalPhysics.NavierStokes
