module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Long.ChartsAndJetBoundsForPillow
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DiskBasic
import OAI.Analysis.AsymptoticField.Step
import OAI.Analysis.AsymptoticField.MVT
import OAI.Analysis.AsymptoticField.Param

/-!
# Slow transitions in log radius

Constructing the scalar profile for the modified saddle at a branch
center. Choose the log slope first (plateau of height 3 or 4, transitions
as slow as needed). Two end regions have flat profile: the outer one to
patch directly to the cat, the inner one to regularize on a tiny scale
that the long winding won't reach.
-/

open OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Meridian.Long
open Analysis.AsymptoticField Set Filter
open scoped FastCol Topology

set_option autoImplicit false

section
variable [Scale]

/-! Basic absolute estimates. -/

def Cap (x a : 𝓡) := |x| ≤ a

namespace Cap

variable {x y a b : 𝓡}

lemma nn (h : Cap x a) : 0 ≤ a := (abs_nonneg _).trans h

lemma mono (h : Cap x a) (e : a ≤ b) : Cap x b := le_trans h e

lemma self (h : 0 ≤ x) : Cap x x := (abs_of_nonneg h).le

lemma of_mem (h : x ∈ Icc 0 a) : Cap x a := (self h.1).mono h.2

lemma add (h : Cap x a) (k : Cap y b) : Cap (x + y) (a + b) :=
  (abs_add_le ..).trans (add_le_add h k)

lemma neg (h : Cap x a) : Cap (-x) a := (abs_neg x).le.trans h

lemma sub (h : Cap x a) (k : Cap y b) : Cap (x - y) (a + b) := by
  rw [sub_eq_add_neg]; exact h.add k.neg

lemma mul (h : Cap x a) (k : Cap y b) : Cap (x * y) (a * b) :=
  (abs_mul ..).le.trans (mul_le_mul h k (abs_nonneg _) h.nn)

lemma pow (h : Cap x a) (n : ℕ) : Cap (x ^ n) (a ^ n) :=
  (abs_pow ..).le.trans (pow_le_pow_left₀ (abs_nonneg _) h _)

lemma div (h : Cap x a) (g : 0 ≤ b) : Cap (x / b) (a / b) := by
  rw [Cap, abs_div, abs_of_nonneg g]
  exact div_le_div_of_nonneg_right h g

lemma one : Cap 1 1 := self zero_le_one
lemma two : Cap 2 2 := self zero_le_two

end Cap

open Disk (Fat)

/-- Same cost, up to ordinary constants. -/
def Like (a b : 𝓡) := a ≼ₐ b ∧ b ≼ₐ a

/-- Slowing power: 4 at the blown-up corner, 3 at the others.
Chosen to make the Hamiltonian smooth in pillow charts. -/
def degree : Corner → ℕ
 | none => 4
 | some _ => 3

/-- Outer radius. -/
def radius : 𝓡 := 1 / 1000

lemma radius_fat : Fat radius := by
  unfold radius
  exact ⟨by norm_num, by ptrop, by ptrop⟩

/-- Mesh far finer than reached by the winding. -/
def mesh := clogN⁻¹

lemma mesh_pos : 0 < mesh := inv_pos.mpr clogN_pos
lemma mesh_tiny : mesh ≺ₐ 1 := by unfold mesh; ptrop
lemma mesh_poly : 1 ≼ₚ mesh := by unfold mesh; ptrop
end

/-! ### Choosing the transitions

Smooth a log-slope step over a very wide log-radius interval,
so the first two derivatives of that slope are uniformly tiny.
Choose this width uniformly across scales: the only dependence
on the growth scale should come from the inner cutoff. -/

namespace Corner

open Disk (Fat)

/-- Ordinary bound for step derivatives, uniform in the growth scale. -/
lemma uniform_step_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ [Scale] (s : 𝓡),
      Cap (deriv cstep s) (fixed C) ∧ Cap (deriv (deriv cstep) s) (fixed C) := by
  obtain ⟨a, ha⟩ := cstep_fee 1
  obtain ⟨b, hb⟩ := cstep_fee 2
  refine ⟨max 1 (max a b), lt_max_of_lt_left zero_lt_one, ?_⟩
  intro _ s
  rw [deriv_as_dirDerivWithin cstep, deriv_as_dirDerivWithin]
  constructor
  · exact le_trans (by simpa [cds_cons, cds_nil] using ha s [1] rfl)
      (fixed_le.mpr ((le_max_left a b).trans (le_max_right ..)))
  · exact le_trans (by simpa [cds_cons, cds_nil] using hb s [1, 1] rfl)
      (fixed_le.mpr ((le_max_right a b).trans (le_max_right ..)))

variable [Scale]

def ν : 𝓡 := 1 / (2 * 10 ^ 24)

lemma ν_pos : 0 < ν := by unfold ν; norm_num

def C := fixed uniform_step_bound.choose

/-- Transition speed and width, positive ordinary units in the log-radius variable. -/
def η := min 1 (ν / (8 * C))

lemma b_C : Fat (8 * C) :=
  Disk.Fat.mul ⟨by norm_num, by ptrop, by ptrop⟩ (Disk.fat_fixed uniform_step_bound.choose_spec.1)

lemma b_η : Fat η :=
  Disk.fat_one.min ((show Fat ν from ⟨ν_pos, by unfold ν; ptrop, by unfold ν; ptrop⟩).div b_C)

def w := η⁻¹

lemma b_w : Fat w := b_η.inv

def σ (s) := cstep (s * η)

/-- Smoothed positive part: slopes in [0,1], exactly slope one beyond w. -/
def T (s) := intervalIntegral 0 s σ

lemma regular_σ : Regular σ := by unfold σ; fun_prop

lemma regular_T : Regular T := regular_intervalIntegral_right regular_σ 0

lemma dT (s) : HasDerivAt T (σ s) s := hasDerivAt_intervalIntegral regular_σ.ni 0 s

variable {s a b r : 𝓡}

lemma mvt (h : a ≤ b) : ∃ x ∈ Icc a b, T b - T a = σ x * (b - a) :=
  (regular_T.ni.mono (subset_univ _)).mvt_Icc h fun x _ => dT x

lemma σ₀ (h : s ≤ 0) : σ s = 0 :=
  cstep_zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h b_η.pos.le)

lemma σ₁ (h : w ≤ s) : σ s = 1 :=
  cstep_one_of_one_le ((div_le_iff₀ b_η.pos).mp (by rw [one_div]; exact h))

lemma T₀ (h : s ≤ 0) : T s = 0 := by
  obtain ⟨x, hx, e⟩ := mvt h
  rwa [σ₀ hx.2, zero_mul, show T 0 = 0 by simp [T], zero_sub, neg_eq_zero] at e

def debt := w - T w

lemma T₁ (h : w ≤ s) : T s = s - debt := by
  obtain ⟨x, hx, e⟩ := mvt h
  rw [σ₁ hx.1, one_mul] at e
  unfold debt; linear_combination e

lemma Lipschitz (h : a ≤ b) : T b - T a ∈ Icc 0 (b - a) := by
  obtain ⟨x, -, e⟩ := mvt h
  rw [e]
  have p := sub_nonneg.mpr h
  exact ⟨mul_nonneg (cstep_nonneg _) p, mul_le_of_le_one_left p (cstep_le_one _)⟩

lemma T_cost (h : s ≤ a) (l : Limited a) : Limited (T s) := by
  rcases le_total s 0 with h' | h'
  · rw [T₀ h']; exact limited_zero
  have e := Lipschitz h'
  rw [T₀ le_rfl, sub_zero, sub_zero] at e
  ptrop [e.1, e.2, h, l]

lemma l_debt : Limited debt := b_w.limited.sub (T_cost le_rfl b_w.limited)

/-- Log radii where the two slow transitions end. -/
def lo := clog (2 * mesh) + w
def hi := clog radius

lemma l_hi : Limited hi := radius_fat.limited.clog radius_fat.unit

lemma two : 0 < 2 * mesh := mul_pos zero_lt_two mesh_pos

lemma reach (p : 0 < r) (h : mesh ≺ₐ r) : lo ≤ clog r := by
  have e := Disk.fat_exp b_w.limited
  unfold lo
  rw [← clog_cexp b_w.limited.exp_ok b_w.limited.neg.exp_ok, ← clog_mul two.ne' e.ne]
  exact clog_le_clog (mul_pos two e.pos) (by ptrop [p, h, e.limited])

lemma gap : lo ≤ hi := reach radius_fat.pos (by ptrop [mesh_tiny, radius_fat.unit])

/-- Log γ (before raising to the slowdown power).
Difference of two smoothed positive parts, so exactly linear
on each of the plateau/core regions. -/
def L (s) := T (lo - s) - T (hi - s)

lemma depth (s) : -L s ∈ Icc 0 (hi - lo) := by
  have h := Lipschitz (sub_le_sub_right gap s)
  simpa only [L, neg_sub, sub_sub_sub_cancel_right] using h

lemma nonpos (s) : L s ≤ 0 := neg_nonneg.mp (depth s).1

lemma ok (s) : ExpOK (L s) := ExpOK.zero.mono (nonpos s)

lemma unit (s) : cexp (L s) ∈ Ioc (0 : 𝓡) 1 := by
  have p := l_hi.exp_ok.add ((expOK_neg_clog (2 * mesh)).add b_w.limited.neg.exp_ok)
  refine ⟨cexp_pos (ok s) (p.mono ((depth s).2.trans_eq ?_)), ?_⟩
  · simp only [lo, sub_eq_add_neg, neg_add]
  · exact cexp_zero ▸ cexp_le_cexp ExpOK.zero (nonpos s)

lemma adjust (h : r ∈ Icc mesh 1) : Limited (L (clog r) - clog r) := by
  have p := mesh_pos.trans_le h.1
  have a : Limited (T (lo - clog r)) := by
    have f : Fat (2 : 𝓡) := ⟨zero_lt_two, by ptrop, by ptrop⟩
    apply T_cost _ ((f.limited.clog f.unit).add b_w.limited)
    rw [lo, clog_mul two_ne_zero mesh_pos.ne']
    linear_combination clog_le_clog mesh_pos h.1
  have b : Limited (T (hi - clog r) + clog r) := by
    rcases le_total (hi - clog r) w with s | s
    · have u := clog_le_clog p h.2
      rw [clog_one] at u
      refine (T_cost s b_w.limited).add ((l_hi.sub b_w.limited).mono ?_)
      rw [cmag_real, cmag_real]
      exact abs_le_abs_of_nonpos u (sub_le_comm.mp s)
    rw [T₁ s, sub_right_comm, sub_add_cancel]
    exact l_hi.sub l_debt
  rw [L, sub_sub]; exact a.sub b

def wave (f : 𝓡 → 𝓡) s := f ((hi - s) * η) - f ((lo - s) * η)

lemma wave_eq (s) : wave cstep s = σ (hi - s) - σ (lo - s) := rfl

/-! ### The profile -/

variable (i : Corner)

/-- γ as a function of log-radius. -/
def g (s) := cexp (L s) ^ degree i
/-- Logarithmic slope, and its first two derivatives. -/
def m (s) := degree i * wave cstep s
def n (s) := degree i * (wave (deriv cstep) s * -η)
def t (s) := degree i * ((wave (deriv (deriv cstep)) s * -η) * -η)

lemma g_mem (s) : i.g s ∈ Ioc (0 : 𝓡) 1 :=
  ⟨pow_pos (unit s).1 _, pow_le_one₀ (unit s).1.le (unit s).2⟩

lemma factor (p : 0 < r) (h : Limited a) (e : L (clog r) = a + clog r) :
    i.g (clog r) = cexp a ^ degree i * r ^ degree i := by
  rw [g, e, cexp_add h.exp_ok (expOK_clog _), cexp_clog p, mul_pow]

lemma like (h : r ∈ Icc mesh 1) : Like (i.g (clog r)) (r ^ degree i) := by
  rw [i.factor (mesh_pos.trans_le h.1) (adjust h) (sub_add_cancel ..).symm]
  have b := (Disk.fat_exp (adjust h)).pow (degree i)
  exact ⟨by ptrop [b.limited], by ptrop [b.unit]⟩

lemma flats (h : s ≤ clog (2 * mesh)) : L s = lo - hi ∧ i.m s = 0 := by
  have p : w ≤ lo - s := (le_sub_iff_add_le').mpr (add_le_add_left h w)
  have q := p.trans (sub_le_sub_right gap s)
  rw [L, T₁ p, T₁ q, m, wave_eq, σ₁ p, σ₁ q]
  simp

lemma inner (p : 0 < r) (h : r ≤ 2 * mesh) :
    i.g (clog r) = i.g (clog mesh) ∧ i.m (clog r) = 0 := by
  obtain ⟨a, b⟩ := i.flats (clog_le_clog p h)
  have e := i.flats (clog_le_clog mesh_pos (by linear_combination mesh_pos.le))
  exact ⟨by rw [g, g, a, e.1], b⟩

lemma law (h : lo ≤ s) :
    L s = -T (hi - s) ∧ i.m s = degree i * σ (hi - s) := by
  rw [L, m, wave_eq, T₀ (sub_nonpos.mpr h), σ₀ (sub_nonpos.mpr h)]
  simp

lemma last (h : hi ≤ s) : i.g s = 1 ∧ i.m s = 0 := by
  obtain ⟨a, b⟩ := i.law (gap.trans h)
  rw [g, a, b, T₀ (sub_nonpos.mpr h), σ₀ (sub_nonpos.mpr h)]
  simp

def core := cexp (hi - w)
def K := cexp (debt - hi) ^ degree i

lemma core_fat : Fat core := Disk.fat_exp (l_hi.sub b_w.limited)

lemma K_fat : Fat i.K := (Disk.fat_exp (l_debt.sub l_hi)).pow _

/-- Exact power beyond mesh out to a positive ordinary radius. -/
lemma power (p : 0 < r) (h : mesh ≺ₐ r) (u : r ≤ core) :
    i.g (clog r) = i.K * r ^ degree i ∧ i.m (clog r) = degree i := by
  have f := l_hi.sub b_w.limited
  have q := clog_le_clog p u
  rw [core, clog_cexp f.exp_ok f.neg.exp_ok] at q
  have v := le_sub_comm.mp q
  obtain ⟨a, b⟩ := i.law (reach p h)
  exact ⟨i.factor p (l_debt.sub l_hi) (by rw [a, T₁ v]; abel), by rw [b, σ₁ v, mul_one]⟩

/-! ### Derivatives -/

lemma regular_L : Regular L := by
  have h := regular_T
  unfold L; fun_prop

lemma dL (s) : HasDerivAt L (wave cstep s) s := by
  have d x := (dT _).comp s ((hasDerivAt_id' s).const_sub x)
  exact ((d lo).sub (d hi)).congr_deriv (by rw [wave_eq, mul_neg_one, mul_neg_one, neg_sub_neg])

lemma regular_g : Regular i.g := (regular_L.cexp fun _ _ => ok _).pow _

lemma dg (s) : HasDerivAt i.g (i.g s * i.m s) s := by
  refine (((hasDerivAt_cexp (ok s)).comp s (dL s)).pow _).congr_deriv ?_
  rw [g, m]
  simp only [Function.comp_apply]
  rw [← mul_assoc, mul_assoc _ (_ ^ _) (cexp _), ← pow_succ,
    Nat.sub_add_cancel (by cases i <;> simp [degree])]
  ac_rfl

lemma dwave {f} (h : Regular f) (s) : HasDerivAt (wave f) (wave (deriv f) s * -η) s := by
  have d x :=
    (h.regAt univ_mem).diff.hasDerivAt.comp s (((hasDerivAt_id' s).const_sub x).mul_const η)
  exact ((d hi).sub (d lo)).congr_deriv (by rw [wave, neg_one_mul, ← sub_mul])

lemma regular_m : Regular i.m := by unfold m wave; fun_prop

lemma dm (s) : HasDerivAt i.m (i.n s) s :=
  (dwave regular_cstep s).const_mul _

lemma dn (s) : HasDerivAt i.n (i.t s) s := by
  have h : Regular (deriv cstep) :=
    deriv_as_dirDerivWithin cstep ▸ regular_cstep.cd uniqueDiffOn_univ 1
  exact ((dwave h s).mul_const _).const_mul _

lemma k : (degree i : 𝓡) ∈ Icc (0 : 𝓡) 4 := by cases i <;> norm_num [degree]

lemma m_mem (s) : i.m s ∈ Icc (0 : 𝓡) 4 := by
  have h := mul_le_mul_of_nonneg_right (sub_le_sub_right gap s) b_η.pos.le
  exact ⟨mul_nonneg i.k.1 (sub_nonneg.mpr (monotone_cstep h)),
    (mul_le_of_le_one_right i.k.1 ((sub_le_self _ (cstep_nonneg _)).trans
      (cstep_le_one _))).trans i.k.2⟩

lemma cap {v} (h : Cap v (C + C)) :
    Cap (degree i * (v * -η)) ν :=
  ((Cap.of_mem i.k).mul (h.mul (Cap.self b_η.pos.le).neg)).mono (by
    have p : 8 * C * η ≤ ν := (le_div_iff₀' b_C.pos).mp (min_le_right ..)
    linear_combination p)

lemma cap_n (s) : Cap (i.n s) ν :=
  have h := uniform_step_bound.choose_spec.2
  i.cap ((h _).1.sub (h _).1)

lemma cap_t (s) : Cap (i.t s) ν := by
  apply i.cap
  have h := uniform_step_bound.choose_spec.2
  exact (((h _).2.sub (h _).2).mul
    (Cap.of_mem ⟨b_η.pos.le, min_le_left ..⟩).neg).mono (mul_one _).le

lemma jet_wave (s) : VJet .arch (VScale.arch.ball 1) (wave cstep) s 1 := by
  have i : VJetOffset .arch (VScale.arch.ball 1) (fun s => s) s 1 := .id Subset.rfl
  have h (x) : VJetOffset .arch (VScale.arch.ball 1) (fun s => (x - s) * η) s 1 := by
    simp_rw [mul_comm _ η]
    exact (((VJetOffset.const x).sub i).const_smul η).mono (by ptrop [b_η.limited])
  exact (h hi).cstep.sub (h lo).cstep

lemma jet_m (s) : VJet .arch (VScale.arch.ball 1) i.m s 1 :=
  ((VJet.const (A := 1) (by ptrop [i.k.1, i.k.2])).mul (jet_wave s)).mono (by ptrop)

lemma jet_g (s) : VJet .arch (VScale.arch.ball 1) i.g s (i.g s) := by
  have h : VJetOffset .arch (VScale.arch.ball 1) L s 1 := by
    refine .of_dirDerivWithin (regular_L.regAt univ_mem) fun x hx => ?_
    refine (((VJet.const hx).mul (jet_wave s)).mono (by ptrop)).congr ?_
    exact Eventually.of_forall fun y => by rw [dirDerivWithin_univ, (dL y).hasFDerivAt.fderiv]; rfl
  exact (h.cexp (ok s)).pow _

/-- The transitions are slow enough that `g` and `m` can't both be large.
Use that g(m²+2ν) is nondecreasing. -/
lemma gentle (s) : i.g s * i.m s ≤ 1 / 10 ^ 12 := by
  let f x := i.g x * (i.m x ^ 2 + 2 * ν)
  let z := max s hi
  have hn : NearlyInternal f := i.regular_g.ni.mul ((i.regular_m.ni.pow 2).add (.const _))
  have h : f s ≤ f z := by
    apply (hn.mono (subset_univ _)).le_of_deriv_nonneg (le_max_left ..)
    intro x _
    have p := neg_le_iff_add_nonneg.mp (abs_le.mp (i.cap_n x)).1
    refine ⟨i.g x * i.m x * (i.m x ^ 2 + 2 * (i.n x + ν)), ?_,
      mul_nonneg (mul_nonneg (i.g_mem _).1.le (i.m_mem _).1) (by positivity)⟩
    exact ((i.dg x).mul (((i.dm x).pow 2).add_const (2 * ν))).congr_deriv (by norm_num; ring)
  obtain ⟨a, b⟩ := i.last (show hi ≤ z from le_max_right ..)
  unfold f ν at h
  rw [a, b] at h
  have e := mul_nonneg (i.g_mem s).1.le (sq_nonneg (i.m s - 1 / 10 ^ 12))
  linear_combination (10 ^ 12 / 2) * (h + e)

end Corner
end HarmonicTransfer.Meridian.Long

end

end OAI.MathematicalPhysics.NavierStokes
