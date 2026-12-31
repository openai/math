module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ClockAgreement.Circuit
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PathStudio
import OAI.Analysis.AsymptoticField.Periodic
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SupplementaryPaths.Certify
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.StaticDataCompatibility
import OAI.Analysis.AsymptoticField.ChangeOfChart


open OAI.Analysis.AsymptoticField PlanarIsometry
open SeparatedParameters
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ClockAgreement

open Analysis.AsymptoticField MovingDomain SupplementaryPaths LayerMatching WaveMatch Real Set
open NonlinearStack (Banner Terms tax)
open scoped FastCol Matrix
set_option autoImplicit false

variable [Scale]

/-! ## Buying arbitrary gaps -/

structure Quiet (d P : ℝ) (n : ℕ) (t : Terms 127) : Prop where
  ok : t.OK
  price (i) : t.p i = P
  cost (j) : 0 < t.a j
  pos (j) : 0 < t.ell j
  low (j) : ‖t.ell j‖ * d ^ 3 ≤ exp (-t.a j - n)
  ratio {k j} : k < j → ‖t.ell j‖ * ((‖t.ell k‖)⁻¹ * d ^ 3) ≤ exp (-t.a j - n)

/-- Precision losses set on a linear ladder, dropping 100 taxes per
slot. Log frequency gaps larger than even the top rung, paying
additionally for the tilt and the desired sample factor. -/
lemma buy {d P : ℝ} (d1 : 1 ≤ d) (hp : 0 < P) (n : ℕ) :
    ∃ t, Quiet d P n t := by
  let C := tax P
  let a (i : Node) := 12900000 + (128 - (i.val : ℝ)) * (100 * C)
  let G := log (d ^ 3) + a 0 + n
  let w (i : Node) := ((i.val : ℝ) + 1) * G
  have c : 0 ≤ 100 * C := by unfold C tax; positivity
  have floor i : 12900000 ≤ a i := le_add_of_nonneg_right (mul_nonneg
    (sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_lt_succ i.isLt))) c)
  have peak i : a i ≤ a 0 := by
    unfold a
    rw [Fin.val_zero]
    gcongr
    exact Nat.zero_le _
  have fall (i : Slot) : a i.succ + 100 * C = a i.castSucc := by
    unfold a; simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring
  have ap i : 0 < a i := lt_of_lt_of_le (by norm_num) (floor i)
  have g : a 0 ≤ G :=
    le_add_of_nonneg_left (log_nonneg (one_le_pow₀ d1)) |>.trans
      (le_add_of_nonneg_right (Nat.cast_nonneg n))
  have rise {k j : Node} (h : k < j) : G ≤ w j - w k := by
    rw [show w j - w k = ((j.val : ℝ) - k.val) * G from by unfold w; ring]
    exact le_mul_of_one_le_left ((ap 0).le.trans g) (le_sub_iff_add_le'.mpr (by
      exact_mod_cast (show k.val + 1 ≤ j.val from h)))
  let t : Terms 127 := ⟨fun j => cpowN (-w j), w, a, fun i => a i.castSucc, fun _ => P, 1⟩
  have ell j : ‖t.ell j‖ = exp (-w j) := norm_cpowN _
  have ld : exp (log (d ^ 3)) = d ^ 3 := exp_log (pow_pos (zero_lt_one.trans_le d1) 3)
  refine ⟨t, ⟨ell, fun _ => hp, zero_lt_one, ?_, ?_, fun _ => le_rfl, ?_⟩,
    fun _ => rfl, ap, fun _ => cpowN_pos _, ?_, ?_⟩
  · intro i
    exact le_trans (by norm_num [Terms.total, t]) (floor i)
  · intro i
    change a i.succ + 50 * C ≤ _
    exact (add_le_add_right (by linarith only [c]) _).trans (fall i).le
  · intro i
    exact (fall i).le.trans (((peak _).trans g).trans (rise Fin.castSucc_lt_succ))
  · intro j
    have r : G ≤ w j := le_mul_of_one_le_left ((ap 0).le.trans g)
      (le_add_of_nonneg_left (Nat.cast_nonneg _))
    rw [ell, ← ld, ← exp_add, exp_le_exp]
    change _ ≤ -a j - n
    unfold G at r
    linarith only [peak j, r]
  · intro k j h
    have r := rise h
    rw [ell, ell, ← exp_neg, ← ld, ← exp_add, ← exp_add, exp_le_exp]
    change _ ≤ -a j - n
    unfold G at r
    linarith only [peak j, r]

/-! ## Test normalizations -/

namespace Test
variable {c : Comparison} (s : Test c)

lemma hor_pos : 0 < ‖hor s.k‖ := by
  by_contra! a
  have b := le_antisymm a (norm_nonneg _)
  have d := s.ok.slope
  rw [b, mul_zero] at d
  apply s.ok.nonzero
  apply norm_le_zero_iff.mp
  rw [norm_asymptoticVector3]
  exact max_le a d

def normal := (Geo.rod ‖hor s.k‖)⁻¹ • s.k

lemma unit : ‖hor s.normal‖ = 1 := by
  rw [normal, map_smul, norm_smul, norm_inv, Geo.norm_rod s.hor_pos,
    inv_mul_cancel₀ s.hor_pos.ne']

lemma vert : ‖s.normal 2‖ ≤ c.tilt := by
  rw [normal, Pi.smul_apply, norm_smul, norm_inv, Geo.norm_rod s.hor_pos]
  exact (inv_mul_le_iff₀ s.hor_pos).mpr (by rw [mul_comm]; exact s.ok.slope)

lemma orth {u} (h : s.k ⬝ᵥ u = 0) : s.normal ⬝ᵥ u = 0 := by
  rw [normal, smul_dotProduct, h, smul_zero]

/-- Spin increment is a multiple of the horizontal response of unit norm
`normal × e₃`. -/
lemma voice : ∃ a : 𝓡, s.k ⨯₃ s.g = ![a * s.normal 1, -(a * s.normal 0), 0] ∧
    ‖a‖ ≤ c.fee := by
  let v := s.normal ⨯₃ asymptoticUnitVec 2
  have e : v = ![s.normal 1, -s.normal 0, 0] := by
    simp [v, cross_apply, asymptoticUnitVec]
  have unit : ‖v‖ = 1 := by
    rw [e, norm_asymptoticVector3, norm_asymptoticVector2]
    simpa [norm_asymptoticVector2, max_comm] using s.unit
  have h : v ⨯₃ (s.k ⨯₃ s.g) = 0 := by
    dsimp only [v]
    rw [cross_cross_eq_smul_sub_smul, s.orth (dot_self_cross ..)]
    simp [asymptoticUnitVec, s.ok.planar]
  obtain ⟨a, ha⟩ := exists_smul_of_cross_zero
    (norm_pos_iff.mp (unit.symm ▸ zero_lt_one)) h
  refine ⟨a, ?_, le_trans ?_ s.ok.size⟩
  · rw [← ha, e]
    ext i; fin_cases i <;> simp
  · rw [← ha, norm_smul, unit, mul_one]

end Test

/-! ## The probe -/
variable [p : Params]

/-- Settings for the comparison: Studio, gates, depth, horizontal
rate and log price. -/
structure Room where
  s : Studio
  deep : ℕ
  shallow : ℕ
  d : ℝ
  H : ℝ
  P : ℝ

namespace Room
variable (r : Room)

def pair : PathPair := ⟨r.s.c, r.deep, r.shallow, r.d, exp r.P⟩

structure Ready (w ε : ℝ) : Prop where
  layout : r.pair.Layout w ε
  depth {i} : i ≤ r.shallow → r.d ≤ r.s.R i
  expanse : widths r.d r.H ⊆ r.s.box
  verify : r.s.Verified
  matchUp : Tested r.s.c r.s.R r.s.G r.s.Ω
  lower : exp (p.B 303) ≤ r.H
  upper : r.H ≤ exp r.P
  pays : Studio.Pays r.d r.P
  margin : 100000 * p.B 299 ≤ r.P

end Room

/-- Inputs for a record: settings, observation point, launch
potential and program, with certificates as above and a core
for the launch potential. -/
structure Probe where
  r : Room
  x : AsymptoticVector3
  seed : AsymptoticVector3 → 𝓡
  prog : Program r.pair
  w : ℝ
  ε : ℝ
  ready : r.Ready w ε
  mem : x ∈ r.s.Ω
  K : Set AsymptoticVector3
  inset : MovingDomain.Inset r.s.Ω K
  base : Ground K r.d r.H (exp r.P) seed

namespace Probe
variable (e : Probe)

def seedSet := e.K ∪ {e.x}

/-- Badge with enough room also for the envelope centered at x. -/
def z : Badge :=
  ⟨e.r.d, e.r.H, p.B 299, e.r.P, e.r.s.Ω, e.r.s.grow e.seedSet⟩

lemma backed : e.r.s.Backed e.z e.z.K :=
  have s : MovingDomain.Inset e.r.s.Ω e.seedSet :=
    e.inset.union (Inset.of_kSet kSet_singleton (singleton_subset_iff.mpr e.mem))
  have k := e.ready.verify.grow s
  ⟨⟨rfl, e.ready.lower, e.ready.upper, e.ready.pays, k.inset⟩, subset_rfl, k, subset_rfl⟩

lemma ground : e.z.Base e.seed :=
  ⟨e.base.reg, (e.base.supp.trans subset_union_left).trans (e.ready.verify.subset_grow _),
    e.base.jet⟩

lemma costs : e.z.Costs := e.backed.costs e.ready.verify
lemma hd : 0 < e.r.d := e.costs.d_pos
lemma hh : 0 < e.r.H := e.costs.H_pos
lemma h1 : 1 ≤ e.r.H := (one_le_exp_iff.mpr (p.B_pos _).le).trans e.ready.lower
lemma d1 : 1 ≤ e.r.d := (one_le_exp_iff.mpr (p.B_pos _).le).trans e.costs.ad

lemma cube : 1 ≤ e.r.d ^ 3 := one_le_pow₀ e.d1
lemma head : e.r.H ≤ e.r.d ^ 3 := e.costs.hd.trans (pow_le_pow_right₀ e.d1 (by decide))

/-! ## The probes at sample n -/

variable (n : ℕ)
def terms := (buy e.d1 e.costs.p n).choose
lemma quiet : Quiet e.r.d e.r.P n (e.terms n) := (buy e.d1 e.costs.p n).choose_spec

def dx (j) := Geo.rod (tariffRate e.r.d e.r.H j)

def core : Set AsymptoticVector3 := {y | ‖e.dx * (y - e.x)‖ ≤ 1}

def wave (k : Slot) := ((e.terms n).ell k.castSucc)⁻¹ • (e.prog k).normal

def phase (k) (y) := e.wave n k ⬝ᵥ (y - e.x)

/-- One angle per stroke, empty gates (no extra symmetry).
Linear phases centered at x; after scaling each gradient by
its wavelength, it's the normalized direction of its stroke. -/
def b : Banner Slot 127 where
  W := e.r.s.Ω
  dx := e.dx
  da _ := 1
  slot := id
  ell := (e.terms n).ell
  theta y k := e.phase n k y
  grad k _ := e.wave n k
  core := e.core
  gate _ _ := ∅

lemma rates (j) : ‖e.dx j‖ = tariffRate e.r.d e.r.H j :=
  Geo.norm_rod (tariffRate.pos e.hd e.hh j)

lemma cushion {y} (hy : ‖e.dx * y‖ ≤ 1) : y ∈ e.r.s.box :=
  e.ready.expanse (cap_widths e.hd e.hh (fun _ => (e.rates _).ge) hy)

lemma nested : e.core ⊆ e.z.K := by
  intro y hy
  have xk := e.ready.verify.subset_grow e.seedSet (Or.inr (mem_singleton e.x))
  simpa using e.backed.core.stable xk (e.cushion hy)

lemma center (k) : e.phase n k e.x = 0 := by simp [phase]

lemma phase_regular (k) : Regular (e.phase n k) :=
  (RegularOn.const _).dot (RegularOn.id.sub (RegularOn.const _))

lemma phase_cd (k y u) : HasRegularDerivAlongAt y u (e.phase n k) (e.wave n k ⬝ᵥ u) :=
  ((HasRegularDerivAlongAt.const _).dot
    (HasRegularDerivAlongAt.id.sub (HasRegularDerivAlongAt.const _))).of_eq (by simp)

lemma phase_grad (k y i) : HasRegularDerivAlongAt y
    (asymptoticUnitVec i) (e.phase n k) (e.wave n k i) :=
  (e.phase_cd n k y _).of_eq (by simp [asymptoticUnitVec])

lemma lift (k D) : (e.b n).Lift k D := by
  refine ⟨_, (e.phase_regular n k).mono (subset_univ _), ?_,
    fun y _ i => (e.phase_grad n k y i).eqn.symm⟩
  intro x _
  change e.phase n k x - _ ∈ _
  rw [sub_self]
  exact cInt.zero_mem

lemma ok : (e.b n).OK where
  dx _ := cpowN_pos _
  da _ := zero_lt_one
  w_add hx hy := e.ready.verify.stable hx (e.cushion hy.le)
  ne := ⟨_, e.mem⟩
  lift k := ⟨fun _ => e.r.s.Ω, subset_iUnion (fun _ : ℕ => e.r.s.Ω) 0,
    fun _ => ⟨e.ready.verify.op, e.lift n k _⟩⟩
  reg _ := RegularOn.const _
  jet _ := ⟨_, fun _ _ => JetBound.const _⟩
  ell := (e.quiet n).pos
  core := by
    apply e.ready.verify.op.isOpen.sdiff
    exact isClosed_le
      (continuous_const.mul (continuous_id'.sub continuous_const)).norm continuous_const
  shift _ h := h.elim
  gate _ _ := by simp [b]
  cylinder _ h := h.elim

/-! ## Phase bounds -/

abbrev ell := (e.b n).ell
def freq (i : Slot) := ‖e.ell n i.castSucc‖⁻¹

lemma ne (j) : e.ell n j ≠ 0 := ((e.quiet n).pos _).ne'

lemma freq_pos (i) : 0 < e.freq n i := inv_pos.mpr (norm_pos_iff.mpr (e.ne n _))

lemma scale (k) : (e.ell n k.castSucc) • e.wave n k = (e.prog k).normal :=
  smul_inv_smul₀ (e.ne n _) _

lemma hor_freq (i) : ‖hor (e.wave n i)‖ = e.freq n i := by
  rw [wave, map_smul, norm_smul, norm_inv, (e.prog i).unit, mul_one]; rfl

lemma full (i) : ‖e.wave n i‖ ≤ e.freq n i * e.r.d ^ 3 := by
  rw [wave, norm_smul, norm_inv]
  refine mul_le_mul_of_nonneg_left ?_ (e.freq_pos n i).le
  rw [norm_asymptoticVector3, (e.prog i).unit]
  exact max_le e.cube (e.prog i).vert

def tiny (j) := exp (-(e.terms n).a j - n)

lemma faint (j) : e.tiny n j < 1 := exp_lt_one_iff.mpr (sub_neg.mpr
  ((neg_neg_of_pos ((e.quiet n).cost j)).trans_le (Nat.cast_nonneg n)))

lemma faint_n (j) : e.tiny n j ≤ exp (-(n : ℝ)) := exp_le_exp.mpr
  (by linarith only [(e.quiet n).cost j])

lemma small (j) : ‖e.ell n j‖ ≤ e.tiny n j :=
  (le_mul_of_one_le_right (norm_nonneg _) e.cube).trans ((e.quiet n).low j)

lemma earlier {k i : Slot} (h : k < i) :
    ‖e.ell n i.castSucc‖ * ‖e.wave n k‖ ≤ e.tiny n i.castSucc :=
  (mul_le_mul_of_nonneg_left (e.full n k) (norm_nonneg _)).trans
    ((e.quiet n).ratio (Fin.castSucc_lt_castSucc_iff.mpr h))

lemma faster (i) : e.r.H < e.freq n i := by
  refine e.head.trans_lt ?_
  rw [freq, lt_inv_comm₀ (pow_pos e.hd _) (norm_pos_iff.mpr (e.ne n _)),
    ← one_div, lt_div_iff₀ (pow_pos e.hd _)]
  exact lt_of_le_of_lt ((e.quiet n).low _) (e.faint n _)

lemma slow (i : Slot) : (e.b n).Slow (e.b n).dx 1 i ((e.terms n).a i.castSucc) := by
  have small : e.tiny n i.castSucc ≤ exp (-(e.terms n).a i.castSucc) :=
    exp_le_exp.mpr (sub_le_self _ (Nat.cast_nonneg n))
  refine ⟨(e.quiet n).cost _, ?_, ?_⟩
  · intro j
    rw [Banner.diag_one, mul_one, norm_mul]
    refine le_trans ?_ (((e.quiet n).low _).trans small)
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    change ‖e.dx j‖ ≤ _
    rw [e.rates, tariffRate]
    split
    · exact pow_le_pow_right₀ e.d1 (by decide)
    · exact e.head
  · intro k j h x hx
    rw [Banner.diag_one, mul_one, show (e.b n).da k = 1 from rfl, norm_one, mul_one]
    exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (norm_nonneg _)).trans
      ((e.earlier n h).trans small)

/-! ## Pitch tests -/

def overtone (m : Slot → 𝓡) := ∑ k, m k • e.wave n k

/-- The last nonzero harmonic dominates horizontally. -/
lemma harmonic {m : Slot → 𝓡} (ne : m ≠ 0) (int : ∀ k, m k ∈ cInt)
    (h : ∀ k, ‖m k‖ ≤ ‖(e.b n).da k‖) :
    ∃ i, m i ≠ 0 ∧ ‖hor (e.overtone n m)‖ = e.freq n i ∧
      ‖e.overtone n m‖ ≤ e.freq n i * e.r.d ^ 3 := by
  have h1 k : ‖m k‖ ≤ 1 := (h k).trans norm_one.le
  obtain ⟨i, nz, hi⟩ := Set.exists_max_image _ id (Set.toFinite _)
    (Function.support_nonempty_iff.mpr ne)
  have unit : ‖m i‖ = 1 := le_antisymm (h1 _) (one_le_norm_int (int _) nz)
  have low : ‖e.overtone n m - m i • e.wave n i‖ < e.freq n i := by
    have zero : ‖(0 : AsymptoticVector3)‖ < e.freq n i := (norm_zero).trans_lt (e.freq_pos n i)
    rw [overtone, ← Finset.sum_erase_eq_sub (h := Finset.mem_univ i)]
    refine Finset.sum_induction _ (fun v => ‖v‖ < _) (fun _ _ => um_add_lt) zero (fun k hk => ?_)
    by_cases z : m k = 0
    · rwa [z, zero_smul]
    rw [norm_smul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (h1 k)).trans_lt
    rw [freq, ← one_div, lt_div_iff₀' (norm_pos_iff.mpr (e.ne n _))]
    exact (e.earlier n ((hi k z).lt_of_ne (Finset.mem_erase.mp hk).1)).trans_lt (e.faint n _)
  refine ⟨i, nz, um_eq (y := hor (m i • e.wave n i)) ?_ ?_, ?_⟩
  · rw [map_smul, norm_smul, unit, one_mul, e.hor_freq]
  · rw [← map_sub]
    exact (norm_hor_le _).trans_lt low
  · exact um_transfer (um_smul_left (h1 _) (e.full n i)) low.le
      (le_mul_of_one_le_right (e.freq_pos n i).le e.cube)

lemma ticket : Ticket (e.b n) e.r.d e.r.H where
  lift k _ _ := e.lift n k _
  boxes hx y hy := by
    simpa [b] using e.ready.verify.stable hx (e.ready.expanse hy)
  pitch := by
    obtain ⟨C, cap⟩ := (Set.finite_range (e.freq n)).bddAbove
    refine ⟨C, fun _ _ m i h => ?_⟩
    change OkSlope _ _ _ _ (fun _ => e.overtone n m)
    by_cases z : m = 0
    · rw [z, show e.overtone n 0 = 0 by simp [overtone]]
      exact Or.inl fun _ _ => ⟨(JetBound.const (hor 0)).mono (by simpa using e.hh.le),
        (JetBound.const _).mono (by simpa using sq_nonneg e.r.d)⟩
    obtain ⟨j, _, a, d⟩ := e.harmonic n z i h
    exact Or.inr ⟨_, ⟨e.faster n j, cap (mem_range_self j)⟩,
      fun _ _ => ⟨(JetBound.const _).mono a.le,
        (JetBound.const _).mono ((norm_le_pi_norm _ _).trans d)⟩,
      fun _ _ => a⟩

lemma normal_load (k j) : ‖(e.prog k).normal j‖ ≤ load e.r.d j := by
  have a := (e.prog k).unit
  rw [norm_asymptoticVector2, hor_zero, hor_one] at a
  fin_cases j
  · exact (le_max_left ..).trans a.le
  · exact (le_max_right ..).trans a.le
  · exact (e.prog k).vert

lemma crew (i) : Crew (e.b n) e.r.d i e.z.g where
  angle _ _ := norm_one.le.trans (one_le_exp_iff.mpr e.costs.gp.le)
  grad k hk _ _ j := by
    obtain rfl : k = i := hk
    change ‖(e.ell n k.castSucc • e.wave n k) j‖ ≤ _
    rw [e.scale]
    rw [← one_mul ‖_‖]
    exact mul_le_mul (one_le_exp_iff.mpr e.costs.gp.le) (e.normal_load k j)
      (norm_nonneg _) (exp_pos _).le
  variation k _ _ _ _ _ j := by
    simpa [b] using mul_nonneg (exp_pos (-100 * e.z.g)).le ((norm_nonneg _).trans (e.normal_load k j))
  min_pitch m ne int s h x _ _ _ := by
    obtain ⟨k, nz, a, _⟩ := e.harmonic n ne int h
    obtain rfl : k = i := by_contradiction (fun u => nz (s k u))
    have low : exp (-e.z.g) ≤ ‖hor (pitch (e.b n) k m x)‖ := by
      change _ ≤ ‖hor (e.ell n k.castSucc • e.overtone n m)‖
      rw [map_smul, norm_smul, a, freq, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (e.ne n _))]
      exact exp_le_one_iff.mpr (neg_nonpos.mpr e.costs.gp.le)
    rw [norm_asymptoticVector2, hor_zero, hor_one, le_max_iff] at low
    exact low.elim (fun a => ⟨0, by decide, a⟩) (fun a => ⟨1, by decide, a⟩)

/-! ## Certification -/
lemma warrant : Warrant (e.b n) e.r.d e.z.g e.r.P where
  ok := e.ok n
  open_W := e.ready.verify.op
  inset := e.backed.inset.right e.nested
  angles := by rw [Fintype.card_fin]
  slots := by decide
  dx j := by
    change 1 ≤ ‖e.dx j‖
    rw [e.rates, tariffRate]
    split
    · exact one_le_pow₀ e.d1
    · exact e.h1
  da _ := norm_one.ge
  D_pos := e.hd
  ell j := (e.small n j).trans (e.faint n j).le
  terms :=
    let q := e.quiet n
    ⟨_, q.ok, rfl, e.slow n, fun i =>
      ⟨_, le_rfl, e.ready.margin.trans (q.price i).ge, e.ready.margin, e.crew n i⟩⟩

theorem certified : e.z.Ready (e.b n) where
  toCosts := e.costs
  sub := subset_rfl
  core := e.nested
  horiz_eq i h := (e.rates i).trans (ite_eq_right h)
  vert := (e.rates 2).le
  warrant := ⟨_, le_rfl, e.warrant n⟩
  ticket := e.ticket n

/-! ## Sinusoid -/

local notation "τ" => (2 * cpi)

omit p in
lemma oscillates (a u : 𝓡) :
    intervalIntegral 0 1 (fun t => a * csin (τ * (u + t))) = 0 := by
  let f t := (-a / τ) * ccos (τ * (u + t))
  have r : RegularOn f (uIcc 0 1) :=
    (RegularOn.const _).mul ((RegularOn.const _).mul ((RegularOn.const _).add .id)).ccos
  have d t : HasRegularDerivAlongAt t 1 f (a * csin (τ * (u + t))) := by
    refine ((HasRegularDerivAlongAt.const _).mul ((HasRegularDerivAlongAt.const _).mul
      ((HasRegularDerivAlongAt.const _).add .id)).ccos).of_eq ?_
    simp only [zero_mul, zero_add, mul_one]
    rw [mul_comm (-csin _), ← mul_assoc, div_mul_cancel₀ _ two_mul_cpi_pos.ne',
      neg_mul_neg]
  rw [intervalIntegral_eq_sub r.ni (fun t _ => (d t).hasDerivAt.hasDerivWithinAt)]
  simp only [f, mul_zero, add_zero, mul_add, mul_one]
  rw [ccos_periodic, sub_self]

/-! ## Envelope and amplitude -/

def window := (exists_ballMask (e.dx * e.x) zero_lt_one).choose

lemma mask : BallMask (e.dx * e.x) 1 e.window :=
  (exists_ballMask _ zero_lt_one).choose_spec

def bump (y) := e.window (e.dx * y)

lemma heart : e.bump e.x = 1 := e.mask.near (by simp)

lemma boundary {y} (h : e.bump y ≠ 0) : y ∈ e.core := by
  change ‖e.dx * (y - _)‖ ≤ _
  rw [mul_sub]; exact e.mask.small h

open ContinuousLinearMap

lemma bump_regular : Regular e.bump :=
  e.mask.reg.comp (RegularOn.id.clm (mul 𝓡 _ e.dx)) (mapsTo_univ ..)

lemma bump_jet (x) : JetBound (e.b n).dirs (fun z => e.bump z.1) x 1 := by
  refine (e.mask.jetNorm _).comp_linear
    ((mul 𝓡 _ e.dx).comp (fst 𝓡 AsymptoticVector3 (Slot → 𝓡))) (fun u hu => ?_)
  change ‖e.dx * u.1‖ ≤ _
  exact (max_le_iff.mp hu).1

def amp (i : Slot) := (e.prog i).voice.choose

lemma amp_le (i) : ‖e.amp i‖ ≤ exp e.r.P :=
  (e.prog i).voice.choose_spec.2

def coeff (i) (y) := e.amp i / τ * e.bump y

lemma coeff_regular (i) : Regular (e.coeff i) := (RegularOn.const _).mul e.bump_regular

/-! ## Wearing the badge -/

/-- Slot voice, depending only on space and its own angle. -/
def sing (i) (z : Banner.Z Slot) := e.coeff i z.1 * csin (τ * z.2 i)

def cast : LayerMatching.Cast Slot 127 := ⟨e.seed, e.sing⟩

lemma jet (i x) : JetBound (e.b n).dirs (e.sing i) x (exp e.r.P) := by
  let read : Banner.Z Slot →L[𝓡] 𝓡 :=
    τ • ((proj i).comp (snd 𝓡 AsymptoticVector3 (Slot → 𝓡)))
  have m : MapsTo read (e.b n).dirs {v | ‖v‖ ≤ 1} := by
    intro z hz
    change ‖τ * z.2 i‖ ≤ 1
    rw [norm_mul, norm_two_mul_cpi, one_mul]
    apply (norm_le_pi_norm _ _).trans
    have c : ‖(e.b n).da * z.2‖ ≤ 1 := (max_le_iff.mp hz).2
    change ‖1 * z.2‖ ≤ _ at c
    rwa [one_mul] at c
  have trig := (cjet_csin (read x)).comp_linear read m
  exact (((JetBound.const (e.amp i / τ)).mul (e.bump_jet n x)).mul trig).mono
    (by rw [mul_one, mul_one, norm_div, norm_two_mul_cpi, div_one]; exact e.amp_le i)

set_option backward.isDefEq.respectTransparency false in
lemma voice (i) : (e.b n).Voice i (e.sing i) where
  reg := ((e.coeff_regular i).comp RegularOn.id.fst (mapsTo_univ ..)).mul
    ((RegularOn.const _).mul (RegularOn.id.snd.apply _)).csin
  loops k z _ := by
    by_cases h : i = k
    · subst k
      simp only [sing, Banner.e, Prod.fst_add, Prod.snd_add, Pi.add_apply,
        Pi.single_eq_same, add_zero, mul_add, mul_one]
      rw [csin_periodic]
    · simp [sing, Banner.e, h]
  jet := ⟨_, fun z _ => e.jet n i z⟩
  compact := by
    intro z _ hz
    have off : e.bump z.1 = 0 := by_contradiction fun a => hz (e.boundary a)
    simp [sing, coeff, off]
  gated := fun _ _ _ _ h => h.elim
  early := by
    intro y _ θ θ' h
    change _ * csin (τ * θ i) = _
    rw [h i Fin.castSucc_lt_succ]; rfl
  mean := by
    intro z _
    have a : (e.b n).angles i = {i} := by ext; simp [Banner.angles, b]
    simp [Banner.avg, a, Banner.avgOne, Banner.e, sing, oscillates]

theorem issue (j) : e.z.Issue (e.b n) j e.cast :=
  ⟨e.ground, (exp_pos _).le, fun i _ => e.voice n i,
    fun i _ z _ => (e.jet n i z).norm⟩

/-! ## Injecting spin -/

/-- Added launch potential (zero offset). -/
def beat (i : Slot) (y) :=
  e.ell n i.castSucc * (e.coeff i y * csin (τ * e.phase n i y))

lemma beat_regular (i) : Regular (e.beat n i) :=
  (RegularOn.const _).mul ((e.coeff_regular i).mul
    ((RegularOn.const _).mul (e.phase_regular n i)).csin)

/-- At x the sine is centered. Only differentiating the sine
contributes; the wavelength cancels. -/
lemma beat_dirDerivWithin (i j) :
    dirDerivWithin univ (asymptoticUnitVec j) (e.beat n i) e.x = e.amp i * (e.prog i).normal j := by
  have c := ((e.coeff_regular i).regAt (x := e.x) Filter.univ_mem).cdat (asymptoticUnitVec j)
  have ph := e.phase_grad n i e.x j
  apply Eq.trans ((HasRegularDerivAlongAt.const _).mul
    (c.mul ((HasRegularDerivAlongAt.const τ).mul ph).csin)).eqn
  rw [e.center, mul_zero, csin_zero, ccos_zero,
    show e.coeff i e.x = e.amp i / τ by rw [coeff, e.heart, mul_one]]
  conv_rhs => rw [← e.scale n, Pi.smul_apply, smul_eq_mul]
  simp only [mul_zero, zero_add, one_mul]
  rw [← mul_assoc (_ / τ), div_mul_cancel₀ _ two_mul_cpi_pos.ne']
  exact mul_left_comm ..

lemma beat_spin (i) :
    WaveMatch.spin (e.beat n i) e.x = (e.prog i).k ⨯₃ (e.prog i).g := by
  rw [spin_formula, e.beat_dirDerivWithin, e.beat_dirDerivWithin]
  exact (e.prog i).voice.choose_spec.1.symm

def launch (j) := potential (e.b n) j e.cast 0

lemma zero : e.launch n 0 = e.seed := by
  ext y
  simp [launch, potential, Banner.total, Banner.chord]
  rfl

lemma jump (i : Slot) :
    e.launch n i.succ = e.launch n i.castSucc + e.beat n i := by
  ext y
  simp only [launch, potential, Banner.total, add_zero, Pi.add_apply]
  by_cases h : (y, (e.b n).theta y) ∈ (e.b n).S
  · rw [Banner.chord_succ _ i h, ← add_assoc]
    rfl
  · have off : e.bump y = 0 := by_contradiction fun a =>
      h ⟨e.backed.inset.sub (e.nested (e.boundary a)), mem_univ _⟩
    rw [Banner.chord, Banner.chord, indicator_of_notMem h, indicator_of_notMem h]
    simp [beat, coeff, off]

/-- Spin at x with j waves. It's independent of sequence index
(`charged`), with exact increments given by the program. -/
def charge (j) := WaveMatch.spin (e.launch 0 j) e.x

lemma clear (j) : e.z.Clear (e.b n) j e.cast 0 :=
  (e.certified n).clear (e.issue n j) _

private lemma update (i : Slot) :
    WaveMatch.spin (e.launch n i.succ) e.x =
      WaveMatch.spin (e.launch n i.castSucc) e.x + (e.prog i).k ⨯₃ (e.prog i).g := by
  have r : Regular (e.launch n i.castSucc) := (e.clear n _).pattern.reg
  rw [e.jump, spin_add r (e.beat_regular n i), e.beat_spin]

lemma advance (i : Slot) :
    e.charge i.succ = e.charge i.castSucc + (e.prog i).k ⨯₃ (e.prog i).g :=
  e.update 0 i

lemma charged (j) : WaveMatch.spin (e.launch n j) e.x = e.charge j := by
  induction j using Fin.induction with
  | zero => rw [charge, e.zero, e.zero]
  | succ i ih => rw [e.advance, e.update, ih]

end Probe

end PressureFeedback.ClockAgreement

end

end OAI.MathematicalPhysics.NavierStokes
