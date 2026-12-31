module

public import OAI.Analysis.AsymptoticField.KSet
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Neck.Statement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Neck.Push
public import Mathlib.Analysis.Calculus.Deriv.Shift


open OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Meridian.Neck
open Analysis.AsymptoticField Set Dynamics
open scoped FastNormed FastCol FastAv

variable [Scale]

open Long (clock run)
open Long.Transit (clock₀)
open Filter

lemma csin_half {x : 𝓡} (hx : x ∈ Icc 0 cpi) : 0 ≤ csin x := by
  obtain ⟨X, hX⟩ := exists_represents x
  let Y i := min Real.pi (max 0 (X i))
  have hY : Represents Y x := by
    simpa only [max_eq_right hx.1, min_eq_right hx.2] using represents_cpi.min
      (Represents.zero.max hX)
  apply Represents.zero.le hY.csin
  exact Eventually.of_forall fun _ =>
    Real.sin_nonneg_of_nonneg_of_le_pi (le_min Real.pi_pos.le (le_max_left ..)) (min_le_left ..)

lemma half {s : 𝓡} (hs : s ∈ Icc 0 (1 / 2)) : (circ (-s)).2 ≤ 0 := by
  rw [circ_neg]
  apply neg_nonpos.mpr
  have hp := mul_pos zero_lt_two cpi_pos
  exact csin_half ⟨mul_nonneg hp.le hs.1,
    (mul_le_mul_of_nonneg_left hs.2 hp.le).trans_eq (by ring)⟩

lemma reduceHalf (s : 𝓡) : ∃ u : 𝓡, |u| ≤ 1 / 2 ∧ s - u ∈ cInt := by
  obtain ⟨k, hk, h⟩ := exists_nearest_cInt s
  exact ⟨s - k, h, by simpa⟩

lemma period_one {c : 𝓡 → Plane} (hc : NearlyInternal c) (hp : Function.Periodic c 1) {s u : 𝓡}
    (h : s - u ∈ cInt) : c s = c u := by simpa using periodic_cInt hc hp h u

lemma width_ball (a : 𝓡) : width a = VScale.poly.ball a := by
  ext s
  change (s ≼ₚ a) ↔ cmag s ≼ₚ a
  constructor <;> intro h <;> actrop [h]

lemma adm {r : 𝓡} (hr : r ≼ₐ 1) : Long.Admissible r (roundShort r) where
  reg := regular_roundShort _
  periodic s := by
    rw [roundShort, roundShort, circ_neg, circ_add_one, ← circ_neg]
  jet s := by
    have h : VJetOffset .poly (width 1) (fun x => x) s 1 := .id (width_ball 1).subset
    exact .add (.const (by actrop))
      (((VJet.const (A := 1)
        (by actrop [hr])).smul (Asymptotic.VJetOffset.circ h.neg)).mono (by actrop))
  close s := by rfl
  c1 s := by rfl

section
variable {r : 𝓡} {c : 𝓡 → Plane}

lemma fat_speed (hr : 1 ≼ₐ r) (hc : Long.Admissible r c) (s : 𝓡) :
    1 ≼ₐ cmag (deriv c s) := by
  have h := hc.c1 s
  rw [deriv_roundShort] at h
  ptrop [hr, h]

lemma chord (hr : 1 ≼ₐ r) (hc : Long.Admissible r c) {s t : 𝓡} (hst : |s - t| ≤ 1 / 2) :
    s - t ≼ₐ cmag (c s - c t) := by
  obtain ⟨u, _, h⟩ := NearlyInternalOn.exists_cmag_sub_le
    ((hc.reg.ni.sub (regular_roundShort r).ni).mono (subset_univ
    (uIcc t s))) fun u _ =>
      ((hc.reg.regAt Filter.univ_mem).diff.hasDerivAt.sub
       ((regular_roundShort _).regAt Filter.univ_mem).diff.hasDerivAt).hasDerivWithinAt
  rw [sub_sub_sub_comm, roundShort, roundShort] at h
  rw [add_sub_add_left_eq_sub, ← smul_sub] at h
  have e : |-s - -t| = |s - t| := by rw [neg_sub_neg, abs_sub_comm]
  have h' := chord_lower (e.trans_le hst)
  rw [e] at h'
  ptrop [hr, h, h', hc.c1 u]

lemma gap_start (hr : 1 ≼ₐ r) (hc : Long.Admissible r c) (s t : 𝓡) :
    ∃ k ∈ cInt, s - t - k ≼ₐ cmag (c s - c t) := by
  obtain ⟨k, hk, h⟩ := exists_nearest_cInt (s - t)
  refine ⟨_, hk, ?_⟩
  rw [period_one hc.reg.ni hc.periodic (show s - (s - k) ∈ cInt by simpa)]
  rw [sub_right_comm] at h ⊢
  exact chord hr hc h

end

/-!
## The moving meridian

Here we take any admissible short curve and carry it along.
-/

abbrev Bundle := Plane × Plane

def liftT (f : 𝓡 → Plane) (s : 𝓡) : Bundle := (f s, deriv f s)

/-- Prepared to carry the short loop. -/
structure Boat where
  b : ℕ
  p : Avg.Program b
  N : 𝓡
  m : PolyB b 𝓡
  r : 𝓡
  K : State → 𝓡
  go : Launch p N m r K
  c : 𝓡 → Plane
  hc : Long.Admissible r c

namespace Boat
variable (B : Boat) {t s u : 𝓡}

/-- Effective orbit at label s. -/
def x (s t) := move B.K 0 t (B.c s)
/-- Physical meridian at time t. -/
def pt (t s) := push B.p B.K t (B.c s)
/-- Physical loop for the geometry API. -/
def y : Loop := Function.uncurry B.pt
/-- Effective energy. -/
def E (t s) := H B.K (t, B.x s t)

@[simp] lemma x_zero (s) : B.x s 0 = B.c s := move_same ..

lemma radius : Radius B.r := B.go.radius

lemma round (s) : Round B.r (B.c s) (circ (-s)) :=
  round_of_near B.radius (B.hc.close s)

lemma M (s) : Voyage B.r B.K (B.x s) := B.go.voyage (B.round s)

lemma lc (s) : Limited (B.c s) := (B.round s).limited B.radius
lemma dc (s) : HasDerivAt B.c (deriv B.c s) s :=
  (B.hc.reg.regAt univ_mem).diff.hasDerivAt
lemma ldc (s) : Limited (deriv B.c s) := by
  have h := B.hc.c1 s
  rw [deriv_roundShort] at h
  ptrop [h, B.radius.lim]
lemma slope (s) : Slope B.r (circ (-s)) (deriv B.c s) := by
  have h := B.hc.c1 s
  rw [deriv_roundShort] at h
  unfold Slope
  actrop [h, B.radius.fat]

lemma begin_test (s) : Start B.r (B.x s 0) (sample B.K (0, B.x s 0)) (circ (-s)) (deriv B.c s) :=
  (B.M s).start (by simpa using B.round s) (B.ldc s)

lemma start : B.pt 0 = B.c := by
  funext s
  rw [pt, push, move_same, B.go.zero_F _ (B.lc s)]

lemma reg : RegularOn B.y (clock ×ˢ univ) :=
  B.go.reg_push.comp (RegularOn.id.fst.prod
    (B.hc.reg.after RegularOn.id.snd)) fun _ h => ⟨h.1, B.lc _⟩

lemma regular_pt (ht : t ∈ clock) : Regular (B.pt t) :=
  B.reg.comp (f := fun s => (t, s)) (by fun_prop) fun _ _ => ⟨ht, trivial⟩

lemma regular_E (ht : t ∈ clock) : Regular (B.E t) :=
  B.go.regular_H.after (.prod (.const t) ((B.go.regular_move clock₀ ht).after B.hc.reg))

lemma period (t) : Function.Periodic (B.pt t) 1 := fun s => by
  rw [pt, pt, B.hc.periodic]

lemma per (t) (h : s - u ∈ cInt) : B.pt t s = B.pt t u :=
  congrArg (push B.p B.K t) (period_one B.hc.reg.ni B.hc.periodic h)

lemma motion (ht : t ∈ run) (s) :
    deriv (fun t => B.pt t s) t = B.p.velocity t (B.pt t s) := by
  have d := (B.M s).deriv ht.1
  rw [← B.go.drift ((B.M s).safe ht).1] at d
  exact (B.go.motion_rule ((B.M s).lim ht.1) d).deriv

lemma pull_pt (ht : t ∈ clock) (s) : pull B.p B.K t (B.pt t s) = B.c s :=
  B.go.pull_push ht (B.lc s)

lemma pos (ht : t ∈ run) (s) : 0 < (B.pt t s).1 := B.go.push_pos ht.1 (B.round s)
lemma limited (ht : t ∈ run) (s) : Limited (B.pt t s) := B.go.lim_push ht.1 (B.lc s)

private lemma bound_coord {x y d : 𝓡}
    (h : y ≈ₛ d * x) (hd : 0 < d) (hd' : d ≤ 2) (hx : |x| ≤ 16) : |y| ≤ 100 := by
  have h1 : |y - d * x| ≤ 1 := by actrop [h]
  have h2 : |d * x| ≤ 2 * 16 := by
    rw [abs_mul, abs_of_pos hd]
    exact mul_le_mul hd' hx (abs_nonneg _) (by norm_num)
  linarith only [h1, h2, abs_sub_abs_le_abs_sub y (d * x)]

lemma bound (ht : t ∈ run) (s) : cmag (B.pt t s) ≤ 100 := by
  have h := ((B.M s).safe ht).1.bound
  rw [cmag_prod, cmag_real, cmag_real, max_le_iff] at h ⊢
  obtain ⟨a, b⟩ := anear_prod.mp (B.go.near_F B.go.fast t ((B.M s).lim ht.1))
  exact ⟨bound_coord a (inv_pos.mpr (B.go.d_pos t)) (B.go.inv_d_two t) h.1,
    bound_coord b (B.go.d_pos t) (B.go.range_d t).2 h.2⟩

lemma lo (ht : t ∈ run) (s) : (B.x s t).1 ≼ₐ (B.pt t s).1 := B.go.lo ht.1 (B.lc s)
lemma hi (ht : t ∈ run) (s) : (B.pt t s).1 ≼ₐ (B.x s t).1 := B.go.hi ht.1 (B.lc s)

lemma lower (ht : t ∈ run) (s) : cexp (-t) ≼ₐ (B.pt t s).1 := by
  ctrop [(B.M s).lower ht, B.lo ht s]
lemma later (ht : t ∈ run) (hu : u ∈ run) (htu : t ≤ u) (s) :
    (B.pt u s).1 ≼ₚ (B.pt t s).1 := by
  ctrop [(B.M s).ratio ht hu htu, B.lo ht s, B.hi hu s]

lemma jets_pt (ht : t ∈ run) (s) :
    VJet .poly (width (B.pt t s).1) (B.pt t) s 1 ∧
    VJet .poly (width (B.pt t s).1) (fun s => (B.pt t s).1) s (B.pt t s).1 := by
  have hj : VJet .poly (width 1) B.c s 1 := B.hc.jet s
  rw [width_ball] at hj ⊢
  have jc := hj.offset.shrink_ball (show (B.pt t s).1 ≼ₚ 1 by ptrop [B.limited ht s])
  rw [mul_one] at jc
  have hp := B.go.push_jet ht (B.round s)
  exact ⟨hp.1.comp jc.map, hp.2.comp jc.map⟩

lemma hd (ht : t ∈ run) (s) : HasDerivAt (B.pt t) (deriv (B.pt t) s) s :=
  ((B.regular_pt ht.1).regAt univ_mem).diff.hasDerivAt
lemma dpt (ht : t ∈ run) (s) :
    deriv (B.pt t) s = dirDerivWithin univ (deriv B.c s) (push B.p B.K t) (B.c s) :=
  (hasDerivAt_dirDerivWithin_comp (B.go.pushAt ht.1 (B.lc s)).diff (B.dc s)).deriv

lemma unit_tangent (ht : t ∈ run) (ha : 1 ≼ₚ (B.pt t s).1) :
    cmag (deriv (B.pt t) s) ≼ₚ 1 := by
  rw [← fderiv_apply_one_eq_deriv, ← dirDerivWithin_univ]
  exact ((B.jets_pt ht s).1.cd ha).eval

lemma da_poly (ht : t ∈ run) (s) : (deriv (B.pt t) s).1 ≼ₚ 1 := by
  let a := (B.pt t s).1
  have h := ((B.jets_pt ht s).2.cd (show a • (1 : 𝓡) ≼ₚ a by actrop)).scalar
  rw [dirDerivWithin_smul_dir, dirDerivWithin_univ,
    fderiv_apply_one_eq_deriv, (deriv_fst (B.hd ht s)).deriv] at h
  ctrop [show a * (deriv (B.pt t) s).1 ≼ₚ a from h, B.pos ht s]

lemma up (ht : t ∈ run) (ha : (B.pt t s).1 ≺ₚ 1) :
    0 < (deriv (B.pt t) s).2 ∧ 1 ≼ₐ (B.pt t s).1 * (deriv (B.pt t) s).2 := by
  rw [B.dpt ht]
  exact B.go.push_up ht (B.round s) (B.ldc s) (B.slope s) ha

/-- The entire pullback from terminal physical coordinates. -/
def P (t : 𝓡) := pull B.p B.K t
/-- Physical endpoint together with the label tangent. -/
def terminal (t s : 𝓡) := liftT (B.pt t) s

lemma lift_pull (ht : t ∈ run) {f} (hf : Regular f) (hl : Limited (f s)) :
    prolong (B.P t) (liftT f s) = liftT (B.P t ∘ f) s :=
  Prod.ext rfl (hasDerivAt_dirDerivWithin_comp (B.go.pullAt ht.1 hl).diff
    (hf.regAt univ_mem).diff.hasDerivAt).deriv.symm

lemma lift_pt (ht : t ∈ run) (s) :
    prolong (B.P t) (B.terminal t s) = liftT B.c s := by
  rw [terminal, B.lift_pull ht (B.regular_pt ht.1) (B.limited ht _),
    show B.P t ∘ B.pt t = B.c from funext (B.pull_pt ht.1)]

lemma stretch (ht : t ∈ run) (s) :
    1 ≼ₚ (B.pt t s).1 * cmag (deriv (B.pt t) s) := by
  by_cases ha : (B.pt t s).1 ≺ₚ 1
  · ptrop [(B.up ht ha).2]
  · -- At a regular endpoint we may differentiate the pullback.
    have hr : 1 ≼ₚ (B.pt t s).1 := by ctrop [ha]
    have hj := B.go.jet_pull (u := circ (-s)) ht (B.limited ht _) hr
      (by rw [B.pull_pt ht.1]; exact B.round s)
    have h : cmag (prolong (B.P t) (B.terminal t s)).2 ≼ₚ cmag (deriv (B.pt t) s) :=
      derivative_bound hj _
    rw [B.lift_pt ht] at h
    change cmag (deriv B.c s) ≼ₚ _ at h
    ctrop [h, hr, fat_speed B.radius.fat B.hc s]

end Boat

/-!
## Isolating the single strand

The crossing interval is a half-circle. Near the strand all labels in question
are there. Energy gives a first label-gap bound and the rising tangent sharpens it.
-/

namespace Boat
variable (B : Boat) {t s u : 𝓡}

local notation "cross" => Icc (0 : 𝓡) (1 / 2)

lemma drift_E (ht : t ∈ run) (s) : B.E t s - B.E 0 s ≺ₚ 1 := (B.M s).drift_zero ht

lemma cross_rise (hs : s ∈ cross) (he : B.E 0 s ≺ₚ 1) :
    (B.x s 0).2 < 1 - B.r / 2 ∧ B.r ^ 10 < deriv (B.E 0) s := by
  rcases (B.begin_test s).crossing (B.slope s) he with h | ⟨_, hz, hd⟩
  · exact absurd (half hs) h.1.not_ge
  refine ⟨hz, ?_⟩
  have d : HasDerivAt (fun s => B.x s 0) (deriv B.c s) s := by simp_rw [x_zero]; exact B.dc s
  have de := hasDerivAt_dirDerivWithin_comp (B.go.regular_H.regAt univ_mem).diff
    ((hasDerivAt_const s (0 : 𝓡)).prodMk d)
  change HasDerivAt (B.E 0) _ s at de
  rw [de.deriv, B.go.dirDerivWithin_H, mul_zero, zero_mul, zero_add]
  exact hd

lemma arc (hs : s ≺ₐ 1) : B.E 0 s < -(B.r ^ 10) := by
  have h := Asymptotic.ANear.circ (show -s ≈ₛ 0 by actrop [hs])
  rw [circ_zero] at h
  have h1 : |(circ (-s)).1 - 1| ≤ 1 / 2 := by actrop [(anear_prod.mp h).1]
  exact (B.begin_test s).sign (by linarith only [(abs_le.mp h1).1])

lemma arc_fat (ht : t ∈ run) (hs : s ≺ₐ 1) : 1 ≼ₐ (B.pt t s).1 := by
  have h : B.E t s ≼ₐ (B.x s t).1 := (B.M s).H_scale ht.1
  ctrop [h, B.drift_E ht s, lt_neg_of_lt_neg (B.arc hs), pow_pos B.radius.pos 10, B.radius.fat,
    B.lo ht s]

lemma tiny_E (ht : t ∈ run) (ha : (B.pt t s).1 ≺ₚ 1) : B.E 0 s ≺ₚ 1 :=
  (B.M s).tiny_start ht (by ctrop [ha, B.lo ht s])

lemma reduce (ht : t ∈ run) (ha : (B.pt t s).1 ≺ₚ 1) : ∃ u ∈ cross, s - u ∈ cInt := by
  obtain ⟨u, hu, h⟩ := reduceHalf s
  rw [B.per t h] at ha
  have side := (B.M u).side ht (by ctrop [ha, B.lo ht u])
  obtain ⟨l, r⟩ := abs_le.mp hu
  refine ⟨u, ⟨?_, r⟩, h⟩
  rcases (B.begin_test u).crossing (B.slope u) (B.tiny_E ht ha) with he | he
  · exact absurd side he.2.not_ge
  by_contra! hneg
  have hh := half (s := -u) ⟨neg_nonneg.mpr hneg.le, neg_le.mp l⟩
  rw [circ_neg] at hh
  exact (neg_pos.mpr he.1).not_ge hh

private lemma dE (s) : HasDerivAt (B.E 0) (deriv (B.E 0) s) s :=
  ((B.regular_E clock₀).regAt univ_mem).diff.hasDerivAt

/-- Tiny initial energy levels can only be crossed upwards on our interval. -/
private lemma bar {k} (hs : s ∈ cross) (hu : u ∈ cross) (h : s ≤ u)
    (hk : k ≺ₚ 1) (hl : k < B.E 0 s) : k < B.E 0 u :=
  barrier h ((B.regular_E clock₀).ni.mono (subset_univ _)) hl fun v hv he =>
    ⟨_, B.dE _, (pow_pos B.radius.pos _).trans
      (B.cross_rise (ordConnected_Icc.out hs hu hv) (by rwa [he])).2⟩

/-- Thus for two points reaching tiny radii we can use the initial energies
to control the label gap: the slope lower bound holds between the two labels. -/
private lemma coarse_inc (ht : t ∈ run) (hs : s ∈ cross) (hu : u ∈ cross) (h : s ≤ u)
    (ha : (B.pt t s).1 ≺ₚ 1) (hb : (B.pt t u).1 ≺ₚ 1) :
    u - s ≺ₚ 1 := by
  have es := B.tiny_E ht ha
  have eu := B.tiny_E ht hb
  obtain ⟨v, hv, he⟩ := ((B.regular_E clock₀).ni.mono (subset_univ _)).mvt_Icc h
    fun _ _ => B.dE _
  have hc := ordConnected_Icc.out hs hu hv
  have lo : B.E 0 s - (B.pt t s).1 < B.E 0 v :=
    B.bar hs hc hv.1 (by ctrop [es, ha]) (sub_lt_self _ (B.pos ht s))
  have hi : B.E 0 v ≤ B.E 0 u := le_of_not_gt fun hg => lt_irrefl _ (B.bar hc hu hv.2 eu hg)
  have ev : B.E 0 v ≺ₚ 1 := by
    rcases le_total 0 (B.E 0 v) with hp | hp
    · ctrop [hi, hp, eu]
    · ctrop [neg_lt_neg lo, neg_nonneg.mpr hp, es, ha]
  ctrop [he, es, eu, (B.cross_rise hc ev).2, pow_pos B.radius.pos 10, B.radius.fat]

/-- Now radius is tiny throughout the label segment (use `da_poly`).
So we know enough on the vertical slope throughout to sharpen the bound. -/
private lemma fine (ht : t ∈ run) (hs : s ∈ cross) (hu : u ∈ cross)
    (ha : (B.pt t s).1 ≺ₚ 1) (hb : (B.pt t u).1 ≺ₚ 1)
    (hz : cmag (B.pt t s - B.pt t u) ≺ₚ 1) :
    s - u ≼ₚ (B.pt t s).1 * cmag (B.pt t s - B.pt t u) := by
  have hg : s - u ≺ₚ 1 := by
    rcases le_total s u with h | h
    · rw [← neg_sub]
      ctrop [B.coarse_inc ht hs hu h ha hb]
    · exact B.coarse_inc ht hu hs h hb ha
  have ni := (B.regular_pt ht.1).ni
  obtain ⟨v, hv, ez⟩ := (ni.snd.mono (subset_univ (uIcc u s))).mvt
    fun _ _ => deriv_snd (B.hd ht _)
  obtain ⟨w, _, ea⟩ := (ni.fst.mono (subset_univ (uIcc s v))).mvt
    fun _ _ => deriv_fst (B.hd ht _)
  have le : |v - s| ≤ |s - u| :=
    abs_sub_le_of_uIcc_subset_uIcc (uIcc_subset_uIcc right_mem_uIcc hv)
  have hp : (B.pt t v).1 ≺ₚ 1 := by ctrop [ha, hg, le, ea, B.da_poly ht w]
  rw [cmag_prod, Prod.snd_sub] at hz ⊢
  actrop [ea, ez, le, hz, B.da_poly ht w, (B.up ht hp).2, B.pos ht s]

lemma gap (ht : t ∈ run) (h : cmag (B.pt t s - B.pt t u) ≺ₚ 1) :
    ∃ k ∈ cInt, s - u - k ≼ₚ (B.pt t s).1 * cmag (B.pt t s - B.pt t u) := by
  have h1 : (B.pt t s).1 - (B.pt t u).1 ≺ₚ 1 := by
    rw [cmag_prod, Prod.fst_sub] at h
    actrop [h]
  by_cases ha : (B.pt t s).1 ≺ₚ 1
  · have hb : (B.pt t u).1 ≺ₚ 1 := by ctrop [h1, ha]
    obtain ⟨v, hv, ev⟩ := B.reduce ht ha
    obtain ⟨w, hw, ew⟩ := B.reduce ht hb
    refine ⟨_, cInt.sub_mem ev ew, ?_⟩
    rw [B.per t ev] at h ha ⊢
    rw [B.per t ew] at h hb ⊢
    rw [show s - u - (s - v - (u - w)) = v - w by ring]
    exact B.fine ht hv hw ha hb h
  · have hb : 1 ≼ₚ (B.pt t u).1 := by ctrop [h1, ha]
    have hh := B.go.stable_pull (s := u) ht (B.limited ht _) hb
      (by rw [B.pull_pt ht.1]; exact B.hc.close u) h
    rw [B.pull_pt ht.1, B.pull_pt ht.1] at hh
    obtain ⟨k, hk, hg⟩ := gap_start B.radius.fat B.hc s u
    exact ⟨k, hk, by ctrop [hg, hh, ha]⟩

lemma geometry : Geometry B.p B.r B.y where
  short := show Long.Admissible B.r (B.pt 0) from B.start.symm ▸ B.hc
  reg := B.reg
  period _ := B.period _
  motion := B.motion
  pos := B.pos
  bound := B.bound
  lower := B.lower
  later := B.later
  jet_a ht s := (B.jets_pt ht s).2
  jet_z ht s := (B.jets_pt ht s).1.snd
  stretch := B.stretch
  upward ht ha := (B.up ht ha).1
  gap := B.gap

private lemma hit (ht : t ∈ run) : ∃ s ∈ cross, B.E t s = 0 := by
  have h0 : B.E 0 0 < -(B.r ^ 10) := B.arc (by ctrop)
  have h1 : B.r ^ 10 < B.E 0 (1 / 2) :=
    (B.begin_test _).opp (by rw [circ_neg, circ_half]; norm_num [mirror])
  have h (s) : |B.E t s - B.E 0 s| < B.r ^ 10 := by
    ctrop [B.drift_E ht s, B.radius.fat, pow_pos B.radius.pos 10]
  rw [← uIcc_of_le (by norm_num : (0 : 𝓡) ≤ 1 / 2)]
  apply ((B.regular_E ht.1).ni.mono (subset_univ _)).ivt
  exact mem_uIcc.mpr (.inl ⟨by linarith only [h0, (abs_lt.mp (h 0)).2],
    by linarith only [h1, (abs_lt.mp (h (1 / 2))).1]⟩)

lemma aim (ht : t ∈ run) (he : cexp (-t) ≺ₚ 1) : ∃ s, cmag (B.pt t s) ≼ₐ cexp (-t) := by
  obtain ⟨s, hs, h⟩ := B.hit ht
  have hx := (B.M s).aim ht
    (B.cross_rise hs (by ctrop [B.drift_E ht s, h])).1.le h he
  have lip := lip (B.go.av_F B.go.fast t) ((B.M s).lim ht.1) limited_zero
  rw [B.go.origin_F, sub_zero, sub_zero] at lip
  exact ⟨s, show cmag (B.p.F t (B.x s t)) ≼ₐ _ by ctrop [lip, hx]⟩

end Boat

/-!
## Scheduling

Hit a tiny prescribed center value as a minimum of a + |z|. The minimum itself
is nearly internal as a function of time.
-/

lemma min_deriv {f : 𝓡 → 𝓡} {s d} (hm : ∀ x, f s ≤ f x)
    (hd : HasDerivAt f d s) : d = 0 :=
  neg_eq_zero.mp (col_deriv_at_max hd.neg
    (Eventually.of_forall fun y => neg_le_neg (hm y)))

namespace Boat
variable (B : Boat) {t s A : 𝓡}

def size (t s : 𝓡) := (B.pt t s).1 + |(B.pt t s).2|

lemma size_ni : NearlyInternalOn (Function.uncurry B.size) (clock ×ˢ univ) :=
  B.reg.ni.fst.add B.reg.ni.snd.abs

lemma le_size (t s) : (B.pt t s).1 ≤ B.size t s := le_add_of_nonneg_right (abs_nonneg _)

local notation "halfway" => Icc (-(1 / 2) : 𝓡) (1 / 2)

def bottom (t) := -colMax halfway (fun s => -B.size t s)

lemma occupied : (halfway).Nonempty := nonempty_Icc.mpr (by norm_num)

lemma ni_bottom : NearlyInternalOn B.bottom clock :=
  (kSet_Icc.ni_colMax occupied
    (B.size_ni.neg.mono (prod_mono Subset.rfl (subset_univ _)))).neg

lemma minimum (ht : t ∈ run) :
    (∃ s, B.size t s = B.bottom t) ∧ ∀ s, B.bottom t ≤ B.size t s := by
  obtain ⟨⟨s, _, hs⟩, hm⟩ := kSet_Icc.colMax_spec occupied
    (B.size_ni.neg.comp ((NearlyInternalOn.const t).prod .id) fun _ _ => ⟨ht.1, trivial⟩)
  refine ⟨⟨s, neg_eq_iff_eq_neg.mp hs⟩, fun v => ?_⟩
  obtain ⟨u, hu, h⟩ := reduceHalf v
  rw [size, B.per t h]
  exact neg_le.mp (hm ⟨u, abs_le.mp hu, rfl⟩)

lemma min_lower (ht : t ∈ run) :
    cexp (-t) ≼ₐ B.bottom t ∧ 0 < B.bottom t := by
  obtain ⟨s, hs⟩ := (B.minimum ht).1
  exact ⟨by ctrop [B.lower ht s, B.le_size t s, B.pos ht s, hs],
    hs ▸ (B.pos ht s).trans_le (B.le_size t s)⟩

lemma min_upper (ht : t ∈ run) (he : cexp (-t) ≺ₚ 1) :
    B.bottom t ≼ₐ cexp (-t) := by
  obtain ⟨s, h⟩ := B.aim ht he
  have hm := (B.minimum ht).2 s
  unfold size at hm
  ptrop [h, hm, (B.min_lower ht).2]

lemma min_center (ht : t ∈ run) (h : B.size t s ≺ₚ 1)
    (hm : ∀ u, B.size t s ≤ B.size t u) :
    B.pt t s = (B.size t s, 0) := by
  have ha : (B.pt t s).1 ≺ₚ 1 := by ctrop [B.pos ht s, B.le_size t s, h]
  suffices he : (B.pt t s).2 = 0 by exact Prod.ext (by simp [size, he]) he
  have dom : (deriv (B.pt t) s).1 ≺ₚ (deriv (B.pt t) s).2 := by
    ctrop [ha, B.da_poly ht s, (B.up ht ha).2]
  have da := deriv_fst (B.hd ht s)
  have dz := deriv_snd (B.hd ht s)
  by_contra hz
  rcases lt_or_gt_of_ne hz with hn | hp
  · have e := min_deriv hm ((da.add dz.neg).congr_of_eventuallyEq (by
      filter_upwards [dz.continuousAt.eventually (gt_mem_nhds hn)] with u hu
      rw [size, abs_of_neg hu]; rfl))
    ctrop (mode := polylog) [dom, e]
  · have e := min_deriv hm ((da.add dz).congr_of_eventuallyEq (by
      filter_upwards [dz.continuousAt.eventually (lt_mem_nhds hp)] with u hu
      rw [size, abs_of_pos hu]; rfl))
    ctrop (mode := polylog) [dom, e]

lemma undershoot (hp : 0 < A) (h : A ≺ₚ 1) :
    ∃ t ∈ run, B.bottom t < A := by
  let t := -clog (A ^ 2)
  have hp' := pow_pos hp 2
  have ht : t ∈ run := by
    have he := clog_le_clog hp' (show A ^ 2 ≤ 1 by ctrop [h])
    rw [clog_one] at he
    exact ⟨show t ≼ₐ clogN by unfold t; ctrop [av_clog_arch (A ^ 2)], neg_nonneg.mpr he⟩
  have e : cexp (-t) = A ^ 2 := by unfold t; rw [neg_neg, cexp_clog hp']
  exact ⟨t, ht, by ctrop [B.min_upper ht (by ctrop [e, h]), e, hp, h]⟩

lemma schedule (hp : 0 < A) (h : A ≺ₚ 1) :
    ∃ t ∈ run, A ≼ₐ cexp (-t) ∧ ∃ s, B.pt t s = (A, 0) := by
  obtain ⟨v, hv, low⟩ := B.undershoot hp h
  have high : A ≤ B.bottom 0 := by
    have hm := B.min_lower run_zero
    rw [neg_zero, cexp_zero] at hm
    ctrop [hm.1, hm.2, h]
  obtain ⟨t, ht, e, _⟩ := hit_up hv.2 (B.ni_bottom.neg.mono (during hv))
    (neg_le_neg high) (neg_le_neg low.le)
  have ht := earlier hv ht
  obtain rfl : B.bottom t = A := neg_injective e
  obtain ⟨⟨s, hs⟩, hm⟩ := B.minimum ht
  refine ⟨t, ht, B.min_upper ht (by ctrop [(B.min_lower ht).1, h]), s, ?_⟩
  rw [← hs] at h hm ⊢
  exact B.min_center ht h hm

end Boat

/-!
## Editable terminal loop

Stability under tiny endpoint perturbations is improved by saturation.
Thus small edits of the terminal curve at the indicated arc pull back
to admissible new short curves.
-/

open Sat
open scoped Topology

lemma regular_lift {f} (hf : Regular f) : Regular (liftT f) := by
  unfold liftT
  simp_rw [← fderiv_apply_one_eq_deriv, ← dirDerivWithin_univ]
  exact hf.prod (hf.cd uniqueDiffOn_univ 1)

namespace Boat
variable (B : Boat) {t s u : 𝓡}

/-- Pullback change resulting from a terminal perturbation `z`
(of both position and tangent). -/
def impact (t s) (z : Bundle) :=
  prolong (B.P t) (B.terminal t s + z) - prolong (B.P t) (B.terminal t s)

lemma terminal_per (h : s - u ∈ cInt) :
    B.terminal t s = B.terminal t u := by
  refine Prod.ext (B.per t h) ?_
  show deriv (B.pt t) s = deriv (B.pt t) u
  have e : (fun x => B.pt t (x + (s - u))) = B.pt t :=
    funext fun x => B.per t (by simpa using h)
  simpa only [e, add_sub_cancel] using (deriv_comp_add_const (B.pt t) (s - u) u).symm

lemma ni_impact (ht : t ∈ run) :
    NearlyInternalOn (fun q : 𝓡 × Bundle => B.impact t q.1 q.2) {q | cmag q ≤ 1} := by
  have ni := (B.go.reg_pull_tan ht.1).ni
  have hn : NearlyInternalOn (fun q : 𝓡 × Bundle => B.terminal t q.1) {q | cmag q ≤ 1} :=
    (regular_lift (B.regular_pt ht.1)).ni.after NearlyInternalOn.id.fst
  refine (ni.comp (hn.add NearlyInternalOn.id.snd) ?_).sub
    (ni.comp hn fun _ _ => ⟨B.limited ht _, trivial⟩)
  intro q hq
  have h : Limited q := by actrop [show cmag q ≤ 1 from hq]
  exact ⟨(B.limited ht _).add h.snd.fst, trivial⟩

lemma tiny_impact (ht : t ∈ run) {z : Bundle} (hs : s ≺ₚ 1) (hz : cmag z ≺ₚ 1) :
    cmag (B.impact t s z) ≺ₚ 1 := by
  have ha : 1 ≼ₚ (B.pt t s).1 := by
    ctrop [B.arc_fat ht (show s ≺ₐ 1 by ctrop [hs])]
  suffices he : cmag (B.impact t s z) ≼ₚ cmag z by ctrop [he, hz]
  refine B.go.stable (s := s) ht (v := B.terminal t s) (B.limited ht _) ha
    (B.unit_tangent ht ha) ?_ hz
  show pull _ _ _ (B.pt t s) ≈ₛ roundShort B.r s
  rw [B.pull_pt ht.1]
  exact B.hc.close s

/-- Infinitesimal solid margin for edits at the regular arc. -/
structure Clearance (B : Boat) (t δ : 𝓡) : Prop where
  time : t ∈ run
  pos : 0 < δ
  solid : 1 ≼ₚ δ
  inf : δ ≺ₐ 1
  stable {s z} : |s| ≤ δ → cmag z ≤ δ → cmag (B.impact t s z) ≺ₐ 1

lemma clearance (ht : t ∈ run) : ∃ δ, B.Clearance t δ := by
  obtain ⟨a, ⟨hp, hl⟩, hn, h⟩ := underflow_here .poly kSet_cmag_unit
    (ni_cmag.mono (subset_univ _))
    (Strict.lt (measured_here (ni_cmag.after (B.ni_impact ht))) (measured_here (.const χ)))
    (by
      intro q _ he
      have he' : cmag q ≺ₚ 1 := he
      rw [cmag_prod] at he'
      have hi := B.tiny_impact ht (s := q.1) (z := q.2) (by actrop [he']) (by actrop [he'])
      show cmag (B.impact t q.1 q.2) < χ
      ctrop (mode := polylog) [hi, χpoly, χpos])
  change 1 ≼ₚ a at hn
  refine ⟨a * χ, ht, mul_pos hp χpos, by ctrop [hn, χpoly], by ctrop [hp, hl, χinf], ?_⟩
  intro s z hs hz
  have he : cmag (s, z) ≤ a := by
    rw [cmag_prod]
    actrop [hp, hs, hz, χinf]
  have hi := h (s, z) (he.trans hl.le) (by rwa [abs_of_nonneg (cmag_nonneg _)])
  change cmag (B.impact t s z) < χ at hi
  actrop [hi, χinf]

namespace Clearance

variable {B} {δ : 𝓡} {g : 𝓡 → Plane} (C : Clearance B t δ) (E : Edit δ (B.pt t) g)
include C

lemma arc_fat (hs : OnArc δ s) : 1 ≼ₐ (B.pt t s).1 := by
  obtain ⟨k, hk, hs⟩ := hs
  rw [B.per t (show s - (s - k) ∈ cInt by simpa)]
  exact B.arc_fat C.time (by ctrop [hs, C.inf])

include E

/-- Pointwise checks for the edited pullback. -/
lemma point (s) :
    Limited (g s) ∧
    liftT (B.P t ∘ g) s ≈ₛ liftT B.c s ∧
    VJet .poly (width 1) (B.P t ∘ g) s 1 := by
  have bl := B.limited C.time s
  rcases E.patch s with h | ⟨ha, hv, hd, j⟩
  · have e : B.P t ∘ g =ᶠ[𝓝 s] B.c := by
      filter_upwards [h] with x hx
      rw [Function.comp_apply, hx, P, B.pull_pt C.time.1]
    exact ⟨h.eq_of_nhds.symm ▸ bl, by rw [liftT, liftT, e.deriv_eq, e.eq_of_nhds],
      (B.hc.jet s).congr e⟩
  -- Through one derivative, pullback remains infinitesimally close.
  have hp : g s ≈ₛ B.pt t s := by actrop [hv, C.inf]
  have hl : Limited (g s) := by actrop [bl, hp]
  have near : liftT (B.P t ∘ g) s ≈ₛ liftT B.c s := by
    obtain ⟨k, hk, hs⟩ := ha
    have hi := C.stable (z := liftT g s - B.terminal t s) hs
      (by rw [cmag_prod]; exact max_le hv hd)
    rw [impact, ← B.terminal_per (show s - (s - k) ∈ cInt by simpa), add_sub_cancel] at hi
    rw [← B.lift_pt C.time, ← B.lift_pull C.time E.reg hl]
    exact hi
  -- So we can use the inverse jet estimate.
  have hg : 1 ≼ₐ (g s).1 := by actrop [C.arc_fat ha, (anear_prod.mp hp).1]
  have hx := round_of_near B.radius ((anear_prod.mp near).1.trans (B.hc.close s))
  exact ⟨hl, near, (B.go.jet_pull C.time hl (by ctrop [hg]) hx).comp j.map⟩

lemma adm_patch : Long.Admissible B.r (B.P t ∘ g) where
  reg := (B.go.reg_pull C.time.1).comp E.reg fun s _ => (C.point E s).1
  periodic s := congrArg (B.P t) (E.period s)
  close s := (anear_prod.mp (C.point E s).2.1).1.trans (B.hc.close s)
  c1 s := (anear_prod.mp (C.point E s).2.1).2.trans (B.hc.c1 s)
  jet s := (C.point E s).2.2

end Clearance

lemma armed {A : 𝓡} (hp : 0 < A) (h : A ≺ₚ 1) :
    ∃ t s y, Armed B.p B.r A t s y := by
  obtain ⟨t, ht, he, s, hs⟩ := B.schedule hp h
  obtain ⟨δ, C⟩ := B.clearance ht
  refine ⟨t, s, B.y, ht, he, B.geometry, hs, δ, ⟨C.pos, by ctrop [C.inf]⟩, C.solid,
    fun _ => C.arc_fat, fun g E => ?_⟩
  let B' := { B with c := B.P t ∘ g, hc := C.adm_patch E }
  exact ⟨B'.y, B'.geometry, fun s => B.go.push_pull C.time.1 (C.point E s).1⟩

end Boat
end HarmonicTransfer.Meridian.Neck

end

end OAI.MathematicalPhysics.NavierStokes
