module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.C.CompactGeoBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphereDivergence
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Cap
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Lead
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.TubeDivOps

/-!
# Ellipticity for curvature jets
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false

noncomputable section
open scoped Extensions.Matrix

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise SmoothBranching.FastCLM
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology
sb_fix_matrix
open SmoothBranching.CEFE SmoothBranching.Ultra Filter
open Jet

open SmoothBranching

/-!
## Localized integration by parts

For spatial currents vanishing at the walls, bulk and slice divergence
totals are both zero. Also package the one-sided Stokes argument in
payload style: deduce almost-everywhere consequences of leading-term
cancellation.
-/

section

variable {d : Drum} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Jet.Spatial (J : Jet d.zone (V 4)) : Prop := J.get 0 = 0

/-- Integration by parts applies spatially. -/
def Test.Horizontal (μ : Test d.zone) : Prop :=
  ∀ J : Jet d.zone (V 4), J.Spatial → J.WallsZero → Ev (μ.total J.div = 0)

namespace Drum.Time
open SmoothBranching.Extensions

open MeasureTheory _root_.Set SmoothBranching.sph

variable (t : d.Time)

private theorem slice_partial_zero [UIdx] (f : Jet d.zone ℝ)
    (hf : ∀ p : d.zone.Loc, d.WallPt p → f p = 0) (i : Fin 3) :
    t.slice.total (f.P i.succ) = 0 := by
  have cd (y : V 3) (hy : y ∈ d.tube.shell t.val) :
      ContDiffAt ℝ 1 f.rep (tx t.val y) :=
    (f.cd ⟨_, t.face_sub (d.tube.tx_face.mpr hy)⟩).of_le (by simp)
  rw [Test.total]
  change (∫ z, _ ∂(d.tube.slice t.val)) = 0
  rw [Tube.integral_slice]
  let g := fun y => f.rep (tx t.val y)
  have e : _ := annulus_partial (f := g) (sub_nonneg.mpr t.good.a_lt.le)
    (sub_le_sub_left t.good.gap.le 2)
    (fun y hy => (cd y hy).comp y (contDiffAt_const.tx contDiffAt_id)) i
  refine Eq.trans ?_ (e.trans ?_)
  · refine setIntegral_congr_fun d.tube.isCompact_shell.measurableSet fun y hy => ?_
    let p : d.zone.Loc := ⟨_, t.face_sub (d.tube.tx_face.mpr hy)⟩
    exact ((f.P _).out_val p).trans (pd_tx_right ((cd y hy).differentiableAt one_ne_zero) i).symm
  · have aux (r : ℝ) (hr : r ∈ Icc (d.tube.b t.val) d.tube.a)
        (h : r = d.tube.a ∨ r = d.tube.b t.val) (q : (sph 2).carrier) :
        g ((2-r) • incl q) = 0 := by
      have e := x_polar t.val (hr.2.trans_lt t.good.a_lt) (rad_incl q)
      let p : d.zone.Loc := ⟨polar t.val r (incl q), t.face_sub ⟨rfl, e.symm ▸ hr⟩⟩
      exact (f.rep_val p).trans (hf p (h.imp (e.trans ·) (e.trans ·)))
    simp only [aux _ ⟨t.good.gap.le, le_rfl⟩ (.inl rfl), aux _ ⟨le_rfl, t.good.gap.le⟩ (.inr rfl),
      smul_zero, integral_zero, sub_self]

theorem slice_horizontal : t.slice.Horizontal := by
  intro J hor wall
  refine Ev.mono wall ?_
  intro idx hw
  rw [Jet.div, Test.total_sum]
  apply Finset.sum_eq_zero
  intro i _
  have e : (J.P i).get i = (J.get i).P i := (Jet.D_get _ _ _).symm
  rw [e]
  cases i using Fin.cases with
  | zero => rw [hor, Jet.P, Jet.D_zero, Test.total_zero]
  | succ i =>
    exact slice_partial_zero t _ (fun p hp => congrFun (hw p hp) _) _

theorem bulk_horizontal : t.bulk.Horizontal := by
  intro J h wall
  have e := t.stokes_local J wall
  rw [h] at e
  simpa only [Test.total_zero, sub_self] using e

end Drum.Time

lemma Lead.pays {v s : Hy ℝ} {a : ℝ} {P : Prop} (h : Lead v s a)
    (nonneg : 0 ≤ a) (pay : a = 0 → P) : Deposit s v P :=
  ⟨h.lower nonneg, fun g => pay (h.eq_zero_real ((h.lower nonneg).antisymm g))⟩

lemma Deposit.trivial {v s : Hy ℝ} {P : Prop} (zero : Ev (v = 0)) (p : P) : Deposit s v P :=
  ⟨.of_nonneg (zero.mono fun h => h.ge), fun _ => p⟩

variable {z : Zone}

theorem Test.paid {μ : Test z} (f : Jet z ℝ) {r : Hy ℝ} {P : Probe z → Prop}
    (h : ∀ᶠ p in μ.probes, Deposit (r*p.A^2) (f p.x) (P p))
    (total : Lower (-μ.total f) r) : ∀ᶠ p in μ.probes, P p := by
  have v := μ.vanish f (h.mono fun _ hp => hp.1) total
  filter_upwards [h, v] with p hp hv
  exact hp.2 (.of_little ((neg_same _).1.trans_little hv))

theorem Test.paid_one {μ : Test z} (f : Jet z ℝ) {P : Probe z → Prop}
    (h : ∀ᶠ p in μ.probes, Deposit (p.A^2) (f p.x) (P p))
    (total : Lower (-μ.total f) 1) : ∀ᶠ p in μ.probes, P p :=
  paid f (by simpa only [one_mul]) total

namespace Drum.Time

variable (t : d.Time) (J : Jet d.zone (V 4)) {P : Probe d.zone → Prop}

theorem bulk_paid (wall : J.WallsZero)
    (h : ∀ᶠ p in t.bulk.probes, Deposit (p.A^2) (J.div p.x) (P p))
    (last : ∀ᶠ p in t.slice.probes, J p.x 0 ≺₀ p.A^2)
    (init : ∀ᶠ p in (0 : d.Time).slice.probes, J p.x 0 ≺₀ p.A^2) :
    ∀ᶠ p in t.bulk.probes, P p := by
  have l := Test.total_real_one _ (R := Little) (J.get 0) last
  have i := Test.total_real_one _ (R := Little) (J.get 0) init
  refine Test.paid_one J.div h ((Lower.of_little (i.sub l)).congr
    ((t.stokes_local J wall).mono ?_))
  intro idx e
  rw [e, neg_sub]

end Drum.Time
end

/-! ## An auxiliary positive definite form -/

lemma Probe.radial_deriv_zero {d : Drum} (p : Probe d.zone) (f : ℝ → ℝ)
    (hp : p.rad ∉ tsupport f) :
    Ev (deriv f (Kerr.x p.x.val) = 0) := by
  simpa using p.near_rad.ev (notMem_tsupport_iff_eventuallyEq.mp hp).deriv

namespace C.Local
section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def slotCoord (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (i : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ :=
  ((Module.finBasis ℝ E).coord i).toContinuousLinearMap

lemma slotCoord_zero {x : E} (h : ∀ i, slotCoord E i x = 0) : x = 0 := by
  apply (Module.finBasis ℝ E).repr.injective
  rw [map_zero]
  exact Finsupp.ext fun i => h i

/-- An auxiliary positive definite form. -/
def ip : E →L[ℝ] E →L[ℝ] ℝ :=
  ∑ i, (slotCoord E i).smulRight (slotCoord E i)

lemma ip_apply (x y : E) : ip x y = ∑ i, slotCoord E i x * slotCoord E i y := by
  simp only [ip, sum_apply]
  rfl

lemma ip_nonneg (x : E) : 0 ≤ ip x x :=
  (ip_apply x x).symm ▸ Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)

lemma ip_zero {x : E} (h : ip x x = 0) : x = 0 := by
  rw [ip_apply, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => mul_self_nonneg _)] at h
  exact slotCoord_zero fun i => mul_self_eq_zero.mp (h i (Finset.mem_univ _))

lemma ip_lead {x y : Hy E} {s : Hy ℝ} {a b : E} (hx : Lead x s a) (hy : Lead y s b) :
    Lead (ip x y) (s^2) (ip a b) :=
  (hx.clm ip).apSq hy

lemma mul_lead {x y s : Hy ℝ} {a b : ℝ} (hx : Lead x s a) (hy : Lead y 1 b) :
    Lead (x * y) s (a * b) := by
  simpa only [mul_one] using hx.mul hy

variable {d : Drum} {F H : Jet d.zone E} {Z : Jet d.zone (V 4)} {p : Probe d.zone}

def flux (F H : Jet d.zone E) (Z : Jet d.zone (V 4)) : Jet d.zone (V 4) :=
  Jet.bilin ip F H • Z

theorem flux_tiny (hZ : ‖Z p.x‖ ≲ 1)
    (hF : ‖F p.x‖ ≲ p.A) (hH : ‖H p.x‖ ≺₀ p.A) :
    Lead (flux F H Z p.x) (p.A^2) 0 := by
  obtain ⟨v, hv⟩ := Lead.exists (.of_forall zero_lt_one) hZ
  obtain ⟨f, hf⟩ := Lead.exists p.pos hF
  simp only [flux, Jet.run_smul, Jet.run_bilin]
  simpa only [mul_one, map_zero, zero_smul] using (ip_lead hf (Lead.of_little p.pos hH)).smul hv

theorem flux_div (hdiv : Z.div p.x ≲ 1) (hD : ‖Z.D F p.x‖ ≲ p.A)
    (hH : ‖H p.x‖ ≺₀ p.A)
    {f k : E} (hf : Lead (F p.x) p.A f) (hk : Lead (Z.D H p.x) p.A k) :
    Lead ((flux F H Z).div p.x) (p.A^2) (ip f k) := by
  obtain ⟨v, hv⟩ := Lead.exists_real (.of_forall zero_lt_one) hdiv
  obtain ⟨g, hg⟩ := Lead.exists p.pos hD
  simp only [flux, Jet.div_smul, Jet.D_bilin, Jet.run_add, Jet.run_bilin, Jet.run_mul]
  have h0 := Lead.of_little p.pos hH
  simpa only [map_zero, zero_add, zero_mul, add_zero] using
    ((ip_lead hg h0).add (ip_lead hf hk)).add (mul_lead (ip_lead hf h0) hv)

end

/-!
## A null Lagrangian

For spatial vector fields `X a` and fields `U b` vanishing at walls,
integrate by parts against the horizontal test. This gives a zero-total
scalar field `test` whose principal part is

  ∑ b ∑ a, s(a) [(X a U b, X b U a) - (X b U b, X a U a)]

with the Minkowski signs and some positive definite inner product.

If U itself is tiny, the fields are controlled, the error terms are negligible,
and the leading coefficient of the differentiated array is symmetric,
trace-free and with a timelike kernel element, then `test` has
nonnegative leading coefficient. Thus this coefficient
must vanish (probe principle); hence the whole leading array vanishes.
-/

namespace Minor

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Positivity -/

lemma sum_pos_def {ι : Type*} [Fintype ι] (f : ι → ℝ) (p : ι → Prop)
    (h : ∀ i, 0 ≤ f i ∧ (f i = 0 → p i)) :
    0 ≤ ∑ i, f i ∧ ((∑ i, f i) = 0 → ∀ i, p i) :=
  ⟨Finset.sum_nonneg (fun i _ => (h i).1), fun e i => (h i).2 <|
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => (h i).1)).mp e i (Finset.mem_univ i)⟩

lemma scalar {k : V 4} (hk : Timelike k) (f : V 4) (ker : k ⬝ᵥ f = 0) :
    0 ≤ ∑ a, esgn a * (f a * f a) ∧ ((∑ a, esgn a * (f a * f a)) = 0 → ∀ a, f a = 0) := by
  by_cases h : f = 0
  · simp [h]
  suffices hh : 0 < ∑ a, esgn a * (f a * f a) from ⟨hh.le, fun e => (hh.ne' e).elim⟩
  have ortho : mdot k (flat f) = 0 := by
    rw [mdot_flip, mdot_flat, flat_flat, dotProduct_comm, ker]
  have nz : flat f ≠ 0 := by
    intro e
    apply h
    rw [← flat_flat f, e]
    funext a
    simp [flat]
  have pos : 0 < mdot (flat f) (flat f) := by
    by_contra! hn
    exact (hk.mdot_causal (Causal.of_mdot hk hn ortho.le) nz).ne ortho
  rw [mdot_flat, flat_flat, dotProduct_comm] at pos
  simpa only [dotProduct, flat, mul_assoc] using pos

lemma vector {k : V 4} (hk : Timelike k) (f : Fin 4 → E)
    (ker : ∑ a, k a • f a = 0) :
    0 ≤ ∑ a, esgn a * ip (f a) (f a) ∧
    ((∑ a, esgn a * ip (f a) (f a)) = 0 → ∀ a, f a = 0) := by
  let g (i : Fin (Module.finrank ℝ E)) : V 4 := fun a => slotCoord E i (f a)
  have orth (i) : k ⬝ᵥ g i = 0 := by
    have := congrArg (slotCoord E i) ker
    simpa only [map_sum, map_smul, map_zero] using! this
  have h := sum_pos_def _ _ (fun i => scalar hk (g i) (orth i))
  simp only [ip_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact ⟨h.1, fun eq a => slotCoord_zero (fun i => h.2 eq i a)⟩

def det2 (f : Fin 4 → Fin 4 → E) (a b : Fin 4) :=
  ip (f a b) (f b a) - ip (f b b) (f a a)

def qform (f : Fin 4 → Fin 4 → E) :=
  ∑ b, ∑ a, esgn a * det2 f a b

theorem positive {f : Fin 4 → Fin 4 → E} {k : V 4} (hk : Timelike k)
    (sym : ∀ a b, f b a = f a b)
    (tr : ∑ a, esgn a • f a a = 0)
    (ker : ∀ b, ∑ a, k a • f a b = 0) :
    0 ≤ qform f ∧ (qform f = 0 → ∀ b a, f a b = 0) := by
  refine sum_pos_def _ _ fun b => ?_
  have e : (∑ a, esgn a * det2 f a b) = ∑ a, esgn a * ip (f a b) (f a b) := by
    have trb := congrArg (ip (f b b)) tr
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at trb
    simp only [det2, mul_sub, Finset.sum_sub_distrib, trb, sub_zero]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sym a b]
  rw [e]
  exact vector hk _ (ker b)

/-! ### Minor identity -/

variable {d : Drum} (X : Fin 4 → Jet d.zone (V 4)) (U : Fin 4 → Jet d.zone E)

def bracket (a b : Fin 4) := D (X a) (X b) - D (X b) (X a)

def wr (a b : Fin 4) : Jet d.zone (V 4) :=
  flux (U b) (D (X b) (U a)) (X a) - flux (U b) (D (X a) (U a)) (X b)

lemma div_wr [UIdx] (a b : Fin 4) (p : d.zone.Loc) :
    (wr X U a b).div p = det2 (fun i j => D (X i) (U j) p) a b +
      ip (U b p) (D (bracket X a b) (U a) p) +
      (ip (U b p) (D (X b) (U a) p) * (X a).div p -
        ip (U b p) (D (X a) (U a) p) * (X b).div p) := by
  rw [bracket, ← D_comm]
  simp only [wr, flux, div_sub, div_smul, D_bilin, run_sub, run_add, run_mul, run_bilin,
    map_sub, det2]
  abel

def test : Jet d.zone ℝ :=
  ∑ b, ∑ a, esgn a • (wr X U a b).div

theorem total_test {μ : Test d.zone} (hor : μ.Horizontal)
    (sp : ∀ a, (X a).Spatial) (wall : ∀ a, (U a).WallsZero) :
    Ev (μ.total (test X U) = 0) := by
  have hx (a) [UIdx] (p : d.zone.Loc) : X a p 0 = 0 :=
    congrArg (fun j : Jet d.zone ℝ => j p) (sp a)
  have pair (a b) : Ev (μ.total (wr X U a b).div = 0) := by
    apply hor
    · exact Jet.ext (by intro i p; simp [wr, flux, hx])
    · refine Ev.mono (wall b) ?_
      intro i h p hp
      simp [wr, flux, h p hp]
  have both : Ev (∀ a b, μ.total (wr X U a b).div = 0) :=
    eventually_all.mpr fun a => eventually_all.mpr (pair a)
  refine both.mono ?_
  intro i h
  simp [test, Test.total_sum, Test.total_smul, h]

lemma test_zero [UIdx] (p : d.zone.Loc)
    (hu : ∀ a, U a p = 0) (hd : ∀ a b, D (X a) (U b) p = 0) :
    test X U p = 0 := by
  simp [test, div_wr, det2, hu, hd]

/-! ### Evaluation -/

variable {X U} {p : Probe d.zone} {s : Hy ℝ} {f : Fin 4 → Fin 4 → E}

theorem evaluate
    (tiny : ∀ a, ‖U a p.x‖ ≺₀ s)
    (grad : ∀ a b, Lead (D (X a) (U b) p.x) s (f a b))
    (divX : ∀ a, (X a).div p.x ≲ 1)
    (comm : ∀ a b, ‖D (bracket X a b) (U a) p.x‖ ≲ s) :
    Lead (test X U p.x) (s^2) (qform f) := by
  have hs := (grad 0 0).pos
  have pair (a b : Fin 4) : Lead ((wr X U a b).div p.x) (s^2) (det2 f a b) := by
    obtain ⟨da, ha⟩ := Lead.exists_real (.of_forall zero_lt_one) (divX a)
    obtain ⟨db, hb⟩ := Lead.exists_real (.of_forall zero_lt_one) (divX b)
    obtain ⟨c, hc⟩ := Lead.exists hs (comm a b)
    have h0 := Lead.of_little hs (tiny b)
    simp only [div_wr, det2]
    have principal := (ip_lead (grad a b) (grad b a)).sub (ip_lead (grad b b) (grad a a))
    simpa only [map_zero, zero_apply, zero_mul, sub_self, add_zero] using
      (principal.add (ip_lead h0 hc)).add
        ((mul_lead (ip_lead h0 (grad b a)) ha).sub (mul_lead (ip_lead h0 (grad a a)) hb))
  simp only [test, run_sum, run_real_smul, smul_eq_mul, qform]
  have pos := (pair 0 0).pos
  exact Lead.sum pos _ fun b _ => Lead.sum pos _ fun a _ => (pair a b).const_smul _

end Minor

/-! ### Normalizing by a localized energy

This lets one recover either boundedness or tininess from corresponding
lower-order assumptions using one positivity argument.
-/

/-- A scale at which the claimed estimate would imply tininess. -/
structure Zoom (b : Bool) (r : Hy ℝ) : Prop where
  pos : Ev (0 < r)
  tiny {x a : Hy ℝ} : x ≲{b} a → x ≺₀ r*a

variable {b : Bool} {z : Zone} {r : Hy ℝ}

lemma Zoom.of_failure (hr : Ev (0 ≤ r)) (fail : ¬ r ≲{b} 1) : Zoom b r := by
  have nz : Ev (r ≠ 0) := by
    rw [ev_not]
    exact fun h => fail (Rel.pre (Bound.of_ev_eq h) Rel.zero)
  refine ⟨(hr.and nz).mono (fun h => lt_of_le_of_ne h.1 (Ne.symm h.2)), ?_⟩
  intro x a h
  cases b with
  | false => simpa only [one_mul] using (StrictBound.little fail).mul_bound h
  | true =>
    have s : 1 ≲ r := by
      by_contra hn
      exact fail (StrictBound.little hn)
    simpa only [one_mul] using s.mul_little h

lemma Zoom.scale_pos (h : Zoom b r) (p : Probe z) : Ev (0 < r*p.A) :=
  (h.pos.and p.pos).mono fun e => mul_pos e.1 e.2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem normalize {F : Jet z E} {μ : Test z}
    (h : ∀ s : Hy ℝ, Zoom b s →
      (∀ᶠ p in μ.probes, ‖F p.x‖ ≲ s*p.A) →
        ∀ᶠ p in μ.probes, ‖F p.x‖ ≺₀ s*p.A) :
    ∀ᶠ p in μ.probes, ‖F p.x‖ ≲{b} p.A := by
  apply (μ.norm2_one_iff F).mp
  by_contra fail
  have zoom := Zoom.of_failure (.of_forall (μ.norm2_nonneg F)) fail
  have k := (μ.norm2_iff (R := Little) F).mpr (h _ zoom ((μ.norm2_iff (R := Bound) F).mp .rfl))
  exact (k.strict (zoom.pos.mono fun h => h.ne')).not_bound .rfl

/-- It suffices to upgrade a normalized bound on an arbitrary
radially localized field to a vanishing bound at that scale. -/
theorem local_normalize {d : Drum} {I : Set ℝ} {F : Jet d.zone E} {μ : Test d.zone}
    (op : IsOpen I)
    (h : ∀ (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f), tsupport f ⊆ I →
      ∀ s : Hy ℝ, Zoom b s →
        (∀ᶠ p in μ.probes, ‖(d.radial f hf • F) p.x‖ ≲ s*p.A) →
        ∀ᶠ p in μ.probes, ‖(d.radial f hf • F) p.x‖ ≺₀ s*p.A) :
    ∀ᶠ p in μ.probes, p.rad ∈ I → ‖F p.x‖ ≲{b} p.A := by
  refine eventually_radial op fun f hf hs => ?_
  refine (normalize (h f hf hs)).mono fun p hp _ he => ?_
  have sc := (lead_one.mpr (p.near_radial f hf)).same_order (by rw [he]; exact one_ne_zero)
  simp only [Jet.run_smul, norm_smul] at hp
  exact Rel.pre (by simpa only [one_mul] using sc.2.mul (Bound.refl ‖F p.x‖)) hp

end C.Local

/-!
## Elliptic recovery in the compact energy argument

Produces `Scene.prepare` and `Scene.exterior`.

Apply the minor identity off the walls with spatial vector fields
obtained by projecting the frame along coordinate time (the limit of L).
Even in the boundedness stage we reason with an actual leading tensor:
the normalization uses the norm of the *localized* top jet; lower jets
and errors are always negligible at this scale. For instance a weak bound
on the Y row yields a vanishing L row on the symbol (off trapping).
-/

namespace C.Scene

variable {s : Scene} {p : Probe s.d.zone}

/-! ### Frame bounds -/

namespace Elliptic

lemma lower_cap (g : s.GeoOK p) {Z : Jet s.d.zone (V 4)} (h : PCap p.x 1 false Z 1) :
    PCap p.x 1 false (s.fr.lower Z) 1 :=
  (g.e_cap.mono (by decide : 1 ≤ 3)).bilin_unit mvL h

lemma lift_bound (g : s.GeoOK p) {Z : Jet s.d.zone (V 4)} (h : ‖Z p.x‖ ≲ 1) :
    ‖s.fr.lift Z p.x‖ ≲ 1 :=
  Rel.norm_bilin (b := false) mvL (Rel.mul_unit g.θ_cap.val h)

lemma cart_cap (a : Fin 4) : PCap p.x 1 false (cart s.d.zone a) 1 :=
  Cap.const (Lead.const _).bound

lemma div_bound {d : Drum} {q : Probe d.zone} {Z : Jet d.zone (V 4)}
    (h : PCap q.x 1 false Z 1) : Z.div q.x ≲ 1 := by
  have hv : PCap q.x 0 false Z.div 1 := Cap.sum fun i _ => (h.P i).get i
  exact (abs_same _).2.trans hv.val

lemma lower_near (g : s.GeoOK p) {Z : Jet s.d.zone (V 4)} {v : V 4}
    (h : Near (𝓝 v) (Z p.x)) :
    Near (𝓝 (mvL (Geo.e 0 p.pole) v)) (s.fr.lower Z p.x) := by
  change Near _ (mvL (s.fr.e p.x) (Z p.x))
  exact ((Near.const mvL).clm_apply g.e_lim).clm_apply h

open Local Local.Minor

/-- Spatial direction obtained by projecting a frame axis along
the limiting time translation (the time coordinate vector). -/
def field (s : Scene) (a : Fin 4) :=
  let e := s.fr.lower (cart s.d.zone a)
  e - e.get 0 • cart s.d.zone 0

lemma spatial (s : Scene) (a : Fin 4) : (field s a).Spatial :=
  Jet.ext (by intro _ p; simp [field, cart])

lemma field_cap (g : s.GeoOK p) (a : Fin 4) :
    PCap p.x 1 false (field s a) 1 :=
  have h := lower_cap g (cart_cap a)
  h.sub ((h.get 0).smul_unit (cart_cap 0))

lemma bracket_bound (g : s.GeoOK p) (a b : Fin 4) :
    ‖Minor.bracket (field s) a b p.x‖ ≲ 1 := by
  have x := field_cap g a
  have y := field_cap g b
  exact ((y.vec (x.mono (by decide : 0 ≤ 1))).sub (x.vec (y.mono (by decide)))).val

/-! ### Symbol calculation -/

/-- Interior assumptions needed for elliptic recovery.
We allow a bound on either the L or (off trapping) the Y row. -/
structure Input (s : Scene) (p : Probe s.d.zone) (b : Bool) : Prop extends s.Start p where
  ext : p.rad < 1/2
  row :
    (‖evalSlot (s.L p.x) (s.F s.n p.x)‖ ≲{b} p.A) ∨
    (p.rad ≠ 1/3 ∧ ‖evalSlot (s.Y p.x) (s.F s.n p.x)‖ ≲{b} p.A)

variable {b : Bool}

theorem input_row (h : Input s p b) :
    ∃ (Z : Jet s.d.zone (V 4)) (a : ℝ), a ≠ 0 ∧
      Near (𝓝 (a • Geo.Li 0 p.pole)) (Z p.x) ∧
      ‖evalSlot (Z p.x) (s.F s.n p.x)‖ ≲{b} p.A := by
  rcases h.row with l | ⟨off, y⟩
  · exact ⟨s.L, 1, one_ne_zero, by simpa using h.L_lim h.ext, l⟩
  · refine ⟨s.Y, Geo.f 0 p.pole, ?_, ?_, y⟩
    · rw [Ne, (h.outside h.ext).f_trap, p.x_pole]
      exact off
    · rw [← Geo.Yi_zero]
      exact h.Y_lim h.ext

/-- After cutting off, directional derivatives of the previous
jet have leading part given by the top symbol. -/
theorem symbol_at {i : ℕ} (hi : i = s.m) (h : Input s p b)
    {r : Hy ℝ} (zoom : Zoom b r)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) {t : Tensor (i+1)}
    (ht : Lead ((s.d.radial f hf • s.F (i+1)) p.x) (r*p.A) t) :
    t ∈ good i ∧ evalSlot (Geo.Li 0 p.pole) t = 0 ∧
    Lead ((s.d.radial f hf • s.F i) p.x) (r*p.A) 0 ∧
    ∀ Z : Jet s.d.zone (V 4), ∀ v, Near (𝓝 v) (Z p.x) →
      Lead (D (s.fr.lower Z) (s.d.radial f hf • s.F i) p.x) (r*p.A) (evalSlot v t) := by
  subst i
  have rz := zoom.scale_pos p
  have near := p.near_radial f hf
  have m : s.m ≤ s.n := Nat.le_succ _
  have lower : s.Subtop p b := fun _ hj => Rel.of_little (h.tiny _ hj)
  have low := lower _ le_rfl
  have ll := Lead.of_little rz (zoom.tiny low)
  simp only [run_smul] at ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← badProj_eq_zero_iff]
    apply (ht.clm _).eq_zero
    have bd := h.bad m (fun i lt => lower i lt.le)
    exact zoom.tiny (by
      simp only [map_smul]
      exact Rel.norm_smul (Rel.mul_unit (lead_one.mpr near).bound bd))
  · obtain ⟨Z, a, ha, v, bound⟩ := input_row h
    have l := ((lead_one.mpr v).clm evalSlot).ap1 ht
    have tiny := Rel.norm_smul (Rel.mul_unit (lead_one.mpr near).bound bound)
    have z := l.eq_zero (zoom.tiny (by simpa only [map_smul] using tiny))
    rw [map_smul, smul_apply, smul_eq_zero] at z
    exact z.resolve_left ha
  · simp only [run_smul]
    simpa only [smul_zero] using (lead_one.mpr near).smul1 ll
  · intro Z v hv
    have e := h.direction (lead_one.mpr hv).bound m low
    have herr := Lead.of_little rz (zoom.tiny e)
    have der := p.near_D_radial f hf (lower_near h.toGeoOK hv)
    have id [UIdx] : let c := s.d.radial f hf
        D (s.fr.lower Z) (c • s.F s.m) p.x =
        D (s.fr.lower Z) c p.x • s.F s.m p.x +
          (c p.x • (D (s.fr.lower Z) (s.F s.m) p.x - evalSlot (Z p.x) (s.F s.n p.x)) +
          evalSlot (Z p.x) (c p.x • s.F s.n p.x)) := by
      simp only [D_smul, run_add, run_smul, map_smul, smul_sub, sub_add_cancel]
    dsimp only at id
    simp only [id]
    simpa only [smul_zero, zero_add] using
      ((lead_one.mpr der).smul1 ll).add
        (((lead_one.mpr near).smul1 herr).add (((lead_one.mpr hv).clm evalSlot).ap1 ht))

/-- Inside the annulus the differentiated array has precisely
the leading symbol predicted by the jet identities. -/
theorem detect {j : ℕ} (hj : j+1 = s.m) (h : Input s p b)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) {r : Hy ℝ} (zoom : Zoom b r)
    (bound : ‖(s.d.radial f hf • s.F (j+2)) p.x‖ ≲ r*p.A) :
    let V := s.d.radial f hf • s.F (j+1)
    let U a := Jet.map (row a) V
    Deposit ((r*p.A)^2) (test (field s) U p.x)
      (‖(s.d.radial f hf • s.F (j+2)) p.x‖ ≺₀ r*p.A) := by
  intro V U
  obtain ⟨t, ht⟩ := Lead.exists (zoom.scale_pos p) bound
  obtain ⟨good, ker, low, der⟩ := symbol_at hj h zoom f hf ht
  let g a b := row b (row a t)
  have hg (a) : Lead (D (field s a) V p.x) (r*p.A) (row a t) := by
    have l := der (cart _ a) (e4 a) (Near.const _)
    have m : Near (𝓝 (Geo.Li 0 p.pole)) (s.fr.lift (cart s.d.zone 0) p.x) :=
      ((Near.const mvL).clm_apply h.θ_lim).clm_apply (Near.const (e4 0))
    have u := der _ _ m
    rw [e4, evalSlot_single] at l
    rw [ker, h.valid.lower_lift] at u
    have d := lower_near h.toGeoOK (Z := cart _ a) (Near.const (e4 a))
    simp only [field, D_sub_left, D_smul_left]
    simpa only [smul_zero, sub_zero] using! l.sub ((lead_one.mpr (d.apply 0)).smul1 u)
  have e : Lead (test (field s) U p.x) ((r*p.A)^2) (qform g) := by
    refine evaluate (fun a => Rel.norm_map (b := true) (row a) low.little) ?_
      (fun a => div_bound (field_cap h.toGeoOK a)) ?_
    · intro a b
      rw [D_map]
      exact (hg a).clm (row b)
    · intro a b
      obtain ⟨v, hv⟩ := Lead.exists (.of_forall zero_lt_one)
        (lift_bound h.toGeoOK (bracket_bound h.toGeoOK a b))
      have l := der _ v (lead_one.mp hv)
      rw [h.valid.lower_lift] at l
      rw [D_map]
      exact (l.clm (row a)).bound
  have orth (b) : ∑ a, Geo.Li 0 p.pole a • g a b = 0 := by
    rw [evalSlot_apply] at ker
    simpa only [map_sum, map_smul, map_zero] using congrArg (row b) ker
  obtain ⟨nonneg, detect⟩ := positive (h.outside h.ext).timelike_L
    (fun a b => good_swap good ..)
    (by simpa [g, Fin.sum_univ_four, esgn] using good_trace good)
    orth
  refine e.pays nonneg fun z => ?_
  have zero : t = 0 :=
    row_ext fun a => row_ext fun b => by rw [map_zero, map_zero]; exact detect z b a
  exact Lead.little (zero ▸ ht)

/-- Elliptic recovery on an open exterior annulus. -/
theorem recover_full {I : Set ℝ} {μ : Test s.d.zone}
    (op : IsOpen I) (sub : I ⊆ Set.Ioo 0 (1/2)) (hor : μ.Horizontal)
    (h : ∀ᶠ p in μ.compact, p.rad ∈ I → Input s p b) :
    ∀ᶠ p in μ.compact, p.rad ∈ I → s.Full p b := by
  obtain ⟨j, hj⟩ : ∃ j, j+1 = s.m :=
    ⟨_, Nat.succ_pred_eq_of_pos (lt_of_lt_of_le (by decide) s.large)⟩
  unfold Full n
  rw [← hj]
  refine Eventually.filter_mono μ.compact_le <|
    local_normalize op fun f hf hs r zoom bound => ?_
  let U a := Jet.map (row a) (s.d.radial f hf • s.F (j+1))
  have wall (a) : (U a).WallsZero :=
    s.wall fun p he =>
      (p.radial_zero f hf fun g => he (sub (hs g))).mono fun z => by simp [U, z]
  have e := total_test (field s) U hor (spatial s) wall
  refine Test.paid (r := r^2) (test (field s) U) ?_
    (.of_nonneg (e.mono fun e => neg_nonneg.mpr e.le))
  filter_upwards [Test.compact_iff.mp h, bound] with p hp hb
  by_cases he : p.rad ∈ I
  · simp only [← mul_pow]
    exact detect hj (hp (sub he).1 he) f hf zoom hb
  have hs' : p.rad ∉ tsupport f := fun h' => he (hs h')
  have hr := p.radial_zero f hf hs'
  have hd := p.radial_deriv_zero f hs'
  apply Deposit.trivial
  · refine (hr.and hd).mono ?_
    rintro i ⟨h1,h2⟩
    refine test_zero _ _ _ (fun a => ?_) (fun a b => ?_)
    · simp [U, h1]
    · simp [U, D_map, D_smul, Drum.D_radial, h1, h2]
  · exact (Bound.of_ev_eq (hr.mono (by intro i e; simp [e]))).trans_little Little.zero

end Elliptic

open Local Elliptic Set

section

variable {b : Bool} {t : s.d.Time}

/-! ### Stages -/

theorem bulk_recovery
    (h : ∀ᶠ p in t.bulk.compact, s.Start p ∧ s.Mixed p b) :
    ∀ᶠ p in t.bulk.compact, p.rad < 1/2 → p.rad ≠ 1/3 → s.Full p b := by
  let I := Ioo 0 (1/2 : ℝ) \ {1/3}
  have input : ∀ᶠ p in t.bulk.compact, p.rad ∈ I → Input s p b :=
    h.mono fun _ hp hr => ⟨hp.1, hr.1.2, .inr ⟨hr.2, hp.2.y hr.1.2⟩⟩
  have r := recover_full (isOpen_Ioo.sdiff isClosed_singleton) sdiff_subset
    t.bulk_horizontal input
  filter_upwards [r, t.bulk.compact_rad] with p hp hpos
  exact fun he off => hp ⟨⟨hpos, he⟩, off⟩

/-- First elliptic pass: boundedness off trapping. -/
public theorem prepare
    (h : ∀ᶠ p in t.bulk.compact,
      s.Start p ∧ s.GeoLoss p ∧ (1/2 ≤ p.rad → s.Full p false)) :
    ∀ᶠ p in t.bulk.compact, s.Bulk p := by
  have k := bulk_recovery (h.mono fun _ hp => ⟨hp.1, hp.1.mixed⟩)
  filter_upwards [h, k] with p hp bound
  exact ⟨hp.1, hp.2.1, fun off =>
    (lt_or_ge _ _).elim (fun e => bound e off) hp.2.2⟩

/-- Final elliptic pass: exterior improvement. -/
public theorem exterior (r : s.Ready t) (e : s.Escape t) : s.Exterior t where
  toEscape := e
  off := bulk_recovery ((r.bulk.and e.both).mono fun _ hp =>
    ⟨hp.1.toStart, hp.2⟩)
  flux := by
    have input : ∀ᶠ p in t.slice.compact, p.rad ∈ Ioo 0 (1/2) → Input s p true :=
      (r.last.and e.time).mono fun _ hp hr => ⟨hp.1.toStart, hr.2, .inl (hp.2 hr.2)⟩
    have rr := recover_full isOpen_Ioo Subset.rfl t.slice_horizontal input
    filter_upwards [rr, t.slice.compact_rad] with p hp hpos
    exact fun he => hp ⟨hpos, he⟩

end

/-! ### Filling the trap

If we also control the full top jet and (on exterior bulk)
the X derivative thereof, vanishing extends over trapping.
Use an integration by parts argument: multiply the squared
top jet by a radial defining function for the trapping shell;
differentiate along X.
-/

variable {t : s.d.Time}
local notation "F" => s.F s.n
local notation "X" => s.fr.lower s.X
private abbrev ext := Ioo 0 (1/2 : ℝ)

variable (s) in
private def J (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) :=
  flux F (s.d.radial g hg • F) X

variable {g : ℝ → ℝ} {hg : ContDiff ℝ ∞ g}

private lemma deposit
    (h : s.Bulk p) (full : s.Full p false)
    (off : p.rad ≠ 1/3 → s.Full p true) (e : p.rad < 1/2)
    (next : ‖evalSlot (s.X p.x) (s.F (s.n+1) p.x)‖ ≲ p.A)
    (root : g (1/3) = 0) (neg : deriv g (1/3) < 0) :
    Deposit (p.A^2) ((J s g hg).div p.x) (s.Full p true) := by
  let x := Geo.e 0 p.pole *ᵥ Geo.Xi 0 p.pole
  have nx : Near (𝓝 x) (X p.x) := lower_near h.toGeoOK (h.X_lim e)
  have c := lower_cap h.toGeoOK ((h.X_cap e).mono (by decide))
  have bound : ‖D X F p.x‖ ≲ p.A := (h.direction (h.X_cap e).val le_rfl full).of_gap next
  obtain ⟨u, hu⟩ := Lead.exists p.pos full
  obtain ⟨v, hv⟩ := Lead.exists p.pos bound
  have near := lead_one.mpr (p.near_radial g hg)
  have z : g p.rad • u = 0 := by
    by_cases he : p.rad = 1/3
    · rw [he, root, zero_smul]
    · rw [hu.eq_zero (off he), smul_zero]
  have tiny := near.smul1 hu
  rw [z] at tiny
  have d := lead_one.mpr (p.near_D_radial g hg nx)
  have lead : Lead (D X (s.d.radial g hg • F) p.x) p.A
      ((deriv g p.rad * covX p.pole ⬝ᵥ x) • u + g p.rad • v) := by
    rw [D_smul]
    exact (d.smul1 hu).add (near.smul1 hv)
  have q := flux_div (div_bound c) bound (H := s.d.radial g hg • F) tiny.little hu lead
  by_cases he : p.rad = 1/3
  · simp only [he, root, zero_smul, add_zero, map_smul, smul_eq_mul] at q
    have pos := mul_pos_of_neg_of_neg neg (h.outside e).Xi_trans
    refine q.pays (mul_nonneg pos.le (ip_nonneg _)) (fun w => ?_)
    have zz := ip_zero ((mul_eq_zero.mp w).resolve_left pos.ne')
    exact Lead.little (zz ▸ hu)
  · exact q.pays (by rw [hu.eq_zero (off he), map_zero, zero_apply]) (fun _ => off he)

private lemma tiny (hs : tsupport g ⊆ ext)
    (slice : 0 < p.rad → s.Slice p ∧ s.Full p true) :
    J s g hg p.x 0 ≺₀ p.A^2 := by
  by_cases he : p.rad ∈ ext
  · obtain ⟨h, small⟩ := slice he.1
    exact (flux_tiny (Z := X) (H := s.d.radial g hg • F)
      (h.lower_bd (h.X_cap he.2).val) h.full
      (Rel.norm_smul (Rel.mul_unit (lead_one.mpr (p.near_radial g hg)).bound small))).apply 0
        |>.little_real
  · refine (Bound.of_ev_eq ?_).trans_little Little.zero
    exact (p.radial_zero g hg (fun e => he (hs e))).mono
      fun e => by simp [J, flux, e]

public theorem fill (v : s.Vanish t)
    (more : ∀ᶠ p in t.bulk.compact, s.Full p false ∧
      (p.rad < 1/2 → ‖evalSlot (s.X p.x) (s.F (s.n+1) p.x)‖ ≲ p.A)) :
    ∀ᶠ p in t.bulk.compact, s.Full p true := by
  obtain ⟨g,hg,hs,root,neg⟩ : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ tsupport g ⊆ ext ∧
      g (1/3) = 0 ∧ deriv g (1/3) < 0 := by
    obtain ⟨f,hf,sub,h⟩ := exists_radial_cutoff (isOpen_Ioo.mem_nhds
      (show (1/3) ∈ ext from ⟨by norm_num, by norm_num⟩))
    let a (x : ℝ) := 1/3 - x
    refine ⟨f * a, hf.mul (contDiff_const.sub contDiff_id),
      (tsupport_mul_subset_left ..).trans sub, by simp [a], ?_⟩
    rw [(h.mul (EventuallyEq.refl _ a)).deriv_eq, one_mul]
    simp [a]
  rw [Test.compact_iff]
  apply t.bulk_paid (J s g hg)
  · exact s.wall fun p he =>
      (p.radial_zero g hg fun e => he (hs e)).mono fun z => by simp [J, flux, z]
  · filter_upwards [Test.compact_iff.mp (v.bulk.and (v.off.and more))] with p hp
    by_cases e : p.rad ∈ ext
    · obtain ⟨h, off, full, xn⟩ := hp e.1
      have k := deposit (hg := hg) h full off e.2 (xn e.2) root neg
      exact ⟨k.1, fun d _ => k.2 d⟩
    · refine .trivial ?_ fun hr => (hp hr).2.1 (by intro eq; exact e ⟨hr, by rw [eq]; norm_num⟩)
      have ns := fun hx => e (hs hx)
      have hd := p.radial_deriv_zero g ns
      filter_upwards [p.radial_zero g hg ns, hd] with i e₁ e₂
      simp [J, flux, div_smul, D_bilin, D_smul, Drum.D_radial, e₁, e₂]
  · exact (Test.compact_iff.mp (v.last.and v.flux)).mono fun _ => tiny hs
  · exact (Test.compact_iff.mp v.init).mono fun _ => tiny hs

end C.Scene

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
