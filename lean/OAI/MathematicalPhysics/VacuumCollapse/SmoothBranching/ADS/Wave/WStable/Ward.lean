module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackAPITubeAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIAF
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIMoment
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCoreOscillator
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.SpinCalc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KRing

/-!
# Differentiating the ordered-leg covariance

Infinitesimal Poincaré symmetries and arcs of radiation inputs.
Internal algebra for the pose part of the reflecting stability
proof. All identities here are exact. They will let us concentrate
on interaction estimates away from the diagonal (distinct chambers),
by testing against special *global* motions for which we can compute
the total response exactly. And even these off-diagonal measurements
have identities among them. In particular we can avoid estimating
many singular pieces by interchanging boosts with vertex translations.

* Derivative rules for the open-leg kernel via arcs (`af_drift`).
* Verification of the infinitesimal Poincaré law including boosts
  (via shear matrices spanning the traceless spinor infinitesimals).
  Both covariance of the ordered interaction and skew-adjointness.
* Also unitary dilation. Tube preservation by all generators.
* Commutators, and versions of Ward in terms of forms. `heel_pull`:
  transferring the boost to the other chamber and recentering it
  on that chamber, a way to exchange a vertex translation for
  **centered** boosts. Also `heel_commute`, to use when both
  variations are translations.
* For a primary equilibrium (`Harbor`), the pulse of a common
  Poincaré motion tested against any variation is an external-potential
  Ward form (`hear`). Dilation counterpart via a finite variation
  followed by differentiation (`dilate_pulse`).

See ADS hstable on the pose Hessians and symmetry shortcuts for
related calculations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Ward

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped ZoomCalc.KRing
open Pack ZoomCalc KSpin
open scoped Matrix ComplexConjugate

class Apprentice : Prop where
  [toArcTheory : ArcTheory]
  [toElemTheory : ElemTheory]
  [toGenericTheory : GenericTheory]
  [toIntegrationTheory : IntegrationTheory]
  [toKIPTheory : KIPTheory]
  [toFourierTheory : FourierTheory]
  [toAFTheory : AFTheory]
  [toLinChangeTheory : LinChangeTheory]
  [toTubeTheory : TubeTheory]
  [toMomentTheory : MomentTheory]

theorem Apprentice.provider
    [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
    [KIPTheory] [FourierTheory] [AFTheory] [LinChangeTheory]
    [TubeTheory] [MomentTheory] : Apprentice := .mk
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.WStable.Ward.Apprentice.provider

open Apprentice in
attribute [scoped instance]
  toArcTheory toElemTheory toGenericTheory toIntegrationTheory
  toKIPTheory toFourierTheory toAFTheory toLinChangeTheory
  toTubeTheory toMomentTheory

-- Most lemmas below work with the same ambient toolkit (internal).

set_option linter.unusedSectionVars false
variable [Apprentice]
variable [Zoom]

/-! ## Differentiating the open-leg kernel -/

structure Slide (x : K → Rad) : Prop where
  smooth : Arc x
  soft : ∀ t ∈ delta, SoftZ (x t)

def drop (x : K → Rad) (t : K) : Rad :=
  fun p => shiftZ (fun t => x t p) t

variable {x y z : K → Rad}

theorem Slide.rest (hx : Slide x) : Slide (fun _ => x 0) :=
  ⟨.const _, fun _ _ => hx.soft _ zero_mem_delta⟩

lemma advance_drop (x : K → Rad) (t : K) : x 0 + t • drop x t = x t := by
  funext p
  simp only [drop, Pi.add_apply, Pi.smul_apply, smul_shiftZ, add_sub_cancel]

lemma drop_zero (x : K → Rad) (p : Sp) : drop x 0 p = difZ (fun t => x t p) 0 1 := slopeZ_zero ..

lemma Slide.drop (hx : Slide x) : Slide (Ward.drop x) := by
  refine ⟨fun p => (hx.smooth.apply p).shift, fun t ht => ?_⟩
  by_cases h : t = 0
  · subst t
    rw [funext (drop_zero x)]
    exact softZ_difZ_arc hx.smooth hx.soft zero_mem_delta _
  · have e := advance_drop x t
    rw [add_comm, ← eq_sub_iff_add_eq, ← eq_inv_smul_iff₀ h] at e
    rw [e]
    exact ((hx.soft t ht).sub (hx.soft _ zero_mem_delta)).const_smul t⁻¹

lemma af_slides (hx : Slide x) (hy : Slide y) (hz : Slide z) (L : K) :
    Arc (fun t => afOrder L (x t) (y t) (z t)) := by
  obtain ⟨a, h⟩ := arc_common_band hx.smooth hx.soft
  obtain ⟨b, g⟩ := arc_common_band hy.smooth hy.soft
  obtain ⟨c, d⟩ := arc_common_band hz.smooth hz.soft
  let p := max a (max b c)
  have ha : a ≤ p := le_max_left ..
  have hb : b ≤ p := le_max_of_le_right (le_max_left ..)
  have hc : c ≤ p := le_max_of_le_right (le_max_right ..)
  exact afOrder_laws.arc (fun _ ht => (h _ ht).mono ha ha)
    (fun _ ht => (g _ ht).mono hb hb) (fun _ ht => (d _ ht).mono hc hc)
    (.const L) hx.smooth hy.smooth hz.smooth

lemma cast_smul (t : K) (x : Rad) : (t : KC) • x = t • x :=
  IsScalarTower.algebraMap_smul ..

lemma af_sm1 (L t : K) (x y z : Rad) :
    afOrder L (t • x) y z = t • afOrder L x y z := by
  simp only [← cast_smul, afOrder_smul_fst]

lemma af_sm2 (L t : K) (x y z : Rad) :
    afOrder L x (t • y) z = t • afOrder L x y z := by
  simp only [← cast_smul, afOrder_smul_snd]

lemma af_sm3 (L t : K) (x y z : Rad) :
    afOrder L x y (t • z) = t • afOrder L x y z := by
  simp only [← cast_smul, afOrder_smul_thd, KC.conj_ofK]

def Drift (x : K → Rad) (d : K) (v : Rad) : Prop :=
  ∀ p, HasDifZ (fun t => x t p) 0 d (v p)

theorem Slide.launch (hx : Slide x) (d : K) : Drift x d (d • Ward.drop x 0) := by
  intro p
  rw [Pi.smul_apply, drop_zero]
  simpa only [smul_eq_mul, mul_one] using
    ((hx.smooth.apply p).hasDifZ zero_mem_delta 1).dir_smul d

variable {u v w : Rad} {d : K}

lemma Drift.uniq (dx : Drift x d u) (dx' : Drift x d v) : u = v :=
  funext fun p => (dx p).uniq (dx' p)

theorem af_drift (hx : Slide x) (hy : Slide y) (hz : Slide z)
    (dx : Drift x d u) (dy : Drift y d v) (dz : Drift z d w)
    (L : K) :
    Drift (fun t => afOrder L (x t) (y t) (z t)) d
      (afOrder L u (y 0) (z 0) + afOrder L (x 0) v (z 0) +
        afOrder L (x 0) (y 0) w) := by
  rw [dx.uniq (hx.launch d), dy.uniq (hy.launch d), dz.uniq (hz.launch d),
    af_sm1, af_sm2, af_sm3, ← smul_add, ← smul_add]
  intro p
  let h := ((af_slides hx.drop hy hz L).apply p).add
    ((af_slides hx.rest hy.drop hz L).apply p)
  let h2 := h.add ((af_slides hx.rest hy.rest hz.drop L).apply p)
  refine (((HasDifZ.const (afOrder L (x 0) (y 0) (z 0) p)).add
    (HasDifZ.id.smul (h2.hasDifZ zero_mem_delta d))).congr_value ?_).congr ?_
  · rw [zero_add, zero_smul, add_zero]; rfl
  refine Filter.Eventually.of_forall fun t => ?_
  change (afOrder _ _ _ _ + t •
    (afOrder _ _ _ _ + afOrder _ _ _ _ + afOrder _ _ _ _)) p = _
  rw [smul_add, smul_add, ← af_sm1, ← af_sm2, ← af_sm3,
    add_comm (_ + _), ← add_assoc, ← afOrder_add_thd, advance_drop,
    add_comm (afOrder _ (t • _) _ _), ← add_assoc, ← afOrder_add_snd, advance_drop,
    ← afOrder_add_fst, advance_drop]

/-! ## Linear generators -/

def gen (p : Sp → Sp) (u : Rad) : Rad :=
  fun s => difZ u s (p s)

open Filter

def roll (p : Sp → Sp) (C : ℝ) (u : Rad) (t : K) : Rad :=
  fun s => u (s + t • mon C • p s)

@[simp] lemma roll_zero (p C u) : roll p C u 0 = u := by
  funext s; simp [roll]

lemma roll_slide (hu : SoftZ u) (p : Sp →ₗ[K] Sp) (a : ℝ)
    (hp : ∀ s q, Price q s → Price (a+q) (p s)) :
    ∀ᶠ C in atTop, Slide (roll p C u) := by
  obtain ⟨b, hu⟩ := hu
  filter_upwards [eventually_ge_atTop (-a), eventually_ge_atTop (2*b-a)] with C ha hb
  let R (t : K) : Sp →ₗ[K] Sp := LinearMap.id + t • mon C • p
  have he (t : K) (ht : t ∈ delta) (s : Sp) (q : ℝ) (h : ExactPrice q s) :
      ExactPrice q (R t s) :=
    h.add (((mem_delta.mp ht).smul_price ((Price.mon C).smul (hp s q h.price))).mono
      (by linarith only [ha]))
  refine ⟨fun s => ?_, fun t ht => hu.softZ.precomp (R t) ?_⟩
  · by_cases hs : Price (-b) s
    · exact (hu.hol s).line (((Price.mon C).smul (hp s _ hs)).mono (by linarith only [hb]))
    obtain ⟨q,hq⟩ := exists_exact (fun (e : s = 0) => hs (e.symm ▸ Price.zero))
    refine (Arc.const 0).congr fun t ht => (hu.eq_zero ?_).symm
    exact fun hr => hs (hq.price.mono (hr.le (he t ht s q hq).low))
  · rw [injective_iff_map_eq_zero]
    intro s hs
    by_contra h
    obtain ⟨q,hq⟩ := exists_exact h
    exact (he t ht s q hq).ne_zero hs

lemma roll_drift (hu : SoftZ u) (p : Sp → Sp) (C : ℝ) :
    Drift (roll p C u) (mon C)⁻¹ (gen p u) := by
  intro s
  have hs : HasDifZ (fun t => s + t • mon C • p s) 0 (mon C)⁻¹ (p s) :=
    ((HasDifZ.const s).add (HasDifZ.id.smul (.const _))).congr_value
      (by rw [zero_add, zero_smul, add_zero, inv_smul_smul₀ (ExactPrice.mon C).ne_zero])
  refine ((hu.holAt _).hasDifZ_comp hs).congr_value ?_
  rw [zero_smul, add_zero]; rfl

lemma gen_soft (hu : SoftZ u) (p : Sp →ₗ[K] Sp) (a : ℝ)
    (hp : ∀ s q, Price q s → Price (a+q) (p s)) :
    SoftZ (gen p u) := by
  obtain ⟨C,hC⟩ := (roll_slide hu p a hp).exists
  rw [(roll_drift hu p C).uniq (hC.launch _)]
  exact (hC.drop.soft _ zero_mem_delta).const_smul (mon C)⁻¹

/-- Poincaré Ward identity. The first two slots and result are kets;
the third slot a bra, acted on by the conjugate generator. -/
structure Law (g h : Rad → Rad) : Prop where
  skew {u v : Rad} : SoftZ u → SoftZ v → kip2 u (g v) = -kip2 (h u) v
  af {u v w : Rad} : RadNice u → RadNice v → SoftZ w → ∀ L,
    afOrder L (g u) v w + afOrder L u (g v) w + afOrder L u v (h w) =
      g (afOrder L u v w)

namespace Law

variable {g g' h h' : Rad → Rad}

lemma add (p : Law g h) (q : Law g' h') : Law (g+g') (h+h') where
  skew hu hv := by
    rw [Pi.add_apply, kip2_add_right, p.skew hu hv, q.skew hu hv, Pi.add_apply,
      kip2_add_left, neg_add]
  af hu hv hw L := by
    simp only [Pi.add_apply, afOrder_add_fst, afOrder_add_snd, afOrder_add_thd]
    rw [add_add_add_comm (afOrder _ _ _ _), add_add_add_comm,
      p.af hu hv hw, q.af hu hv hw]

lemma smul (p : Law g h) (z : KC) : Law (z • g) (conj z • h) where
  skew hu hv := by
    rw [Pi.smul_apply, kip2_smul_right, p.skew hu hv, Pi.smul_apply,
      kip2_smul_left, starRingEnd_self_apply, mul_neg]
  af hu hv hw L := by
    simp only [Pi.smul_apply, afOrder_smul_fst, afOrder_smul_snd, afOrder_smul_thd,
      starRingEnd_self_apply, ← smul_add, p.af hu hv hw]

end Law

lemma Law.congr {g g' h h' : Rad → Rad} (p : Law g h)
    (e : ∀ u, SoftZ u → g' u = g u) (f : ∀ u, SoftZ u → h' u = h u) :
    Law g' h' where
  skew hu hv := by rw [e _ hv, f _ hu, p.skew hu hv]
  af hu hv hw L := by
    rw [e _ hu.ess.1, e _ hv.ess.1, f _ hw, e _ (afOrder_laws.ess hu hv hw _).1, p.af hu hv hw]

lemma orbit (g : Rad → Rad) (R : ℝ → Rad → K → Rad)
    (base : ∀ C u, R C u 0 = u)
    (slide : ∀ u, SoftZ u → ∀ᶠ C in atTop, Slide (R C u))
    (drift : ∀ C u, SoftZ u → Drift (R C u) (mon C)⁻¹ (g u))
    (iso : ∀ C u v, SoftZ u → SoftZ v → ∀ t, kip2 (R C u t) (R C v t) = kip2 u v)
    (eqv : ∀ C u v w, SoftZ u → SoftZ v → SoftZ w → ∀ L t,
      afOrder L (R C u t) (R C v t) (R C w t) = R C (afOrder L u v w) t) :
    Law g g where
  skew {u v} hu hv := by
    obtain ⟨C,s,t⟩ := ((slide u hu).and (slide v hv)).exists
    have h := KIPTheory.hasDifZ_kip2_arc s.smooth t.smooth
      (fun _ ht => (s.soft _ ht).integrableZ)
      (fun _ ht => (t.soft _ ht).integrableZ) zero_mem_delta (mon C)⁻¹
    simp only [base, iso C u v hu hv, fun i => (drift C u hu i).difZ,
      fun i => (drift C v hv i).difZ] at h
    exact eq_neg_of_add_eq_zero_right (h.uniq (.const _))
  af {u v w} hu hv hw L := by
    obtain ⟨C,s,t,q⟩ := ((slide _ hu.ess.1).and
      ((slide _ hv.ess.1).and (slide _ hw))).exists
    have h := af_drift s t q (drift _ _ hu.ess.1) (drift _ _ hv.ess.1) (drift _ _ hw) L
    simp only [base, eqv _ _ _ _ hu.ess.1 hv.ess.1 hw] at h
    exact h.uniq (drift _ _ (afOrder_laws.ess hu hv hw _).1)

/-! Derive the trace-free linear generators using shears. -/

def slash (m : CMat 2) : Rad → Rad := gen (spMat m)

lemma law_nilp (m : CMat 2) (hz : ∀ c : K, (1 + c • m).det = 1) :
    Law (slash m) (slash m) := by
  have hm (c : K) : (1+c • m).det ≠ 0 := (hz c).trans_ne one_ne_zero
  have e C u t :
      roll (spMat m) C u t = fun s => u (spMat (1 + (t * mon C) • m) s) := by
    funext s
    rw [roll, add_spMat, one_spMat, free_spMat.smul_left, mul_smul]
  refine orbit (slash m) (roll (spMat m)) (roll_zero _) ?_
    (fun _ _ hu => roll_drift hu _ _) ?_ ?_
  · obtain ⟨a,pa⟩ := exists_price m
    exact fun _ hu => roll_slide hu (free_spMat.toBilin m) a
      (fun _ _ h => free_spMat.price pa h)
  · intro C u v hu hv t
    have h := LinChangeTheory.volumeZ_comp_linearEquiv
      (hu.bilinear hv kipLinear).integrableZ (spMatEquiv (hm (t * mon C)))
    rw [abs_det_spMatEquiv _ (by rw [hz, KC.abs_one]), inv_one, one_smul] at h
    rw [e,e]
    exact h
  · intro C u v w hu hv hw L t
    have h := afOrder_laws.rlor hu hv hw L (m := (1 + (t * mon C) • m)⁻¹)
      (by rw [Matrix.det_nonsing_inv, hz, Ring.inverse_one, KC.abs_one])
    simp only [rlor, Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hm (t * mon C)))] at h
    rw [e,e,e,e]
    exact h

lemma law_sum (m n : CMat 2)
    (p : Law (slash m) (slash m)) (q : Law (slash n) (slash n)) :
    Law (slash (m+n)) (slash (m+n)) := by
  have e : ∀ u, SoftZ u → slash (m+n) u = (slash m + slash n) u := by
    intro u hu
    funext s
    rw [slash, gen, add_spMat, (hu.holAt s).difZ_dir_add]
    rfl
  exact (p.add q).congr e e

lemma law_trace (m : CMat 2) (h : m 0 0 + m 1 1 = 0) : Law (slash m) (slash m) := by
  have e : m = !![m 0 0, m 0 0; -m 0 0, -m 0 0] +
      !![0, m 0 1 - m 0 0; 0, 0] + !![0, 0; m 1 0 + m 0 0, 0] := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [eq_neg_of_add_eq_zero_right h]
  rw [e]
  refine law_sum _ _ (law_sum _ _ (law_nilp _ ?_) (law_nilp _ ?_)) (law_nilp _ ?_)
  all_goals intro c; simp [Matrix.det_fin_two]
  kring

abbrev Space := Fin 3 → K

def aberrate (b : Space) : Rad → Rad := -gen (spBoost b)
def tilt (b : Space) : Rad → Rad := -gen (spinGen b)

lemma Law.symneg {f : Rad → Rad} (p : Law f f) : Law (-f) (-f) := by
  simpa only [map_neg, map_one, neg_one_smul] using p.smul (-1)

lemma trace_psigma (b : Space) : psigma b 0 0 + psigma b 1 1 = 0 := by
  simp [psigma, Fin.sum_univ_succ, pauli, mat2]

theorem law_aberrate (b : Space) : Law (aberrate b) (aberrate b) := by
  have e : spBoost b = spMat ((1/2:K) • psigma b) := funext fun s => by
    rw [free_spMat.smul_left]; rfl
  rw [aberrate,e]
  exact (law_trace _ (by rw [Matrix.smul_apply, Matrix.smul_apply, ← smul_add,
    trace_psigma, smul_zero])).symneg

theorem law_tilt (b : Space) : Law (tilt b) (tilt b) := by
  have e : spinGen b = spMat ((-KC.I/2) • psigma b) := funext fun s => by
    rw [smul_spMat]; rfl
  rw [tilt,e]
  exact (law_trace _ (by rw [Matrix.smul_apply, Matrix.smul_apply, ← smul_add,
    trace_psigma, smul_zero])).symneg

lemma tilt_eq (b : Space) (u : Rad) : tilt b u = (-KC.I) • rang b u := by
  funext s
  simp only [tilt, Pi.neg_apply, gen, rang, Pi.smul_apply, smul_smul, neg_mul_neg,
    KC.I_mul_I, neg_one_smul]

/-! ## Space-time translations -/

def waveNum (a : K) (b : Space) (s : Sp) : K :=
  a * spDot s s - spDot s (spSigma b s)

lemma waveNum_eq (a : K) (b : Space) (s : Sp) :
    waveNum a b s = (a - b ⬝ᵥ (Pack.dir s).1) * erg s := by
  rw [waveNum, ← erg_spDot, spDot_sigma, sub_mul]

def shift (a : K) (b : Space) (u : Rad) : Rad :=
  KC.I • mADens (fun n => ↑(a - b ⬝ᵥ n.1)) u

lemma shift_eq (a : K) (b : Space) (u : Rad) (s : Sp) :
    shift a b u s = (KC.I * (waveNum a b s:KC)) • u s := by
  rw [shift, Pi.smul_apply, mADens, waveNum_eq, mul_comm _ (erg _),
    KC.ofK_mul, mul_smul, mul_smul]
  rw [← KC.algebraMap_apply (erg _), IsScalarTower.algebraMap_smul]

def phaseRoll (a : K) (b : Space) (C : ℝ) (u : Rad) (t : K) : Rad :=
  fun s => KC.phase (t * (mon C * waveNum a b s)) • u s

lemma phase_slide (a : K) (b : Space) (hu : SoftZ u) :
    ∀ᶠ C in atTop, Slide (phaseRoll a b C u) := by
  obtain ⟨p,ha⟩ := exists_price (a,b)
  obtain ⟨d,hu⟩ := hu
  let r := max d 0
  have h : Band r u := hu.mono (le_max_left ..) (le_max_left ..)
  filter_upwards [eventually_ge_atTop (2*r-p)] with C hC
  let f := fun t s => t * (mon C * waveNum a b s)
  have hp (t) (ht : t ∈ delta) (s : Sp) (hs : Price (-r) s) : Price 0 (f t s) := by
    have hq : Price (p + (-r + -r)) (waveNum a b s) :=
      (ha.fst.mul (free_spDot.price hs hs)).sub
        ((free_spDot.price hs (free_spSigma.price ha.snd hs)).mono (by linarith only))
    exact ((mem_delta.mp ht).price.mul ((Price.mon C).mul hq)).mono (by linarith only [hC])
  have near (s s' : Sp) (e : s' ∈ disc r s) : Price (-r) (s' - s) :=
    (mem_disc.mp e).price.mono (neg_le_self (le_max_right ..))
  unfold phaseRoll
  constructor
  · intro s
    by_cases hs : Price (-r) s
    · exact ((Arc.id.mul (.const _)).phase
        (fun t ht => (hp t ht s hs).sub (hp _ zero_mem_delta s hs))).smul' (.const _)
    simp only [h.eq_zero hs, smul_zero]
    exact .const _
  · intro t ht
    refine PhaseBand.softZ (p := r) (q := r) ⟨?_, ?_, ?_⟩
    · refine LiftsOn.smul ((LiftsOn.const t).mul ((LiftsOn.const _).mul
        (((LiftsOn.const a).mul (free_spDot.lifts .id .id)).sub
          (free_spDot.lifts .id (free_spSigma.lifts (.const b) .id))))).phase h.lifts
    · intro s hs
      by_contra hn
      exact hs (by rw [h.eq_zero hn, smul_zero])
    · intro s g hg hm
      by_cases hs : Price (-r) s
      · have p' (t' : K) (ht' : t' ∈ delta) : Price 0 (f t (g t')) :=
          hp t ht _ ((sub_add_cancel (g t') s) ▸ (near s _ (hm ht')).add hs)
        have g' : Arc (fun z => waveNum a b (g z)) :=
          ((Arc.const a).mul (free_spDot.arc hg hg)).sub
            (free_spDot.arc hg (free_spSigma.arc (.const b) hg))
        exact (((Arc.const t).mul ((Arc.const _).mul g')).phase
          (fun z hz => (p' z hz).sub (p' _ zero_mem_delta))).smul' ((h.hol s).arc hg hm)
      · refine (Arc.const 0).congr fun z hz => ?_
        have : ¬ Price (-r) (g z) := fun h1 =>
          hs (sub_sub_cancel (g z) s ▸ h1.sub (near s _ (hm hz)))
        simp only [h.eq_zero this, smul_zero]

theorem law_shift (a : K) (b : Space) : Law (shift a b) (shift a b) := by
  refine orbit _ (phaseRoll a b) ?_ (fun _ => phase_slide a b) ?_ ?_ ?_
  · intro C x; funext s; simp only [phaseRoll, zero_mul, KC.phase_zero, one_smul]
  · intro C x _ s
    refine (((HasDifZ.id (x := 0) (v := (mon C)⁻¹) |>.mul (.const (mon C * waveNum a b s)))
      |>.phase).smul' (.const (x s))).congr_value ?_
    rw [shift_eq, smul_zero, add_zero, zero_mul, KC.phase_zero, one_mul, zero_mul,
      add_zero, inv_mul_cancel_left₀ (ExactPrice.mon C).ne_zero]
  · intro C u v _ _ t
    unfold kip2 phaseRoll
    simp only [kip_smul_left, kip_smul_right, KC.conj_phase, ← mul_assoc, ← KC.phase_add,
      add_neg_cancel, KC.phase_zero, one_mul]
  · intro C u v w hu hv hw L t
    have e x : phaseRoll a b C x t = rchirp (t * mon C * a) ((-(t * mon C)) • b) x := by
      funext s
      unfold phaseRoll waveNum rchirp
      rw [← erg_spDot, ← spDot, free_spSigma.smul_left, free_spDot.smul_right]
      congr 2
      ring
    rw [e,e,e,e, afOrder_laws.rchirp hu hv hw]

/-! ## Dilation orbits -/

def dilate (u : Rad) : Rad := KC.I • mATime 1 u

def stretch (C : ℝ) (t : K) : K := 1 + t * mon C

lemma stretch_pos {C : ℝ} (hC : 0 ≤ C) {t : K} (ht : t ∈ delta) : 0 < stretch C t := by
  have h : High 0 (t * mon C) :=
    ((mem_delta.mp ht).mul_price (Price.mon C)).mono (by rwa [zero_add])
  have e := h.abs_lt_mon
  rw [mon_zero] at e
  exact neg_lt_iff_pos_add'.mp (abs_lt.mp e).1

@[simp] lemma stretch_zero (C : ℝ) : stretch C 0 = 1 := by simp [stretch]

lemma stretch_hasDifZ (C : ℝ) : HasDifZ (stretch C) 0 (mon C)⁻¹ 1 := by
  exact ((HasDifZ.const (x := 0) (v := (mon C)⁻¹) (1 : K)).add (HasDifZ.id.mul (.const (mon C)))).congr_value
    (by rw [zero_add, zero_mul, add_zero, inv_mul_cancel₀ (mon_pos C).ne'])

def scaleRoll (C : ℝ) (u : Rad) (t : K) : Rad := rdil (stretch C t) u

@[simp] lemma scaleRoll_zero (C : ℝ) (u : Rad) : scaleRoll C u 0 = u := by
  funext s; simp [scaleRoll, rdil]

lemma scale_drift (hu : SoftZ u) (C : ℝ) : Drift (scaleRoll C u) (mon C)⁻¹ (dilate u) := by
  have d := MomentTheory.hasDifZ_rdil hu
  rw [← hasDifZ_line_iff] at d
  refine HasDifZ.apply (hasDifZ_line_iff.mp ?_)
  simpa [dilate, scaleRoll, stretch, mul_assoc, (mon_pos C).ne'] using d

lemma scale_slide (hu : SoftZ u) : ∀ᶠ C in atTop, Slide (scaleRoll C u) := by
  obtain ⟨p,h⟩ := hu
  let b := max p 0
  have hb : 0 ≤ b := le_max_right ..
  filter_upwards [eventually_ge_atTop (2*b)] with C hC
  have h0 := (mul_nonneg zero_le_two hb).trans hC
  refine ⟨TubeTheory.arc_rdil hb (fun _ _ => h.mono (le_max_left ..) (le_max_left ..))
    (stretch_pos h0 zero_mem_delta) ?_ ((Arc.const _).add (.mul .id (.const _))) (.const _),
    fun _ ht => (TubeTheory.rdil_laws (stretch_pos h0 ht)).soft h.softZ⟩
  intro t ht
  rw [stretch_zero, div_one, stretch, add_sub_cancel_left]
  exact ((mem_delta.mp ht).mul_price (Price.mon C)).mono (by rwa [zero_add])

lemma dilate_skew (hu : SoftZ u) (hv : SoftZ v) :
    kip2 u (dilate v) = -kip2 (dilate u) v := by
  obtain ⟨C,hC,s,t⟩ := ((eventually_ge_atTop 0).and
    ((scale_slide hu).and (scale_slide hv))).exists
  have h := KIPTheory.hasDifZ_kip2_arc s.smooth t.smooth
    (fun _ ht => (s.soft _ ht).integrableZ)
    (fun _ ht => (t.soft _ ht).integrableZ) zero_mem_delta (mon C)⁻¹
  simp only [scaleRoll_zero, fun i => (scale_drift hu C i).difZ,
    fun i => (scale_drift hv C i).difZ] at h
  exact eq_neg_of_add_eq_zero_right (h.uniq ((HasDifZ.const (kip2 u v)).congr
    ((WideZ.delta.near zero_mem_delta).mono fun _ ht =>
      ((TubeTheory.rdil_laws (stretch_pos hC ht)).kip hu hv).symm)))

/-! ## Complex notation for momentum, boost and tilt -/

abbrev Oar := Fin 3 → KC

def ei (j : Fin 3) : Space := Pi.single j 1

def flag (b : Oar) (n : KS2) : KC := ∑ j, b j * ↑(n.1 j)

def sail (b : Oar) (i : Fin 3) (n : KS2) : KC :=
  ∑ j, b j * ↑(cross3 n.1 (ei j) i)

/-- Spatial translation. -/
def zed (b : Oar) (u : Rad) : Rad :=
  (-KC.I) • mADens (flag b) u

/-- Time translation. -/
def aft (u : Rad) : Rad := KC.I • mADens 1 u

/-- Global infinitesimal boost. -/
def roc (b : Oar) (u : Rad) : Rad := ∑ j, b j • aberrate (ei j) u

/-- Global infinitesimal rotation. -/
def rot (b : Oar) (u : Rad) : Rad := ∑ j, b j • tilt (ei j) u

lemma Law.neg {f g : Rad → Rad} (p : Law f g) : Law (-f) (-g) := by
  simpa only [map_neg, map_one, neg_one_smul] using p.smul (-1)

lemma Law.smulK {f g : Rad → Rad} (p : Law f g) (t : K) : Law (t • f) (t • g) := by
  have h := p.smul t
  rw [KC.conj_ofK, ← KC.algebraMap_apply] at h
  simpa only [IsScalarTower.algebraMap_smul] using h

lemma Law.weigh {F : Fin 3 → Rad → Rad} (p : ∀ j, Law (F j) (F j)) (b : Oar) :
    Law (fun u => ∑ j, b j • F j u) (fun u => ∑ j, star b j • F j u) := by
  simp only [Fin.sum_univ_three]
  exact ((((p 0).smul (b 0)).add ((p 1).smul (b 1))).add ((p 2).smul (b 2)))

theorem law_roc (b : Oar) : Law (roc b) (roc (star b)) :=
  Law.weigh (fun _ => law_aberrate _) b

theorem law_rot (b : Oar) : Law (rot b) (rot (star b)) :=
  Law.weigh (fun _ => law_tilt _) b

lemma mADens_at (p : KS2 → KC) (u : Rad) (s : Sp) :
    mADens p u s = (↑(erg s) * p (Pack.dir s)) • u s := by
  rw [mul_smul, ← KC.algebraMap_apply, IsScalarTower.algebraMap_smul]; rfl

lemma zed_eq (b : Oar) : zed b = fun u => ∑ j, b j • shift 0 (ei j) u := by
  funext u s
  simp only [zed, Finset.sum_apply, Pi.smul_apply, mADens_at, flag,
    Finset.mul_sum, Finset.sum_smul, Finset.smul_sum, shift, smul_smul, ei,
    single_dotProduct, one_mul, zero_sub]
  refine Finset.sum_congr rfl fun _ _ => congrArg (· • u s) ?_
  kring

theorem law_zed (b : Oar) : Law (zed b) (zed (star b)) := by
  rw [zed_eq, zed_eq]
  exact Law.weigh (fun _ => law_shift _ _) b

theorem law_aft : Law aft aft := by
  have : aft = shift 1 0 := by
    funext u; simp [shift, aft, Pi.one_def]
  rw [this]; exact law_shift ..

lemma dilate_at (hu : SoftZ u) (s : Sp) :
    dilate u s = difZ u s (tdir s) + u s := by
  rw [dilate, Pi.smul_apply, MomentTheory.mATime_one hu, smul_smul,
    mul_neg, KC.I_mul_I, neg_neg, one_smul]

lemma tilt_basis (hu : SoftZ u) (v : Space) (s : Sp) :
    tilt v u s = ∑ j, v j • tilt (ei j) u s := by
  have h : v = ∑ j, v j • ei j := by
    funext i
    simp [Finset.sum_apply, ei, Pi.single_apply]
  conv_lhs => rw [h]
  simp only [Fin.sum_univ_three, tilt, Pi.neg_apply, gen, free_spinGen.add_left,
    free_spinGen.smul_left, (hu.holAt s).difZ_dir_add,
    (hu.holAt s).difZ_dir_smul, smul_neg, neg_add]

lemma aberrate_ei (hu : SoftZ u) (j : Fin 3) (s : Sp) :
    aberrate (ei j) u s =
      (Pack.dir s).1 j • (u s - dilate u s) +
      ∑ i, cross3 (Pack.dir s).1 (ei j) i • tilt (ei i) u s := by
  have e : spBoost (ei j) s =
      (Pack.dir s).1 j • tdir s + spinGen (cross3 (Pack.dir s).1 (ei j)) s := by
    rw [spinGen_cross_eq, free_spSigma.sub_left, free_spSigma.smul_left,
      spSigma_dir, ei, single_dotProduct, one_mul, tdir, smul_comm _ (1/2:K),
      ← smul_add, add_sub_cancel]; rfl
  rw [aberrate, Pi.neg_apply, Pi.neg_apply, gen, e,
    (hu.holAt s).difZ_dir_add, (hu.holAt s).difZ_dir_smul,
    neg_add, ← smul_neg, dilate_at hu, sub_add_cancel_right, ← tilt_basis hu]
  rfl

theorem roc_eq (b : Oar) (hu : SoftZ u) :
    roc b u = skyMul (flag b) (u - dilate u) + ∑ i, skyMul (sail b i) (tilt (ei i) u) := by
  funext s
  simp only [roc, Finset.sum_apply, Pi.smul_apply, aberrate_ei hu, smul_add,
    Finset.smul_sum, Pi.add_apply, skyMul, flag, sail, Finset.sum_smul, Pi.sub_apply,
    mul_smul, ← KC.algebraMap_apply, IsScalarTower.algebraMap_smul, Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_comm)

variable {p : ℝ} {s : RayRow}

lemma reg_flag (b : Oar) : RegularZ p (flag b) Set.univ := by
  refine RegularZ.sum fun j _ => ?_
  exact (.mul (.const _) (RegularZ.id'.ksph_val.apply j).ofK)

lemma reg_sail (b : Oar) (i : Fin 3) : RegularZ p (sail b i) Set.univ := by
  have h (v : Space) : RegularZ p (fun n : KS2 => cross3 n.1 v i) Set.univ := by
    fin_cases i
    all_goals
      exact .sub ((RegularZ.id'.ksph_val.apply _).mul (.const _))
        ((RegularZ.id'.ksph_val.apply _).mul (.const _))
  refine RegularZ.sum fun j _ => ?_
  exact (.mul (.const _) (h _).ofK)

theorem sky_eq (hs : RowGood p s) (hu : Tube p s u) (f : KS2 → KC) :
    skyMul f u = mADens f (fun z => (erg z)⁻¹ • u z) := by
  funext z
  unfold skyMul mADens
  rw [smul_comm (erg z)]
  by_cases hz : u z = 0
  · simp [hz]
  rw [smul_inv_smul₀ (mt erg_eq_zero.mp
    (((TubeTheory.tubeRules hs).rad hu).annular z hz).ne_zero)]

theorem tube_sky (hs : RowGood p s) (hu : Tube p s u) {f : KS2 → KC}
    (hf : RegularZ p f Set.univ) : Tube p s (skyMul f u) := by
  rw [sky_eq hs hu]
  exact MomentTheory.dens_laws.act_tube hs hf ((TubeTheory.tubeRules hs).inv_energy hu)

theorem tube_zed (hs : RowGood p s) (hu : Tube p s u) (b : Oar) : Tube p s (zed b u) :=
  Tube.locus.smul (MomentTheory.dens_laws.act_tube hs (reg_flag _) hu) _

theorem tube_aft (hs : RowGood p s) (hu : Tube p s u) : Tube p s (aft u) :=
  Tube.locus.smul (MomentTheory.dens_laws.act_tube hs (.const _) hu) _

theorem tube_dilate (hs : RowGood p s) (hu : Tube p s u) : Tube p s (dilate u) :=
  Tube.locus.smul (MomentTheory.time_laws.act_tube hs (.const _) hu) _

theorem tube_tilt (hs : RowGood p s) (hu : Tube p s u) (b : Space) : Tube p s (tilt b u) := by
  rw [tilt_eq]; exact Tube.locus.smul (MomentTheory.ang_laws.tube hs hu _) _

theorem tube_rot (hs : RowGood p s) (hu : Tube p s u) (b : Oar) : Tube p s (rot b u) :=
  Tube.locus.sum (fun _ _ => Tube.locus.smul (tube_tilt hs hu _) _)

theorem tube_roc (hs : RowGood p s) (hu : Tube p s u) (b : Oar) : Tube p s (roc b u) := by
  rw [roc_eq b hu.ess.1]
  exact Tube.locus.add (tube_sky hs (Tube.locus.sub hu (tube_dilate hs hu)) (reg_flag _))
    (Tube.locus.sum (fun _ _ => tube_sky hs (tube_tilt hs hu _) (reg_sail ..)))

/-! ## Commutators on energy and momentum -/

private lemma transport (hu : SoftZ u) (V : Fin 3 → Sp → Sp) (b : Oar)
    (f : Sp → KC) (z : Sp) {d : Fin 3 → KC} (hd : ∀ j, HasDifZ f z (V j z) (d j)) :
    let M := fun x : Rad => ∑ j, b j • -gen (V j) x
    f z • M u z - M (fun p => f p • u p) z = (∑ j, b j * d j) • u z := by
  simp only [Finset.sum_apply, Finset.smul_sum, Pi.smul_apply, Pi.neg_apply, gen,
    Finset.sum_smul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [((hd j).smul' (hu.hasDifZ z (V j z))).difZ, mul_smul, smul_comm (f z) (b j),
    smul_neg (f z), ← smul_sub, sub_neg_eq_add]
  congr 1
  abel

lemma erg_mul (u : Rad) :
    mADens 1 u = fun z => (↑(erg z) : KC) • u z := by
  funext z; rw [mADens_at, Pi.one_apply, mul_one]

lemma cast_dif {f : Sp → K} {z v u} (h : HasDifZ f z v u) :
    HasDifZ (fun x => (f x : KC)) z v (↑u) :=
  h.linear (Algebra.linearMap K KC)

theorem roc_erg (hu : SoftZ u) (b : Oar) :
    mADens 1 (roc b u) - roc b (mADens 1 u) = mADens (flag b) u := by
  rw [erg_mul, erg_mul]
  funext z
  rw [Pi.sub_apply, mADens_at]
  refine (transport hu (fun j => spBoost (ei j)) b _ z
    (fun j => cast_dif (hasDifZ_erg_spBoost (ei j) z))).trans ?_
  refine congrArg (· • u z) ?_
  rw [flag, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [ei, single_dotProduct]; kring

private lemma tilt_erg (b : Space) (z : Sp) : HasDifZ erg z (spinGen b z) 0 := by
  refine (hasDifZ_erg _ _).congr_value ?_
  rw [spDot, ← spIP_re, spinGen_eq, spIP_spC_right, spIP_spSigma]
  kring

theorem rot_erg (hu : SoftZ u) (b : Oar) :
    mADens 1 (rot b u) = rot b (mADens 1 u) := by
  rw [erg_mul, erg_mul]
  funext z
  apply sub_eq_zero.mp
  exact (transport hu (fun j => spinGen (ei j)) b _ z
    (fun j => cast_dif (tilt_erg (ei j) _))).trans (by simp)

private lemma flag_shift (b : Oar) (j : Fin 3) (z : Sp) :
    HasDifZ (fun p => (↑(erg p) : KC) * flag b (Pack.dir p))
      z (spBoost (ei j) z) (b j * ↑(erg z)) := by
  rcases eq_or_ne z 0 with rfl|hz
  · rw [erg_eq_zero.mpr rfl, KC.ofK_zero, mul_zero, free_spBoost.zero_right]
    exact HasDifZ.dir_zero _ _
  have h := (hasDifZ_dir_spBoost (ei j) hz)
  unfold flag
  refine ((cast_dif (hasDifZ_erg_spBoost (ei j) z)).mul
    (HasDifZ.sum (fun k _ => (HasDifZ.const _).mul (cast_dif (h.apply k))))).congr_value ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_eq_single j]
  · rw [Pi.sub_apply, Pi.smul_apply, ei, Pi.single_eq_same]
    kring
  · intro k _ h
    rw [Pi.sub_apply, Pi.smul_apply, ei, Pi.single_eq_of_ne h]
    kring
  · simp

lemma zed_at (b : Oar) (u : Rad) (z : Sp) :
    zed b u z = (-KC.I * (↑(erg z) * flag b (Pack.dir z))) • u z := by
  rw [zed, Pi.smul_apply, mADens_at, smul_smul]

lemma aft_at (u : Rad) (z : Sp) :
    aft u z = (KC.I * ↑(erg z)) • u z := by
  rw [aft, Pi.smul_apply, erg_mul, mul_smul]

theorem roc_zed (hu : SoftZ u) (b c : Oar) :
    roc b (zed c u) = zed c (roc b u) + (b ⬝ᵥ c) • aft u := by
  rw [funext (zed_at c u)]
  funext z
  rw [Pi.add_apply, Pi.smul_apply, zed_at, aft_at, smul_smul, ← sub_neg_eq_add, eq_sub_iff_add_eq,
    add_comm, ← eq_sub_iff_add_eq]
  symm
  rw [← neg_smul]
  refine (transport hu (fun j => spBoost (ei j)) b _ z
    (fun j => (HasDifZ.const _).mul (flag_shift c j z))).trans ?_
  refine congrArg (· • u z) ?_
  rw [dotProduct, Finset.sum_mul, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by kring)

lemma erg_rdil (u : Rad) (f : KS2 → KC) {a : K} (ha : 0 < a) :
    rdil a (mADens f u) = a • mADens f (rdil a u) := by
  funext z
  rw [rdil, mADens, Pi.smul_apply, erg_smul, K.sq_sqrt ha.le,
    Pack.dir_smul (K.sqrt_pos.mpr ha).ne', mADens, rdil, mul_smul]
  rw [smul_comm a (erg z), smul_comm a (f _)]

theorem dilate_erg (hu : SoftZ u) (f : KS2 → KC) (hw : SoftZ (mADens f u)) :
    dilate (mADens f u) = mADens f u + mADens f (dilate u) := by
  funext z
  have h := scale_drift hw 0 z
  have d := (stretch_hasDifZ 0).smul ((HasDifZ.const (↑(erg z) * f (Pack.dir z))).smul'
    (scale_drift hu 0 z))
  rw [Pi.add_apply, mADens_at, mADens_at]
  refine h.uniq ((d.congr_value ?_).congr ?_)
  · simp
  · refine (WideZ.delta.near zero_mem_delta).mono fun t ht => ?_
    simp only [Set.mem_ofPred_eq, scaleRoll, erg_rdil _ _ (stretch_pos le_rfl ht),
      Pi.smul_apply, mADens_at]

/-! ## Ward forms

Think of a bra-ket form F on radiation as linear on rank-one dyads
|u⟩⟨v|. At a wave u, evaluate on the first variation

  |x⟩⟨u| + |u⟩⟨y|.

Use a similar convention for Lie differentiation along
conjugate generator pairs: `push g h F`. Below, `Law.pull` is a
useful Ward identity between the exchange Hessian and a direct
measurement.
-/

abbrev Probe := Rad → Rad → KC

def vary (F : Probe) (u x y : Rad) : KC := F u x + F y u

def push (g h : Rad → Rad) (F : Probe) : Probe :=
  fun x y => F x (g y) + F (h x) y

def field (f : KS2 → KC) : Probe := fun x y => kip2 x (mADens f y)

lemma field_adj (f : KS2 → KC) (u v : Rad) :
    field f u v = kip2 (mADens (star f) u) v := by
  unfold field kip2
  simp only [mADens_at, kip_smul_left, kip_smul_right, map_mul, KC.conj_ofK,
    Pi.star_apply, show ∀ x : KC, conj (star x) = x from star_star]

lemma conj_field (f : KS2 → KC) (u v : Rad) :
    conj (field f u v) = field (star f) v u := by
  rw [field_adj, kip2_conj_symm, field]

lemma field_add (f g : KS2 → KC) : field (f+g) = field f + field g := by
  funext x y
  unfold field
  rw [Pi.add_apply, Pi.add_apply, ← kip2_add_right]
  congr 1
  funext s
  rw [Pi.add_apply, mADens_at, mADens_at, mADens_at, Pi.add_apply, mul_add, add_smul]

lemma field_smul (a : KC) (f : KS2 → KC) : field (a • f) = a • field f := by
  funext x y
  unfold field
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, ← kip2_smul_right]
  congr 1
  funext s
  rw [Pi.smul_apply, mADens_at, mADens_at, Pi.smul_apply, smul_eq_mul,
    mul_left_comm _ a, mul_smul]

def fieldLinear : (KS2 → KC) →ₗ[KC] Probe := ⟨⟨field, field_add⟩, field_smul⟩

lemma push_roc (b : Oar) (hu : SoftZ u) (hv : SoftZ v) (he : SoftZ (mADens 1 v)) :
    push (roc b) (roc (star b)) (field 1) u v = field (flag b) u v := by
  simp only [push, field]
  rw [← roc_erg hv, kip2_sub_right, (law_roc b).skew hu he, sub_neg_eq_add]

lemma push_rot (b : Oar) (hu : SoftZ u) (hv : SoftZ v) (he : SoftZ (mADens 1 v)) :
    push (rot b) (rot (star b)) (field 1) u v = 0 := by
  simp only [push, field]
  rw [rot_erg hv, (law_rot b).skew hu he, neg_add_cancel]

lemma push_dilate (f : KS2 → KC) (hu : SoftZ u) (hv : SoftZ v)
    (he : SoftZ (mADens f v)) :
    push dilate dilate (field f) u v = -field f u v := by
  unfold push field
  rw [← neg_eq_iff_eq_neg.mpr (dilate_skew hu he),
    dilate_erg hv f he, kip2_add_right]
  abel

lemma flag_star (b : Oar) : flag (star b) = star (flag b) := by
  funext n
  change _ = conj (flag b n)
  simp only [flag, map_sum, map_mul, KC.conj_ofK]
  rfl

lemma push_zed (f : KS2 → KC) (b : Oar) (u v : Rad) :
    push (zed b) (zed (star b)) (field f) u v = 0 := by
  unfold push field zed
  rw [kip2_smul_left, map_neg, KC.conj_I, neg_neg,
    flag_star, ← field_adj, field, ← kip2_smul_right, ← kip2_add_right]
  suffices mADens f (-KC.I • mADens (flag b) v) +
      KC.I • mADens (flag b) (mADens f v) = 0 by rw [this, kip2_zero_right]
  funext z
  simp only [Pi.add_apply, mADens_at, Pi.smul_apply, smul_smul, ← add_smul]
  refine smul_eq_zero_of_left ?_ _
  kring

lemma push_aft (f : KS2 → KC) (u v : Rad) :
    push aft aft (field f) u v = 0 := by
  unfold push field aft
  rw [kip2_smul_left, KC.conj_I, ← star_one (R := KS2 → KC), ← field_adj, star_one, field,
    ← kip2_smul_right, ← kip2_add_right]
  suffices mADens f (KC.I • mADens 1 v) +
      (-KC.I) • mADens 1 (mADens f v) = 0 by rw [this, kip2_zero_right]
  funext z
  simp only [Pi.add_apply, mADens_at, Pi.smul_apply, smul_smul, ← add_smul]
  refine smul_eq_zero_of_left ?_ _
  kring

/-- Direct probe from fixed dyad `|v⟩⟨v|`. -/
def direct (L : K) (v : Rad) : Probe := fun x y => afO L y v x v

/-- Pair of variations. Arguments after each base are ket and bra
variations respectively. -/
def twine (L : K) (u x y v z w : Rad) : KC :=
  (afO L x z u v + afO L x v u w) +
    (afO L u z y v + afO L u v y w)

variable {x y z : Rad}

/-- Lie variation on second side becomes minus variation on the direct
probe with that side fixed. -/
lemma Law.transfer {g h : Rad → Rad} (p : Law g h)
    (hx : SoftZ x) (hy : RadNice y) (hv : RadNice v) (L : K) :
    afO L y (g v) x v + afO L y v x (h v) = -push g h (direct L v) x y := by
  unfold push direct afO
  rw [neg_add, ← p.skew hx (afOrder_laws.ess hy hv hv.ess.1 _).1,
    ← p.af hy hv hv.ess.1, add_assoc, kip2_add_right, neg_add_cancel_left, kip2_add_right]

lemma Law.pull {g h : Rad → Rad} (p : Law g h)
    (hu : RadNice u) (hv : RadNice v) (hx : RadNice x) (hy : SoftZ y) (L : K) :
    twine L u x y v (g v) (h v) = -vary (push g h (direct L v)) u x y := by
  rw [twine, p.transfer hu.ess.1 hx hv, p.transfer hy hu hv, vary, neg_add]

lemma twine_symm (hu : SoftZ u) (hv : SoftZ v) (hx : SoftZ x) (hy : SoftZ y)
    (hz : SoftZ z) (hw : SoftZ w) (L : K) :
    twine L u x y v z w = twine L v z w u x y := by
  rw [twine, afO_swap hx hz hu hv, afO_swap hx hv hu hw, afO_swap hu hz hy hv,
    afO_swap hu hv hy hw, add_add_add_comm]
  rfl

/-! ## Centered boost

`heel b t`: boost about the vertex at time t. The transfer between
distinct times identifies mixed translation effects using only this
line-preserving generator. In the special case both variations are
translations, the formula then closes because of the boost-translation
commutator.
-/

def heel (b : Oar) (t : K) : Rad → Rad := roc b - t • zed b

lemma law_heel (b : Oar) (t : K) : Law (heel b t) (heel (star b) t) := by
  simp only [heel, sub_eq_add_neg]; exact
    (law_roc b).add (((law_zed b).smulK t).neg)

lemma heel_apply (b : Oar) (t : K) (u : Rad) : heel b t u = roc b u - t • zed b u := rfl

lemma heel_change (b : Oar) (t t' : K) (u : Rad) :
    heel b t u = heel b t' u + (t' - t) • zed b u := by
  rw [heel_apply, heel_apply, sub_smul]
  abel

lemma heel_zed (hu : SoftZ u) (b c : Oar) (t : K) :
    heel b t (zed c u) = zed c (heel b t u) + (b ⬝ᵥ c) • aft u := by
  rw [heel_apply, roc_zed hu, add_sub_right_comm, heel_apply]
  congr 1
  funext s
  simp only [Pi.sub_apply, Pi.smul_apply, zed_at]
  rw [smul_sub, smul_comm _ t, smul_comm (-KC.I * (↑(erg s) * flag b (Pack.dir s)))]

lemma tube_heel (hs : RowGood p s) (hu : Tube p s u) (b : Oar) (t : K) :
    Tube p s (heel b t u) :=
  Tube.locus.sub (tube_roc hs hu _) (Tube.locus.smulK (tube_zed hs hu _) _)

lemma twine_shears (L : K) (u x y v z w z' w' : Rad) (a : K) :
    twine L u x y v (z + a • z') (w + a • w') =
    twine L u x y v z w + a • twine L u x y v z' w' := by
  simp only [twine, afO, afOrder_add_snd, afOrder_add_thd, af_sm2, af_sm3,
    kip2_add_right, kip2_real_right, smul_add]
  abel

lemma heel_pull (hu : RadNice u) (hv : RadNice v) (hx : RadNice x) (hy : SoftZ y) (L : K)
    (b : Oar) (t t' : K) :
    twine L u x y v (heel b t' v) (heel (star b) t' v) +
      (t' - t) • twine L u x y v (zed b v) (zed (star b) v) =
      -vary (push (heel b t) (heel (star b) t) (direct L v)) u x y := by
  have h := (law_heel b t).pull hu hv hx hy L
  rwa [heel_change b t t', heel_change (star b) t t', twine_shears] at h

lemma heel_commute (hu : RadNice u) (hv : RadNice v) {b : Oar} (hb : b ⬝ᵥ star b = 1)
    {t : K} (hx : RadNice (heel b t u)) (hy : SoftZ (heel (star b) t u)) (L : K) :
    vary (push (heel b t) (heel (star b) t) (direct L v)) u
        (zed (star b) u) (zed b u) =
      push aft aft (direct L v) u u -
        twine L u (heel b t u) (heel (star b) t u) v (zed (star b) v) (zed b v) := by
  have hp := (law_zed (star b)).pull hu hv hx hy L
  rw [star_star] at hp
  rw [hp]
  simp only [vary, push, heel_zed hu.ess.1, dotProduct_comm (star b) b, hb, one_smul,
    direct, afO, afOrder_add_fst, kip2_add_left, kip2_add_right]
  abel

lemma push_heel_field (f : KS2 → KC) (b : Oar) (t : K) :
    push (heel b t) (heel (star b) t) (field f) =
    push (roc b) (roc (star b)) (field f) := by
  funext u v
  suffices push (heel b t) (heel (star b) t) (field f) u v =
      push (roc b) (roc (star b)) (field f) u v -
      t • push (zed b) (zed (star b)) (field f) u v by
    rwa [push_zed, smul_zero, sub_zero] at this
  unfold push
  simp only [heel_apply, field_adj f u]
  simp only [field, kip2_sub_left, kip2_sub_right,
    kip2_real_left, kip2_real_right, smul_add]
  abel

/-! ## Equilibrium identities -/

variable {N : Type} [Fintype N]

/-- The equilibrium with affine infrared term. -/
structure Harbor (N : Type) [Fintype N] where
  X : N → Rad
  V : K → KS2 → KC
  s : N → K
  σ : K
  nice (i) : RadNice (X i)
  affine (L n) : V L n = V 0 n - L * σ
  real : star (V 0) = V 0
  eqn (L i) :
    (mADens (V L) (X i) - s i • X i) +
      ∑ j, afOrder L (X i) (X j) (X j) = 0

namespace Harbor

variable (a : Harbor N)

/-- Response on emitted side; inputs are ket, bra. -/
def pulse (x y : N → Rad) (i : N) : Rad :=
  (mADens (a.V 0) (x i) - a.s i • x i) +
    ∑ j, (afOrder 0 (x i) (a.X j) (a.X j) +
      afOrder 0 (a.X i) (x j) (a.X j) + afOrder 0 (a.X i) (a.X j) (y j))

lemma force (i : N) (L : K) :
    ∑ j, afOrder L (a.X i) (a.X j) (a.X j) =
      -(mADens (a.V L) (a.X i) - a.s i • a.X i) :=
  eq_neg_of_add_eq_zero_right (a.eqn ..)

theorem hear {g h : Rad → Rad} (p : Law g h) (hu : SoftZ u) (i : N) :
    kip2 u (a.pulse (g ∘ a.X) (h ∘ a.X) i) = push g h (field (a.V 0)) u (a.X i) := by
  have e :
      (∑ j, kip2 u (afOrder 0 (g (a.X i)) (a.X j) (a.X j) +
        afOrder 0 (a.X i) (g (a.X j)) (a.X j) + afOrder 0 (a.X i) (a.X j) (h (a.X j)))) =
      ∑ j, -kip2 (h u) (afOrder 0 (a.X i) (a.X j) (a.X j)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [p.af (a.nice _) (a.nice _) (a.nice _).ess.1,
      p.skew hu (afOrder_laws.ess (a.nice _) (a.nice _) (a.nice _).ess.1 _).1]
  simp only [pulse, Function.comp_apply, push, field]
  rw [kip2_add_right, kip2_sum_right, e, Finset.sum_neg_distrib, ← kip2_sum_right,
    force, kip2_neg_right, neg_neg, kip2_sub_right, kip2_real_right,
    p.skew hu (a.nice _).ess.1, kip2_sub_right, kip2_real_right, smul_neg]
  abel

lemma conj_push (g h : Rad → Rad) (u v : Rad) :
    conj (push g h (field (a.V 0)) u v) = push h g (field (a.V 0)) v u := by
  simp only [push, map_add, conj_field, a.real, add_comm]

private def forceOrbit (i : N) (r : K) : Rad :=
  ∑ j, afOrder 0 (rdil r (a.X i)) (rdil r (a.X j)) (rdil r (a.X j))

private lemma forceOrbit_eq (i : N) {r : K} (hr : 0 < r) :
    r ^ 2 • a.forceOrbit i r =
    let w := rdil r (a.X i)
    a.s i • w -
      r • (mADens (a.V 0) w + (K.log r * a.σ) • mADens 1 w) := by
  let d := (rdil_linear r).mk' (rdil r)
  have e : r ^ 2 • a.forceOrbit i r =
      ∑ j, d (afOrder (0-K.log r) (a.X i) (a.X j) (a.X j)) := by
    rw [forceOrbit, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [afOrder_laws.rdil (a.nice _).ess.1 (a.nice _).ess.1 (a.nice _).ess.1 _ hr,
      smul_inv_smul₀ (pow_ne_zero 2 hr.ne')]
    rfl
  rw [e, ← map_sum, force, neg_sub, map_sub, d.map_smul_of_tower]
  refine congrArg (_ - ·) ((erg_rdil _ _ hr).trans ?_)
  refine congrArg (r • ·) ?_
  funext z
  simp only [Pi.add_apply, Pi.smul_apply, mADens_at, Pi.one_apply,
    ← KC.algebraMap_apply, ← IsScalarTower.algebraMap_smul KC (K.log r * a.σ),
    smul_smul, ← add_smul]
  refine congrArg (· • _) ?_
  rw [a.affine (0-K.log r)]
  kring

private def forceVel (i : N) : Rad :=
  ∑ j, (afOrder 0 (dilate (a.X i)) (a.X j) (a.X j) +
        afOrder 0 (a.X i) (dilate (a.X j)) (a.X j) +
        afOrder 0 (a.X i) (a.X j) (dilate (a.X j)))

theorem dilate_pulse (i : N) :
    a.pulse (dilate ∘ a.X) (dilate ∘ a.X) i =
      mADens (a.V 0) (a.X i) - a.σ • mADens 1 (a.X i) - (2 * a.s i) • a.X i := by
  change (mADens (a.V 0) (dilate (a.X i)) - a.s i • dilate (a.X i)) + a.forceVel i = _
  obtain ⟨C,hC,s⟩ := ((eventually_ge_atTop 0).and
    (eventually_all.mpr (fun j => scale_slide (a.nice j).ess.1))).exists
  have d j := scale_drift (a.nice j).ess.1 C
  funext z
  have h : HasDifZ (fun t => a.forceOrbit i (stretch C t) z) 0 (mon C)⁻¹
      (a.forceVel i z) := by
    simp only [forceOrbit, forceVel, Finset.sum_apply]
    refine HasDifZ.sum fun j _ => ?_
    have hj := af_drift (s i) (s j) (s j) (d i) (d j) (d j) 0 z
    rw [scaleRoll_zero, scaleRoll_zero] at hj
    exact hj
  have fe : a.forceOrbit i (stretch C 0) = -(mADens (a.V 0) (a.X i) - a.s i • a.X i) := by
    simp only [forceOrbit, stretch_zero, rdil_one]
    exact a.force _ _
  have g := stretch_hasDifZ C
  have gl := g.log (by simp)
  have da (f : KS2 → KC) :
      HasDifZ (fun t => mADens f (scaleRoll C (a.X i) t) z) 0 (mon C)⁻¹
        (mADens f (dilate (a.X i)) z) := by
    simp only [mADens_at]
    simpa only [zero_smul, zero_add] using
      (HasDifZ.const (↑(erg z) * f (Pack.dir z))).smul' (d i z)
  have left := (g.pow 2).smul h
  have right := ((HasDifZ.const (a.s i)).smul (d i z)).sub
    (g.smul ((da (a.V 0)).add ((gl.mul (.const a.σ)).smul (da 1))))
  have e := left.uniq (right.congr ((WideZ.delta.near zero_mem_delta).mono fun t ht =>
    congrFun (a.forceOrbit_eq i (stretch_pos hC ht)).symm z))
  rw [fe] at e
  simp only [stretch_zero, mul_one, one_pow, scaleRoll_zero, zero_smul, zero_add,
    K.log_one, div_one, one_mul, zero_mul, add_zero, one_smul] at e
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply,
    Nat.cast_ofNat, mul_smul, two_smul] at e ⊢
  rw [add_comm _ (a.forceVel i z), ← eq_sub_iff_add_eq] at e
  rw [e]
  abel

theorem phase_pulse (c : N → KC) (i : N) :
    a.pulse (fun j => c j • a.X j) (fun j => -(conj (c j)) • a.X j) i = 0 := by
  have V : mADens (a.V 0) (c i • a.X i) = c i • mADens (a.V 0) (a.X i) := by
    funext z
    rw [mADens_at, Pi.smul_apply, Pi.smul_apply, mADens_at, smul_comm]
  simp only [pulse, afOrder_smul_fst, afOrder_smul_snd, afOrder_smul_thd,
    map_neg, starRingEnd_self_apply]
  simp only [neg_smul, ← sub_eq_add_neg, add_sub_cancel_right,
    ← Finset.smul_sum]
  rw [V, smul_comm (a.s i), ← smul_sub, ← smul_add, a.eqn, smul_zero]

end Harbor

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Ward
