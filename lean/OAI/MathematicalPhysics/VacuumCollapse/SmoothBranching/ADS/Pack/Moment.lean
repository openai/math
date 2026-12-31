module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Moment.Generator
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyKmanBridge

/-!
# Angular disintegration and moment laws

For a phase-invariant density of annular bandwidth, prove angular regularity
of its pushforward and an infinitesimal Ward formula for its boost.

Reduce angular moments to disintegrated matrix elements of individual
primitive generators; derive all three sets of laws via `Realization`.

Complete the moment laws with their transport under the basic motions.
The vector behavior of the impact moment is encoded by a cross product;
transport of actions follows abstractly from transport of moments by duality.

Cf. ADS qpack.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Moment

set_option autoImplicit false

@[expose] public section

noncomputable section

section

open ZoomCalc KSpin Set
open scoped ComplexConjugate

variable [Zoom]

/-! ### The radial integral -/

variable {E : K} {z : Sp} {p : ℝ} {f : Sp → KC}

def point (z : Sp) (E : K) : Sp := (2 * K.sqrt E) • z

def fiber (f : Sp → KC) (z : Sp) (E : K) : KC := spJac E • f (point z E)

lemma jac_pos (h : spJac E ≠ 0) : 0 < E := by
  by_contra! he
  simp [spJac, max_eq_right he] at h

lemma fiber_congr {g : K → KC}
    (h : ∀ E, 0 < E → f (point z E) = g E) (E : K) :
    fiber f z E = spJac E • g E := by
  by_cases he : spJac E = 0
  · simp [fiber, he]
  rw [fiber, h E (jac_pos he)]

lemma dir_point (he : 0 < E) (z : Sp) : dir (point z E) = dir z :=
  dir_smul (mul_ne_zero (by norm_num) (K.sqrt_pos.mpr he).ne') _

def size2 (z : Sp) : K := 4 * erg z

lemma size_unit (hz : z ∈ spSphere) : size2 z = 1 := by
  rw [size2, erg, show z ⬝ᵥ z = 1 from hz]
  norm_num

lemma erg_point (he : 0 < E) (z : Sp) : erg (point z E) = E * size2 z := by
  rw [point, erg_smul, mul_pow, K.sq_sqrt he.le, size2]
  ring

lemma low_unit (hz : z ∈ spSphere) : Low 0 (size2 z) := by
  rw [size_unit hz]
  exact ExactPrice.one.low

lemma fiber_support (hf : Band p f) (hz : Low 0 (size2 z)) (E : K)
    (h : fiber f z E ≠ 0) : Price (-(2*p)) E := by
  have pz := price_erg.mpr (hf.support (point z E) (right_ne_zero_of_smul h))
  rw [erg_point (jac_pos (left_ne_zero_of_smul h))] at pz
  simpa [hz.ne_zero] using pz.div hz

variable {X R : Type} [Reps X R] {s : Set X}

lemma point_lifts {e : X → K} {z : X → Sp} (az : LiftsOn z s) (ae : LiftsOn e s) :
    LiftsOn (fun i => point (z i) (e i)) s :=
  ((LiftsOn.const _).mul ae.sqrt).smul az

lemma jac_lifts {e : X → K} (ae : LiftsOn e s) : LiftsOn (fun i => spJac (e i)) s :=
  (LiftsOn.const _).mul (ae.max (.const _))

lemma fiber_lifts (hf : Band p f) (z : Sp) : Lifts (fiber f z) :=
  (jac_lifts .id).smul (hf.lifts.comp (point_lifts (.const z) .id) (mapsTo_univ ..))

lemma fiber_integrable [IntegrationTheory] (hf : Band p f) (hz : Low 0 (size2 z)) :
    IntegrableZ (fiber f z) volumeZ :=
  (fiber_lifts hf z).integrable_volumeZ ⟨_, fiber_support hf hz⟩

lemma mom_mem (n : KS2) : momUnit n ∈ spSphere := (momUnit_spec n).2

lemma mom_low (n : KS2) : Low 0 (size2 (momUnit n)) := low_unit (mom_mem n)

lemma jac_mul {c : K} (hc : 0 < c) (E : K) : spJac (c * E) = c * spJac E := by
  rw [spJac, spJac, ← mul_zero c, ← mul_max_of_nonneg _ _ hc.le, mul_zero]
  ring

lemma phase_eq (hf : AngBand p f) {y z : Sp}
    (he : erg y = erg z) (hn : dir y = dir z) :
    f y = f z := by
  obtain ⟨θ, rfl⟩ := exists_sp_phase he hn
  exact (hf.phase _ _).symm

lemma fiber_change (hf : AngBand p f) (hz : 0 < size2 z) (E : K) :
    fiber f (momUnit (dir z)) (size2 z * E) = size2 z • fiber f z E := by
  rw [fiber, jac_mul hz, mul_smul, fiber_congr]
  intro a ha
  apply phase_eq hf
  · rw [erg_point ha, erg_point (mul_pos hz ha), size_unit (mom_mem _), mul_one, mul_comm]
  · rw [dir_point ha, dir_point (mul_pos hz ha), (momUnit_spec _).1]

lemma val_unit (hf : AngBand p f) (hz : z ∈ spSphere) :
    angVal f (dir z) = ∫ᶻ E, fiber f z E := by
  apply integralZ_congr
  intro E _
  have h := fiber_change (z := z) hf (by rw [size_unit hz]; exact zero_lt_one) E
  rw [size_unit hz, one_mul, one_smul] at h
  exact h

lemma card_K : Nat.card (Cart.Index K) = 1 := by
  change Nat.card Unit = _
  simp

lemma val_scale [IntegrationTheory] (hf : AngBand p f) (hz : 0 < size2 z) :
    angVal f (dir z) = size2 z ^ 2 • ∫ᶻ E, fiber f z E := by
  change integralZ volumeZ (fiber f _) = _
  rw [← volumeZ_scale (fiber_integrable hf.band (mom_low _)) hz.ne',
    abs_of_pos hz, sq, card_K, pow_one, mul_smul]
  simp only [smul_eq_mul, fiber_change hf hz, integralZ_smul]

lemma val_price [IntegrationTheory] (hf : Band p f) {a : ℝ} (pf : Price a f) :
    Price (a-4*p) (angVal f) := by
  intro n
  have h : ∀ E, Price (-(2*p) + a) (fiber f (momUnit n) E) := by
    intro E
    by_cases h : fiber f (momUnit n) E = 0
    · rw [h]; exact Price.zero
    have pj : Price 0 (16 * K.pi^2) := by
      simpa using (Price.ofNat 16).mul (Price.pi_const.pow 2)
    have pe := fiber_support hf (mom_low n) E h
    have epos := jac_pos (left_ne_zero_of_smul h)
    rw [fiber, spJac, max_eq_left epos.le]
    exact ((pj.mul pe).mono (by simp)).smul (pf _)
  exact (price_volumeZ (fiber_lifts hf _) h (fiber_support hf (mom_low n))).mono
    (by rw [card_K]; push_cast; linarith)

lemma fiber_arc {z : K → Sp} (hf : Band p f)
    (hz : ∀ t ∈ delta, Low 0 (size2 (z t))) (az : Arc z)
    (dz : MapsTo z delta (disc (2*p) (z 0))) (E : K) :
    Arc (fun t => fiber f (z t) E) := by
  by_cases pe : Price (-(2*p)) E
  · refine (Arc.const _).smul (hf.hol (point (z 0) E) ((Arc.const _).smul az) ?_)
    intro t ht
    change High p (_ • z t - _ • z 0)
    rw [← smul_sub]
    exact (((Price.ofNat 2).mul pe.sqrt).smul_high (dz ht)).mono (by linarith)
  refine (Arc.const 0).congr ?_
  intro t ht
  exact (not_ne_iff.mp (mt (fiber_support hf (hz _ ht) E) pe)).symm

lemma val_lifts [IntegrationTheory] [GenericTheory] {f : X → Sp → KC}
    (hf : ∀ i ∈ s, AngBand p (f i)) (af : LiftPacket f s) :
    LiftPacket (fun i => angVal (f i)) s := by
  apply liftsOn_descend_dir LiftsOn.id.snd
  refine (LiftsOn.integralZ (μ := volumeZ)
    (f := fun a => fiber (f a.1.1) a.2.1) ?_ ?_).congr ?_
  · exact (jac_lifts LiftsOn.id.snd).smul (af.comp (LiftsOn.id.fst.fst.fst.pair
      (point_lifts LiftsOn.id.fst.snd.ksph_val LiftsOn.id.snd)) fun _ h => h.1.1)
  · obtain ⟨t, ht, mem⟩ := exists_compactZ_of_price (A := K) (-(2*p))
    exact ⟨t, ht, subset_univ _, fun a ha E _ h =>
      mem E (fiber_support (hf _ ha.1).band (low_unit a.2.2) E h)⟩
  · intro a ha
    change _ = angVal (f a.1.1) a.1.2
    rw [← ha.2]
    exact (val_unit (hf _ ha.1) a.2.2).symm

lemma val_arc [IntegrationTheory] {f : K → Sp → KC}
    (hf : ∀ i ∈ delta, Band p (f i)) (af : Arc f) :
    Arc (fun i => angVal (f i)) := fun n =>
  arc_integralZ (fun _ _ => (Arc.const _).smul (af _))
    (fun _ hi => fiber_integrable (hf _ hi) (mom_low n))

lemma val_regular [ArcTheory] [KGeom] [IntegrationTheory] [GenericTheory]
    (hp : 0 ≤ p) (hf : AngBand p f) : RegularZ (2*p) (angVal f) univ := by
  constructor
  · have h := val_lifts (s := (univ : Set K)) (f := fun _ => f) (fun _ _ => hf)
      (hf.band.lifts.comp LiftsOn.id.snd (mapsTo_univ ..))
    have h' := h.comp (U := kThick (2*p) univ) ((LiftsOn.const 0).pair .id) (fun _ _ => trivial)
    simpa only [Function.uncurry] using h'
  intro x _ n an dn
  obtain ⟨z, az, en, dz⟩ := lift_arc_dir an
  have d : MapsTo (fun t => (z t).1) delta (disc (2*p) (z 0).1) := by
    intro t ht
    exact dz _ (by positivity) _ (KSph.mem_kBall_iff.mp
      (kBall_trans (dn ht) (kBall_symm (dn zero_mem_delta))))
  refine (arc_integralZ (fun _ _ => fiber_arc hf.band (fun t _ => low_unit (z t).2)
      az.ksph_val d _) (fun t _ => fiber_integrable hf.band (low_unit (z t).2))).congr ?_
  intro t ht
  simp only [← en t ht, val_unit hf (z t).2]

lemma val_sky (w : KS2 → KC) (f : Sp → KC) (n : KS2) :
    angVal (fun z => w (dir z) * f z) n = w n * angVal f n := by
  rw [angVal, angVal, ← integralZ_const_mul_c]
  apply integralZ_congr
  intro E _
  dsimp only
  rw [mul_smul_comm]
  refine fiber_congr (f := fun z => w (dir z) * f z)
    (z := momUnit n) (g := fun E => w n * f (point (momUnit n) E)) ?_ E
  intro a ha
  rw [dir_point ha, (momUnit_spec _).1]

lemma val_int [IntegrationTheory] [SpinTheory] (hf : AngBand p f)
    {w : KS2 → KC} (hw : Lifts w) :
    ∫ᶻ z, w (dir z) * f z = ∫ᶻ n, w n * angVal f n ∂kProb2 := by
  simp_rw [← val_sky]
  apply volumeZ_dir
  · apply LiftsOn.integrable_volumeZ
    · exact glue_annular .id (fun i _ h => hf.annular i (right_ne_zero_of_mul h))
        ((hw.comp (liftsOn_dir.mono fun _ h => h.2) (mapsTo_univ ..)).mul
          (hf.band.lifts.mono (subset_univ _)))
    · exact ⟨_, fun z h => hf.band.support z (right_ne_zero_of_mul h)⟩
  · intro θ z
    rw [dir_phase, hf.phase]

/-! ### The boost Ward formula -/

lemma energy_band (hf : AngBand p f) : AngBand p (energyWt f) where
  band := hf.band.smul_of_right lifts_erg (fun _ => hol_erg.mono (subset_univ _))
  phase θ z := by simp only [energyWt, erg_phase, hf.phase]
  annular z h := hf.annular z (right_ne_zero_of_smul h)

lemma phase_boost (b : Fin 3 → K) (θ : K) (z : Sp) :
    spBoost b (phase θ z) = phase θ (spBoost b z) := by
  unfold spBoost
  rw [(kOrth_phase θ).linear.map_smul, phase_eq_spC, phase_eq_spC, spSigma_spC]

lemma boost_band [ArcTheory] [GenericTheory] [IntegrationTheory]
    (hf : AngBand p f) (b : Fin 3 → K) :
    AngBand p (densityBoost b f) where
  band := by
    let := Fintype.ofFinite (Cart.Index Sp)
    have e : densityBoost b f = fun z => -∑ i, Cart.coord (spBoost b z) i •
        difZ f z (Cart.unit i) := by
      funext z
      exact congrArg Neg.neg ((hf.band.holAt z).difZ_eq_sum _)
    rw [e]
    refine (PhaseBand.sum (fun i _ => (hf.band.difZ _).smul_of_right
      ((free_spBoost.lifts (.const b) .id).coord.apply i) ?_)).neg
    intro z y ay _
    exact Cart.arc_coord.mpr (free_spBoost.arc (.const b) ay) i
  phase θ z := by
    change -difZ f _ (spBoost b _) = -difZ f _ (spBoost b _)
    rw [phase_boost]
    congr 1
    apply difZ_congr_line
    filter_upwards with t
    have l := (kOrth_phase θ).linear
    rw [← l.map_smul, ← l.map_add, hf.phase]
  annular z h := by
    by_contra hn
    have e : f =ᶠ[nhdsZ z] fun _ => 0 := by
      filter_upwards [disc_mem_nhdsZ p] with y hy
      have hi : High p y := by
        simpa using High.add hy (not_low_iff.mp hn)
      exact not_ne_iff.mp (mt (hf.annular y) (not_low_iff.mpr hi))
    simp [densityBoost, difZ_congr e] at h

lemma cross_axis_sum (v w : Fin 3 → K) :
    cross3 v w = ∑ i, v i • cross3 (axis i) w := by
  let L : (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
    { toFun := (cross3 · w)
      map_add' := fun _ _ => add_kcross3 ..
      map_smul' := fun _ _ => smul_kcross3 .. }
  have e : v = ∑ i, v i • axis i := by
    funext i
    simp [Finset.sum_apply, axis, Pi.single_apply]
  simpa only [map_sum, map_smul] using! congrArg L e

lemma tangent_eq (b : Fin 3 → K) (n : KS2) :
    b - (b ⬝ᵥ n.1) • n.1 = ∑ i, cross3 n.1 b i • kRframe i n := by
  simpa only [kcross3_cross3', n.2, one_smul] using! cross_axis_sum (cross3 n.1 b) n.1

section

variable [ArcTheory] [GenericTheory] [KGeom]

lemma grad_boost {w : KS2 → K} (hw : SmoothZ w univ) (b : Fin 3 → K) (hz : z ≠ 0) :
    HasDifZ (fun x => w (dir x)) z (spBoost b z) (b ⬝ᵥ KS2.grad w (dir z)) := by
  have l : HolAt (fun a => w (KSph.toSph a)) (dir z).1 := by
    have h : CompactZ {(dir z).1} := CompactZ.singleton _
    obtain ⟨q,hq⟩ := hw.comp (SmoothZ.id'.toSph h
      (by rintro _ rfl; exact KSph.val_ne_zero _)) h (mapsTo_univ ..)
    exact ⟨q, by rw [← kBall_eq_disc]; exact hq.hol _ rfl⟩
  have d := (hasDifZ_dir_spBoost b hz).comp l
  simp only [KSph.toSph_val_self] at d
  refine d.congr_value ?_
  rw [tangent_eq, l.difZ_dir_sum, KS2.grad, dotProduct_comm, kcross3_dot, dotProduct_comm]
  simp only [l.difZ_dir_smul]
  rfl

lemma dirDif_boost {w : KS2 → KC} (hw : SmoothZ w univ) (b : Fin 3 → K) (hz : z ≠ 0) :
    HasDifZ (fun x => w (dir x)) z (spBoost b z) (dirDif b w (dir z)) := by
  let L : K × K →ₗ[K] KC :=
    { toFun := fun p => KC.mk p.1 p.2
      map_add' := by intros; ext <;> simp
      map_smul' := by intros; ext <;> simp }
  refine (((grad_boost hw.re b hz).pair (grad_boost hw.im b hz)).linear L).congr ?_
  filter_upwards with x using KC.mk_eta _

end

/-- Differentiation under the integral given holomorphy on a fixed disc. -/
lemma diff_integral [IntegrationTheory] {F : Sp → K → KC}
    (hF : ∀ E, Hol (F · E) (disc p z))
    (iF : ∀ y ∈ disc p z, IntegrableZ (F y) volumeZ)
    {v : Sp} {g : K → KC} (dF : ∀ E, HasDifZ (F · E) z v (g E)) :
    HasDifZ (fun y => integralZ volumeZ (F y)) z v (integralZ volumeZ g) := by
  obtain ⟨a, pv⟩ := PriceFinite.exists_price v
  let s := mon (p-a)
  have hs : s ≠ 0 := (ExactPrice.mon _).ne_zero
  let c (t : K) := z + t • s • v
  have ac : Arc c := (Arc.const _).add (Arc.id.smul (.const _))
  have mc : MapsTo c delta (disc p z) := by
    intro t ht
    change High p (z + _ - z)
    rw [add_sub_cancel_left]
    exact (High.smul_price ht ((Price.mon _).smul pv)).mono (by linarith)
  have d := hasDifZ_integralZ_arc (f := fun t => F (c t)) s⁻¹
    (fun E _ => hF E ac mc) (fun _ h => iF _ (mc h)) zero_mem_delta
  have e (t : K) : c (0 + t • s⁻¹) = z + t • v := by simp [c, mul_smul, hs]
  refine (d.congr_line ?_).congr_value ?_
  · filter_upwards with t; simp only [e]
  · apply integralZ_congr
    intro E _
    refine ((dF E).congr_line ?_).difZ
    filter_upwards with t; simp only [e]

lemma size_low : Low 0 (size2 z) ↔ Low 0 z := by
  have e : size2 z = pairZ z z := by rw [size2, erg, pairZ_eq_dot]; ring
  rw [e]
  simpa using low_pairZ_self (p := 0) (x := z)

lemma size_pos (hz : z ≠ 0) : 0 < size2 z := mul_pos (by norm_num) (erg_pos.mpr hz)

/-- Use energy in the original fiber as extra weight so only `f`
is differentiated. The resulting homogeneity explains the factor 3. -/
def raw (f : Sp → KC) (z : Sp) : KC := ∫ᶻ E, E • fiber f z E

lemma raw_scale [IntegrationTheory] (hf : AngBand p f) (hz : z ≠ 0) :
    angVal (energyWt f) (dir z) = size2 z ^ 3 • raw f z := by
  rw [val_scale (energy_band hf) (size_pos hz), pow_succ _ 2, mul_smul]
  congr 1
  rw [raw, ← integralZ_smul]
  apply integralZ_congr
  intro E _
  simp only [fiber, energyWt]
  by_cases he : spJac E = 0
  · simp [he]
  rw [erg_point (jac_pos he)]
  module

lemma diff_raw [IntegrationTheory] [ArcTheory] (hp : 0 ≤ p) (hf : Band p f)
    (hz : Low 0 z) (b : Fin 3 → K) :
    HasDifZ (raw f) z (spBoost b z) (-raw (densityBoost b f) z) := by
  have l {y} (h : y ∈ disc (2*p) z) : Low 0 (size2 y) := by
    apply size_low.mpr
    simpa using hz.add (High.mono h (by positivity))
  unfold raw
  rw [← integralZ_neg]
  refine diff_integral (p := 2*p) ?_ ?_ ?_
  · intro E y ay dy
    refine (Arc.const _).smul (fiber_arc hf (fun _ ht => l (dy ht)) ay ?_ E)
    rwa [disc_eq (dy zero_mem_delta)]
  · exact fun _ h => (fiber_integrable hf (l h)).smul_left .id
  · intro E
    have d := (hf.hasDifZ (point z E) (spBoost b (point z E)))
    simp only [fiber, densityBoost, smul_neg, neg_neg]
    refine (((d.congr_line ?_).const_smul (spJac E)).const_smul E)
    filter_upwards with t
    simp only [point, free_spBoost.smul_right, smul_add, smul_comm t]

lemma ang_mono {q : ℝ} (hf : AngBand p f) (h : p ≤ q) : AngBand q f :=
  ⟨hf.band.mono h h, hf.phase, fun _ e => (hf.annular _ e).mono h⟩

lemma val_boost [IntegrationTheory] [GenericTheory] [ArcTheory] [KGeom]
    (hf : AngBand p f) (b : Fin 3 → K) (n : KS2) :
    angVal (energyWt (densityBoost b f)) n =
      (3 * (b ⬝ᵥ n.1)) • angVal (energyWt f) n - dirDif b (angVal (energyWt f)) n := by
  let z := momUnit n
  have dn : dir z = n := (momUnit_spec n).1
  have hz : Low 0 z := size_low.mp (mom_low n)
  have uz : size2 z = 1 := size_unit (mom_mem n)
  have h := ang_mono hf (le_max_left p 0)
  have hp := le_max_right p 0

  have dz : HasDifZ size2 z (spBoost b z) (b ⬝ᵥ n.1) := by
    refine ((hasDifZ_erg_spBoost b z).const_smul 4).congr_value ?_
    rw [smul_eq_mul, dn, mul_left_comm]
    exact (show _ * size2 z = _ by rw [uz, mul_one])
  have da := (dz.pow 3).smul (diff_raw hp h.band hz b)
  have dw := dirDif_boost ⟨_, val_regular hp (energy_band h)⟩ b hz.ne_zero
  have eq := da.uniq (dw.congr (by
    filter_upwards [disc_mem_nhdsZ 0] with y hy
    have ly : Low 0 y := by simpa using hz.add hy
    exact raw_scale hf ly.ne_zero))
  rw [dn, uz] at eq
  rw [← eq, ← dn, raw_scale (boost_band hf b) hz.ne_zero, raw_scale hf hz.ne_zero, uz]
  norm_num

/-! ### Elementary slice moments

Reduce the three moments in `API.Moment` to matrix elements `piece S`
for one primitive generator `S`. We need them both in density form
and in `slice` form (angular Hilbert pairing).
-/

lemma val_add (f g : Sp → KC) (n : KS2) :
    angVal (fun z => f z + g z) n = angVal f n + angVal g n := by
  simp only [angVal, smul_add, integralZ_add]

lemma val_sum {ι : Type} [Fintype ι] (f : ι → Sp → KC) (n : KS2) :
    angVal (fun z => ∑ i, f i z) n = ∑ i, angVal (f i) n := by
  simp only [angVal, Finset.smul_sum, integralZ_sum]

lemma val_mul (f : Sp → KC) (c : KC) (n : KS2) :
    angVal (fun z => c * f z) n = c * angVal f n :=
  val_sky (fun _ => c) f n

lemma val_smul (f : Sp → KC) (c : K) (n : KS2) :
    angVal (fun z => c • f z) n = c • angVal f n := by
  unfold angVal
  rw [← integralZ_smul]
  exact integralZ_congr fun _ _ => smul_comm ..

def slice (x y : Rad) := angVal fun z => kip (y z) (x z)

def piece (S : Rad → Rad) (x y : Rad) (n : KS2) : KC :=
  (1/2 : K) • (slice (S x) y n + slice x (S y) n)

lemma conj_smulK (c : K) (x : KC) : conj (c • x) = c • conj x := by
  simp [KC.smul_def]

lemma conj_slice (x y : Rad) (n : KS2) : conj (slice x y n) = slice y x n := by
  simp only [slice, angVal, conj_integralZ, conj_smulK, kip_conj_symm]

lemma slice_add_left (x u y : Rad) (n : KS2) :
    slice (x + u) y n = slice x y n + slice u y n := by
  simp only [slice, Pi.add_apply, kip_add_right, val_add]

lemma slice_add_right (x y v : Rad) (n : KS2) :
    slice x (y + v) n = slice x y n + slice x v n := by
  simp only [slice, Pi.add_apply, kip_add_left, val_add]

lemma slice_c_left (c : KC) (x y : Rad) (n : KS2) :
    slice (c • x) y n = c * slice x y n := by
  simp only [slice, Pi.smul_apply, kip_smul_right, val_mul]

lemma slice_r_left (c : K) (x y : Rad) (n : KS2) :
    slice (c • x) y n = c • slice x y n := by
  simp only [slice, Pi.smul_apply, kip_real_right, val_smul]

lemma slice_r_right (c : K) (x y : Rad) (n : KS2) :
    slice x (c • y) n = c • slice x y n := by
  simp only [slice, Pi.smul_apply, kip_real_left, val_smul]

lemma phase_cancel (t : K) (u : KC) :
    conj (KC.phase t) * (KC.phase t * u) = u := by
  rw [KC.conj_phase, ← mul_assoc, ← KC.phase_add, neg_add_cancel, KC.phase_zero, one_mul]

variable {x y : Rad}

lemma kip_band (hx : RadBand p x) (hy : RadBand p y) :
    AngBand p (fun z => kip (y z) (x z)) where
  band := hy.band.bilinear hx.band kipLinear
  phase θ z := by
    simp only [kip_pi, kip_kc, hx.helic θ z, hy.helic θ z, map_mul]
    refine Finset.sum_congr rfl (fun _ _ => ?_)
    rw [mul_comm (conj (KC.phase _)), mul_assoc, phase_cancel]
  annular z h := hx.annular z fun e => h (by rw [e, kip_zero_right])

lemma common_band (hx : RadNice x) (hy : RadNice y) :
    ∃ p, RadBand p x ∧ RadBand p y := by
  obtain ⟨p,hp⟩ := hx
  obtain ⟨q,hq⟩ := hy
  exact ⟨_, hp.mono (le_max_left p q), hq.mono (le_max_right p q)⟩

lemma slice_price [IntegrationTheory] (hx : RadBand p x) (hy : RadBand p y)
    {a b : ℝ} (px : Price a x) (py : Price b y) : Price (a+b-4*p) (slice x y) := by
  rw [add_comm a b]
  exact val_price (kip_band hx hy).band (fun z => (py z).kip (px z))

lemma slice_dual [IntegrationTheory] [SpinTheory] (hx : RadNice x) (hy : RadNice y)
    {w : KS2 → KC} (hw : Lifts w) :
    kip2 y (skyMul w x) = ∫ᶻ n, w n * slice x y n ∂kProb2 := by
  obtain ⟨_,bx,by'⟩ := common_band hx hy
  simp only [kip2, skyMul, kip_smul_right]
  exact val_int (kip_band bx by') hw

lemma slice_shift (x y : Rad) (t : K) (n : KS2) :
    slice (rshift t x) (rshift t y) n = slice x y n := by
  simp only [slice, rshift, kip_smul_left]
  simp only [kip_smul_right, phase_cancel]

lemma orth_unit {g : Sp → Sp} (hg : KOrth g) (n : KS2) :
    g (momUnit n) ∈ spSphere := by
  have h := hg.erg (momUnit n)
  rw [erg, erg, (momUnit_spec _).2] at h
  exact (div_left_inj' (show (4 : K) ≠ 0 by norm_num)).mp h

lemma slice_pull (hx : RadNice x) (hy : RadNice y) {g : Sp → Sp} (hg : KOrth g) (n : KS2) :
    angVal (fun z => kip (y (g z)) (x (g z))) n = slice x y (dir (g (momUnit n))) := by
  obtain ⟨_,bx,by'⟩ := common_band hx hy
  rw [slice, val_unit (kip_band bx by') (orth_unit hg n)]
  simp only [angVal, hg.linear.map_smul]
  rfl

lemma unit_ne (hz : z ∈ spSphere) : z ≠ 0 := (size_low.mp (low_unit hz)).ne_zero

lemma rotate_cancel (r : KS3) (n : KS2) : KS2.rotate r⁻¹ (KS2.rotate r n) = n := by
  rw [← (momUnit_spec n).1, ← dir_spin r (unit_ne (mom_mem n)),
    ← dir_spin _ (unit_ne (orth_unit (kOrth_spin r) n)), spin_inv_spin]

lemma slice_spin (hx : RadNice x) (hy : RadNice y) (r : KS3) (n : KS2) :
    slice (rspin r x) (rspin r y) (KS2.rotate r n) = slice x y n := by
  unfold slice rspin
  rw [slice_pull hx hy (kOrth_spin _), dir_spin _ (unit_ne (mom_mem _)),
    (momUnit_spec _).1, rotate_cancel]
  rfl

lemma slice_flip (hx : RadNice x) (hy : RadNice y) (n : KS2) :
    slice (rflip x) (rflip y) n = slice x y (-n) := by
  have h := slice_pull hx hy kOrth_antip n
  rw [dir_antip (unit_ne (mom_mem _)), (momUnit_spec _).1] at h
  rw [← h, slice]
  congr 2
  funext z
  rw [kip_pi, kip_pi]
  simp [rflip, Fin.sum_univ_two, add_comm]

lemma slice_dil [IntegrationTheory] (hx : RadNice x) (hy : RadNice y)
    {a : K} (ha : 0 < a) (n : KS2) : slice (rdil a x) (rdil a y) n = slice x y n := by
  obtain ⟨_,bx,by'⟩ := common_band hx hy
  have h : size2 (a.sqrt • momUnit n) = a := by
    rw [size2, erg_smul, K.sq_sqrt ha.le, mul_left_comm]
    exact (show a * size2 _ = _ by rw [size_unit (mom_mem n), mul_one])
  have e := val_scale (kip_band bx by') (h.symm ▸ ha)
  rw [h, dir_smul (K.sqrt_pos.mpr ha).ne', (momUnit_spec n).1] at e
  unfold slice
  rw [e, ← integralZ_smul]
  apply integralZ_congr
  intro E _
  simp only [rdil, kip_real_left, kip_real_right, fiber, point, spJac]
  rw [smul_comm _ a.sqrt]
  module

def density (S : Rad → Rad) (x y : Rad) (z : Sp) : KC :=
  (1/2 : K) • (kip (y z) (S x z) + kip (S y z) (x z))

lemma density_val (S : Rad → Rad) (x y : Rad) :
    angVal (density S x y) = piece S x y := by
  funext n
  unfold density
  rw [val_smul, val_add]
  rfl

lemma ang_half {g : Sp → KC} (hf : AngBand p f) (hg : AngBand p g) :
    AngBand p (fun z => (1/2 : K) • (f z + g z)) where
  band := (hf.band.add hg.band).const_smul _
  phase _ _ := by rw [hf.phase, hg.phase]
  annular z h := by
    by_cases e : f z = 0
    · rw [e, zero_add] at h
      exact hg.annular z (right_ne_zero_of_smul h)
    · exact hf.annular z e

lemma ang_sum {ι : Type} [Fintype ι] {f : ι → Sp → KC} (h : ∀ i, AngBand p (f i)) :
    AngBand p (fun z => ∑ i, f i z) where
  band := PhaseBand.sum (fun i _ => (h i).band)
  phase _ _ := Finset.sum_congr rfl (fun i _ => (h i).phase ..)
  annular z g := by
    by_contra l
    exact g (Finset.sum_eq_zero (fun i _ => not_ne_iff.mp (mt ((h i).annular z) l)))

lemma density_band {S : Rad → Rad} (h : Primitive S)
    (hx : RadBand p x) (hy : RadBand p y) :
    AngBand p (density S x y) :=
  ang_half (kip_band (h.rad hx) hy) (kip_band hx (h.rad hy))

lemma density_tag [ArcTheory] {w : KS2 → KC} (hw : RegularZ 0 w univ)
    {S : Rad → Rad} (h : Primitive S) (hx : RadBand p x) (hy : RadBand p y) :
    AngBand p (fun z => w (dir z) * density S x y z) := by
  have r {x} (hx : RadBand p x) : RadBand p (skyMul w x) := by
    simpa using sky_rad hx le_rfl hw
  simpa only [skyMul, kip_smul_right, density, mul_smul_comm, mul_add] using
    ang_half (kip_band (r (h.rad hx)) hy) (kip_band (r hx) (h.rad hy))

lemma rho_piece (x y : Rad) : mρ x y = piece energy x y := by
  rw [← density_val, mρ]
  congr 1
  funext z
  rw [density, energy, energy, kip_real_left, kip_real_right]
  module

lemma curr_value (x y : Rad) (z u : Sp) :
    momCurr x y z u = (1/2 : K) • ((-KC.I) * kip (y z) (difZ x z u) +
      KC.I * kip (difZ y z u) (x z)) := by
  rw [momCurr, KC.smul_def]
  push_cast
  field_simp [KC.I_ne_zero]
  linear_combination
    (kip (y z) (difZ x z u) - kip (difZ y z u) (x z)) * KC.I_sq

lemma curr_time (x y : Rad) :
    (fun z => momCurr x y z (tdir z)) = density time x y := by
  funext z
  rw [curr_value, density, time, time, kip_smul_left, kip_smul_right,
    kip_add_left, kip_add_right, map_neg, KC.conj_I]
  congr 1
  ring

lemma curr_ang (x y : Rad) (z : Sp) (b : Fin 3 → K) :
    momCurr x y z (spinGen b z) = density (rang b) x y z := by
  rw [curr_value, density, rang, rang, kip_smul_left, kip_smul_right, map_neg, KC.conj_I,
    neg_neg]

lemma time_piece (x y : Rad) : mTime x y = piece time x y := by
  rw [mTime, curr_time, density_val]

section

variable [ArcTheory]

def currLin (hx : SoftZ x) (hy : SoftZ y) (z : Sp) : Sp →ₗ[K] KC :=
  (2 * KC.I)⁻¹ • ((kipLinear (y z)).comp (hx.holAt z).difZLinear -
    (kipLinear.flip (x z)).comp (hy.holAt z).difZLinear)

lemma currLin_apply (hx : SoftZ x) (hy : SoftZ y) (z u : Sp) :
    currLin hx hy z u = momCurr x y z u := by
  rw [momCurr, div_eq_inv_mul]
  rfl

abbrev spinOp (j : Fin 3) := rang (axis j)

lemma curr_impact (hx : SoftZ x) (hy : SoftZ y) (i : Fin 3) :
    (fun z => momCurr x y z (bdir i z)) =
      fun z => ∑ j, rowC j (dir z) i * density (spinOp j) x y z := by
  funext z
  rw [← currLin_apply hx hy, bdir_sum, map_sum]
  simp only [map_smul, currLin_apply, curr_ang, KC.smul_def]
  rfl

lemma impact_piece (hx : SoftZ x) (hy : SoftZ y) (n : KS2) :
    mImpact x y n = ∑ j, piece (spinOp j) x y n • rowC j n := by
  funext i
  rw [mImpact, curr_impact hx hy, val_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [val_sky (fun n => rowC j n i), density_val, mul_comm]
  rfl

end

/-! ### Laws for a finite sum of primitives -/

lemma kip_ext [KIPTheory] [IntegrationTheory] (hx : RadNice x) (hy : RadNice y)
    (h : ∀ z, RadNice z → kip2 z x = kip2 z y) : x = y := by
  apply sub_eq_zero.mp
  refine (hx.sub hy).ess.softZ.integrableZ.kip2_self_eq_zero.mp ?_
  rw [kip2_sub_right, h _ (hx.sub hy), sub_self]

lemma price_half : Price 0 (1/2 : K) := Price.one.of_abs_le (by norm_num)

lemma price_sky {w : KS2 → KC} {a b : ℝ} (pw : Price a w) (px : Price b x) :
    Price (a+b) (skyMul w x) :=
  fun z => (pw (dir z)).smul (px z)

lemma conj_piece (S : Rad → Rad) (x y : Rad) (n : KS2) :
    conj (piece S x y n) = piece S y x n := by
  simp only [piece, conj_smulK, map_add, conj_slice]
  rw [add_comm]

namespace Primitive

variable {S : Rad → Rad} (h : Primitive S) {w : KS2 → KC}
include h

lemma nice (hx : RadNice x) : RadNice (S x) := by
  obtain ⟨_,b⟩ := hx
  exact (h.rad b).nice

lemma combo (hx : RadNice x) (hy : RadNice y) (c d : KC) (z : Rad) (n : KS2) :
    piece S (c • x + d • y) z n = c * piece S x z n + d * piece S y z n := by
  unfold piece
  rw [h.lin.combo hx.ess.softZ hy.ess.softZ]
  simp only [slice_add_left, slice_c_left, KC.smul_def]
  ring

lemma blend {s s' : RayRow} (hs : RowPair p s s')
    (hx : BlendTube p s s' x) : BlendTube p s s' (S x) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hx
  exact ⟨_, _, h.tube hs.fst ha, h.tube hs.snd hb,
    h.lin.add ha.ess.softZ hb.ess.softZ⟩

lemma piece_blend [ExpandedTheory] {s s' : RayRow} (hs : RowPair p s s')
    (hx : BlendTube p s s' x) (hy : BlendTube p s s' y) :
    RegularZ p (piece S x y) univ :=
  (RegularZ.const _).smul ((regular_angVal_kip hs hy (h.blend hs hx)).add
    (regular_angVal_kip hs (h.blend hs hy) hx))

lemma piece_price [IntegrationTheory] (hx : RadBand p x) (hy : RadBand p y)
    {a b : ℝ} (px : Price a x) (py : Price b y) :
    Price (a+b-6*p) (piece S x y) := by
  have l := slice_price (h.rad hx) hy (h.price hx.band px) py
  have r := slice_price hx (h.rad hy) px (h.price hy.band py)
  intro n
  exact (price_half.smul ((l n).add ((r n).mono (by linarith)))).mono (by linarith)

lemma piece_lifts [IntegrationTheory] [GenericTheory] {x y : X → Rad}
    (hx : ∀ i ∈ s, RadBand p (x i)) (hy : ∀ i ∈ s, RadBand p (y i))
    (ax : LiftPacket x s) (ay : LiftPacket y s) :
    LiftPacket (fun i => piece S (x i) (y i)) s := by
  simp_rw [← density_val]
  refine val_lifts (fun i hi => density_band h (hx i hi) (hy i hi)) ?_
  have lx := h.lifts (fun _ hi => (hx _ hi).band) ax
  have ly := h.lifts (fun _ hi => (hy _ hi).band) ay
  exact (LiftsOn.const _).smul ((ay.kip lx).add (ly.kip ax))

lemma piece_arc [IntegrationTheory] {x y : K → Rad}
    (hx : ∀ i ∈ delta, RadBand p (x i)) (hy : ∀ i ∈ delta, RadBand p (y i))
    (ax : Arc x) (ay : Arc y) :
    Arc (fun i => piece S (x i) (y i)) := by
  simp_rw [← density_val]
  refine val_arc (fun i hi => (density_band h (hx i hi) (hy i hi)).band) ?_
  have lx := h.arc (fun _ hi => (hx _ hi).band) ax
  have ly := h.arc (fun _ hi => (hy _ hi).band) ay
  intro z
  exact (Arc.const _).smul (((ay z).bilinear (lx z) kipLinear).add
    ((ly z).bilinear (ax z) kipLinear))

variable [ArcTheory]

lemma dual [IntegrationTheory] [SpinTheory] (hx : RadNice x) (hy : RadNice y)
    (hw : SmoothZ w univ) :
    kip2 y (anti S w x) = ∫ᶻ n, w n * piece S x y n ∂kProb2 := by
  rw [anti, kip2_real_right, kip2_add_right,
    h.adj (sky_nice hx hw).ess.softZ hy.ess.softZ,
    slice_dual (h.nice hx) hy hw.liftsOn, slice_dual hx (h.nice hy) hw.liftsOn,
    ← integralZ_add, ← integralZ_smul]
  simp only [piece, mul_smul_comm, mul_add]

lemma anti_tube [ExpandedTheory] [TubeTheory] {s : RayRow} (hs : RowGood p s)
    (hx : Tube p s x) (hw : RegularZ p w univ) :
    Tube p s (anti S w x) :=
  ((sky_tube hs (h.tube hs hx) hw).add (h.tube hs (sky_tube hs hx hw))).smulK _

lemma anti_rad (hp : 0 ≤ p) (hx : RadBand p x) (hw : RegularZ p w univ) :
    RadBand (2*p) (anti S w x) := by
  rw [two_mul]
  exact ((sky_rad (h.rad hx) hp hw).add (h.rad (sky_rad hx hp hw))).smulK _

lemma anti_price (hp : 0 ≤ p) (hx : RadBand p x) (hw : RegularZ p w univ)
    {a b : ℝ} (pw : Price a w) (px : Price b x) :
    Price (a+b-4*p) (anti S w x) := by
  have l := price_sky pw (h.price hx.band px)
  have r := h.price (sky_rad hx hp hw).band (price_sky pw px)
  exact (price_half.smul ((l.mono (by linarith)).add r)).mono (by linarith)

lemma anti_lifts (hp : 0 ≤ p) {x : X → Rad} {w : X → KS2 → KC}
    (hx : ∀ i ∈ s, RadBand p (x i)) (hw : ∀ i ∈ s, RegularZ p (w i) univ)
    (ax : LiftPacket x s) (aw : LiftPacket w s) :
    LiftPacket (fun i => anti S (w i) (x i)) s := by
  have l := sky_lifts (fun i hi => h.rad (hx i hi)) aw
    (h.lifts (fun i hi => (hx i hi).band) ax)
  have r := h.lifts (fun i hi => (sky_rad (hx i hi) hp (hw i hi)).band)
    (sky_lifts hx aw ax)
  exact (LiftsOn.const (1/2 : K)).smul (l.add r)

lemma anti_arc (hp : 0 ≤ p) {x : K → Rad} {w : K → KS2 → KC}
    (hx : ∀ i ∈ delta, RadBand p (x i)) (hw : ∀ i ∈ delta, RegularZ p (w i) univ)
    (ax : Arc x) (aw : Arc w) :
    Arc (fun i => anti S (w i) (x i)) := by
  have l := h.arc (fun i hi => (hx i hi).band) ax
  have r := h.arc (fun i hi => (sky_rad (hx i hi) hp (hw i hi)).band)
    (fun z => (aw (dir z)).smul' (ax z))
  intro z
  exact (Arc.const (1/2 : K)).smul (((aw (dir z)).smul' (l z)).add (r z))

end Primitive

section

variable {A U J : Type} [Reps A U] [Prices A] [Arcs A] [AddCommGroup A]
  [Module K A] [Module KC A] [StarAddMonoid A]
  [Fintype J]

/-- An angular moment assembled from finitely many primitives.

The coefficient vector `C j n` weights the j-th primitive both in the
observable and (by contraction) in the action. -/
structure Realization (M : Rad → Rad → KS2 → A) (T : (KS2 → A) → Rad → Rad)
    (P : A → A → KC) (S : J → Rad → Rad) (C : J → KS2 → A) : Prop where
  free : FreeBil P
  smul_l (c : KC) (x y : A) : P (c • x) y = c * P x y
  smul_r (c : KC) (x y : A) : P x (c • y) = c * P x y
  conjugate (x y : A) : conj (P x y) = P (star x) (star y)
  smooth_star {w : KS2 → A} : SmoothZ w univ → SmoothZ (star w) univ
  prim (j : J) : Primitive (S j)
  real (j : J) (n : KS2) : star (C j n) = C j n
  reg (j : J) : RegularZ 0 (C j) univ
  price (j : J) : Price 0 (C j)
  obs {x y : Rad} : RadNice x → RadNice y →
    M x y = fun n => ∑ j, piece (S j) x y n • C j n
  act {w : KS2 → A} {x : Rad} : SmoothZ w univ → RadNice x →
    T w x = ∑ j, anti (S j) (fun n => P (w n) (C j n)) x

lemma via_combo {B D : Type} [AddCommGroup B] [AddCommGroup D]
    [Module KC B] [Module KC D] {P : B → Prop} {f : B → D}
    (z : P 0) (h : ∀ {x y}, P x → P y → ∀ c d : KC,
      f (c • x + d • y) = c • f x + d • f y) :
    CLinOn P f :=
  ⟨by simpa using h z z 0 0, h⟩

namespace Realization

variable {M : Rad → Rad → KS2 → A} {T : (KS2 → A) → Rad → Rad}
  {P : A → A → KC} {S : J → Rad → Rad} {C : J → KS2 → A}
  (r : Realization M T P S C) {w : KS2 → A}
include r

lemma left (hy : RadNice y) : CLinOn RadNice (M · y) := by
  apply via_combo RadNice.zero
  intro x u hx hu c d
  rw [r.obs ((hx.smul _).add (hu.smul _)) hy, r.obs hx hy, r.obs hu hy]
  funext n
  simp only [fun j => (r.prim j).combo hx hu, add_smul, mul_smul,
    Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply, Finset.smul_sum]

lemma conj_obs [StarModule KC A] (hx : RadNice x) (hy : RadNice y) :
    star (M x y) = M y x := by
  rw [r.obs hx hy, r.obs hy hx]
  funext n
  simp only [Pi.star_apply, star_sum, star_smul, r.real,
    show star = (conj : KC → KC) from rfl, conj_piece]

lemma right [StarModule KC A] (hx : RadNice x) : CAntiOn RadNice (M x) where
  zero := by rw [← r.conj_obs RadNice.zero hx, (r.left hx).zero, star_zero]
  combo hy hu c d := by
    rw [← r.conj_obs ((hy.smul _).add (hu.smul _)) hx,
      (r.left hx).combo hy hu, star_add, star_smul, star_smul,
      r.conj_obs hy hx, r.conj_obs hu hx]
    rfl

variable [Cart A] [AddCommGroup U] [Module ℝ U] [RepsCart A U]

lemma tag (hp : 0 ≤ p) (hw : RegularZ p w univ) (j : J) :
    RegularZ p (fun n => P (w n) (C j n)) univ :=
  hw.bilinear ((r.reg j).weaken hp) r.free.toBilin

lemma dual [IntegrationTheory] [SpinTheory] [ArcTheory]
    (hw : SmoothZ w univ) (hx : RadNice x) (hy : RadNice y) :
    kip2 y (T w x) = ∫ᶻ n, P (w n) (M x y n) ∂kProb2 := by
  obtain ⟨_,hp,h⟩ := hw.exists_regularZ_ge 0
  rw [r.act hw hx, r.obs hx hy, kip2_sum_right]
  simp_rw [fun j => (r.prim j).dual hx hy ⟨_,r.tag hp h j⟩, ← integralZ_sum]
  apply integralZ_congr
  intro n _
  have e := map_sum (r.free.toBilin (w n))
    (fun j => piece (S j) x y n • C j n) Finset.univ
  simp only [r.free.apply, r.smul_r] at e
  dsimp only
  rw [e]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm ..)

variable [ArcTheory]

lemma act_rad (hp : 0 ≤ p) (hw : RegularZ p w univ) (hx : RadBand p x) :
    RadBand (2*p) (T w x) := by
  rw [r.act hw.smoothZ hx.nice]
  exact RadBand.sum fun j _ => (r.prim j).anti_rad hp hx (r.tag hp hw j)

lemma act_nice (hw : SmoothZ w univ) (hx : RadNice x) : RadNice (T w x) := by
  obtain ⟨q,b⟩ := hx
  obtain ⟨_,hp,h⟩ := hw.exists_regularZ_ge (max q 0)
  exact (r.act_rad ((le_max_right ..).trans hp) h (b.mono ((le_max_left ..).trans hp))).nice

section

variable [IntegrationTheory] [SpinTheory]

lemma adj [StarModule KC A] (hw : SmoothZ w univ) (hx : RadNice x) (hy : RadNice y) :
    kip2 y (T w x) = kip2 (T (star w) y) x := by
  rw [r.dual hw hx hy, ← kip2_conj_symm, r.dual (r.smooth_star hw) hy hx, conj_integralZ]
  simp only [r.conjugate, Pi.star_apply, star_star]
  rw [← r.conj_obs hy hx]
  rfl

variable [KIPTheory]

lemma act_lin [StarModule KC A] (hw : SmoothZ w univ) : CLinOn RadNice (T w) := by
  apply via_combo RadNice.zero
  intro x y hx hy c d
  have h := (hx.smul c).add (hy.smul d)
  refine kip_ext (r.act_nice hw h)
    (((r.act_nice hw hx).smul _).add ((r.act_nice hw hy).smul _)) ?_
  intro z hz
  rw [r.adj hw h hz]
  simp only [kip2_add_right, kip2_smul_right, r.adj hw hx hz, r.adj hw hy hz]

lemma wt_lin [IsScalarTower K KC A] (hx : RadNice x) :
    CLinOn (fun w => SmoothZ w univ) (T · x) := by
  apply via_combo
  · exact SmoothZ.const _
  intro u v hu hv c d
  have h : SmoothZ (c • u + d • v) univ :=
    ((SmoothZ.const c).smul' hu).add ((SmoothZ.const d).smul' hv)
  refine kip_ext (r.act_nice h hx)
    (((r.act_nice hu hx).smul _).add ((r.act_nice hv hx).smul _)) ?_
  intro z hz
  rw [kip2_add_right, kip2_smul_right, kip2_smul_right,
    r.dual h hx hz, r.dual hu hx hz, r.dual hv hx hz]
  simp only [Pi.add_apply, Pi.smul_apply, r.free.add_left, r.smul_l,
    integralZ_add, integralZ_const_mul_c]

end

lemma act_lifts {w : X → KS2 → A} {x : X → Rad}
    (hw : ∀ i ∈ s, RegularZ p (w i) univ) (hx : ∀ i ∈ s, RadBand p (x i))
    (aw : LiftPacket w s) (ax : LiftPacket x s) :
    LiftPacket (fun i => T (w i) (x i)) s := by
  let u (j : J) (i : X) (n : KS2) := P (w i n) (C j n)
  have hp := le_max_right p 0
  have au (j : J) : LiftPacket (u j) s :=
    r.free.lifts aw ((r.reg j).liftsOn.comp LiftsOn.id.snd (mapsTo_univ ..))
  have h (j : J) : LiftPacket (fun i => anti (S j) (u j i) (x i)) s :=
    (r.prim j).anti_lifts hp (fun i hi => (hx i hi).mono (le_max_left ..))
      (fun i hi => r.tag hp ((hw i hi).weaken (le_max_left ..)) j) ax (au j)
  refine (LiftsOn.sum (s := Finset.univ) fun j _ => h j).congr ?_
  rintro ⟨i,z⟩ hi
  simp only [u, Function.uncurry, r.act (hw i hi).smoothZ (hx i hi).nice, Finset.sum_apply]

lemma act_arc {w : K → KS2 → A} {x : K → Rad}
    (hw : ∀ i ∈ delta, RegularZ p (w i) univ) (hx : ∀ i ∈ delta, RadBand p (x i))
    (aw : Arc w) (ax : Arc x) :
    Arc (fun i => T (w i) (x i)) := by
  let u (j : J) (i : K) (n : KS2) := P (w i n) (C j n)
  have hp := le_max_right p 0
  have h (j : J) : Arc (fun i => anti (S j) (u j i) (x i)) :=
    (r.prim j).anti_arc hp (fun i hi => (hx i hi).mono (le_max_left ..))
      (fun i hi => r.tag hp ((hw i hi).weaken (le_max_left ..)) j) ax
      (fun n => r.free.arc (aw n) (.const _))
  intro z
  refine (Arc.sum (s := Finset.univ) (f := fun i j => anti (S j) (u j i) (x i) z)
    fun j _ => h j z).congr ?_
  intro i hi
  simp only [u, r.act (hw i hi).smoothZ (hx i hi).nice, Finset.sum_apply]

variable [IsScalarTower K KC A] [TubeTheory] [ExpandedTheory]

omit [ArcTheory] in
lemma blend {s s' : RayRow} (hs : RowPair p s s')
    (hx : BlendTube p s s' x) (hy : BlendTube p s s' y) :
    RegularZ p (M x y) univ := by
  rw [r.obs (hx.rad hs).nice (hy.rad hs).nice]
  exact RegularZ.sum fun j _ =>
    ((r.prim j).piece_blend hs hx hy).smul' ((r.reg j).weaken hs.fst.width_pos.le)

theorem laws [IntegrationTheory] [GenericTheory] [KIPTheory] [KGeom] [SpinTheory]
    [StarModule KC A] [PriceSMul KC A] : MomentLaws M T P where
  dual hw _ _ := r.dual hw
  adj hw _ _ := r.adj hw
  lin_left := r.left
  anti_right := r.right
  star_eq := r.conj_obs
  act_lin := r.act_lin
  weight_lin := r.wt_lin
  tube hs _ _ hx hy :=
    r.blend hs.refl ⟨_, _, hx, Tube.zero, by simp⟩ ⟨_, _, hy, Tube.zero, by simp⟩
  blend hs _ _ := r.blend hs
  regular hp _ _ hx hy := by
    rw [r.obs hx.nice hy.nice]
    simp_rw [← density_val]
    exact RegularZ.sum fun j _ =>
      (val_regular hp (density_band (r.prim j) hx hy)).smul' ((r.reg j).weaken (by positivity))
  act_tube hs _ hw _ hx := by
    rw [r.act hw.smoothZ (hx.rad hs).nice]
    exact Tube.sum fun j _ => (r.prim j).anti_tube hs hx (r.tag hs.width_pos.le hw j)
  act_rad hp _ hw _ := r.act_rad hp hw
  price hp _ _ hx hy _ _ px py := by
    rw [r.obs hx.nice hy.nice]
    intro n
    exact Price.sum fun j _ =>
      (((r.prim j).piece_price hx hy px py n).smul (r.price j n)).mono (by linarith)
  act_price hp _ hw _ hx _ _ pw px := by
    rw [r.act hw.smoothZ hx.nice]
    exact Price.sum fun j _ =>
      ((r.prim j).anti_price hp hx (r.tag hp hw j) (fun n => r.free.price (pw n) (r.price j n))
        px).mono (by linarith)
  act_lifts := r.act_lifts
  act_arc := r.act_arc
  lifts {X R} _ {s x y} _ hx hy ax ay := by
    have l (j : J) : LiftsOn (fun q => piece (S j) (x q.1) (y q.1) q.2 • C j q.2)
        (Prod.fst ⁻¹' s) :=
      ((r.prim j).piece_lifts hx hy ax ay).bilinear
        ((r.reg j).liftsOn.comp LiftsOn.id.snd (mapsTo_univ ..)) (smulBilinearZ KC A)
    refine (LiftsOn.sum (s := Finset.univ) fun j _ => l j).congr ?_
    rintro ⟨i,n⟩ hi
    exact (congrFun (r.obs (hx i hi).nice (hy i hi).nice) n).symm
  arc {x y} _ hx hy ax ay := by
    intro n
    refine (Arc.sum (s := Finset.univ)
      (f := fun i j => piece (S j) (x i) (y i) n • C j n) (fun j _ =>
        ((r.prim j).piece_arc hx hy ax ay n).smul' (.const _))).congr ?_
    intro i hi
    exact (congrFun (r.obs (hx i hi).nice (hy i hi).nice) n).symm

end Realization

end

/-! ### The three realizations -/

lemma scalar_realization {M : Rad → Rad → KS2 → KC} {T : (KS2 → KC) → Rad → Rad}
    {S : Rad → Rad} (h : Primitive S) (e : ∀ x y, M x y = piece S x y)
    (d : ∀ {w x}, SmoothZ w univ → RadNice x → T w x = anti S w x) :
    Realization M T (· * ·) (fun _ : Unit => S) (fun _ _ => 1) where
  free := ⟨add_mul, mul_add, smul_mul_assoc, fun _ _ _ => mul_smul_comm .., Price.mul⟩
  smul_l _ _ _ := mul_assoc ..
  smul_r _ _ _ := mul_left_comm ..
  conjugate _ _ := map_mul _ _ _
  smooth_star hw := hw.conj
  prim _ := h
  real _ _ := star_one _
  reg _ := RegularZ.const _
  price _ _ := Price.one
  obs _ _ := by simp [e]
  act hw hx := by simp [d hw hx]

lemma tag_dot : FreeBil (fun u v : Fin 3 → KC => u ⬝ᵥ v) where
  add_left := add_dotProduct
  add_right := dotProduct_add
  smul_left := smul_dotProduct
  smul_right _ _ _ := dotProduct_smul ..
  price pu pv := Price.sum fun i _ => (pu i).mul (pv i)

variable [ArcTheory] [TubeTheory] [GenericTheory] [IntegrationTheory] [KIPTheory]

theorem dens_real [ElemTheory] :
    Realization mρ mADens (· * ·) (fun _ : Unit => energy) (fun _ _ => 1) :=
  scalar_realization energy_prim rho_piece fun _ _ => energy_act ..

variable [TransferTheory] [FilterTheory]

theorem time_real [ElemTheory] :
    Realization mTime mATime (· * ·) (fun _ : Unit => time) (fun _ _ => 1) :=
  scalar_realization time_prim time_piece fun hw hx =>
    time_act hx.ess.softZ (sky_nice hx hw).ess.softZ

theorem impact_real [KPolarAPI] [KGeom] [SpinTheory] :
    Realization mImpact mAImpact (· ⬝ᵥ ·) spinOp rowC where
  free := tag_dot
  smul_l _ _ _ := smul_dotProduct ..
  smul_r _ _ _ := dotProduct_smul ..
  conjugate _ _ := by simp [dotProduct]
  smooth_star hw := SmoothZ.pi (fun i => (hw.apply i).conj)
  prim j := ang_prim (price_axis j)
  real _ _ := funext (fun _ => KC.conj_ofK _)
  reg := row_reg
  price := row_price
  obs hx hy := funext (impact_piece hx.ess.softZ hy.ess.softZ)
  act {w} _ hw hx := by
    rw [impact_act hw hx]
    simp_rw [fun j => funext (impactWt_eq w j)]

end

open ZoomCalc KSpin Set Matrix
open scoped ComplexConjugate

/-! ### Transport -/

variable [Zoom] {x y : Rad}

lemma soft (hx : RadNice x) : SoftZ x := hx.ess.softZ

structure Move (F : Rad → Rad) : Prop where
  laws : MotionLaws F
  nice {x : Rad} : RadNice x → RadNice (F x)
  onto {x : Rad} : RadNice x → ∃ y, RadNice y ∧ F y = x

lemma tight_nice {F : Rad → Rad} (h : TightMotion F) (hx : RadNice x) :
    RadNice (F x) := by
  obtain ⟨p,b⟩ := hx
  exact (h.rad (le_max_right p 0) (b.mono (le_max_left ..))).nice

lemma nice_ann (hx : ess x) {p : ℝ} (a : ∀ z, x z ≠ 0 → Low p z) :
    RadNice x := by
  obtain ⟨q,b⟩ := hx.softZ
  have h := le_max_right p q
  exact ⟨_, b.mono h h, hx.helic, fun _ e => (a _ e).mono (le_max_left ..)⟩

section

variable [TubeTheory]

lemma spin_move (r : KS3) : Move (rspin r) where
  laws := (rspin_laws r).toMotionLaws
  nice := tight_nice (rspin_laws r)
  onto hx := ⟨_, tight_nice (rspin_laws r⁻¹) hx,
    by rw [← rspin_mul, mul_inv_cancel, rspin_one]⟩

lemma flip_move : Move rflip where
  laws := rflip_laws.toMotionLaws
  nice := tight_nice rflip_laws
  onto hx := ⟨_, tight_nice rflip_laws hx, hx.ess.helic.rflip_rflip⟩

lemma shift_nice (hx : RadNice x) (t : K) : RadNice (rshift t x) := by
  obtain ⟨_,b⟩ := hx
  exact nice_ann ((rshift_laws t).ess b.ess) fun z e => b.annular z (right_ne_zero_of_smul e)

lemma shift_move (t : K) : Move (rshift t) where
  laws := rshift_laws t
  nice hx := shift_nice hx t
  onto hx := ⟨_, shift_nice hx (-t), by rw [← rshift_add, add_neg_cancel, rshift_zero]⟩

lemma dil_nice (hx : RadNice x) {a : K} (ha : 0 < a) : RadNice (rdil a x) := by
  obtain ⟨p,b⟩ := hx
  obtain ⟨q,h⟩ := PriceFinite.exists_price a.sqrt
  apply nice_ann ((rdil_laws ha).ess b.ess) (p := p-q)
  intro z e
  by_contra low
  have l := b.annular _ (right_ne_zero_of_smul e)
  exact not_low_iff.mpr ((h.smul_high (not_low_iff.mp low)).mono (by linarith)) l

lemma dil_move {a : K} (ha : 0 < a) : Move (rdil a) where
  laws := rdil_laws ha
  nice hx := dil_nice hx ha
  onto hx := ⟨_, dil_nice hx (inv_pos_of_pos ha),
    by rw [← rdil_mul ha.le, mul_inv_cancel₀ ha.ne', rdil_one]⟩

end

/-! ### Rotation and impact -/

lemma cross_rotate (r : KS3) (v w : Fin 3 → K) :
    r.rotate *ᵥ cross3 v w = cross3 (r.rotate *ᵥ v) (r.rotate *ᵥ w) := by
  obtain ⟨_,hr⟩ := exists_reads r
  obtain ⟨_,hv⟩ := exists_reads v
  obtain ⟨_,hw⟩ := exists_reads w
  have h := hr.rotate_mulVec (hv.cross3 hw)
  simp only [S3.rotate_cross3] at h
  exact h.uniq ((hr.rotate_mulVec hv).cross3 (hr.rotate_mulVec hw))

lemma cols (r : KS3) (i j : Fin 3) :
    ∑ k, r.rotate k i * r.rotate k j = if i = j then 1 else 0 := by
  have h := r.rotate_dot (axis i) (axis j)
  simpa [eq_comm, axis, Pi.single_apply, mulVec, dotProduct] using h

lemma rotate_row (r : KS3) (i : Fin 3) :
    r.rotate *ᵥ (r.rotate i) = axis i := by
  have h : r.rotateᵀ * r.rotate = 1 := by
    ext j k
    simpa [Matrix.mul_apply, Matrix.one_apply] using cols r j k
  funext j
  change (r.rotate * r.rotateᵀ) j i = _
  rw [mul_eq_one_comm.mp h, Matrix.one_apply, axis, Pi.single_apply]

lemma dot_rotVec (r : KS3) (v w : Fin 3 → KC) :
    rotVec r v ⬝ᵥ rotVec r w = v ⬝ᵥ w := by
  simp only [rotVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp_rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← Finset.sum_smul, cols]
  simp

lemma axis_eval {A : Type} [AddCommGroup A] [Module K A]
    (L : (Fin 3 → K) →ₗ[K] A) (b : Fin 3 → K) :
    ∑ i, b i • L (axis i) = L b := by
  simp_rw [← L.map_smul, ← map_sum]
  congr 1
  funext i
  simp [axis, Finset.sum_apply, Pi.single_apply]

section

variable [ArcTheory]

lemma spin_combo (hx : SoftZ x) (hy : SoftZ y) (n : KS2) (u v : Fin 3 → K) (a b : K) :
    piece (rang (a • u + b • v)) x y n =
      a • piece (rang u) x y n + b • piece (rang v) x y n := by
  unfold piece
  rw [rang_param hx, rang_param hy]
  simp only [slice_add_left, slice_add_right, slice_r_left, slice_r_right]
  module

def spinObs (hx : SoftZ x) (hy : SoftZ y) (n : KS2) : (Fin 3 → K) →ₗ[K] KC where
  toFun b := piece (rang b) x y n
  map_add' u v := by simpa using spin_combo hx hy n u v 1 1
  map_smul' a u := by simpa using spin_combo hx hy n u u a 0

lemma impact_entry (hx : SoftZ x) (hy : SoftZ y) (n : KS2) (i : Fin 3) :
    mImpact x y n i = piece (rang (cross3 n.1 (axis i))) x y n := by
  rw [impact_piece hx hy, Finset.sum_apply]
  refine Eq.trans ?_ (axis_eval (spinObs hx hy n) (cross3 n.1 (axis i)))
  refine Finset.sum_congr rfl (fun _ _ => ?_)
  rw [Pi.smul_apply, smul_eq_mul, KC.smul_def, mul_comm]
  rfl

lemma impact_test (hx : SoftZ x) (hy : SoftZ y) (n : KS2) (b : Fin 3 → K) :
    ∑ i, b i • mImpact x y n i = piece (rang (cross3 n.1 b)) x y n := by
  let L : (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
    { toFun := cross3 n.1
      map_add' := kcross3_add _
      map_smul' := fun _ _ => kcross3_smul .. }
  simp_rw [impact_entry hx hy]
  exact axis_eval ((spinObs hx hy n).comp L) b

lemma impact_tangent' (hx : SoftZ x) (hy : SoftZ y) (n : KS2) :
    ∑ i, n.1 i • mImpact x y n i = 0 := by
  rw [impact_test hx hy, kcross3_self]
  exact map_zero (spinObs hx hy n)

lemma piece_neg (hx : SoftZ x) (hy : SoftZ y) (n : KS2) (b : Fin 3 → K) :
    piece (rang (-b)) x y n = -piece (rang b) x y n :=
  map_neg (spinObs hx hy n) b

end

/-! ### Transport of observables -/

lemma piece_cov {F S S' : Rad → Rad} {n m : KS2} (hx : RadNice x) (hy : RadNice y)
    (s : ∀ {z}, RadNice z → RadNice (S z))
    (k : ∀ {x y}, RadNice x → RadNice y → slice (F x) (F y) n = slice x y m)
    (e : ∀ {z}, SoftZ z → S' (F z) = F (S z)) :
    piece S' (F x) (F y) n = piece S x y m := by
  unfold piece
  rw [e (soft hx), e (soft hy), k (s hx) hy, k hx (s hy)]

section

variable [TubeTheory] [ArcTheory] [KPolarAPI] [KGeom] [SpinTheory]
  [IntegrationTheory] [GenericTheory] [TransferTheory] [FilterTheory] [KIPTheory]

lemma nice_ang {b : Fin 3 → K} (hx : RadNice x) : RadNice (rang b x) := by
  obtain ⟨_,h⟩ := hx
  exact (ang.rad h b).nice

lemma impact_spin (hx : RadNice x) (hy : RadNice y) (r : KS3) (n : KS2) :
    mImpact (rspin r x) (rspin r y) (KS2.rotate r n) = rotVec r (mImpact x y n) := by
  funext i
  rw [rotVec, impact_test (soft hx) (soft hy),
    impact_entry (soft ((spin_move r).nice hx)) (soft ((spin_move r).nice hy))]
  refine piece_cov hx hy nice_ang (fun g h => slice_spin g h r n) ?_
  intro z hz
  have e := ang.rspin hz (cross3 n.1 (r.rotate i)) r
  rw [cross_rotate, rotate_row] at e
  exact e

theorem transport [ElemTheory] (hx : RadNice x) (hy : RadNice y) :
    MomentTransport x y where
  ρ_rshift t := by
    rw [rho_piece, rho_piece]
    funext n
    simp only [piece, energy_shift, slice_shift]
  time_rshift t := by
    rw [time_piece, time_piece, rho_piece]
    funext n
    simp only [Pi.add_apply, Pi.smul_apply, piece, time_shift (soft hx),
      time_shift (soft hy), slice_shift]
    rw [slice_add_left, slice_add_right, slice_r_left, slice_r_right]
    module
  impact_rshift t := by
    funext n i
    rw [impact_entry (soft (shift_nice hx t)) (soft (shift_nice hy t)),
      impact_entry (soft hx) (soft hy)]
    exact piece_cov hx hy nice_ang (fun _ _ => slice_shift ..) (fun h => ang.rshift h _ _)

  ρ_rflip n := by
    rw [rho_piece, rho_piece]
    exact piece_cov hx hy energy_prim.nice (fun g h => slice_flip g h n) energy_flip
  time_rflip n := by
    rw [time_piece, time_piece]
    exact piece_cov hx hy time_prim.nice (fun g h => slice_flip g h n) time_flip
  impact_rflip n := by
    funext i
    have c : cross3 (-n).1 (axis i) = -cross3 n.1 (axis i) := neg_kcross3 ..
    rw [impact_entry (soft (flip_move.nice hx)) (soft (flip_move.nice hy)),
      Pi.neg_apply, impact_entry (soft hx) (soft hy), c,
      piece_neg (soft hx) (soft hy), neg_neg]
    exact piece_cov hx hy nice_ang (fun g h => slice_flip g h n) (fun h => ang.rflip h _)

  ρ_rspin r n := by
    rw [rho_piece, rho_piece]
    exact piece_cov hx hy energy_prim.nice (fun g h => slice_spin g h r n)
      (fun h => energy_spin h r)
  time_rspin r n := by
    rw [time_piece, time_piece]
    exact piece_cov hx hy time_prim.nice (fun g h => slice_spin g h r n)
      (fun h => time_spin h r)
  impact_rspin := impact_spin hx hy

  ρ_rdil ha := by
    rw [rho_piece, rho_piece]
    funext n
    rw [Pi.smul_apply, piece, piece, energy_dil _ ha, energy_dil _ ha,
      slice_r_left, slice_r_right, slice_dil (energy_prim.nice hx) hy ha,
      slice_dil hx (energy_prim.nice hy) ha, ← smul_add, smul_comm]
  time_rdil ha := by
    rw [time_piece, time_piece]
    funext n
    exact piece_cov hx hy time_prim.nice (fun g h => slice_dil g h ha n)
      (fun h => time_dil h ha)
  impact_rdil ha := by
    funext n i
    rw [impact_entry (soft (dil_nice hx ha)) (soft (dil_nice hy ha)),
      impact_entry (soft hx) (soft hy)]
    exact piece_cov hx hy nice_ang (fun g h => slice_dil g h ha n) (fun h => ang.rdil h _ ha)

end

/-! ### Dual transport of actions -/

def Preserves (d : KS2 → KS2) : Prop :=
  ∀ (f : KS2 → KC), Lifts f → ∫ᶻ n, f (d n) ∂kProb2 = ∫ᶻ n, f n ∂kProb2

lemma preserves_matrix [KAreaRender] [KAreaSym] (A : Matrix (Fin 3) (Fin 3) K)
    {d : KS2 → KS2} (t : TightZ d) (m : ∀ n, (d n).1 = A *ᵥ n.1) :
    Preserves d := by
  intro f hf
  rw [kProb_integral (hf.comp t.lifts_univ (mapsTo_univ ..)), kProb_integral hf,
    kArea_comp_matrix A d hf m]

section

variable [KGeom]

lemma tight_rot (r : KS3) : TightZ (KS2.rotate r) := by
  simpa only [Function.uncurry] using tightZ_ks2_rotate.comp_univ (s := univ)
    ((TightZ.const r).pair .id)

lemma tight_neg : TightZ (fun n : KS2 => -n) := tightZ_ksph_neg _

lemma smooth_rotField {w : KS2 → Fin 3 → KC} (hw : SmoothZ w univ) (r : KS3) :
    SmoothZ (rotField r w) univ := by
  have h := hw.pre (tight_rot r⁻¹) (mapsTo_univ ..)
  unfold rotField rotVec
  exact SmoothZ.pi (fun _ => SmoothZ.sum fun j _ => (SmoothZ.const _).smul (h.apply j))

variable [KAreaRender] [KAreaSym]

lemma preserves_rot (r : KS3) : Preserves (KS2.rotate r) :=
  preserves_matrix r.rotate (tight_rot r) (fun _ => rfl)

lemma preserves_neg : Preserves (- ·) :=
  preserves_matrix (-1) tight_neg (fun n => by rw [neg_mulVec, one_mulVec]; rfl)

end

section

variable {A R : Type} [Reps A R] [Prices A] [Arcs A] [AddCommGroup A] [Module KC A] [Star A]
  {M : Rad → Rad → KS2 → A} {T : (KS2 → A) → Rad → Rad} {P : A → A → KC}
  (l : MomentLaws M T P) {w v : KS2 → A} {F : Rad → Rad}
include l

lemma nice_T (hw : SmoothZ w univ) (hx : RadNice x) : RadNice (T w x) := by
  obtain ⟨q,b⟩ := hx
  obtain ⟨_,hp,h⟩ := hw.exists_regularZ_ge (max q 0)
  exact (l.act_rad ((le_max_right ..).trans hp) h (b.mono ((le_max_left ..).trans hp))).nice

lemma lifts_M (hx : RadNice x) (hy : RadNice y) : Lifts (M x y) := by
  obtain ⟨q,b,c⟩ := common_band hx hy
  exact (l.regular (le_max_right q 0) (b.mono (le_max_left ..)) (c.mono (le_max_left ..))).liftsOn

variable [IntegrationTheory] [KIPTheory]

lemma test (hx : RadNice x) (f : Move F) (hv : SmoothZ v univ) {z : Rad} (hz : RadNice z)
    (e : ∀ y, RadNice y →
      ∫ᶻ n, P (v n) (M (F x) (F y) n) ∂kProb2 = kip2 y z) :
    T v (F x) = F z := by
  refine kip_ext (nice_T l hv (f.nice hx)) (f.nice hz) ?_
  intro y hy
  obtain ⟨u,h,rfl⟩ := f.onto hy
  rw [l.dual hv (f.nice hx) hy, e u h, f.laws.kip (soft h) (soft hz)]

lemma natural (hx : RadNice x) (f : Move F) (hw : SmoothZ w univ)
    (e : ∀ y, RadNice y → M (F x) (F y) = M x y) :
    T w (F x) = F (T w x) :=
  test l hx f hw (nice_T l hw hx) fun y hy => by rw [e y hy, l.dual hw hx hy]

lemma natural_map [Module K A] [Cart A] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    (kp : FreeBil P) (hx : RadNice x) (f : Move F) (hw : SmoothZ w univ) (hv : SmoothZ v univ)
    {d : KS2 → KS2} (i : Preserves d)
    (e : ∀ y, RadNice y → ∀ n,
      P (v (d n)) (M (F x) (F y) (d n)) = P (w n) (M x y n)) :
    T v (F x) = F (T w x) := by
  refine test l hx f hv (nice_T l hw hx) fun y hy => ?_
  rw [← i _ (kp.lifts hv.liftsOn (lifts_M l (f.nice hx) (f.nice hy))), l.dual hw hx hy]
  exact integralZ_congr fun _ _ => e y hy _

end

lemma neg_twice (n : KS2) : - -n = n := Subtype.ext (neg_neg n.1)

theorem act_transport' [IntegrationTheory] [KIPTheory] [TubeTheory] [KGeom]
    [KAreaRender] [KAreaSym]
    (lρ : MomentLaws mρ mADens (· * ·))
    (lt : MomentLaws mTime mATime (· * ·))
    (li : MomentLaws mImpact mAImpact (· ⬝ᵥ ·))
    (km : FreeBil (fun a b : KC => a * b))
    (hx : RadNice x) (tr : ∀ {y}, RadNice y → MomentTransport x y) :
    MomentActTransport x where
  dens_rshift hw t := natural lρ hx (shift_move t) hw (fun _ h => (tr h).ρ_rshift t)
  time_rshift hw t := by
    refine test lt hx (shift_move t) hw
      ((nice_T lt hw hx).add ((nice_T lρ hw hx).smulK t)) fun y h => ?_
    rw [(tr h).time_rshift, kip2_add_right, kip2_real_right, lt.dual hw hx h, lρ.dual hw hx h]
    simp only [Pi.add_apply, Pi.smul_apply, mul_add, mul_smul_comm, integralZ_add, integralZ_smul]
  impact_rshift hw t := natural li hx (shift_move t) hw (fun _ h => (tr h).impact_rshift t)

  dens_rdil hw a ha := by
    have e (z : Rad) : a⁻¹ • rdil a z = rdil a (a⁻¹ • z) :=
      funext (fun u => smul_comm a⁻¹ a (z (a.sqrt • u)))
    rw [e]
    refine test lρ hx (dil_move ha) hw ((nice_T lρ hw hx).smulK _) fun y h => ?_
    rw [(tr h).ρ_rdil ha, kip2_real_right, lρ.dual hw hx h]
    simp only [Pi.smul_apply, mul_smul_comm, integralZ_smul]
  time_rdil hw _ ha := natural lt hx (dil_move ha) hw (fun _ h => (tr h).time_rdil ha)
  impact_rdil hw _ ha := natural li hx (dil_move ha) hw (fun _ h => (tr h).impact_rdil ha)

  dens_rflip hw :=
    natural_map lρ km hx flip_move hw (hw.pre tight_neg (mapsTo_univ ..)) preserves_neg
      fun _ h _ => by rw [(tr h).ρ_rflip, neg_twice]
  time_rflip hw :=
    natural_map lt km hx flip_move hw (hw.pre tight_neg (mapsTo_univ ..)) preserves_neg
      fun _ h _ => by rw [(tr h).time_rflip, neg_twice]
  impact_rflip hw :=
    natural_map li tag_dot hx flip_move hw (hw.pre tight_neg (mapsTo_univ ..)).neg preserves_neg
      fun _ h _ => by rw [(tr h).impact_rflip, neg_twice, neg_dotProduct, dotProduct_neg, neg_neg]

  dens_rspin hw r :=
    natural_map lρ km hx (spin_move r) hw
      (hw.pre (tight_rot _) (mapsTo_univ ..)) (preserves_rot r)
      fun _ h _ => by rw [(tr h).ρ_rspin, Function.comp_apply, rotate_cancel]
  time_rspin hw r :=
    natural_map lt km hx (spin_move r) hw
      (hw.pre (tight_rot _) (mapsTo_univ ..)) (preserves_rot r)
      fun _ h _ => by rw [(tr h).time_rspin, Function.comp_apply, rotate_cancel]
  impact_rspin hw r :=
    natural_map li tag_dot hx (spin_move r) hw (smooth_rotField hw r) (preserves_rot r)
      fun _ h _ => by rw [(tr h).impact_rspin, rotField, rotate_cancel, dot_rotVec]

variable [TubeTheory] [ArcTheory] [KPolarAPI] [KGeom] [SpinTheory]
  [IntegrationTheory] [GenericTheory] [TransferTheory] [FilterTheory] [KIPTheory]
  [ExpandedTheory] [ElemTheory] [KAreaRender] [KAreaSym]

omit [Zoom] in
theorem provider : MomentTheory where
  dens_laws := dens_real.laws
  time_laws := time_real.laws
  impact_laws := impact_real.laws
  ang_laws := ang
  m_transport := transport
  act_transport hx :=
    act_transport' dens_real.laws time_real.laws impact_real.laws dens_real.free hx
      (fun hy => transport hx hy)
  radiation_act hs _ hx := by
    refine ExpandedTheory.radiationAct hx hs ?_
    intro w hw z
    rw [time_eq (hx.rad hs).nice hw, time_one hx.ess.softZ]
    rfl

  hasDifZ_rshift hx := by
    rw [energy_act, anti_one]
    exact energy_flow.diff hx
  hasDifZ_rdil hx := by
    rw [time_one hx]
    exact diff_time hx
  hasDifZ_rspin := diff_ang

  mATime_one hx z := congrFun (time_one hx) z
  mATime_eq hx _ hw := time_eq hx hw
  impact_tangent hx hy := impact_tangent' (soft hx) (soft hy)
  impact_eq hx _ hw := by
    rw [impact_act hw hx, Finset.smul_sum]
    rfl

  angVal_regular hp _ := val_regular hp
  angVal_int hf _ := val_int hf
  energyWt_angBand := energy_band
  boost_angBand := boost_band
  angVal_boost := val_boost
  kip_angBand := kip_band
  time_angBand hx hy := by
    rw [curr_time]
    exact density_band time_prim hx hy
  impact_angBand hx hy i := by
    rw [curr_impact hx.band.softZ hy.band.softZ]
    exact ang_sum fun j =>
      density_tag ((row_reg j).apply i) (ang_prim (price_axis j)) hx hy

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Pack.Moment.provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Moment
