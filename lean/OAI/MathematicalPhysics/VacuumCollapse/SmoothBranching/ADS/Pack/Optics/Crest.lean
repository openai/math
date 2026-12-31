module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIOpticDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIPlane
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APISpin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCoreOscillator
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Wigner expectations, cutoff geometry and the optical flat comparison

First part of optical estimates (ADS qpack). Test a symbol on phase space
against a Wigner pair; `Settles` means uniform cutoff convergence on
these tests for packets with fixed bandwidth and amplitude bounds.

* `Settles` implies algebra, liftability and arc principles for the
  limiting potential. This section doesn't care how convergence is proved.
* `channels`: twistor geometry of off-torus moments, joint vs individual
  rank, and how rank implies Fourier window bounds.
* `af_settles` for the flat potential: separate-channel cutoff stationarity.
  We get e.g. arc regularity near nondegenerate probes.
* For the optical potential itself: near-broad-plane cutoff stationarity
  by **joint** rank; this controls very small motion in the classical
  probe (`arc_near`). Also a reduction to the flat potential in a
  self-configuration at the level of symbols.
* The global convergence and Lipschitz estimates will use a different
  argument in frequency space (next files); it needs only individual rank.

The namespace `Optics` is internal to the proof of the packet contracts;
lemma names matching fields there are components of their proofs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Optics

set_option autoImplicit false

-- Throughout optics proofs, we work in sections assuming the relevant group
-- of contracts (some lemmas in the section might use fewer).

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open scoped FastAdd

open scoped ZoomCalc.ZMove ZoomCalc.ZMove.Side RealArith

open KSpin ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

-- Scoped instance shortcuts for the frequently-used shapes

namespace Quick
@[reducible] scoped instance : AddCommGroup Sp := inferInstance
@[reducible] scoped instance : Module K Sp := inferInstance
@[reducible] scoped instance : Cart Sp := inferInstance
@[reducible] scoped instance : RepsCart Sp (Fin 4 → ℝ) := inferInstance
@[reducible] scoped instance : AddCommGroup Hel := inferInstance
@[reducible] scoped instance : Module K Hel := inferInstance
@[reducible] scoped instance : Cart Hel := inferInstance
@[reducible] scoped instance : RepsCart Hel (Fin 2 → ℂ) := inferInstance
@[reducible] scoped instance : AddCommGroup Zond := inferInstance
@[reducible] scoped instance : Module K Zond := inferInstance
@[reducible] scoped instance : Cart Zond := inferInstance
@[reducible] scoped instance : RepsCart Zond ((Fin 4 → ℝ) × (Fin 4 → ℝ)) := inferInstance
end Quick
open scoped Quick

/-! ## Symbol tests -/

section

variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
variable [LinChangeTheory] [KIPTheory] [PhaseTheory]

open Filter

variable {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
  [Module KC B] [IsScalarTower K KC B] [UnitaryCart B]
variable {p c d : ℝ} {X R : Type} [Reps X R] {s : Set X}

/-- Test a real symbol against the complex Wigner weight. -/
def test (k : Zond → K) (a b : Sp → B) : KC :=
  ∫ᶻ W, k W • kwig a b W

/-- Symbol depending on cutoff, log parameter and probe. -/
abbrev Crest := K → K → Zond → Zond → K

/-- Convergence requirement: uniform Cauchy property in matrix elements.
We test it at the indicated packet fiber B. -/
structure Settles (B : Type) [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Module KC B] {S : Type} [Reps B S] (k : Crest) : Prop where
  lifts {T : K} : 0 < T → Lifts (fun a : K × Zond × Zond => k T a.1 a.2.1 a.2.2)
  tail {p : ℝ} (hp : 0 < p) (d : ℝ) :
    ∃ r : ℝ, ∀ {a b : Sp → B}, Band p a → Band p b →
      Price (-p) (knorm2 a) → Price (-p) (knorm2 b) →
      ∀ {L Z}, Price (-p) L → Price (-p) Z →
      ∀ {T T'}, 0 < T → T ≤ T' → Low (-r) T →
        Price d (test (k T L Z) a b - test (k T' L Z) a b)

def drop (k : Crest) (L : K) (Z : Zond) (a b : Sp → B) : KC :=
  Plane.atInfinity (fun T => test (k T L Z) a b)

lemma dim_sp : Nat.card (Cart.Index Sp) = 4 := by
  rw [card_index_pi_k, Nat.card_fin]

lemma dim_zond : Nat.card (Cart.Index Zond) = 8 := by
  change Nat.card (Cart.Index Sp ⊕ Cart.Index Sp) = 8
  rw [Nat.card_sum, dim_sp]

lemma price_vol {f : Zond → KC} (l : Lifts f) (h : ∀ w, Price c (f w))
    (s : ∀ w, f w ≠ 0 → Price p w) : Price (c + 8*p) (∫ᶻ w, f w) := by
  simpa only [dim_zond, Nat.cast_ofNat] using price_volumeZ l h s

lemma pay_l2 {a : Sp → B} (ha : Band p a) (pa : Price c a) : Price (c-2*p) (knorm2 a) := by
  have := ha.price_knorm2 pa
  rw [dim_sp, Nat.cast_ofNat] at this
  exact this.mono (by rarith)

/-! ## Tests at a fixed cutoff -/

section

variable {k k' : Zond → K} {a b : Sp → B}

lemma test_conj (k : Zond → K) (ha : SoftZ a) (hb : SoftZ b) :
    conj (test k a b) = test k b a := by
  unfold test
  rw [conj_integralZ]
  congr 1; ext w : 1
  rw [← ha.conj_kwig hb]
  exact map_smul (starLinearEquiv K) _ _

lemma test_sub (k k' : Zond → K) (a b : Sp → B) :
    test k a b - test k' a b = test (k - k') a b := by
  simp only [test, Pi.sub_apply, sub_smul, integralZ_sub]

lemma test_smul (c : K) (k : Zond → K) (a b : Sp → B) :
    test (c • k) a b = c • test k a b := by
  simp only [test, Pi.smul_apply, smul_assoc, integralZ_smul]

lemma test_vol (l : Lifts k) (ha : SoftZ a) (hb : SoftZ b) :
    IntegrableZ (fun W => k W • kwig a b W) volumeZ := by
  obtain ⟨p, a, b⟩ := (ha.bands.and hb.bands).exists
  refine integrableZ_volumeZ.mpr ⟨l.smul (a.kwig b).lifts,
    -p, fun W h => (a.kwig b).support W ?_⟩
  exact right_ne_zero_of_smul h

lemma test_cov {e : Zond → Zond} (he : KSympl e)
    (l : Lifts k) (ha : SoftZ a) (hb : SoftZ b) (a' b' : Sp → B)
    (hk : ∀ W, k (e W) = k' W)
    (h : ∀ W, kwig a b (e W) = kwig a' b' W) :
    test k a b = test k' a' b' := by
  refine (he.integralZ_comp (test_vol l ha hb)).symm.trans ?_
  simp_rw [hk, h]
  rfl

lemma price_test {m n : ℝ} (l : Lifts k) (ha : Band p a) (hb : Band p b)
    (pa : Price m (knorm2 a)) (pb : Price n (knorm2 b))
    (pk : ∀ W, Price (-p) W → Price c (k W)) :
    Price (m+n+c - 8*p) (test k a b) := by
  have hg := ha.kwig hb
  refine (price_vol (c := c+(m+n)) (p := -p) (l.smul hg.lifts) ?_
    (fun W h => hg.support W (right_ne_zero_of_smul h))).mono (by rarith)
  intro W
  by_cases h : kwig a b W = 0
  · rw [h, smul_zero]; exact .zero
  exact (pk _ (hg.support W h)).smul (ha.softZ.price_kwig hb.softZ pa pb W)

end

lemma volume_support {f : X → Zond → KC}
    (h : ∀ x ∈ s, ∀ W : Zond, f x W ≠ 0 → Price p W) :
    SupportFamilyZ f s volumeZ.set := by
  obtain ⟨_, hc, g⟩ := exists_compactZ_of_price (A := Zond) p
  exact ⟨_, hc, fun _ _ => trivial, fun _ hx W _ hn => g W (h _ hx W hn)⟩

lemma lifts_vol {f : X → Zond → KC} (l : LiftPacket f s)
    (h : ∀ x ∈ s, ∀ W : Zond, f x W ≠ 0 → Price p W) :
    LiftsOn (fun x => ∫ᶻ W, f x W) s :=
  (l.mono (fun _ h => h.1)).integralZ (volume_support h)

lemma vol_swap {μ : MeasureZ X} [μ.Finite] {f : X → Zond → KC} (l : LiftPacket f μ.set)
    (h : ∀ x ∈ μ.set, ∀ W : Zond, f x W ≠ 0 → Price p W) :
    (∫ᶻ x, ∫ᶻ W, f x W ∂volumeZ ∂μ) = ∫ᶻ W, ∫ᶻ x, f x W ∂μ :=
  integralZ_swap (l.mono fun _ h => h.1)
    ((volume_support h).uncurry_of_compact μ.compact_set)

lemma lifts_wig {a b : X → Sp → B} (ha : ∀ x ∈ s, Band p (a x))
    (hb : ∀ x ∈ s, Band p (b x)) (la : LiftPacket a s) (lb : LiftPacket b s) :
    LiftPacket (fun x => kwig (a x) (b x)) s := by
  rw [LiftPacket, ← Set.prod_univ] at *
  exact liftsOn_kwig la lb (fun _ h => (ha _ h).support) (fun _ h => (hb _ h).support)

lemma lifts_test {a b : X → Sp → B} {k : X → Zond → K}
    (l : LiftPacket k s) (ha : ∀ x ∈ s, Band p (a x))
    (hb : ∀ x ∈ s, Band p (b x)) (la : LiftPacket a s) (lb : LiftPacket b s) :
    LiftsOn (fun x => test (k x) (a x) (b x)) s :=
  lifts_vol (l.smul (lifts_wig ha hb la lb)) fun _ h W hn =>
    ((ha _ h).kwig (hb _ h)).support W (right_ne_zero_of_smul hn)

lemma arc_test {a b : K → Sp → B} {k : K → Zond → K}
    (l : ∀ t ∈ delta, Lifts (k t))
    (ak : ∀ W : Zond, Price (-p) W → Arc (fun t => k t W))
    (ha : ∀ t ∈ delta, Band p (a t)) (hb : ∀ t ∈ delta, Band p (b t))
    (aa : Arc a) (ab : Arc b) :
    Arc (fun t => test (k t) (a t) (b t)) := by
  unfold test
  refine arc_integralZ ?_ fun _ h =>
    test_vol (l _ h) (ha _ h).softZ (hb _ h).softZ
  intro W _
  by_cases h : Price (-p) W
  · exact (ak W h).smul ((arc_kwig aa ab
      (fun _ h => (ha _ h).softZ)
      (fun _ h => (hb _ h).softZ)).apply W)
  refine (Arc.const 0).congr fun t ht => ?_
  rw [not_ne_iff.mp (mt (((ha t ht).kwig (hb t ht)).support W) h), smul_zero]

lemma band_mean {μ : MeasureZ X} [μ.Finite] {a : X → Sp → B}
    (ha : ∀ t ∈ μ.set, Band p (a t)) (la : LiftPacket a μ.set) :
    Band p (fun z => ∫ᶻ t, a t z ∂μ) :=
  phaseBand_integralZ ha (la.mono (fun _ h => h.1)) (.of_compact μ.compact_set _ _)

lemma kwig_mean {μ : MeasureZ X} [μ.Finite] {a : X → Sp → B} {b : Sp → B}
    (ha : ∀ t ∈ μ.set, Band p (a t)) (la : LiftPacket a μ.set) (hb : SoftZ b)
    (W : Zond) :
    kwig (fun z => ∫ᶻ t, a t z ∂μ) b W = ∫ᶻ t, kwig (a t) b W ∂μ := by
  rw [(band_mean ha la).softZ.kwig_eq_kwin hb, kwin, kip2_integralZ
    (hb.reflect.weylShift _).lifts (la.mono (fun _ h => h.1))
    ((supportFamilyZ_of_phaseBand ha).uncurry_of_compact μ.compact_set),
    ← integralZ_smul]
  exact integralZ_congr' fun _ h => ((ha _ h).softZ.kwig_eq_kwin hb W).symm

lemma test_mean {μ : MeasureZ X} [μ.Finite] {a : X → Sp → B} {b : Sp → B}
    (ha : ∀ t ∈ μ.set, Band p (a t)) (la : LiftPacket a μ.set) (hb : Band p b)
    {k : Zond → K} (l : Lifts k) :
    test k (fun z => ∫ᶻ t, a t z ∂μ) b = ∫ᶻ t, test k (a t) b ∂μ := by
  unfold test
  simp_rw [kwig_mean ha la hb.softZ, ← integralZ_smul]
  symm
  refine vol_swap ?_ fun t h W hn =>
    ((ha t h).kwig hb).support W (right_ne_zero_of_smul hn)
  exact LiftsOn.smul (by zmove [l]; zside)
    (lifts_wig ha (fun _ _ => hb) la (by zmove [hb.lifts]; zside))

/-! ## Cutoff convergence -/

lemma low_larger {x y : K} (hx : 0 ≤ x) (l : Low p x) (h : x ≤ y) : Low p y :=
  l.of_abs_le <| (abs_of_nonneg hx).trans_le (h.trans (le_abs_self y))

lemma ev_big (p : ℝ) : ∀ᶠ T : K in atTop, 0 < T ∧ Low p T :=
  (eventually_ge_atTop (mon p)).mono fun _ h =>
    ⟨(mon_pos p).trans_le h, low_larger (mon_pos p).le (by zprice []) h⟩

lemma cofinal : Tendsto (fun n : ℕ => mon (-n)) atTop atTop := by
  refine tendsto_atTop.2 fun x => ?_
  obtain ⟨c, h⟩ := exists_price x
  obtain ⟨n, h'⟩ := exists_nat_gt (-c)
  filter_upwards [eventually_ge_atTop n] with i hi
  zprice +sign [h, h', hi, mon_pos (-(i : ℝ))]

lemma limit {f : K → KC}
    (h : ∀ d, ∀ᶠ T in atTop, ∀ T' ≥ T, Price d (f T - f T')) :
    LimZ atTop f (Plane.atInfinity f) := by
  have hc : PriceCauchy (fun n => f (mon (-n))) := by
    intro d
    obtain ⟨n, g⟩ := eventually_atTop.mp (cofinal.eventually (h d))
    refine ⟨n, fun i hi j hj => ?_⟩
    rcases le_total (mon (-i)) (mon (-j)) with e|e
    · exact g i hi _ e
    exact (g j hj _ e).sub_symm
  obtain ⟨x, hx⟩ := hc.complete
  apply Classical.epsilon_spec
  refine ⟨x, fun d => (h d).mono fun T hT => ?_⟩
  exact (hx.sub_price ((cofinal.eventually (eventually_ge_atTop T)).mono
    fun _ e => (hT _ e).sub_symm)).sub_symm

lemma pay_large {A : Type} [Prices A] [PriceFinite A] (x : A) :
    ∀ᶠ p in atTop, Price (-p) x :=
  let ⟨_, h⟩ := exists_price x
  (eventually_ge_atTop _).mono fun _ e => h.mono (neg_le.mp e)

namespace Settles

variable {k : Crest} (h : Settles B k)
variable {a b : Sp → B}

include h

lemma lim (ha : SoftZ a) (hb : SoftZ b) (L : K) (Z : Zond) :
    LimZ atTop (fun T => test (k T L Z) a b) (drop k L Z a b) := by
  apply limit
  intro d
  suffices Hend : ∀ᶠ _p : ℝ in atTop, ∀ᶠ T in atTop,
      ∀ T' ≥ T, Price d (test (k T L Z) a b - test (k T' L Z) a b) from
    Hend.exists.choose_spec
  filter_upwards [ha.bands, hb.bands, pay_large (knorm2 a), pay_large (knorm2 b),
    pay_large L, pay_large Z, eventually_gt_atTop 0] with p a b pa pb pl pz hp
  obtain ⟨r, g⟩ := h.tail hp d
  exact (ev_big (-r)).mono fun _ e _ ge => g a b pa pb pl pz e.1 ge e.2

lemma approx (hp : 0 < p) (d : ℝ) :
    ∃ r : ℝ, ∀ {a b : Sp → B}, Band p a → Band p b →
      Price (-p) (knorm2 a) → Price (-p) (knorm2 b) →
      ∀ {L Z}, Price (-p) L → Price (-p) Z →
      ∀ {T}, 0 < T → Low (-r) T →
        Price d (test (k T L Z) a b - drop k L Z a b) := by
  obtain ⟨r, g⟩ := h.tail hp d
  refine ⟨r, fun {_ _} ha hb pa pb L Z pl pz T t l => ?_⟩
  apply Price.sub_symm
  exact (h.lim ha.softZ hb.softZ L Z).sub_price
    ((eventually_ge_atTop T).mono fun _ e => (g ha hb pa pb pl pz t e l).sub_symm)

lemma herm (ha : SoftZ a) (hb : SoftZ b) (L : K) (Z : Zond) :
    conj (drop k L Z a b) = drop k L Z b a :=
  ((h.lim ha hb L Z).linear (starLinearEquiv K).toLinearMap).uniq
    ((h.lim hb ha L Z).congr (.of_forall fun _ => (test_conj _ ha hb).symm))

lemma lin (hb : SoftZ b) (L : K) (Z : Zond) :
    CLinOn SoftZ (fun a => drop k L Z a b) where
  zero := by
    refine (h.lim (a := 0) .zero hb L Z).uniq ((LimZ.const _).congr (.of_forall fun T => ?_))
    simp [test]
  combo {a a'} ha ha' c d := by
    have haa : SoftZ (c • a + d • a') := (ha.const_smul c).add (ha'.const_smul d)
    refine (h.lim haa hb L Z).uniq ((((h.lim ha hb L Z).const_smul c).add
      ((h.lim ha' hb L Z).const_smul d)).congr (.of_forall fun T => ?_))
    simp only [test, kwig_add_left, kwig_smul_left, Pi.add_apply, Pi.smul_apply,
      smul_add, smul_comm _ c, smul_comm _ d, integralZ_add, integralZ_csmul]

lemma anti (ha : SoftZ a) (L : K) (Z : Zond) :
    CAntiOn SoftZ (drop k L Z a) where
  zero := by
    rw [← h.herm (a := 0) .zero ha, (h.lin ha L Z).zero, map_zero]
  combo {b b'} hb hb' c d := by
    have hbb : SoftZ (c • b + d • b') := (hb.const_smul c).add (hb'.const_smul d)
    rw [← h.herm hbb ha, (h.lin ha L Z).combo hb hb' c d]
    simp only [smul_eq_mul, map_add, map_mul, h.herm hb ha, h.herm hb' ha]

lemma lifts_fixed {T : K} (t : 0 < T) (L : K) (Z : Zond) : Lifts (k T L Z) := by
  zmove [h.lifts t]; zside

lemma cov {e : Zond → Zond} (he : KSympl e)
    (ha : SoftZ a) (hb : SoftZ b) {a' b' : Sp → B} (ha' : SoftZ a') (hb' : SoftZ b')
    {L : K} {Z Z' : Zond}
    (hk : ∀ T W, k T L Z (e W) = k T L Z' W)
    (g : ∀ W, kwig a b (e W) = kwig a' b' W) :
    drop k L Z a b = drop k L Z' a' b' :=
  ((h.lim ha hb L Z).congr ((eventually_gt_atTop 0).mono fun _ t =>
    test_cov he (h.lifts_fixed t L Z) ha hb a' b' (hk _) g)).uniq (h.lim ha' hb' L Z')

lemma scale (ha : SoftZ a) (hb : SoftZ b) (L : K) (Z : Zond) (s : K)
    (hk : ∀ T : K, 0 < T → ∀ W, k T L (s • Z) W = s^2 * k (T * |s|) L Z W) :
    drop k L (s • Z) a b = (s^2) • drop k L Z a b := by
  have H : LimZ atTop (fun T => s^2 • test (k (T * |s|) L Z) a b)
      (s^2 • drop k L Z a b) := by
    by_cases hs : s = 0
    · rw [hs]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul]
      exact .const _
    exact ((h.lim ha hb L Z).comp (tendsto_id.atTop_mul_const (abs_pos.mpr hs))).const_smul _
  refine (h.lim ha hb L _).uniq (H.congr ((eventually_gt_atTop 0).mono fun T hT => ?_))
  have e : k T L (s • Z) = s^2 • k (T * |s|) L Z := funext (hk T hT)
  simp only [e, test_smul]

lemma lifts_cut {a b : X → Sp → B} {L : X → K} {Z : X → Zond}
    (ha : ∀ x ∈ s, Band p (a x))
    (hb : ∀ x ∈ s, Band p (b x)) (la : LiftPacket a s) (lb : LiftPacket b s)
    (lL : LiftsOn L s) (lZ : LiftsOn Z s) {T} (t : 0 < T) :
    LiftsOn (fun x => test (k T (L x) (Z x)) (a x) (b x)) s := by
  refine lifts_test ?_ ha hb la lb
  zmove [lL, lZ, h.lifts t] <;> zside

end Settles

lemma lifts_bounded {A S D T : Type} [AddCommGroup A] [Module K A]
    [Prices A] [Arcs A] [Cart A]
    [Reps A S] [AddCommGroup S] [Module ℝ S] [RepsCart A S] [Reps D T]
    {f : X → A} (l : LiftsOn f s) {g : X → D} (q : ℝ)
    (h : ∀ p > q, LiftsOn g {x ∈ s | Price (-p) (f x)}) : LiftsOn g s := by
  have : Nonempty {n : ℕ // q < n} := let ⟨n, h⟩ := exists_nat_gt q; ⟨⟨n, h⟩⟩
  apply LiftsOn.glue (fun (n : {n : ℕ // q < n}) x => High (-(n.val:ℝ)) (f x))
    (fun _ => .high l _)
  · intro x _
    obtain ⟨c, hc⟩ := exists_price (f x)
    obtain ⟨n, hn⟩ := exists_nat_gt (max q (-c))
    exact ⟨⟨n, (le_max_left ..).trans_lt hn⟩, hc.high (neg_lt.mp ((le_max_right ..).trans_lt hn))⟩
  exact fun n => (h _ n.property).mono fun _ hw => ⟨hw.1, hw.2.price⟩

lemma lifts_l2 {a : X → Sp → B} (ha : ∀ x ∈ s, Band p (a x)) (la : LiftPacket a s) :
    LiftsOn (fun x => knorm2 (a x)) s :=
  liftsOn_knorm2 (la.mono (fun _ h => h.1)) (fun _ h => (ha _ h).support)

namespace Settles

variable {k : Crest} (h : Settles B k)
include h

lemma lifts_drop {a b : X → Sp → B} {L : X → K} {Z : X → Zond}
    (ha : ∀ x ∈ s, Band p (a x))
    (hb : ∀ x ∈ s, Band p (b x)) (la : LiftPacket a s) (lb : LiftPacket b s)
    (lL : LiftsOn L s) (lZ : LiftsOn Z s) :
    LiftsOn (fun x => drop k (L x) (Z x) (a x) (b x)) s := by
  refine lifts_bounded (((lifts_l2 ha la).pair (lifts_l2 hb lb)).pair (lL.pair lZ))
    (max p 0) fun m hm => ?_
  apply LiftsOn.limit
  intro d
  obtain ⟨e, hpos⟩ := max_lt_iff.mp hm
  obtain ⟨r, H⟩ := h.approx hpos d
  obtain ⟨T, t, l⟩ := (ev_big (-r)).exists
  refine ⟨_, (h.lifts_cut ha hb la lb lL lZ t).mono fun _ h => h.1, ?_⟩
  rintro x ⟨hx, ⟨pa, pb⟩, pl, pz⟩
  exact H ((ha x hx).mono e.le e.le) ((hb x hx).mono e.le e.le) pa pb pl pz t l

lemma arc {a b : K → Sp → B} {L : K → K} {Z : K → Zond}
    (ha : ∀ t ∈ delta, Band p (a t)) (hb : ∀ t ∈ delta, Band p (b t))
    (aa : Arc a) (ab : Arc b)
    (ak : ∀ T, 0 < T → ∀ W : Zond, Price (-p) W → Arc (fun t => k T (L t) (Z t) W)) :
    Arc (fun t => drop k (L t) (Z t) (a t) (b t)) := by
  refine arc_of_limZ ?_ fun t ht =>
    (h.lim (ha t ht).softZ (hb t ht).softZ _ _).comp cofinal
  exact .of_forall fun _ => arc_test (fun _ _ => h.lifts_fixed (mon_pos _) _ _)
    (ak _ (mon_pos _)) ha hb aa ab

lemma mean {μ : MeasureZ X} [μ.Finite] {a : X → Sp → B} {b : Sp → B}
    (ha : ∀ t ∈ μ.set, Band p (a t)) (la : LiftPacket a μ.set) (hb : SoftZ b)
    (L : K) (Z : Zond) :
    drop k L Z (fun z => ∫ᶻ t, a t z ∂μ) b = ∫ᶻ t, drop k L Z (a t) b ∂μ := by
  obtain ⟨c, hc⟩ := μ.compact_set.exists_price_image (lifts_l2 ha la)
  have hp : ∀ᶠ m in atTop,
      0 < m ∧ p ≤ m ∧ -m ≤ c ∧ Band m b ∧ Price (-m) (knorm2 b) ∧
        Price (-m) L ∧ Price (-m) Z :=
    (eventually_gt_atTop _).and <| (eventually_ge_atTop p).and <|
      ((eventually_ge_atTop (-c)).mono fun _ g => neg_le.mp g).and <|
      hb.bands.and <| (pay_large _).and <| (pay_large _).and (pay_large _)
  obtain ⟨m, hm, e, g, bb, pb, pl, pz⟩ := hp.exists
  have ha (t) (ht : t ∈ μ.set) := (ha t ht).mono e e
  have lb : LiftPacket (fun _ => b) μ.set := by zmove [hb.lifts]; zside
  have l := h.lifts_drop ha (fun _ _ => bb) la lb (.const L) (.const Z)
  obtain ⟨r, pr⟩ := exists_price μ.mass
  apply (h.lim (band_mean ha la).softZ hb L Z).uniq
  intro d
  obtain ⟨q, H⟩ := h.approx hm (d-r)
  filter_upwards [ev_big (-q)] with T ⟨t, lt⟩
  rw [test_mean ha la bb (h.lifts_fixed t L Z), ← integralZ_sub]
  have l' := h.lifts_cut ha (fun _ _ => bb) la lb (.const L) (.const Z) t
  exact (price_integralZ_finite pr (l'.sub l) (fun x hx =>
    H (ha x hx) bb ((hc x hx).mono g) pb pl pz t lt)).mono (by rarith)

lemma mean_right {μ : MeasureZ X} [μ.Finite] {a : Sp → B} {b : X → Sp → B}
    (ha : SoftZ a) (hb : ∀ t ∈ μ.set, Band p (b t)) (lb : LiftPacket b μ.set)
    (L : K) (Z : Zond) :
    drop k L Z a (fun z => ∫ᶻ t, b t z ∂μ) = ∫ᶻ t, drop k L Z a (b t) ∂μ := by
  rw [← h.herm (band_mean hb lb).softZ ha, h.mean hb lb ha, conj_integralZ]
  exact integralZ_congr' fun _ e => h.herm (hb _ e).softZ ha _ _

end Settles

end

/-! ## The two-channel map -/

abbrev Drum := KC × KC

variable {Z Z' : Zond} {p d : ℝ}

/-- Off-torus moments. -/
def channels (Z W : Zond) : Drum :=
  (twX Z W, twY Z W)

/-- Symplectic transpose (in the second twistor). -/
def kick (Z : Zond) (b : Drum) : Zond :=
  (1/2 : K) • (twC b.1 Z + twC b.2 (twFlip Z))

lemma ps_kick (Z W : Zond) (b : Drum) :
    psPair (kick Z b) W = pairZ b (channels Z W) := by
  rw [kick, psPair_smul_left, psPair_add_left, psPair_twX, psPair_twX,
    twX_twC_left, twX_twC_left, ← twY_eq, ← kip_kc, ← kip_kc, kip_re, kip_re]
  simp only [pairZ_prod, channels]
  ring

lemma isotropic (h : twHorizontal Z) (b c : Drum) :
    psPair (kick Z b) (kick Z c) = 0 := by
  obtain ⟨x, y⟩ := twXY_isotropic h (fun W => ps_kick Z W c)
  rw [ps_kick, channels, x, y]
  exact pairZ_zero_right _

lemma channels_free : FreeBil channels where
  add_left _ _ _ := Prod.ext (free_twX.add_left ..) (free_twY.add_left ..)
  add_right _ _ _ := Prod.ext (free_twX.add_right ..) (free_twY.add_right ..)
  smul_left _ _ _ := Prod.ext (free_twX.smul_left ..) (free_twY.smul_left ..)
  smul_right _ _ _ := Prod.ext (free_twX.smul_right ..) (free_twY.smul_right ..)
  price h g := ⟨free_twX.price h g, free_twY.price h g⟩

lemma kick_free : FreeBil kick where
  add_left _ _ _ := by
    simp only [kick, free_twFlip.add, free_twC.add_right]
    rw [add_add_add_comm, smul_add]
  add_right _ _ _ := by
    simp only [kick, Prod.fst_add, Prod.snd_add, free_twC.add_left]
    rw [add_add_add_comm, smul_add]
  smul_left _ _ _ := by
    simp only [kick, free_twFlip.smul, free_twC.smul_right]
    rw [← smul_add, smul_comm]
  smul_right _ _ _ := by
    simp only [kick, Prod.smul_fst, Prod.smul_snd, free_twC.smul_left]
    rw [← smul_add, smul_comm]
  price h g := by
    have := (free_twC.price g.fst h).add (free_twC.price g.snd (free_twFlip.price h))
    rw [kick]
    zprice [this]

lemma price_ps (h : Price p Z) (g : Price d Z') :
    Price (p+d) (psPair Z Z') :=
  (h.fst.pairZ g.snd).sub (h.snd.pairZ g.fst)

/-! ## Rank vs Fourier support

The packet charts are extremely thin. To know the Fourier support along
one channel we need the projection's rank *in broad directions*. A simple
duality argument then gives the support identically after zooming.

`Window` expresses the Fourier support condition on the unprojected
phase space. Use `M = twLoc` when the flipped branch has already been
removed; otherwise there's the isotropic window with `M = id`.
-/

variable {M : Zond → Zond} {r : ℝ} {b : Drum}

/-- Window for a frequency (represented as a symplectic kick).
If M maps unit-scaled twistors to physical twistors, this means the
dual frequency is bounded by the inverse window scale. -/
def Window (M : Zond → Zond) (r : ℝ) (v : Zond) : Prop :=
  ∀ ⦃p : ℝ⦄ ⦃W⦄, Price p W → Price (p-r) (psPair v (M W))

/-- Rank cost d for both axes separately. -/
structure Axes (M : Zond → Zond) (d : ℝ) (Z : Zond) : Prop where
  free : FreeLin M
  x : Fills d (twX Z ∘ M)
  y : Fills d (twY Z ∘ M)

/-- Window plus full joint rank implies decay in all directions. -/
lemma Window.joint (w : Window M r (kick Z b))
    (f : Fills d (channels Z ∘ M)) : Price (-(r+d)) b := by
  apply Cart.price_iff.mpr
  intro i
  obtain ⟨W, g, e⟩ := f.cover _ (Cart.price_unit i)
  rw [← pairZ_unit_right, ← e, Function.comp_apply, ← ps_kick]
  exact (w g).mono (by rarith)

/-- Axis rank instead of joint rank: still implies decay near the axes.
Crucial since our radial operator samples the axes up to second derivatives. -/
lemma Window.axes (w : Window M r (kick Z b)) (f : Axes M d Z)
    (hp : 0 ≤ p) (hr : 0 ≤ r) (hd : 0 ≤ d) (hZ : Price (-p) Z)
    (h : Price p b.1 ∨ Price p b.2) : Price (-(r+d)) b := by
  have h' {W : Zond} (g : Price (-d) W) :
      Price (-(r+d)) (pairZ b.1 (twX Z (M W)) + pairZ b.2 (twY Z (M W))) := by
    have := w g
    rw [ps_kick, channels, pairZ_prod] at this
    exact this.mono (by rarith)
  have e : -(r+d) ≤ p + (-p + -d) := by rarith [hr]
  have e' : -(r+d) ≤ p := by rarith [hr, hp, hd]
  rcases h with h | h
  · refine ⟨h.mono e', Cart.price_iff.mpr fun i => ?_⟩
    obtain ⟨W, g, hW⟩ := f.y.cover _ (Cart.price_unit i)
    rw [← pairZ_unit_right, ← hW, Function.comp_apply]
    simpa only [add_sub_cancel_left] using (h' g).sub
      ((h.pairZ (free_twX.price hZ (f.free.price g))).mono e)
  · refine ⟨Cart.price_iff.mpr (fun i => ?_), h.mono e'⟩
    obtain ⟨W, g, hW⟩ := f.x.cover _ (Cart.price_unit i)
    rw [← pairZ_unit_right, ← hW, Function.comp_apply]
    simpa only [add_sub_cancel_right] using (h' g).sub
      ((h.pairZ (free_twY.price hZ (f.free.price g))).mono e)

/-! ## Rank computations -/

variable {q u : K}

lemma loc_free (q : K) (hu : Price 0 u) : FreeLin (twLoc q u) := by
  have h : FreeLin (fun W : Zond => (W.1, u • W.2)) := {
    add _ _ := Prod.ext rfl (smul_add ..)
    smul _ _ := Prod.ext rfl (smul_comm ..)
    price h := ⟨h.fst, by simpa using hu.smul h.snd⟩ }
  exact (kOrth_twMove q).free.comp h

lemma broad_free (q : K) : FreeLin (twBroad q) := by
  have h : FreeLin (fun w : Sp => (w, (0 : Sp))) := {
    add _ _ := Prod.ext rfl (add_zero _).symm
    smul _ _ := Prod.ext rfl (smul_zero _).symm
    price h := ⟨h,.zero⟩ }
  exact (kOrth_twMove q).free.comp h

lemma loc_pos (q u : K) (w : Sp) : twLoc q u (w, 0) = twBroad q w := by
  simp only [twLoc, smul_zero, twBroad]

lemma loc_near {e : ℝ} (q : K) (pu : Price e u) (h : Price p Z) :
    Price (e+p) (twLoc q u Z - twBroad q Z.1) := by
  rw [twLoc, twBroad, ← (kOrth_twMove q).free.sub]
  apply (kOrth_twMove q).free.price
  exact ⟨by simp, by simpa using pu.smul h.snd⟩

section
variable [PlaneSpinTheory]

lemma rank_ip {z : Sp} (h : Low d z) : Fills d (spIP z) := by
  rw [show spIP z = spdet (antip z) by
    funext w; rw [spdet_eq, antip_antip, free_spIP.neg_left, neg_neg]]
  exact fills_spdet (kOrth_antip.low_iff.mpr h)

lemma rank_twX (hz : Low d Z) : Fills d (twX Z) := by
  have lin := (free_twX.toBilin Z).isLinear
  rcases show Low d Z.1 ∨ Low d Z.2 by zprice [hz] with h|h
  · refine Fills.of_comp (q := d) (fun w => (0, w)) (fun _ h => ⟨.zero, h⟩) lin ?_
    have e : twX Z ∘ (fun w => (0, w)) = fun w => spIP Z.1 w / 2 := by
      funext w; rw [Function.comp_apply, twX_eq, free_spIP.zero_right, sub_zero]
    rw [e]; exact (rank_ip h).div_two
  · refine Fills.of_comp (q := d) (fun w => (-w, 0)) (fun _ h => ⟨h.neg,.zero⟩) lin ?_
    have e : twX Z ∘ (fun w => (-w, 0)) = fun w => spIP Z.2 w / 2 := by
      funext w
      rw [Function.comp_apply, twX_eq, free_spIP.zero_right, free_spIP.neg_right,
        sub_neg_eq_add, zero_add]
    rw [e]; exact (rank_ip h).div_two

lemma axes_id (h : Low d Z) : Axes id d Z where
  free := ⟨fun _ _ => rfl, fun _ _ => rfl, id⟩
  x := rank_twX h
  y := by
    rw [show twY Z = _ from funext (twY_eq Z)]
    exact rank_twX (kOrth_twFlip.low_iff.mpr h)

variable [SpinTheory]

lemma rank_loc_X (hu : Price 0 u) (h : Low d (twUnmove q Z).2) :
    Fills d (twX Z ∘ twLoc q u) := by
  have lin := ((free_twX.toBilin Z).comp (loc_free q hu).toLinearMap).isLinear
  refine Fills.of_comp (q := d) (fun w => (-w, 0)) (fun _ h => ⟨h.neg,.zero⟩) lin ?_
  have e : (twX Z ∘ twLoc q u) ∘ (fun w => (-w, 0)) =
      fun w => spIP (twUnmove q Z).2 w / 2 := by
    funext w
    rw [Function.comp_apply, Function.comp_apply, loc_pos, twBroad]
    nth_rw 1 [← twMove_twUnmove q Z]
    rw [twX_twMove, twX_eq, free_spIP.zero_right, free_spIP.neg_right, sub_neg_eq_add, zero_add]
  rw [e]; exact (rank_ip h).div_two

lemma axes_loc (hu : Price 0 u)
    (hz : Low d (twUnmove q Z).1) (hζ : Low d (twUnmove q Z).2) :
    Axes (twLoc q u) d Z where
  free := loc_free q hu
  x := rank_loc_X hu hζ
  y := by
    rw [show twY Z = _ from funext (twY_eq Z)]
    refine rank_loc_X hu ?_
    rw [twUnmove_twFlip]
    exact kOrth_spK.low_iff.mpr (kOrth_flip.low_iff.mpr hz)

end

section

variable [PlaneSpinTheory] {q' : K} {z : Sp}

lemma joint_broad (hac : Across p q q') (hz : Low p z)
    (h : High (2*p) (Z - twBroad q z)) :
    Fills (2*p) (channels Z ∘ twBroad q') := by
  have f : Fills (2*p) (channels (twBroad q z) ∘ twBroad q') := fills_broad hac hz
  refine f.perturb (((channels_free.toBilin Z).comp (broad_free q').toLinearMap).isLinear)
    (fun w g => ?_)
  rw [Function.comp_apply, Function.comp_apply, ← channels_free.sub_left]
  obtain ⟨s, e, g'⟩ := h
  exact (channels_free.price g' ((broad_free q').price g)).high (by rarith [e])

lemma joint_loc (hac : Across p q q') (hz : Low p z)
    (h : High (2*p) (Z - twBroad q z)) (hu : Price 0 u) :
    Fills (2*p) (channels Z ∘ twLoc q' u) := by
  refine Fills.of_comp (q := 2*p) (fun w => (w, 0)) (fun _ g => ⟨g,.zero⟩)
    (((channels_free.toBilin Z).comp (loc_free q' hu).toLinearMap).isLinear) ?_
  simpa only [Function.comp_def, loc_pos] using joint_broad hac hz h

lemma joint (hp : 0 ≤ p) (hz : Low p z) (h : High (2*p) (Z - twBroad q z)) :
    Fills (2*p) (channels Z) := by
  have hac : Across p q (q-K.pi/2) := by
    rw [Across, sub_sub_cancel, K.sin_pi_div_two]
    zprice [hp]
  exact Fills.of_comp _ (fun _ g => (broad_free _).price g) (channels_free.toBilin Z).isLinear
    (joint_broad hac hz h)

end

/-! ## Flat potential

The two logarithmic terms reach exact stationarity once the projection on
each channel fills its plane and the cutoff clears its frequency window.
Multiplication by the determinant squared preserves band, and gives
uniform decay when we lose both rank bounds.
-/

lemma abs_scale (t : K) (x : KC) : (t • x).abs = |t| * x.abs := by
  rw [KC.smul_def, KC.abs_mul, KC.abs_ofK]

/-- Scaled determinant coordinate. -/
def detCh (z w : Sp) : KC := spdet z w / 2

lemma det_free : FreeBil detCh := by
  refine free_spdet.post (g := fun x => x / 2) ?_
  exact ⟨fun _ _ => add_div .., fun _ _ => smul_div_assoc .., fun h => by zprice [h]⟩

lemma det_sq (z w : Sp) : detSq (z, w) = (detCh z w).normSq := by
  rw [detSq, ← KC.sq_abs, ← KC.sq_abs, detCh, KC.abs_div, div_pow]
  rw [show KC.abs 2 = 2 by rw [← KC.ofK_ofNat, KC.abs_ofK]; norm_num]
  norm_num

lemma weight (T L : K) (Z W : Zond) :
    afOptWeight T L Z W =
      (detCh Z.1 W.1).normSq / 2 *
        (Plane.logCut T (detCh Z.1 W.1).abs + L - Plane.logCut T (twX Z W).abs - 1) := by
  rw [afOptWeight, det_sq]; rfl

variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
variable [LinChangeTheory] [KIPTheory] [PhaseTheory]
variable [PlaneTheory] [PlaneSpinTheory]

lemma af_lifts {T : K} (t : 0 < T) :
    Lifts (fun a : K × Zond × Zond => afOptWeight T a.1 a.2.1 a.2.2) := by
  zmove [weight, Plane.liftsOn_logCut, det_free.lifts, free_twX.lifts] <;> exact fun _ _ => t

section

open Plane

variable {T T' : K} {x y : Rad}

lemma det_mod (Z : Zond) {g : Zond → KC} (h : Band p g) :
    Band p (fun W => ((detCh Z.1 W.1).normSq / 2) • g W) := by
  apply h.smul_of_right
  · zmove [det_free.lifts]
  zmove [det_free.arc]

lemma af_stable (hx : Band p x) (hy : Band p y)
    (hz : Low d Z.1)
    (t : 0 < T) (t' : 0 < T') (ht : ¬ Price (-p-d) T) (ht' : ¬ Price (-p-d) T') (L : K) :
    afOptCut T L x y Z = afOptCut T' L x y Z := by
  have rank : Fills d (fun W : Zond => detCh Z.1 W.1) := by
    refine Fills.of_comp (q := d) (fun w => (w, 0)) (fun _ g => ⟨g,.zero⟩)
      (((det_free.toBilin Z.1).comp (LinearMap.fst ..)).isLinear) ?_
    exact (fills_spdet hz).div_two
  have g := det_mod Z (hx.kwig hy)
  have rd := logCut_stable g rank t t' ht ht'
  have rx := logCut_stable g (rank_twX (Z := Z) (by zprice [hz])) t t' ht ht'
  simp only [afOptCut, weight]
  simp_rw [mul_comm ((detCh _ _).normSq / 2), mul_smul, sub_smul, add_smul,
    integralZ_sub, integralZ_add]
  rw [rd, rx]

lemma af_small (hp : 0 < p) (hx : Band p x) (hy : Band p y) {a b : ℝ}
    (px : Price a (knorm2 x)) (py : Price b (knorm2 y))
    {L : K} (l : Price (-p) L) (hz : Price d Z.1) (t : 0 < T) :
    Price (a+b+(2*d-3*p) - 8*p) (afOptCut T L x y Z) := by
  refine price_test (k := afOptWeight T L Z) ?_ hx hy px py ?_
  · zmove [af_lifts t]; zside
  intro W hw
  rw [weight]
  zprice [det_free.price hz hw.fst, l, hp, price_logCut t (detCh Z.1 W.1).abs,
    price_logCut t (twX Z W).abs]

end

lemma af_settles : Settles Hel afOptWeight where
  lifts := af_lifts
  tail {p} hp d := by
    let e := (d + 13*p)/2
    refine ⟨2*p+e, fun {_ _} hx hy px py L Z l _ T T' t ge lt => ?_⟩
    change Price d (afOptCut T L _ _ Z - afOptCut T' L _ _ Z)
    by_cases h : Low e Z.1
    · have lt' := low_larger t.le lt ge
      have g := af_stable hx hy h t (t.trans_le ge)
        (by zprice [hp, lt]) (by zprice [hp, lt']) L
      rw [g, sub_self]; exact .zero
    · have hz : Price e Z.1 := by zprice [h]
      have f {T} (t : 0 < T) := af_small hp hx hy px py l hz t
      exact ((f t).sub (f (t.trans_le ge))).mono (by dsimp [e]; rarith)

open Filter

lemma af_lim {x y : Rad} (hx : SoftZ x) (hy : SoftZ y) (L : K) (Z : Zond) :
    LimZ atTop (fun T => afOptCut T L x y Z) (afOpt L x y Z) :=
  af_settles.lim hx hy L Z

lemma afOpt_eq_cut {p : ℝ} (hp : 0 < p) {x y : Rad}
    (hx : Band p x) (hy : Band p y) {Z : Zond} (_pZ : Price (-p) Z) (hZ : Low p Z.1)
    {T : K} (tpos : 0 < T) (hT : Low (-(20*p)) T) (L : K) :
    afOpt L x y Z = afOptCut T L x y Z := by
  apply (af_lim hx.softZ hy.softZ L Z).uniq
  refine (LimZ.const _).congr ((ev_big (-(20*p))).mono fun _ g => ?_)
  exact af_stable hx hy hZ tpos g.1 (by zprice [hp, hT]) (by zprice [hp, g.2]) L

lemma price_afOpt {p α β : ℝ} {x y : Rad}
    (hp : 0 < p) (hx : Band p x) (hy : Band p y) (px : Price α x) (py : Price β y)
    {L : K} (hL : Price 0 L) {Z : Zond} (pZ : Price (-p) Z) :
    Price (α+β - 10^4*p) (afOpt L x y Z) := by
  apply (af_lim hx.softZ hy.softZ L Z).price
  filter_upwards [eventually_gt_atTop 0] with T t
  exact (af_small hp hx hy (pay_l2 hx px) (pay_l2 hy py) (hL.mono (by rarith [hp]))
    pZ.fst t).mono (by rarith [hp])

lemma lifts_afOpt {X R : Type} [Reps X R] {s : Set X} {x y : X → Rad}
    {p : ℝ} (hx : ∀ t ∈ s, Band p (x t)) (hy : ∀ t ∈ s, Band p (y t))
    (lx : LiftPacket x s) (ly : LiftPacket y s)
    {L : X → K} {Z : X → Zond} (lL : LiftsOn L s) (lZ : LiftsOn Z s) :
    LiftsOn (fun t => afOpt (L t) (x t) (y t) (Z t)) s :=
  af_settles.lifts_drop hx hy lx ly lL lZ

lemma afOpt_lin {y : Rad} (hy : SoftZ y) (L : K) (Z : Zond) :
    CLinOn SoftZ (fun x => afOpt L x y Z) :=
  af_settles.lin hy L Z

lemma afOpt_anti {x : Rad} (hx : SoftZ x) (L : K) (Z : Zond) :
    CAntiOn SoftZ (fun y => afOpt L x y Z) :=
  af_settles.anti hx L Z

lemma afOpt_conj {x y : Rad} (hx : SoftZ x) (hy : SoftZ y) (L : K) (Z : Zond) :
    conj (afOpt L x y Z) = afOpt L y x Z :=
  af_settles.herm hx hy L Z

lemma arc_afOpt {x y : K → Rad} {p : ℝ}
    (hx : ∀ t ∈ delta, Band p (x t)) (hy : ∀ t ∈ delta, Band p (y t))
    (ax : Arc x) (ay : Arc y) {L : K → K} (aL : Arc L) (Z : Zond) :
    Arc (fun t => afOpt (L t) (x t) (y t) Z) := by
  refine af_settles.arc (L := L) (Z := fun _ => Z) hx hy ax ay fun T _ W _ => ?_
  zmove [weight, aL]

lemma arc_afOpt_probe {x y : K → Rad} {p : ℝ} (hp : 0 < p)
    (hx : ∀ t ∈ delta, Band p (x t)) (hy : ∀ t ∈ delta, Band p (y t))
    (ax : Arc x) (ay : Arc y) {L : K → K} (aL : Arc L)
    {Z : K → Zond} (aZ : Arc Z) (pZ : Price (-p) (Z 0)) (hZ : Low p (Z 0).1)
    (iZ : ∀ t ∈ delta, High (100*p) (Z t - Z 0)) :
    Arc (fun t => afOpt (L t) (x t) (y t) (Z t)) := by
  let T := mon (-(20*p))
  have c : Arc (fun t => afOptCut T (L t) (x t) (y t) (Z t)) := by
    refine arc_test (k := fun t => afOptWeight T (L t) (Z t))
      (fun _ _ => af_settles.lifts_fixed (mon_pos _) _ _) (fun W hw => ?_) hx hy ax ay
    have e : Price (-(20*p)) T := (ExactPrice.mon _).price
    have dx (t) (h : t ∈ delta) :
        Price (20*p) (twX (Z t) W - twX (Z 0) W) := by
      rw [← free_twX.sub_left]
      exact (free_twX.price (iZ t h).price hw).mono (by rarith [hp])
    have dd (t) (h : t ∈ delta) :
        Price (20*p) (detCh (Z t).1 W.1 - detCh (Z 0).1 W.1) := by
      rw [← det_free.sub_left]
      exact (det_free.price (iZ t h).price.fst hw.fst).mono (by rarith [hp])
    have a := det_free.arc aZ.fst (.const W.1)
    zmove [weight, a, Plane.arc_logCut a dd e, aL,
      Plane.arc_logCut (free_twX.arc aZ (.const W)) dx e]
  refine c.congr fun t h => (afOpt_eq_cut hp (hx t h) (hy t h) ?_ ?_
    (mon_pos _) (ExactPrice.mon _).low (L t)).symm
  · zprice [pZ, iZ t h, hp]
  have e : High (100*p) ((Z t).1 - (Z 0).1) := (iZ t h).fst
  zprice [hZ, e, hp]

lemma afOpt_hom {x y : Rad} (hx : SoftZ x) (hy : SoftZ y) (L t : K) (Z : Zond) :
    afOpt L x y (t • Z) = (t^2) • afOpt L x y Z := by
  refine af_settles.scale hx hy L Z t (fun T h W => ?_)
  rw [weight, weight, Prod.smul_fst, det_free.smul_left, free_twX.smul_left,
    ← KC.sq_abs, abs_scale, abs_scale]
  by_cases ht : t = 0
  · simp [ht]
  rw [Plane.logCut_mul h (abs_pos.mpr ht), Plane.logCut_mul h (abs_pos.mpr ht),
    mul_comm |t| T, mul_pow, sq_abs, KC.sq_abs]
  ring

lemma weight_congr {Z Z' W W' : Zond}
    (a : (twX Z W).abs = (twX Z' W').abs)
    (b : (spdet Z.1 W.1).abs = (spdet Z'.1 W'.1).abs)
    (T L : K) : afOptWeight T L Z W = afOptWeight T L Z' W' := by
  simp_rw [weight, a, ← KC.sq_abs, detCh, KC.abs_div, b]

lemma afOpt_twPhase {x y : Rad} (hx : SoftZ x) (hy : SoftZ y) (L t : K) (Z : Zond) :
    afOpt L x y (twPhase t Z) = afOpt L x y Z := by
  refine af_settles.cov KSympl.id hx hy hx hy (fun T W => weight_congr ?_ ?_ T L)
    (fun _ => rfl)
  · simp only [twPhase_eq, twX_twC_left, KC.abs_mul, KC.abs_conj, KC.abs_phase, one_mul]
  · change (spdet (spC (KC.phase t) Z.1) W.1).abs = _
    rw [spdet_spC_left, KC.abs_mul, KC.abs_phase, one_mul]

section
variable {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
  [Module KC B] [IsScalarTower K KC B] [UnitaryCart B]
variable {x y : Sp → B} {m : Sp → Sp}

lemma soft_comp (h : KOrth m) (hx : SoftZ x) : SoftZ (x ∘ m) :=
  hx.precomp h.free.toLinearMap h.bijective.1

lemma kwig_orth (h : KOrth m) (hx : SoftZ x) (hy : SoftZ y) (W : Zond) :
    kwig (x ∘ m) (y ∘ m) W = kwig x y (m W.1, m W.2) := by
  refine (hx.kwig_comp_linearEquiv hy h.equiv W).trans ?_
  rw [kAbsDet_of_orth (e := h.equiv) h, KOrth.kAdj_eq (e := h.equiv) h, inv_one, one_smul]
  rfl

end

lemma afOpt_rspin {x y : Rad} (hx : SoftZ x) (hy : SoftZ y) (L : K)
    (r : KS3) (Z : Zond) :
    afOpt L (rspin r x) (rspin r y) (twSpin r Z) = afOpt L x y Z := by
  have o := kOrth_spin r⁻¹
  refine af_settles.cov (kSympl_twSpin r) (soft_comp o hx) (soft_comp o hy) hx hy
    (fun T W => weight_congr ?_ ?_ T L) (fun W => ?_)
  · rw [twX_twSpin]
  · exact congrArg KC.abs (spdet_spin r Z.1 W.1)
  · refine (kwig_orth o hx hy _).trans ?_
    simp [twSpin, ← spin_mul]

/-- Spatial reflection (as passive change). -/
def mirror (W : Zond) : Zond := (antip W.1, antip W.2)

lemma mirror_sympl : KSympl mirror :=
  fun Z W => congrArg₂ (· - ·) (kOrth_antip Z.1 W.2) (kOrth_antip Z.2 W.1)

lemma mirror_mirror (W : Zond) : mirror (mirror W) = -W :=
  Prod.ext (antip_antip _) (antip_antip _)

lemma spIP_both (z w : Sp) :
    spIP (antip z) (antip w) = conj (spIP z w) := by rw [spIP_antip, conj_spIP]

lemma weight_mirror (T L : K) (Z W : Zond) :
    afOptWeight T L (mirror Z) (mirror W) = afOptWeight T L Z W := by
  apply weight_congr
  · simp only [twX_eq, mirror, spIP_both, ← map_sub, KC.abs_div, KC.abs_conj]
  · simp only [mirror]
    rw [spdet_eq, spdet_eq, spIP_both, ← map_neg, KC.abs_conj]

lemma kwig_mirror {x y : Rad} (hx : SoftZ x) (hy : SoftZ y) (W : Zond) :
    kwig x y (mirror W) = kwig (rflip x) (rflip y) W := by
  symm
  refine Eq.trans ?_ (kwig_orth kOrth_antip hx hy W)
  apply congrFun _ W
  rw [kwig_pi, kwig_pi (x ∘ antip)]
  exact Equiv.sum_comp Fin.revPerm (fun i => kwig (fun z => x (antip z) i) (fun z => y (antip z) i))

lemma soft_rflip {x : Rad} (hx : SoftZ x) : SoftZ (rflip x) :=
  SoftZ.pi (fun i => (soft_comp kOrth_antip hx).apply i.rev)

lemma afOpt_rflip {x y : Rad} (hx : SoftZ x) (hy : SoftZ y) (L : K) (Z : Zond) :
    afOpt L (rflip x) (rflip y) (antip Z.1, antip Z.2) = afOpt L x y Z := by
  have e : afOpt L x y (mirror (mirror Z)) = afOpt L x y Z := by
    simpa [mirror_mirror] using afOpt_hom hx hy L (-1) Z
  refine Eq.trans ?_ e
  exact (af_settles.cov mirror_sympl hx hy (soft_rflip hx) (soft_rflip hy)
    (fun T W => weight_mirror T L (mirror Z) W) (kwig_mirror hx hy)).symm

lemma test_energy {x y : Rad} (hx : SoftZ x) (hy : SoftZ y) :
    test (fun W => erg W.1) x y = kip2 y (mADens 1 x) := by
  have l : Lifts (fun W : Zond => erg W.1) := by zmove [erg_eq, @LiftsOn.pairZ]
  rw [test, volumeZ_prod (test_vol l hx hy)]
  apply integralZ_congr'
  intro z _
  dsimp only
  rw [integralZ_smul, hx.marginal_kwig hy, mADens, Pi.one_apply, one_smul, kip_real_right]

lemma det_sum (z w : Sp) : detSq (z, w) + detSq (z, antip w) = 4 * erg z * erg w := by
  have e : spdet z (antip w) = -spIP w z := by rw [spdet_eq, spIP_antip]
  simp only [detSq, e, KC.normSq_neg, normSq_spdet, normSq_spIP]
  rw [dotProduct_comm (dir w).1]
  ring

lemma test_det {x y : Rad} (hx : SoftZ x) (hy : SoftZ y)
    (ex : rflip x = x) (ey : rflip y = y) (z : Sp) :
    test (fun W => detSq (z, W.1) / 2) x y = erg z • kip2 y (mADens 1 x) := by
  let k (W : Zond) := detSq (z, W.1) / 4
  have l : Lifts k := by
    unfold k
    zmove [det_sq, det_free.lifts]
  have cov : test k x y = test (k ∘ mirror) x y :=
    test_cov mirror_sympl l hx hy x y (fun _ => rfl)
      (fun W => by rw [kwig_mirror hx hy, ex, ey])
  calc
    _ = test k x y + test k x y := by
      unfold test k
      rw [← integralZ_add]
      apply integralZ_congr'
      intro W _
      rw [← add_smul]
      congr 1; ring
    _ = test k x y + test (k ∘ mirror) x y := by rw [← cov]
    _ = _ := by
      rw [← test_energy hx hy]
      unfold test k
      rw [← integralZ_add, ← integralZ_smul]
      apply integralZ_congr'
      intro W _
      simp only [mirror, Function.comp_apply, ← add_smul, ← add_div, det_sum, ← mul_smul]
      congr 1; ring

lemma afOpt_addL_even {x y : Rad} (hx : SoftZ x) (hy : SoftZ y)
    (ex : rflip x = x) (ey : rflip y = y) (L L' : K) (Z : Zond) :
    afOpt (L+L') x y Z =
      afOpt L x y Z + (L' * erg Z.1) • kip2 y (mADens 1 x) := by
  rw [mul_smul, ← test_det hx hy ex ey]
  refine (af_lim hx hy _ _).uniq (((af_lim hx hy _ _).add
    (.const _)).congr (.of_forall fun T => ?_))
  simp only [afOptCut, test]
  rw [← integralZ_smul, ← integralZ_add]
  apply integralZ_congr'
  intro W _
  rw [← mul_smul, ← add_smul]
  congr 1
  unfold afOptWeight
  ring

/-! ## Two cutoff reductions for optics

Here we can already prove stationarity near a broad plane. Later we
prove global convergence (even near singular configurations), with
uniform tail estimates.

Also here: in the diagonal packet chart with the probe in that chart,
the cut expectation is approximated by the flat one to second order.
This will be used after we bound the flipped-branch remainder.
-/

open Plane

lemma lifts_symbol : Lifts (fun a : K × Zond × Zond => symbolCut a.1 a.2.1 a.2.2) := by
  unfold symbolCut
  zmove [lifts_fCut, free_twX.lifts, free_twY.lifts]; zside

lemma lifts_symbol_right (T : K) (Z : Zond) : Lifts (symbolCut T Z) := by
  zmove [lifts_symbol]; zside

lemma price_symbol {a b : ℝ} {W : Zond} (g : Price a Z) (h : Price b W)
    {T} (t : 0 < T) : Price (2*(a+b)) (symbolCut T Z W) := by
  unfold symbolCut
  have x := free_twX.price g h
  have y := free_twY.price g h
  zprice [price_fCut t x.norm y.norm]

lemma price_opticCut {a b : WallOsc} {m n : ℝ}
    (ha : Band p a) (hb : Band p b) (pa : Price m (knorm2 a)) (pb : Price n (knorm2 b))
    (g : Price d Z) {T} (t : 0 < T) :
    Price (m+n+2*(d + -p) - 8*p) (opticCut T a b Z) :=
  price_test (lifts_symbol_right T Z) ha hb pa pb (fun _ h => price_symbol g h t)

lemma fCut_scale (T : K) {c : K} (hc : 0 ≤ c) (r s : K) :
    fCut T (c*r) (c*s) = c^2 * fCut (T*c) r s := by
  rcases hc.eq_or_lt with e|e
  · subst c
    have h : fWave 0 0 = fun _ => 0 := by funext; simp [fWave, J_zero]
    simp [fCut, h]
  rw [fCut_mul T e, mul_comm T]

lemma symbol_scale (T s : K) (Z W : Zond) :
    symbolCut T (s • Z) W = s^2 * symbolCut (T*|s|) Z W := by
  simp only [symbolCut, free_twX.smul_left, free_twY.smul_left, abs_scale]
  rw [fCut_scale T (abs_nonneg _), sq_abs, mul_div_assoc]

lemma symbol_scale_right (T s : K) (Z W : Zond) :
    symbolCut T Z (s • W) = s^2 * symbolCut (T*|s|) Z W := by
  rw [← symbol_scale]
  simp only [symbolCut, free_twX.smul_left, free_twY.smul_left,
    free_twX.smul_right, free_twY.smul_right]

lemma stable {g : Zond → KC} (hg : Band p g)
    (h : Fills d (channels Z ∘ M))
    {T T' : K} (t : 0 < T) (t' : 0 < T')
    (ht : ¬ Price (-p-d) T) (ht' : ¬ Price (-p-d) T') :
    (∫ᶻ W, symbolCut T Z (M W) • g W) = (∫ᶻ W, symbolCut T' Z (M W) • g W) := by
  simp only [symbolCut, div_eq_inv_mul, mul_smul, integralZ_smul]
  rw [fCut_stable hg h t t' ht ht']

lemma optic_eq_cut {a b : WallOsc} (ha : Band p a) (hb : Band p b)
    (h : Fills d (channels Z))
    {T} (t : 0 < T) (ht : ¬ Price (-p-d) T) :
    optic a b Z = opticCut T a b Z := by
  have l : LimZ atTop (fun T => opticCut T a b Z) (opticCut T a b Z) := by
    refine (LimZ.const _).congr ((ev_big (-p-d-1)).mono fun _ g => ?_)
    exact stable (M := id) (ha.kwig hb) h t g.1 ht (by zprice [g.2])
  exact (Classical.epsilon_spec ⟨_, l⟩).uniq l

lemma arc_near (hp : 0 < p) {f : ℝ}
    {a b : K → WallOsc} (ha : ∀ t ∈ delta, Band f (a t))
    (hb : ∀ t ∈ delta, Band f (b t)) (aa : Arc a) (ab : Arc b)
    {Z : K → Zond} (az : Arc Z) {z : Sp} (hz : Low p z)
    (h : ∀ t ∈ delta, High (2*p) (Z t - twBroad q z))
    (e : ∀ t ∈ delta, Price (2*f + 3*p) (Z t - Z 0)) :
    Arc (fun t => optic (a t) (b t) (Z t)) := by
  let T := mon (-(f + 3*p))
  have pt : ExactPrice (-(f+3*p)) T := ExactPrice.mon _
  have g : Arc (fun t => opticCut T (a t) (b t) (Z t)) := by
    refine arc_test (fun _ _ => lifts_symbol_right _ _) (fun W w => ?_) ha hb aa ab
    have s := arc_fCut (p := f+3*p) (free_twX.arc az (.const W)) (free_twY.arc az (.const W))
    have h' := s (fun t ht => by
        rw [← free_twX.sub_left]; exact (free_twX.price (e t ht) w).mono (by rarith))
      (fun t ht => by
        rw [← free_twY.sub_left]; exact (free_twY.price (e t ht) w).mono (by rarith))
      pt.price
    unfold symbolCut
    zmove [h']
  refine g.congr fun t ht => ?_
  exact (optic_eq_cut (ha t ht) (hb t ht) (joint hp.le hz (h t ht))
    (mon_pos _) (by zprice [pt, hp])).symm

lemma hol_optic_broad {p : ℝ} (hp : 0 < p) {a b : WallOsc}
    (ha : Band p a) (hb : Band p b) {z : Sp} (_pz : Price (-p) z) (hz : Low p z) (q : K) :
    Hol (optic a b) (disc (1000*p) (twBroad q z)) := by
  intro Z aZ g
  refine arc_near (q := q) hp (fun _ _ => ha) (fun _ _ => hb) (.const _) (.const _)
    aZ hz (fun _ h => (g h).mono (by rarith [hp])) ?_
  exact fun _ h => ((g h).sub_trans (g zero_mem_delta).sub_symm).price.mono (by rarith [hp])

section
variable [SpinTheory] {T : K} {U : ℝ}

lemma price_abs_sub {x y : KC} (h : Price p (x - y)) :
    Price p (x.abs - y.abs) := by
  apply h.norm.of_abs_le
  have g (x y : KC) : x.abs - y.abs ≤ (x-y).abs :=
    sub_le_iff_le_add.mpr <| by simpa using KC.abs_add_le (x-y) y
  rw [abs_of_nonneg (KC.abs_nonneg _), abs_sub_le_iff]
  exact ⟨g x y, by rw [← neg_sub y x, KC.abs_neg]; exact g y x⟩

lemma h_err {r : ℝ} (t : 0 < T) (l : Low r T) (x : K) :
    Price (-2*r) (hCut T x - Plane.h x) :=
  (show Price (-2*r) (1/T^2) by zprice [l]).of_abs_le ((hCut_error t x).trans (le_abs_self _))

lemma axial (hp : p ≤ 0) (hu : Narrow 0 U u) (t : 0 < T) (l : Low (-5*U) T)
    {x y z : K} (px : Price p x) (pz : Price p z) (py : Price (2*U+p) (y - z)) :
    Price (2*U + 2*p)
      (fCut T (u*x) y - z^2 * (logCut (u*T) z + -K.log u - logCut (u*T) x - 1)) := by
  have a := price_fCut_axial t (hu.exactPrice.price.mul px) y
  have t' := mul_pos hu.pos t
  have l' : Low (-4*U) (u*T) := by zprice [l, hu.exactPrice]
  have b := (price_lCut_hCut t' l' pz).mono (q := 2*U + 2*p)
    (by apply le_min <;> rarith [hp, hu.width])
  have py' : Price p y := by zprice [py, pz, hu.width]
  have c : Price (2*U + 2*p) (hCut T y - hCut (u*T) z) :=
    ((price_hCut_sub t py' pz py).mono (by rarith)).sub_trans <|
      ((h_err t l z).mono (by rarith [hp, hu.width])).sub_trans
        ((h_err t' l' z).mono (by rarith [hp, hu.width])).sub_symm
  have e :
      fCut T (u*x) y - z^2 * (logCut (u*T) z + -K.log u - logCut (u*T) x - 1) =
      (fCut T (u*x) y - y^2 * lCut T (u*x) - 4 * hCut T y) +
      (z^2 * (lCut (u*T) z + 1) + 4 * hCut (u*T) z) +
      4 * (hCut T y - hCut (u*T) z) + (y-z)*(y+z)*lCut T (u*x) := by
    rw [lCut_mul t hu.pos, logCut, logCut]
    ring
  rw [e]
  refine (((a.mono (by rarith)).add b).add (by zprice [c])).add ?_
  exact ((py.mul (py'.add pz)).mul (price_lCut t _)).mono (by rarith)

lemma X_loc (q u : K) (Z W : Zond) :
    twX (twLoc q u Z) (twLoc q u W) = u • twX Z W := by
  rw [twLoc, twLoc, twX_twMove, twX_eq, twX_eq, free_spIP.smul_left,
    free_spIP.smul_right, ← smul_sub, smul_div_assoc]

lemma Y_loc (q u : K) (Z W : Zond) :
    twY (twLoc q u Z) (twLoc q u W) =
      KC.I * (detCh Z.1 W.1 + u • u • detCh Z.2 W.2) := by
  rw [twLoc, twLoc, twY_twMove, free_spdet.smul_left, free_spdet.smul_right,
    mul_div_assoc, add_div, smul_div_assoc, smul_div_assoc]
  rfl

lemma symbol_loc (hp : 0 < p) (hu : Narrow 0 U u) (t : 0 < T) (l : Low (-5*U) T)
    (q : K) {W : Zond} (pz : Price (-p) Z) (pw : Price (-p) W) :
    Price (2*U - 4*p)
      (symbolCut T (twLoc q u Z) (twLoc q u W) - afOptWeight (u*T) (-K.log u) Z W) := by
  rw [symbolCut, X_loc, Y_loc, KC.abs_mul, KC.abs_I, one_mul, abs_scale, abs_of_pos hu.pos,
    weight, ← KC.sq_abs, div_mul_eq_mul_div, ← sub_div]
  have a : Price (2*U + (-p + -p))
      ((detCh Z.1 W.1 + u • u • detCh Z.2 W.2).abs - (detCh Z.1 W.1).abs) := by
    apply price_abs_sub
    rw [add_sub_cancel_left]
    exact (hu.exactPrice.price.smul
      (hu.exactPrice.price.smul (det_free.price pz.snd pw.snd))).mono (by rarith)
  have b := axial (by rarith [hp]) hu t l (free_twX.price pz pw).norm
    (det_free.price pz.fst pw.fst).norm a
  exact (b.div (show Low 0 (2 : K) by zprice [])).mono (by rarith)

/-- Diagonal chart expectation with physical probe Z. Thus u-scaled
as in `optic_self_af` (the symbol homogeneity scaled the cutoff). -/
def plate (q u : K) (x y : Rad) (Z : Zond) (T : K) : KC :=
  test (symbolCut T Z ∘ twLoc q u) x y

lemma plate_af (hp : 0 < p) (hu : Narrow (20*p) U u) (t : 0 < T) (l : Low (-5*U) T)
    {x y : Rad} (hx : RadSmall p x) (hy : RadSmall p y)
    (q : K) (pz : Price (-p) Z) (hz : Low p Z.1) :
    Price (2*U - 18*p)
      (plate q u x y (twLoc q u Z) T - afOpt (-K.log u) x y Z) := by
  have t' := mul_pos hu.pos t
  rw [afOpt_eq_cut hp hx.band hy.band pz hz t' (by zprice [l, hu.exactPrice, hp, hu.width])]
  change Price _ (test _ x y - test _ x y)
  rw [test_sub]
  have hu' : Narrow 0 U u := hu.mono (by rarith [hp])
  exact (price_test ((show Lifts (symbolCut T (twLoc q u Z) ∘ twLoc q u) from by
      zmove [lifts_symbol, (loc_free q hu'.price).lifts]; zside).sub
        (af_settles.lifts_fixed t' _ _))
    hx.band hy.band (pay_l2 hx.band hx.price) (pay_l2 hy.band hy.price)
    (fun _ g => symbol_loc hp hu' t l q pz g)).mono (by rarith)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Optics
