module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIAF
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIAFCut
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIMix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIPlane
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender

/-!
# The AF kernel

Cutoff estimates from the plane formula (provider for `AFCutTheory`),
regularity of the angular mixing integral, band control for the open slot,
and symmetries of matrix elements.
Also covariance, and dependence on log scale (`AFTheory`). The two versions of the kernel
(folded and smooth-cut ordered) are treated together.

Part of the analysis for ADS qpack.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.AF

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc KSpin
open scoped ComplexConjugate

/-! ## Plane cutoffs -/

variable [Zoom]

section
open scoped RealArith

lemma low_two : Low 0 (2 : K) :=
  ExactPrice.one.low.of_abs_le (by norm_num)

lemma sqroot_det (z : Duo) :
    K.sqrt (detSq z) = (spdet z.1 z.2 / 2).abs := by
  refine K.sqrt_eq (KC.abs_nonneg _) ?_
  rw [KC.abs_div, div_pow, KC.sq_abs, detSq,
    ← KC.ofK_ofNat 2, KC.abs_ofK, sq_abs]
  norm_num

lemma weight_eq (L : K) (z : Duo) :
    afWeight L z = 2 * Plane.h (K.sqrt (detSq z)) + detSq z / 2 * (K.log 2 + L) := by
  rw [afWeight, Plane.h, K.sq_sqrt (detSq_nonneg _)]
  obtain h|h := (detSq_nonneg z).eq_or_lt
  · rw [← h, zero_div, zero_div, zero_mul, zero_mul, mul_zero, zero_mul, add_zero]
  rw [K.log_mul two_ne_zero (K.sqrt_pos.mpr h).ne', Plane.eulerJ]
  ring

variable {X R : Type} [Reps X R] {s : Set X}

section

variable [PlaneTheory]

lemma lifts_weight {L : X → K} {z : X → Duo}
    (hL : LiftsOn L s) (hz : LiftsOn z s) :
    LiftsOn (fun x => afWeight (L x) (z x)) s := by
  have d := hz.post lifts_detSq
  simp only [weight_eq]
  exact ((LiftsOn.const _).mul (d.sqrt.post Plane.lifts_h)).add
    ((d.div (.const _) (fun _ _ => two_ne_zero)).mul ((LiftsOn.const _).add hL))

lemma lifts_cut {L T : X → K} {z : X → Duo}
    (hT : LiftsOn T s) (pos : ∀ x ∈ s, 0 < T x) (hL : LiftsOn L s) (hz : LiftsOn z s) :
    LiftsOn (fun x => afWeightCut (T x) (L x) (z x)) s := by
  have d := hz.post lifts_detSq
  have hc := Plane.liftsOn_hCut.comp (hT.pair d.sqrt) (fun x hx => pos x hx)
  have hs := hc.sub ((LiftsOn.const 1).div ((LiftsOn.const 2).mul (hT.pow 2))
    (fun x hx => mul_ne_zero two_ne_zero (pow_ne_zero _ (pos x hx).ne')))
  exact ((LiftsOn.const _).mul hs).add
    ((d.div (.const _) (fun _ _ => two_ne_zero)).mul ((LiftsOn.const _).add hL))

lemma lift_weight (L : K) : Lifts (afWeight L) := lifts_weight (.const _) .id

lemma lift_cut {T : K} (hT : 0 < T) (L : K) : Lifts (afWeightCut T L) :=
  lifts_cut (.const _) (fun _ _ => hT) (.const _) .id

lemma cut_err {T : K} (hT : 0 < T) {r : ℝ} (ht : Low r T) (L : K) :
    Price (-2*r) (afWeightCut T L - afWeight L) := by
  intro z
  rw [Pi.sub_apply, weight_eq, afWeightCut, add_sub_add_right_eq_sub, ← mul_sub]
  exact ((Price.ofNat 2).mul (Plane.price_hSharp_error hT ht _)).mono (zero_add _).ge

lemma arc_cut {q : ℝ} {T : K} (ht : Price (-q) T) (L : K)
    {z : K → Duo} (hz : Arc z)
    (hp : ∀ t ∈ delta, Price q (spdet (z t).1 (z t).2 - spdet (z 0).1 (z 0).2)) :
    Arc (fun t => afWeightCut T L (z t)) := by
  let x (t : K) := spdet (z t).1 (z t).2 / 2
  have hx : Arc x := by
    simp only [x, div_eq_mul_inv]
    exact (free_spdet.arc hz.fst hz.snd).mul (Arc.const _)
  have px (t : K) (h : t ∈ delta) : Price q (x t - x 0) := by
    unfold x
    rw [← sub_div]
    have h2 : Low 0 (2 : KC) := by rw [← KC.ofK_ofNat]; exact low_two.ofK
    exact ((hp t h).div h2).mono (sub_zero _).ge
  have d : Arc (fun t => detSq (z t) / 2) := by
    simp only [div_eq_mul_inv]
    exact (hol_detSq.arc hz (fun _ _ => trivial)).mul (Arc.const _)
  simp only [afWeightCut, Plane.hSharp, sqroot_det]
  exact ((Arc.const _).mul ((Plane.arc_hCut hx px ht).sub (Arc.const _))).add
    (d.mul (Arc.const _))

lemma hol_cut {q r : ℝ} {z : Sp} (pz : Price (-r) z)
    {T : K} (ht : Price (-q) T) (L : K) (w : Sp) :
    Hol (fun w' => afWeightCut T L (z,w')) (disc (r+q) w) := by
  intro y hy hm
  refine arc_cut ht _ ((Arc.const z).pair hy) ?_
  intro t h
  have dy : Price (r+q) (y t - y 0) := by
    apply High.price
    rw [← mem_disc, disc_eq (hm zero_mem_delta)]
    exact hm h
  rw [← free_spdet.sub_right]
  exact (free_spdet.price pz dy).mono (neg_add_cancel_left r q).ge

end

lemma band_multiplier {p q : ℝ} (h : -p ≤ q)
    {a : Twin} (ha : PhaseBand p q a)
    {m : Duo → K} (hm : Lifts m)
    (hm' : ∀ {z : K → Duo}, Arc z → (∀ t ∈ delta, Price (-p) (z t)) →
      (∀ t ∈ delta, Price q (z t - z 0)) → Arc (fun t => m (z t))) :
    PhaseBand p q (weightOp m a) := by
  refine ⟨hm.smul ha.lifts, ?_, ?_⟩
  · intro x hx
    apply ha.support
    intro e
    exact hx (by rw [weightOp, e, smul_zero])
  · intro x z hz hx
    by_cases cn : ∃ t ∈ delta, a (z t) ≠ 0
    · obtain ⟨t,ht,nt⟩ := cn
      have d {r s : K} (hr : r ∈ delta) (hs : s ∈ delta) : Price q (z r - z s) := by
        apply High.price
        rw [← mem_disc, disc_eq (hx hs)]
        exact hx hr
      refine (hm' hz (fun r hr => ?_) (fun _ hr => d hr zero_mem_delta)).smul
        ((ha.hol x).arc hz hx)
      rw [← sub_add_cancel (z r) (z t)]
      exact ((d hr ht).mono h).add (ha.support _ nt)
    · push Not at cn
      exact (Arc.const 0).congr (fun r hr => by rw [weightOp, cn r hr, smul_zero])

lemma band_cut [PlaneTheory] {p : ℝ} (hp : 0 ≤ p)
    {a : Twin} (ha : Band p a)
    {T : K} (hT : 0 < T) {r : ℝ} (hr : 0 ≤ r) (ht : Price (-r) T)
    (L : K) :
    PhaseBand p (p+r) (weightOp (afWeightCut T L) a) := by
  refine band_multiplier (by rarith [hp, hr])
    (ha.mono le_rfl (le_add_of_nonneg_right hr)) (lift_cut hT L) ?_
  intro z hz pz dz
  refine arc_cut ht _ hz (fun t hs => ?_)
  exact free_spdet.price_sub (pz 0 zero_mem_delta).fst (pz t hs).snd
    (dz t hs).fst (dz t hs).snd (by rarith) (by rarith)

section

variable [PlaneTheory] [PlaneSpinTheory]

/-- Exact cutoff substitution once the determinant projection fills. -/
lemma slice {p q r : ℝ} {f : WallOsc}
    (hf : PhaseBand p q f)
    {z : Sp} (hz : Low r z)
    {T : K} (hT : 0 < T) (ht : ¬Price (-q-r) T)
    (L : K) :
    ∫ᶻ w, afWeightCut T L (z,w) • f w =
      ∫ᶻ w, afWeight L (z,w) • f w := by
  simp only [weight_eq, afWeightCut, add_smul, sqroot_det]
  simp only [mul_smul (2:K), integralZ_add, integralZ_smul]
  rw [Plane.hSharp_stable hf (fills_spdet hz).div_two hT ht]

end

lemma act (m : Duo → K) (a : Twin) (x : Rad) (z : Sp) (i : Fin 2) :
    contract (weightOp m a) x z i =
      ∫ᶻ w, m (z,w) • kip (x w) (a (z,w) i) := by
  rw [contract, kip2]
  exact integralZ_congr' fun w _ => kip_real_right (x w) (m (z,w)) (a (z,w) i)

lemma contract_cut [PlaneTheory] [PlaneSpinTheory] {p : ℝ}
    {a : Twin} (ha : Band p a) (hann : ∀ z, a z ≠ 0 → Low p z.1)
    {x : Rad} (hx : Band p x)
    {T : K} (hT : 0 < T) (ht : ¬Price (-2*p) T)
    (L : K) :
    contract (weightOp (afWeightCut T L) a) x =
      contract (weightOp (afWeight L) a) x := by
  funext z i
  rw [act, act]
  by_cases hz : Low p z
  · rw [show -2*p = -p-p by rarith] at ht
    exact slice (f := fun w => kip (x w) (a (z,w) i))
      (hx.bilinear ((ha.fix_fst z).apply i) kipLinear) hz hT ht L
  · refine integralZ_congr' (fun w _ => ?_)
    have e : a (z,w) = 0 := not_ne_iff.mp fun h => hz (hann _ h)
    rw [e, Pi.zero_apply, kip_zero_right, smul_zero, smul_zero]

lemma contract_sub (a b : Twin) (z : Rad) :
    contract (a-b) z = contract a z - contract b z :=
  eq_sub_of_add_eq (by rw [← contract_add_left, sub_add_cancel])

lemma weight_sub (m n : Duo → K) (a : Twin) :
    weightOp m a - weightOp n a = weightOp (m-n) a :=
  funext fun _ => (sub_smul ..).symm

lemma weight_int {a : Twin} (ha : IntegrableZ a volumeZ)
    {m : Duo → K} (hm : Lifts m) : IntegrableZ (weightOp m a) volumeZ :=
  ha.smul_left (hm.restrict _)

section

variable [KIPTheory]

lemma weight_knorm {p q : ℝ} {a : Twin} (ha : IntegrableZ a volumeZ)
    (pa : Price p (knorm2 a)) {m : Duo → K} (hm : Lifts m) (pm : Price q m) :
    Price (p+q) (knorm2 (weightOp m a)) := by
  refine Price.close fun t ht => ?_
  have le : knorm2 (weightOp m a) ≤ knorm2 (mon (t-p) • a) := by
    refine KIPTheory.knorm2_mono (weight_int ha hm) (ha.const_smul (mon (t-p))) ?_
    intro z
    rw [weightOp, Pi.smul_apply, knorm_smulK, knorm_smulK]
    have h := ((pm.apply z).high (show t-p < q by rarith [ht])).abs_lt_mon
    exact mul_le_mul_of_nonneg_right (h.le.trans (le_abs_self _)) (knorm_nonneg _)
  rw [knorm2_smulK] at le
  exact (((Price.mon _).abs.mul pa).of_le (knorm2_nonneg _) le).mono (sub_add_cancel t p).ge

variable [PlaneTheory] [IntegrationTheory]

lemma kip_err {p q r : ℝ} {a b : Twin} (ha : SoftZ a) (hb : SoftZ b)
    (pa : Price p (knorm2 a)) (pb : Price q (knorm2 b))
    {T : K} (hT : 0 < T) (ht : Low r T) (L : K) :
    Price (p+q-2*r) (kip2 b (weightOp (afWeightCut T L) a) -
      kip2 b (weightOp (afWeight L) a)) := by
  rw [← kip2_sub_right, weight_sub]
  have l : Lifts (afWeightCut T L - afWeight L) := (lift_cut hT L).sub (lift_weight L)
  exact (hb.integrableZ.price_kip2 (weight_int ha.integrableZ l) pb
    (weight_knorm ha.integrableZ pa l (cut_err hT ht L))).mono (by rarith)

lemma contract_err {p q r : ℝ} {a : Twin} (ha : SoftZ a) (pa : Price p (knorm2 a))
    {x : Rad} (hx : SoftZ x) (px : Price q (knorm2 x))
    {T : K} (hT : 0 < T) (ht : Low r T) (L : K) :
    Price (p+q-2*r) (knorm2 (contract (weightOp (afWeightCut T L) a) x -
      contract (weightOp (afWeight L) a) x)) := by
  rw [← contract_sub, weight_sub]
  have l : Lifts (afWeightCut T L - afWeight L) := (lift_cut hT L).sub (lift_weight L)
  exact (((weight_knorm ha.integrableZ pa l (cut_err hT ht L)).mul px).of_le
    (knorm2_nonneg _)
    (knorm2_contract_le (weight_int ha.integrableZ l) hx.integrableZ)).mono (by rarith)

omit [Zoom] in
theorem cut_provider [PlaneSpinTheory] : AFCutTheory where
  price_afWeightCut := cut_err
  lifts_afWeightCut := lifts_cut (.fst .id) (fun _ h => h) (.fst (.snd .id)) (.snd (.snd .id))
  hol_afWeightCut pz _ _ ht := hol_cut pz ht
  band_weightCut := band_cut
  slice_afWeightCut := slice
  contract_weightCut := contract_cut
  price_kip2_weightCut := kip_err
  price_contract_weightCut := contract_err

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Pack.AF.cut_provider

end

/-! ## Divided differences (including at zero) -/

section

variable {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]

/-- Divided difference from zero, written with an integral so it has good lifts. -/
def dd (f : K → B) (x : K) : B :=
  ∫ᶻ t in 0..1, difZ f (x*t) 1

lemma dd_zero (f : K → B) : dd f 0 = difZ f 0 1 := by
  simp only [dd, zero_mul, integralZ_const_boxZ, Cart.content_k, sub_zero, one_smul]

variable [TransferTheory] [FilterTheory] [IntegrationTheory] {p : ℝ}

omit [IntegrationTheory] in
lemma dif_lifts {f : K → B} (l : Lifts f) (h : ∀ t, Hol f (disc p t)) :
    Lifts (fun t => difZ f t 1) :=
  LiftsOn.difZ_family (f := fun _ => f)
    ((LiftsOn.id.snd).post l) (fun t _ => h t) .id (.const _)

lemma dd_lifts {f : X → K → B} {x : X → K}
    (l : LiftPacket f s) (h : ∀ i ∈ s, ∀ t, Hol (f i) (disc p t))
    (lx : LiftsOn x s) :
    LiftsOn (fun i => dd (f i) (x i)) s := by
  refine IntegrationTheory.liftsOn_boxZ
    (f := fun i t => difZ (f i) (x i * t) 1) (.const _) (.const _) ?_
  refine LiftsOn.difZ_family (f := fun z : X × K => f z.1)
    ?_ (fun z hz => h z.1 hz.1 _)
    ((lx.comp (.fst .id) (fun _ hz => hz.1)).mul (.snd .id)) (.const _)
  exact l.comp (LiftsOn.id.fst.fst.pair LiftsOn.id.snd) (fun _ hz => hz.1.1)

variable [ArcTheory]

lemma dd_smul {f : K → B} (l : Lifts f) (h : ∀ t, Hol f (disc p t)) (x : K) :
    x • dd f x = f x - f 0 := by
  have ld := dif_lifts l h
  have e := IntegrationTheory.boxZ_scale (a := (0:K)) (b := 1) (c := x) (ld.restrict _)
  have card : Nat.card (Cart.Index K) = 1 := by change Nat.card Unit = 1; simp
  rw [card, pow_one, smul_zero, smul_eq_mul x 1, mul_one] at e
  exact e.trans (IntegrationTheory.integralZ_eq_sub (l.restrict _) (ld.restrict _)
    (fun t _ => ArcTheory.hasDifZ ⟨p,h t⟩ _))

variable [GenericTheory]

lemma dd_price {f : K → B} (l : Lifts f) (h : ∀ t, Hol f (disc p t))
    {q : ℝ} (hf : Price q f) (x : K) :
    Price (q-p) (dd f x) := by
  rw [← zero_add (q-p), ← add_zero q]
  apply price_integralZ_finite
  · rw [boxZ_mass_k, sub_zero]; exact Price.one
  · exact ((LiftsOn.const x).mul .id).post (dif_lifts l h)
  · intro t _
    exact (h _).price_difZ_disc (fun _ _ => hf _) mem_disc_self Price.one

end

section
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [ArcTheory]

lemma dd_of_even {f : K → B} (he : ∀ x, f (-x) = f x) (h : HolAt f 0) : dd f 0 = 0 := by
  have hh : HolAt f (-0) := by simpa only [neg_zero] using h
  have d := hh.difZ_comp (f := fun x => -x) HolAt.id.neg 1
  rw [funext he, neg_zero, HolAt.id.difZ_neg, difZ_id, h.difZ_dir_neg] at d
  rw [dd_zero]
  have e : (2 : K) • difZ f 0 1 = 0 := by
    rw [two_smul K, ← eq_neg_iff_add_eq_zero]
    exact d
  exact (smul_eq_zero.mp e).resolve_left two_ne_zero

end

/-! ## Angular kernel

`k = true` for the folded formula ending at π/2, `k = false` for
the partition of unity. We factor through the divided differences
of `sin` and `mixAvg` at zero. The latter divided difference vanishes
there by evenness. The former is bounded from below on the active set.
-/

def top (k : Bool) : K := if k then K.pi/2 else K.pi

def bump (k : Bool) (θ : K) : K := if k then 1 else mixCut θ

def factor (k : Bool) (θ : K) : K :=
  if k then (K.sin θ)⁻¹ else mixCut θ / K.sin θ

/-- Integrand (with the subtraction at zero). -/
def kp (k : Bool) (a : Twin) (θ : K) : Twin :=
  factor k θ • (mixAvg a θ - a)

def avg (k : Bool) (a : Twin) : Twin :=
  fun z => ∫ᶻ θ in 0..top k, kp k a θ z

def den (θ : K) : K := max (1/4) (dd K.sin θ)

lemma avg_fp (a : Twin) : avg true a = mixFP a := rfl

lemma avg_fm (a : Twin) : avg false a = mixFM a := rfl

lemma factor_eq (k : Bool) (θ : K) : factor k θ = bump k θ / K.sin θ := by
  cases k
  · rfl
  · exact (one_div _).symm

lemma den_bound (θ : K) : 1/4 ≤ den θ := le_max_left ..

lemma den_pos (θ : K) : 0 < den θ := lt_of_lt_of_le (by norm_num) (den_bound θ)

lemma bump_smooth (θ : K) (h : mixCut θ ≠ 0) : 0 < 1/2 + K.cos θ :=
  lt_of_not_ge fun e => h (K.smoothTransition.zero_of_nonpos e)

lemma half_cos_aux {u : K} (h : 0 < 1/2 + K.cos (2*u)) :
    1/2 ≤ |K.cos u| := by
  refine le_of_sq_le_sq ?_ (abs_nonneg _)
  rw [sq_abs]
  rw [K.cos_two_mul] at h
  linear_combination h / 2 - K.sin_sq_add_cos_sq u / 2

lemma top_pos (k : Bool) : 0 < top k := by
  cases k
  · exact K.pi_pos
  · exact half_pos K.pi_pos

lemma top_le (k : Bool) : top k ≤ K.pi := by
  cases k
  · exact le_rfl
  · exact half_le_self K.pi_pos.le

lemma sin_bound {k : Bool} {θ : K} (hθ : θ ∈ Set.uIcc 0 (top k)) (h : bump k θ ≠ 0) :
    θ * (1/4) ≤ K.sin θ := by
  rw [Set.uIcc_of_le (top_pos k).le] at hθ
  rw [← abs_of_nonneg (K.sin_nonneg_of_nonneg_of_le_pi hθ.1 (hθ.2.trans (top_le k)))]
  cases k with
  | true =>
    have a := K.abs_le_two_abs_sin (x := θ) (by rw [abs_of_nonneg hθ.1]; exact hθ.2)
    rw [← mul_div_assoc, mul_one, div_le_iff₀' (by norm_num : (0:K)<4)]
    exact ((le_abs_self _).trans a).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))
  | false =>
    let u := θ/2
    have u2 : 2*u = θ := mul_div_cancel₀ _ two_ne_zero
    have c := half_cos_aux (u := u) (u2.symm ▸ bump_smooth θ h)
    have a : |u| ≤ K.pi/2 := by
      rw [abs_of_nonneg (show 0 ≤ u from div_nonneg hθ.1 zero_le_two)]
      exact div_le_div_of_nonneg_right hθ.2 zero_le_two
    have a' := (le_abs_self u).trans (K.abs_le_two_abs_sin a)
    rw [← u2, K.sin_two_mul, abs_mul, abs_mul, abs_of_pos (show (0:K)<2 from zero_lt_two),
      show 2*u*(1/4) = u*(1/2) by ring]
    exact mul_le_mul a' c (by norm_num) (mul_nonneg zero_le_two (abs_nonneg _))

lemma lifts_bump (k : Bool) : Lifts (bump k) := by
  cases k
  · exact ((LiftsOn.const _).add LiftsOn.id.cos).smoothTransition
  · exact LiftsOn.const _

lemma price_factor_reg (k : Bool) (θ : K) : Price 0 (bump k θ / den θ) := by
  have pb : Price 0 (bump k θ) := by
    cases k
    · exact Price.smoothTransition _
    · exact Price.one
  have lo : Low 0 (1/(4:K)) :=
    (sub_zero (0:ℝ)) ▸ ExactPrice.one.low.div (Price.ofNat 4) (by norm_num)
  have ld := lo.of_abs_le (by
    rw [abs_of_pos (den_pos θ), abs_of_pos (by norm_num : (0:K) < 1/4)]
    exact den_bound _)
  exact (pb.div ld).mono (sub_zero _).ge

omit [Zoom] in
lemma pull {A A' B B' Y Y' : Type} [Reps A A'] [Reps B B'] [Reps Y Y'] {t : Set Y}
    {a : X → A → B} (ha : LiftPacket a s) {q : Y → X} (hq : LiftsOn q t)
    (m : Set.MapsTo q t s) : LiftPacket (fun y => a (q y)) t :=
  LiftPacket.evalJoint ha (hq.comp (.fst .id) (fun _ h => h)) (.snd .id) (fun _ h => m h)

/- We group contract dependencies for vectors/kernels from here on. -/

set_option linter.unusedSectionVars false

variable [ElemTheory] [ArcTheory] [IntegrationTheory] [LinChangeTheory] [KIPTheory]
  [GenericTheory] [TransferTheory] [FilterTheory]

open Mixer.Sweep hiding hol_sin

lemma mix_zero (a : Twin) : mixAvg a 0 = a := by rw [mixAvg_eq, avg_zero]

lemma mix_price {a : Twin} {q : ℝ} (ha : SoftZ a) (pa : Price q a) (θ : K) :
    Price q (mixAvg a θ) := by
  rw [mixAvg_eq]; exact avg_price false ha pa θ

lemma mix_hol {a : Twin} {p : ℝ} (hp : 0 ≤ p) (ha : Band p a) (z : Duo) (x : K) :
    Hol (fun θ => mixAvg a θ z) (disc (2*p) x) := by
  simp only [mixAvg_eq]
  intro θ hθ m
  apply (avg_arc false hp (fun _ _ => ha) (Arc.const _) hθ ?_).apply z
  intro t ht
  rw [← mem_disc, disc_eq (m zero_mem_delta)]
  exact m ht

lemma mix_lifts {a : Twin} (ha : Lifts a) (z : Duo) :
    Lifts (fun θ => mixAvg a θ z) :=
  LiftPacket.evalJoint
    (lifts_mixAvg (s := Set.univ) (LiftPacket.constFamily ha) LiftsOn.id)
    .id (.const z) (fun _ _ => trivial)

lemma factor_mul {k : Bool} {θ : K} (hθ : θ ∈ Set.uIcc 0 (top k)) (hne : θ ≠ 0) :
    factor k θ * θ = bump k θ / den θ := by
  rw [factor_eq]
  rcases eq_or_ne (bump k θ) 0 with e|e
  · rw [e, zero_div, zero_div, zero_mul]
  have eq : K.sin θ = θ * dd K.sin θ := by
    have d := dd_smul LiftsOn.id.sin hol_sin θ
    rw [K.sin_zero, sub_zero] at d
    exact d.symm
  have a : 1 / 4 ≤ dd K.sin θ := by
    have b := sin_bound hθ e
    rw [eq] at b
    rw [Set.uIcc_of_le (top_pos k).le] at hθ
    exact le_of_mul_le_mul_left b (lt_of_le_of_ne hθ.1 (Ne.symm hne))
  rw [den, max_eq_right a, eq, mul_comm θ, div_mul_eq_div_div, div_mul_cancel₀ _ hne]

variable {p q : ℝ}

/-- Regularized expression for the integrand. -/
lemma kp_eq {a : Twin} (hp : 0 ≤ p) (ha : Band p a) {k : Bool} {θ : K}
    (hθ : θ ∈ Set.uIcc 0 (top k)) (z : Duo) :
    kp k a θ z = (bump k θ / den θ) • dd (fun t => mixAvg a t z) θ := by
  rw [kp, Pi.smul_apply, Pi.sub_apply]
  rcases eq_or_ne θ 0 with rfl|hne
  · rw [mix_zero, sub_self, dd_of_even _ ⟨_, mix_hol hp ha z 0⟩, smul_zero, smul_zero]
    exact fun t => congrFun (mixAvg_neg ha.lifts t) z
  · rw [← factor_mul hθ hne, mul_smul, dd_smul (mix_lifts ha.lifts z) (mix_hol hp ha z), mix_zero]

lemma lift_den : Lifts den := by
  apply (LiftsOn.const _).max
  exact dd_lifts (f := fun _ => K.sin)
    (LiftPacket.constFamily LiftsOn.id.sin) (fun _ _ => hol_sin) LiftsOn.id

lemma kp_eval {a : X → Twin} (hp : 0 ≤ p) (ha : ∀ i ∈ s, Band p (a i))
    (la : LiftPacket a s) {k : Bool} {θ : X → K} (lθ : LiftsOn θ s)
    (hθ : ∀ i ∈ s, θ i ∈ Set.uIcc 0 (top k)) {z : X → Duo} (lz : LiftsOn z s) :
    LiftsOn (fun i => kp k (a i) (θ i) (z i)) s := by
  have w := (lθ.post (lifts_bump k)).div (lθ.post lift_den) (fun _ _ => (den_pos _).ne')
  have m : LiftPacket (fun i t => mixAvg (a i) t (z i)) s := by
    have lm : LiftPacket (fun u : X × K => mixAvg (a u.1) u.2) {u | u.1 ∈ s} :=
      lifts_mixAvg (pull la (.fst .id) (fun _ h => h)) (.snd .id)
    exact LiftPacket.evalJoint lm .id (lz.comp (.fst .id) (fun _ h => h)) (fun _ h => h)
  exact (w.smul (dd_lifts m (fun i hi => mix_hol hp (ha i hi) _) lθ)).congr
    (fun _ hi => (kp_eq hp (ha _ hi) (hθ _ hi) _).symm)

lemma kp_lifts {a : X → Twin} (ha : ∀ i ∈ s, Band p (a i))
    (la : LiftPacket a s) {k : Bool} {θ : X → K} (lθ : LiftsOn θ s)
    (hθ : ∀ i ∈ s, θ i ∈ Set.uIcc 0 (top k)) :
    LiftPacket (fun i => kp k (a i) (θ i)) s :=
  kp_eval (s := {u : X × Duo | u.1 ∈ s}) (a := fun u => a u.1) (k := k)
    (θ := fun u => θ u.1) (le_max_left 0 p)
    (fun _ hi => (ha _ hi).mono (le_max_right ..) (le_max_right ..))
    (pull la (.fst .id) (fun _ h => h)) (lθ.comp (.fst .id) (fun _ h => h))
    (fun _ hi => hθ _ hi) (.snd .id)

lemma kp_price {a : Twin} (hp : 0 ≤ p) (ha : Band p a) (pa : Price q a)
    {k : Bool} {θ : K} (hθ : θ ∈ Set.uIcc 0 (top k)) :
    Price (q - 2*p) (kp k a θ) := by
  intro z
  rw [kp_eq hp ha hθ, ← zero_add (q - 2*p)]
  exact (price_factor_reg k θ).smul (dd_price (mix_lifts ha.lifts z)
    (mix_hol hp ha z) (fun t => (mix_price ha.softZ pa t).apply z) θ)

lemma kp_lift {a : Twin} (ha : SoftZ a) (k : Bool) :
    LiftPacket (kp k a) (boxZ 0 (top k)).set := by
  rw [boxZ_set_k]
  obtain ⟨p,hp⟩ := ha
  exact kp_lifts (fun _ _ => hp) (LiftPacket.constFamily hp.lifts) .id (fun _ h => h)

lemma kp_band {a : Twin} (ha : Band p a) (k : Bool) (θ : K) :
    Band p (kp k a θ) :=
  ((band_mixAvg ha θ).sub ha).const_smul (factor k θ)

lemma avg_band_kernel {a : Twin} (ha : Band p a) (k : Bool) :
    Band p (avg k a) :=
  band_integral (fun θ _ => kp_band ha k θ) (kp_lift ha.softZ k)

lemma avg_soft_kernel {a : Twin} (ha : SoftZ a) (k : Bool) :
    SoftZ (avg k a) := by
  obtain ⟨p,hp⟩ := ha
  exact (avg_band_kernel hp k).softZ

lemma avg_lifts_kernel {a : X → Twin} (ha : ∀ i ∈ s, Band p (a i))
    (la : LiftPacket a s) (k : Bool) :
    LiftPacket (fun i => avg k (a i)) s := by
  refine lift_integral (μ := boxZ 0 (top k)) (f := fun z => kp k (a z.1) z.2) ?_
  rw [boxZ_set_k]
  exact kp_lifts (fun _ hi => ha _ hi.1)
    (pull la (.fst .id) (fun _ hi => hi.1)) (.snd .id) (fun _ hi => hi.2)

lemma kp_at {a : Twin} (ha : SoftZ a) (k : Bool) (z : Duo) :
    LiftsOn (fun θ => kp k a θ z) (boxZ 0 (top k)).set :=
  LiftPacket.evalJoint (kp_lift ha k) .id (.const _) (fun _ h => h)

lemma avg_price_kernel {a : Twin} (hp : 0 ≤ p) (ha : Band p a) (pa : Price q a)
    (k : Bool) : Price (q - 2*p) (avg k a) := by
  intro z
  rw [← zero_add (q - 2*p)]
  refine price_integralZ_finite ?_ (kp_at ha.softZ k z) ?_
  · rw [boxZ_mass_k, sub_zero]
    exact Price.pi_const.of_le (top_pos k).le (top_le k)
  · rw [boxZ_set_k]
    exact fun _ h => (kp_price hp ha pa h).apply z

lemma avg_arc_kernel {a : K → Twin} (ha : Arc a) (sa : ∀ t ∈ delta, SoftZ (a t))
    (k : Bool) : Arc (fun t => avg k (a t)) := by
  refine arc_pi_iff.mpr fun z =>
    arc_integralZ_finite ?_ (fun t ht => kp_at (sa t ht) k z)
  intro θ _
  have ar := (arc_mixAvg ha (fun t ht => (sa t ht).lifts) θ).apply z
  exact (Arc.const (factor k θ)).smul (ar.sub (ha.apply z))

variable {a b : Twin}

lemma avg_kip_kernel (ha : SoftZ a) (hb : SoftZ b) (k : Bool) :
    kip2 a (avg k b) = ∫ᶻ θ in 0..top k, kip2 a (kp k b θ) := by
  obtain ⟨_, h⟩ := hb
  exact kip_integral ha (fun θ _ => kp_band h k θ) (kp_lift h.softZ k)

lemma avg_adj (ha : SoftZ a) (hb : SoftZ b) (k : Bool) :
    kip2 a (avg k b) = kip2 (avg k a) b := by
  rw [avg_kip_kernel ha hb, ← kip2_conj_symm (avg k a), avg_kip_kernel hb ha, conj_integralZ]
  refine integralZ_congr' fun θ _ => ?_
  rw [kip2_conj_symm, kp, kp, kip2_real_right, kip2_real_left, kip2_sub_right, kip2_sub_left,
    kip2_mixAvg ha hb]

lemma avg_apply (k : Bool) (a : Twin) (z : Duo) (i j : Fin 2) :
    avg k a z i j = ∫ᶻ θ in 0..top k,
      factor k θ • (mixAvg a θ z i j - a z i j) := by
  rw [avg, integralZ_apply, integralZ_apply]
  rfl

lemma avg_swap (ha : Lifts a) (k : Bool) : avg k (twSwap a) = twSwap (avg k a) := by
  funext z i j
  rw [twSwap, avg_apply, avg_apply]
  refine integralZ_congr' fun θ _ => ?_
  rw [← twSwap_mixAvg ha]
  rfl

lemma avg_helic (ha : Lifts a) (he : twinHelic a) (k : Bool) : twinHelic (avg k a) := by
  intro θ φ x y i j
  rw [avg_apply, avg_apply, ← integralZ_const_mul_c]
  refine integralZ_congr' fun t _ => ?_
  rw [he.avg ha, he, ← mul_sub, ← mul_smul_comm]

/-! ### Folding -/

open Set

lemma box_map_k (x y t : K) : Cart.boxMap x y t = x + (y-x)*t := rfl

lemma fold_box {f : K → HH} (l : LiftsOn f (uIcc 0 K.pi)) :
    (∫ᶻ θ in 0..K.pi, f θ) =
      ∫ᶻ θ in 0..K.pi/2, f θ + f (K.pi-θ) := by
  have hπ : K.pi/2 ∈ uIcc 0 K.pi := by
    rw [uIcc_of_le K.pi_pos.le]
    exact K.pi_div_two_mem_Icc
  have i₂ := uIcc_subset_uIcc right_mem_uIcc hπ
  rw [integralZ_add]
  have l₂ := l.mono i₂
  have lr : LiftsOn (fun θ => f (K.pi-θ)) (uIcc 0 (K.pi/2)) := by
    refine l.comp ((LiftsOn.const _).sub .id) (fun θ h => ?_)
    rw [uIcc_of_le K.pi_div_two_mem_Icc.1] at h
    rw [uIcc_of_le K.pi_pos.le]
    exact ⟨sub_nonneg.mpr (h.2.trans K.pi_div_two_mem_Icc.2),
      sub_le_self _ h.1⟩
  have plus := IntegrationTheory.boxZ_add_k (l.mono (union_subset Subset.rfl i₂))
  rw [← plus, add_assoc]
  refine (add_eq_left.mpr ?_).symm
  rw [IntegrationTheory.boxZ_eq_unitZ (by rw [boxZ_set_k]; exact l₂),
    IntegrationTheory.boxZ_eq_unitZ (by rw [boxZ_set_k]; exact lr),
    Cart.content_k, Cart.content_k, sub_zero]
  have m (x : K) : Cart.boxMap K.pi (K.pi/2) x = K.pi - Cart.boxMap 0 (K.pi/2) x := by
    rw [box_map_k, box_map_k]; ring
  rw [funext m, show K.pi/2 - K.pi = -(K.pi/2) by ring, neg_smul]
  exact neg_add_cancel _

lemma factor_fold (θ : K) :
    factor false θ + factor false (K.pi-θ) = factor true θ := by
  simp only [factor_eq, bump, mixCut, K.sin_pi_sub, K.cos_pi_sub]
  rw [← add_div, show 1/2 + -θ.cos = 1 - (1/2 + θ.cos) by ring,
    K.smoothTransition.one_sub]
  simp

lemma fold (ha : SoftZ a) (he : twinHelic a) (hs : twSwap a = a) :
    avg false a = avg true a := by
  funext z
  have l := kp_at ha false z
  rw [boxZ_set_k] at l
  refine (fold_box l).trans (integralZ_congr' fun θ _ => ?_)
  simp only [kp, mixAvg_reflect' ha.lifts he θ, hs, Pi.smul_apply]
  rw [← add_smul, factor_fold]

/-! ## Pair kernel -/

def detHalf (z : Duo) := detSq z / 2

def op (k : Bool) (L : K) (a : Twin) : Twin :=
  weightOp (afWeight L) a + weightOp detHalf (avg k a)

def cutOp (k : Bool) (T L : K) (a : Twin) : Twin :=
  weightOp (afWeightCut T L) a + weightOp detHalf (avg k a)

lemma op_fp : op true = afOp := rfl

lemma op_fm : op false = afOrderOp := rfl

lemma op_add (k : Bool) (L : K) (a b : Twin) : op k L (a+b) = op k L a + op k L b := by
  cases k
  · exact afOrderOp_add ..
  · exact afOp_add ..

lemma op_smul (k : Bool) (L : K) (c : KC) (a : Twin) :
    op k L (c • a) = c • op k L a := by
  cases k
  · exact afOrderOp_smul ..
  · exact afOp_smul ..

lemma op_fold (L : K) (ha : SoftZ a) (he : twinHelic a) (hs : twSwap a = a) :
    op false L a = op true L a := by rw [op, op, fold ha he hs]

lemma lifts_detHalf : Lifts detHalf :=
  lifts_detSq.div (.const _) (fun _ _ => two_ne_zero)

lemma band_detHalf (ha : Band p a) : Band p (weightOp detHalf a) := by
  have h : Hol detHalf univ := by
    intro z hz m
    simp only [detHalf, div_eq_mul_inv]
    exact (hol_detSq.arc hz m).mul (Arc.const _)
  exact ha.smul_of_right lifts_detHalf (fun _ => h.mono (subset_univ _))

lemma soft_detHalf (ha : SoftZ a) : SoftZ (weightOp detHalf a) :=
  ha.imp fun _ => band_detHalf

lemma det_mix (a : Twin) (z : Duo) (θ : K) :
    mixAvg (weightOp detHalf a) θ z = detHalf z • mixAvg a θ z := by
  rw [mixAvg_circle, mixAvg_circle, ← integralZ_smul]
  refine integralZ_congr' fun φ _ => ?_
  rw [mix, weightOp, detHalf, detSq_mixPt]
  exact map_smul (((mixHel_linear θ φ).mk' _).restrictScalars K) _ _

lemma det_avg (a : Twin) (k : Bool) :
    avg k (weightOp detHalf a) = weightOp detHalf (avg k a) := by
  funext z
  change (∫ᶻ θ in 0..top k, kp k (weightOp detHalf a) θ z) = detHalf z • _
  rw [avg, ← integralZ_smul]
  refine integralZ_congr' fun θ _ => ?_
  simp only [kp, Pi.smul_apply, Pi.sub_apply, det_mix]
  rw [weightOp, ← smul_sub, smul_comm]

lemma weight_adj (a b : Twin) (w : Duo → K) :
    kip2 a (weightOp w b) = kip2 (weightOp w a) b := by
  rw [kip2, kip2]
  exact integralZ_congr' fun z _ =>
    (kip_real_right (a z) (w z) (b z)).trans (kip_real_left ..).symm

lemma op_adj (ha : SoftZ a) (hb : SoftZ b) (k : Bool) (L : K) :
    kip2 a (op k L b) = kip2 (op k L a) b := by
  rw [op, op, kip2_add_right, kip2_add_left, weight_adj, weight_adj,
    avg_adj (soft_detHalf ha) hb, det_avg]

lemma op_swap (ha : Lifts a) (k : Bool) (L : K) :
    op k L (twSwap a) = twSwap (op k L a) := by
  rw [op, op, avg_swap ha]
  have aux (w : Duo → K) (h : ∀ z, w z.swap = w z) (b : Twin) :
      weightOp w (twSwap b) = twSwap (weightOp w b) := by
    funext z i j
    change w z • _ = w z.swap • b z.swap j i
    rw [h]; rfl
  rw [aux _ (fun z => by rw [afWeight, afWeight, detSq_swap]),
      aux _ (fun z => by rw [detHalf, detHalf, detSq_swap]), twSwap_add]

lemma helic_add (ha : twinHelic a) (hb : twinHelic b) : twinHelic (a+b) := by
  intro θ φ x y i j
  simp only [Pi.add_apply, ha θ, hb θ, mul_add]

lemma helic_smul (c : KC) (ha : twinHelic a) : twinHelic (c • a) := by
  intro θ φ x y i j
  simp only [Pi.smul_apply, ha θ, mul_smul_comm]

lemma op_helic (ha : Lifts a) (he : twinHelic a) (k : Bool) (L : K) :
    twinHelic (op k L a) := by
  have aux (w : Duo → K) (h : ∀ θ φ x y, w (phase θ x, phase φ y) = w (x,y))
      {b : Twin} (hb : twinHelic b) : twinHelic (weightOp w b) := by
    intro θ φ x y i j
    simp only [weightOp, Pi.smul_apply, h, hb θ, mul_smul_comm]
  exact helic_add (aux _ (fun _ _ _ _ => by rw [afWeight, afWeight, detSq_phase]) he)
    (aux _ (fun _ _ _ _ => by rw [detHalf, detHalf, detSq_phase]) (avg_helic ha he k))

variable [PlaneTheory]

lemma op_int (ha : SoftZ a) (k : Bool) (L : K) : IntegrableZ (op k L a) volumeZ :=
  (weight_int ha.integrableZ (lift_weight L)).add
    (weight_int (avg_soft_kernel ha k).integrableZ lifts_detHalf)

lemma op_lift (ha : SoftZ a) (k : Bool) (L : K) : Lifts (op k L a) := by
  exact (op_int ha k L).lifts

lemma op_lifts {g : X → Twin} (hg : ∀ i ∈ s, Band p (g i)) (l : LiftPacket g s)
    (k : Bool) {L : X → K} (hL : LiftsOn L s) :
    LiftPacket (fun i => op k (L i) (g i)) s := by
  have lu : LiftsOn (fun u : X × Duo => L u.1) {u | u.1 ∈ s} :=
    hL.comp (.fst .id) (fun _ h => h)
  exact ((lifts_weight lu (.snd .id)).smul l).add
    ((LiftsOn.id.snd.post lifts_detHalf).smul (avg_lifts_kernel hg l k))

lemma op_arc {g : K → Twin} (ag : Arc g) (sg : ∀ t ∈ delta, SoftZ (g t))
    (k : Bool) {L : K → K} (aL : Arc L) : Arc (fun t => op k (L t) (g t)) := by
  refine arc_pi_iff.mpr fun z => ?_
  have w : Arc (fun t => afWeight (L t) z) :=
    (Arc.const _).mul ((((Arc.const _).add aL).sub (Arc.const _)).sub (Arc.const _))
  exact (w.smul (ag.apply z)).add ((Arc.const _).smul ((avg_arc_kernel ag sg k).apply z))

lemma op_of_large (ha : Band p a) (k : Bool) (L : K) {z : Duo} (h : ¬Price (-p) z) :
    op k L a z = 0 := by
  have x := not_ne_iff.mp (mt (ha.support z) h)
  have y := not_ne_iff.mp (mt ((avg_band_kernel ha k).support z) h)
  rw [op, Pi.add_apply, weightOp, weightOp, x, y, smul_zero, smul_zero, add_zero]

lemma op_price (hp : 0 ≤ p) (ha : Band p a) (pa : Price q a)
    (k : Bool) {L : K} (hL : Price 0 L) :
    Price (q - 6*p) (op k L a) := by
  intro z
  by_cases h : Price (-p) z
  · have d : Price (-(4*p)) (detHalf z) :=
      ((price_detSq h).div low_two).mono (by rarith)
    have w : Price (-(4*p)) (afWeight L z) :=
      (d.mul ((((Price.log _).add hL).sub (Price.real _)).sub Price.one)).mono (add_zero _).ge
    exact ((w.smul (pa.apply z)).mono (by rarith [hp])).add
      ((d.smul ((avg_price_kernel hp ha pa k).apply z)).mono (by rarith))
  · rw [op_of_large ha k L h]; exact Price.zero

lemma price_contract {r : ℝ} (ha : Lifts a) (pa : Price q a)
    {x : Rad} (hx : Band p x) (px : Price r x) :
    Price (q+r-4*p) (contract a x) := by
  intro z i
  have e : (Nat.card (Cart.Index Sp) : ℝ) = 4 := by
    rw [card_index_pi_k (Fin 4), Nat.card_fin, Nat.cast_ofNat]
  rw [show q+r-4*p = r+q + (Nat.card (Cart.Index Sp) : ℝ)*(-p) by rw [e]; rarith]
  refine IntegrationTheory.price_volumeZ (f := fun w => kip (x w) (a (z,w) i)) ?_ ?_ ?_
  · exact hx.lifts.kip ((((LiftsOn.const z).pair .id).post ha).apply i)
  · exact fun w => (px.apply w).kip ((pa.apply _).apply i)
  · intro w h
    exact hx.support w (fun hz => h (by rw [hz, kip_zero_left]))

variable [AFCutTheory]

lemma band_cutOp (hp : 0 ≤ p) (ha : Band p a)
    {T : K} (hT : 0 < T) {r : ℝ} (hr : 0 ≤ r) (ht : Price (-r) T) (k : Bool) (L : K) :
    PhaseBand p (p+r) (cutOp k T L a) :=
  (band_weightCut hp ha hT hr ht L).add
    ((band_detHalf (avg_band_kernel ha k)).mono le_rfl (le_add_of_nonneg_right hr))

def ann (p : ℝ) (a : Twin) := ∀ z, a z ≠ 0 → Low p z.1

/-- After contraction, one can substitute the cutoff at scale just
beyond the threshold; this proves bandwidth also for the full kernel.
Annularity in the open leg is key. -/
lemma contract_band_op [FourierTheory] (hp : 0 ≤ p) (ha : Band p a) (sa : ann p a)
    {x : Rad} (hx : Band p x) (k : Bool) (L : K) :
    PhaseBand p (3*p) (contract (op k L a) x) := by
  have b (t : ℝ) (ht : 2*p < t) :
      PhaseBand p (p+t) (contract (op k L a) x) := by
    have nt : ¬Price (-2*p) (mon (-t)) := by rw [price_mon_iff]; rarith [ht]
    have e : contract (cutOp k (mon (-t)) L a) x = contract (op k L a) x := by
      rw [cutOp, op, contract_add_left, contract_add_left,
        contract_weightCut ha sa hx (mon_pos _) nt]
    rw [← e]
    exact band_contract
      (band_cutOp hp ha (mon_pos _) (by rarith [hp, ht]) (Price.mon _) k L) hx.softZ
  obtain ⟨t, ht⟩ := exists_gt (2*p)
  refine phaseBand_iff_support.mpr ⟨(b t ht).lifts, (b t ht).support, fun ξ h => ?_⟩
  refine Price.close fun r hr => ?_
  exact ((phaseBand_iff_support.mp (b (-r-p) (by rarith [hr]))).2.2 ξ h).mono (by rarith)

/-! ## Open-leg kernels -/

def ket (k : Bool) (x y : Rad) := if k then pairS x y else pair x y

def result (k : Bool) (L : K) (x y z : Rad) :=
  contract (op k L (ket k x y)) z

lemma result_true : result true = af := rfl
lemma result_false : result false = afOrder := rfl

variable (k : Bool) {x y w z : Rad}

lemma ket_true (x y : Rad) :
    ket true x y = (2:KC)⁻¹ • (pair x y + pair y x) := pairS_eq ..

lemma ket_band (hx : Band p x) (hy : Band p y) : Band p (ket k x y) := by
  cases k
  · exact band_pair hx hy
  · rw [ket_true]
    exact ((band_pair hx hy).add (band_pair hy hx)).const_smul (2:KC)⁻¹

lemma ket_soft (hx : SoftZ x) (hy : SoftZ y) : SoftZ (ket k x y) := by
  obtain ⟨p,hp⟩ := hx
  obtain ⟨q,hq⟩ := hy
  have i := le_max_left p q
  have j := le_max_right p q
  exact (ket_band k (hp.mono i i) (hq.mono j j)).softZ

lemma ket_price (hx : Price p x) (hy : Price q y) : Price (p+q) (ket k x y) := by
  cases k
  · exact price_pair hx hy
  · have lo : Low 0 (2 : KC) := by rw [← KC.ofK_ofNat]; exact low_two.ofK
    rw [ket_true]
    exact (lo.inv.smul ((price_pair hx hy).add
      ((price_pair hy hx).mono (by rarith)))).mono (by rarith)

lemma ket_ann (hx : RadBand p x) (hy : RadBand p y) : ann p (ket k x y) := by
  intro v
  contrapose!
  intro hv
  have e : pair x y v = 0 :=
    not_ne_iff.mp fun h => hv (hx.annular _ (pair_ne_zero h).1)
  cases k
  · exact e
  · have e' : pair y x v = 0 :=
      not_ne_iff.mp fun h => hv (hy.annular _ (pair_ne_zero h).1)
    rw [ket_true, Pi.smul_apply, Pi.add_apply, e, e', add_zero, smul_zero]

lemma ket_helic (hx : helic x) (hy : helic y) : twinHelic (ket k x y) := by
  cases k
  · exact twinHelic_pair hx hy
  · rw [ket_true]
    exact helic_smul _ (helic_add (twinHelic_pair hx hy) (twinHelic_pair hy hx))

lemma ket_swap (x y : Rad) : ket k y x = twSwap (ket k x y) := by
  cases k
  · exact (twSwap_pair x y).symm
  · change pairS y x = _
    rw [pairS_comm]
    exact (twSwap_twSym _).symm

lemma ket_lifts {x y : X → Rad} (lx : LiftPacket x s) (ly : LiftPacket y s) :
    LiftPacket (fun t => ket k (x t) (y t)) s := by
  cases k
  · exact lifts_pair lx ly
  · simp only [ket_true]
    exact (LiftsOn.const (2:KC)⁻¹).smul ((lifts_pair lx ly).add (lifts_pair ly lx))

lemma ket_arc {x y : K → Rad} (ax : Arc x) (ay : Arc y) :
    Arc (fun t => ket k (x t) (y t)) := by
  cases k
  · exact arc_pair ax ay
  · simp only [ket_true]
    exact arc_pi_iff.mpr fun v =>
      (Arc.const (2:KC)⁻¹).smul' (((arc_pair ax ay).apply v).add ((arc_pair ay ax).apply v))

lemma result_helic (hx : ess x) (hy : ess y) (L : K) (z : Rad) : helic (result k L x y z) :=
  (op_helic (ket_soft k hx.1 hy.1).lifts (ket_helic k hx.2 hy.2) k L).contract z

lemma result_band [FourierTheory] (hp : 0 ≤ p) (hx : RadBand p x) (hy : RadBand p y)
    (hz : Band p z) (L : K) : Band (100*p) (result k L x y z) :=
  (contract_band_op hp (ket_band k hx.band hy.band) (ket_ann k hx hy) hz k L).mono
    (by rarith [hp]) (by rarith [hp])

lemma result_price (hp : 0 ≤ p) (hx : Band p x) (hy : Band p y) (hz : Band p z)
    {a b c : ℝ} (px : Price a x) (py : Price b y) (pz : Price c z)
    {L : K} (hL : Price 0 L) :
    Price (a+b+c - 100*p) (result k L x y z) := by
  have bnd := ket_band k hx hy
  exact (price_contract (op_lift bnd.softZ k L)
    (op_price hp bnd (ket_price k px py) k hL) hz pz).mono (by rarith [hp])

lemma result_arc {x y z : K → Rad} {L : K → K}
    (hx : ∀ t ∈ delta, Band p (x t)) (hy : ∀ t ∈ delta, Band p (y t))
    (hz : ∀ t ∈ delta, Band p (z t))
    (hL : Arc L) (ax : Arc x) (ay : Arc y) (az : Arc z) :
    Arc (fun t => result k (L t) (x t) (y t) (z t)) := by
  have h := fun t ht => (ket_band k (hx t ht) (hy t ht)).softZ
  exact arc_contract (op_arc (ket_arc k ax ay) h k hL) az
    (fun t ht => op_int (h t ht) _ _) (fun t ht => (hz t ht).integrableZ)

lemma result_lifts {x y z : X → Rad} {L : X → K}
    (hx : ∀ t ∈ s, Band p (x t)) (hy : ∀ t ∈ s, Band p (y t))
    (hz : ∀ t ∈ s, Band p (z t))
    (hL : LiftsOn L s) (ax : LiftPacket x s) (ay : LiftPacket y s) (az : LiftPacket z s) :
    LiftPacket (fun t => result k (L t) (x t) (y t) (z t)) s :=
  lifts_contract
    (op_lifts (fun t ht => ket_band k (hx t ht) (hy t ht)) (ket_lifts k ax ay) k hL)
    az (fun t ht => (hz t ht).support)

/-! ## Symmetries of matrix elements -/

lemma result_kip (hx : SoftZ x) (hy : SoftZ y) (hw : SoftZ w) (hz : SoftZ z) (L : K) :
    kip2 w (result k L x y z) = kip2 (pair w z) (op k L (ket k x y)) :=
  kip2_contract_eq (op_lift (ket_soft k hx hy) k L) hw.integrableZ hz.integrableZ

lemma kip_twSwap (ha : SoftZ a) (hb : Lifts b) :
    kip2 (twSwap a) (twSwap b) = kip2 a b := by
  obtain ⟨p, bp⟩ := ha
  have int : IntegrableZ (fun z => kip (a z) (b z)) volumeZ :=
    IntegrationTheory.integrableZ_volumeZ.mpr ⟨bp.lifts.kip hb,
      -p, fun z h => bp.support z (fun e => h (by simp only [e, kip_zero_left]))⟩
  rw [kip2, kip2, ← kOrth_swap.integralZ_comp int]
  refine integralZ_congr' fun z _ => ?_
  simp only [kip_pi]
  rw [Finset.sum_comm]
  rfl

lemma result_swap (hx : SoftZ x) (hy : SoftZ y) (hw : SoftZ w) (hz : SoftZ z) (L : K) :
    kip2 w (result k L x y z) = kip2 z (result k L y x w) := by
  have ketS := ket_soft k hx hy
  rw [result_kip k hx hy hw hz, result_kip k hy hx hz hw, ket_swap k x y, op_swap ketS.lifts,
    ← twSwap_pair w z, kip_twSwap (soft_pair hw hz) (op_lift ketS k L)]

lemma af_swap (hx : SoftZ x) (hy : SoftZ y) (hw : SoftZ w) (hz : SoftZ z) (L : K) :
    kip2 w (af L x y z) = kip2 z (af L x y w) := by
  rw [af_comm L x y w]
  exact result_swap true hx hy hw hz L

lemma result_kip_sym (hx : SoftZ x) (hy : SoftZ y) (hw : SoftZ w) (hz : SoftZ z) (L : K) :
    kip2 w (result k L x y z) = kip2 (ket k w z) (op k L (ket k x y)) := by
  cases k
  · exact result_kip false hx hy hw hz L
  · have e : kip2 w (result true L x y z) = kip2 z (result true L x y w) :=
      af_swap hx hy hw hz L
    rw [ket_true w z, kip2_smul_left, kip2_add_left, ← result_kip true hx hy hw hz,
      ← result_kip true hx hy hz hw, e, map_inv₀, map_ofNat, ← two_mul,
      inv_mul_cancel_left₀ two_ne_zero]

lemma result_adj (hx : SoftZ x) (hy : SoftZ y) (hw : SoftZ w) (hz : SoftZ z) (L : K) :
    conj (kip2 w (result k L x y z)) = kip2 x (result k L w z y) := by
  rw [result_kip_sym k hx hy hw hz, result_kip_sym k hw hz hx hy, kip2_conj_symm,
    op_adj (ket_soft k hx hy) (ket_soft k hw hz)]

lemma via_order (hx : ess x) (hy : ess y) (L : K) (z : Rad) :
    af L x y z = (2 : KC)⁻¹ • (afOrder L x y z + afOrder L y x z) := by
  change contract (op true L (ket true x y)) z = _
  rw [← op_fold L (ket_soft true hx.1 hy.1) (ket_helic true hx.2 hy.2)
    (twSwap_twSym _), ket_true, op_smul, op_add, contract_smul_left, contract_add_left]
  rfl

end

/-!
## Covariance and the log scale argument of AF

Proof of `AFTheory` (ADS qpack).
We handle symmetries uniformly through scaled pullbacks that conjugate
mixing. Contracting a leg is covariant because these pullbacks are unitary.
For dilations the weight produces a shift of the log scale.

The dependence on that argument is affine with a slope that simplifies
on the even subspace, since averaging `detSq / 2` in either leg against
the antipodal then gives the product of the energies.
-/

def rev (b : Bool) : Equiv.Perm (Fin 2) :=
  if b then Fin.revPerm else 1

def angle (b : Bool) (φ : K) : K := if b then -φ else φ

def onBoth (e : Sp → Sp) (p : Duo) : Duo := (e p.1, e p.2)

structure Pull (a : K) where
  e : Sp ≃ₗ[K] Sp
  w : Sp → KC
  flip : Bool
  pos : 0 < a
  jac : |LinearMap.det e.toLinearMap| = a^2
  norm : ∀ z, w z * conj (w z) = ↑(a^2)
  det : ∀ p, detSq (onBoth e p) = a^2 * detSq p
  point : ∀ θ φ p,
    onBoth e (mixPt θ φ p) = mixPt θ (angle flip φ) (onBoth e p)
  weight : ∀ θ φ p,
    w (mixPt θ φ p).1 * w (mixPt θ φ p).2 = w p.1 * w p.2

lemma hel_rev (b : Bool) (θ φ : K) (v : HH) (i j : Fin 2) :
    mixHel θ φ (fun k l => v (rev b k) (rev b l)) i j =
      mixHel θ (angle b φ) v (rev b i) (rev b j) := by
  cases b
  · rfl
  fin_cases i <;> fin_cases j <;>
    simp [rev, mixHel, angle, Mixer.Sweep.mixB_neg]

lemma kip_perm (σ : Equiv.Perm (Fin 2)) (v w : Fin 2 → KC) :
    kip (v ∘ σ) (w ∘ σ) = kip v w := by
  rw [kip_pi, kip_pi]
  exact Equiv.sum_comp σ (fun i => kip (v i) (w i))

lemma kip_int [IntegrationTheory] {x g : Rad} (hx : SoftZ x) (hg : Lifts g) :
    IntegrableZ (fun z => kip (x z) (g z)) volumeZ :=
  ⟨hx.integrableZ.lifts.kip (hg.mono (Set.subset_univ _)),
    hx.integrableZ.support.of_support (by intro z _ h; rw [h, kip_zero_left])⟩

namespace Pull

variable {a : K} (P : Pull a)

def rad (x : Rad) : Rad :=
  fun z => P.w z • (x (P.e z) ∘ rev P.flip)

def twin (f : Twin) : Twin :=
  fun p i => (P.w p.1 * P.w p.2) • (f (onBoth P.e p) (rev P.flip i) ∘ rev P.flip)

lemma twin_apply (f : Twin) (p : Duo) (i j : Fin 2) :
    P.twin f p i j =
      P.w p.1 * P.w p.2 * f (onBoth P.e p) (rev P.flip i) (rev P.flip j) := rfl

lemma pair_rad (x y : Rad) :
    pair (P.rad x) (P.rad y) = P.twin (pair x y) := by
  funext p i j
  exact mul_mul_mul_comm ..

lemma mix_twin (f : Twin) (θ φ : K) :
    mix (P.twin f) θ φ = P.twin (mix f θ (angle P.flip φ)) := by
  funext p i j
  have h (q : Duo) : P.twin f q =
      (P.w q.1 * P.w q.2) •
        (fun k l => f (onBoth P.e q) (rev P.flip k) (rev P.flip l)) := rfl
  rw [mix, h, mixHel_smul, P.weight, P.point, Pi.smul_apply, Pi.smul_apply, hel_rev]
  rfl

lemma afWeight_onBoth (L : K) (p : Duo) :
    afWeight (L-K.log a) (onBoth P.e p) = a^2 * afWeight L p := by
  rw [afWeight, P.det, afWeight, K.sqrt_mul (sq_nonneg _), K.sqrt_sq P.pos.le]
  rcases (detSq_nonneg p).eq_or_lt with h | h
  · simp [← h]
  rw [mul_left_comm 2 a, K.log_mul P.pos.ne'
    (mul_ne_zero two_ne_zero (K.sqrt_pos.mpr h).ne')]
  ring

include P in
lemma neSq : a^2 ≠ 0 := pow_ne_zero _ P.pos.ne'

-- Group contract dependencies for the AF results.

set_option linter.unusedSectionVars false

variable [ElemTheory] [ArcTheory] [IntegrationTheory] [LinChangeTheory] [KIPTheory]
  [GenericTheory] [TransferTheory] [FilterTheory] [PlaneTheory] [AFCutTheory]

lemma ket_rad (k : Bool) (x y : Rad) :
    ket k (P.rad x) (P.rad y) = P.twin (ket k x y) := by
  cases k
  · exact P.pair_rad ..
  rw [ket_true, pair_rad, pair_rad, ket_true]
  funext p i j
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, twin_apply]
  ring

lemma circle_angle {f : Twin} (l : Lifts f) (b : Bool) (θ : K) (p : Duo) :
    ∫ᶻ φ, mix f θ (angle b φ) p ∂circleZ = mixAvg f θ p := by
  cases b
  · exact (mixAvg_circle ..).symm
  · exact mixAvg_rev l θ p

lemma mixAvg_twin {f : Twin} (l : Lifts f) (θ : K) :
    mixAvg (P.twin f) θ = P.twin (mixAvg f θ) := by
  funext p i j
  simp only [mixAvg_circle (P.twin f), integralZ_apply, mix_twin, twin_apply]
  rw [integralZ_const_mul_c, ← circle_angle l P.flip θ, integralZ_apply, integralZ_apply]

lemma avg_twin {f : Twin} (l : Lifts f) (k : Bool) :
    avg k (P.twin f) = P.twin (avg k f) := by
  funext p i j
  simp only [avg_apply, mixAvg_twin P l, twin_apply]
  rw [← integralZ_const_mul_c]
  exact integralZ_congr' fun θ _ => by rw [← mul_sub, mul_smul_comm]

lemma op_twin {f : Twin} (l : Lifts f) (k : Bool) (L : K) :
    (↑(a^2) : KC) • op k L (P.twin f) = P.twin (op k (L-K.log a) f) := by
  rw [op, P.avg_twin l, op]
  funext p i j
  simp only [weightOp, Pi.add_apply, Pi.smul_apply, twin_apply,
    P.afWeight_onBoth, detHalf, P.det, mul_div_assoc (a^2),
    KC.smul_def, KC.ofK_mul, smul_eq_mul]
  ring

lemma contract_twin {f : Twin} (l : Lifts f) {x : Rad} (hx : SoftZ x) :
    contract (P.twin f) (P.rad x) = P.rad (contract f x) := by
  funext z i
  let g : Rad := fun y => f (P.e z, y) (rev P.flip i)
  have lg : Lifts g := (l.comp ((LiftsOn.const _).pair .id)
    (fun _ _ => Set.mem_univ _)).apply _
  have eq (y : Sp) :
      kip (P.rad x y) (P.twin f (z,y) i) =
        (P.w z * ↑(a^2)) * kip (x (P.e y)) (g (P.e y)) := by
    rw [rad, twin, kip_smul_left, kip_smul_right, kip_perm, ← P.norm y,
      ← mul_assoc, mul_comm (conj _), mul_assoc (P.w _)]
    rfl
  change ∫ᶻ y, kip (P.rad x y) (P.twin f (z,y) i) =
    P.w z * ∫ᶻ y, kip (x y) (g y)
  simp_rw [eq]
  rw [integralZ_const_mul_c, LinChangeTheory.volumeZ_comp_linearEquiv (kip_int hx lg),
    P.jac, KC.smul_def, KC.ofK_inv, mul_assoc, mul_inv_cancel_left₀]
  exact mt (KC.ofK_eq_zero _).mp P.neSq

theorem covariant (k : Bool) {x y z : Rad} (hx : SoftZ x) (hy : SoftZ y) (hz : SoftZ z)
    (L : K) :
    result k L (P.rad x) (P.rad y) (P.rad z) =
      (a^2)⁻¹ • P.rad (result k (L-K.log a) x y z) := by
  have s := ket_soft k hx hy
  rw [eq_inv_smul_iff₀ P.neSq, result, P.ket_rad, result]
  rw [← P.contract_twin (op_lift s _ _) hz, ← P.op_twin s.lifts, contract_smul_left]
  funext w i; exact KC.smul_def ..

theorem invariant (Q : Pull 1) (k : Bool) {x y z : Rad}
    (hx : SoftZ x) (hy : SoftZ y) (hz : SoftZ z) (L : K) :
    result k L (Q.rad x) (Q.rad y) (Q.rad z) = Q.rad (result k L x y z) := by
  rw [Q.covariant k hx hy hz]
  simp

end Pull

/-! ## Examples of covariant pullbacks -/

lemma mix_orth (θ φ : K) : KOrth (mixPt θ φ) :=
  Mixer.Sweep.pt_orth false θ φ

def inversion : Pull 1 where
  e := kOrth_antip.equiv
  w := fun _ => 1
  flip := true
  pos := one_pos
  jac := by rw [one_pow]; exact KOrth.abs_det kOrth_antip
  norm := fun _ => by simp
  det := fun p => by rw [one_pow, one_mul]; exact detSq_antip ..
  point := by
    intro θ φ p
    change _ = mixPt θ (-φ) (antip p.1, antip p.2)
    rw [mixPt_antip, neg_neg]
    rfl
  weight := fun _ _ _ => rfl

lemma flip_eq : rflip = inversion.rad := by
  funext x z; exact (one_smul KC _).symm

lemma det_ne {m : CMat 2} (hm : m.det.abs = 1) : m.det ≠ 0 := by
  intro h
  rw [h, KC.abs_zero] at hm
  exact zero_ne_one hm

def lor {m : CMat 2} (hm : m.det.abs = 1) : Pull 1 where
  e := spMatEquiv (det_ne hm)
  w := fun _ => 1
  flip := false
  pos := one_pos
  jac := by rw [one_pow]; exact abs_det_spMatEquiv _ hm
  norm := fun _ => by simp
  det := fun p => by rw [one_pow, one_mul]; exact detSq_spMat hm ..
  point := fun θ φ p => (mixPt_spMat θ φ m p).symm
  weight := fun _ _ _ => rfl

lemma inv_det {m : CMat 2} (hm : m.det.abs = 1) : m⁻¹.det.abs = 1 := by
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, KC.abs_inv, hm, inv_one]

lemma lor_eq {m : CMat 2} (hm : m.det.abs = 1) :
    rlor m = (lor (inv_det hm)).rad := by
  funext x z; exact (one_smul KC _).symm

lemma q_det (r : KS3) : (qmat r).det.abs = 1 := by rw [det_qmat_one, KC.abs_one]

lemma spin_eq (r : KS3) : rspin r = (lor (q_det r⁻¹)).rad := by
  funext x z; exact (one_smul KC _).symm

lemma sqrt_four {a : K} (ha : 0 < a) : K.sqrt a ^ 4 = a^2 := by
  rw [show 4 = 2*2 from rfl, pow_mul, K.sq_sqrt ha.le]

def dil {a : K} (ha : 0 < a) : Pull a where
  e := LinearEquiv.smulOfNeZero K Sp _ (K.sqrt_pos.mpr ha).ne'
  w := fun _ => a
  flip := false
  pos := ha
  jac := by
    change |LinearMap.det (K.sqrt a • (LinearMap.id : Sp →ₗ[K] Sp))| = _
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one,
      show Module.finrank K Sp = 4 by simp [Sp], sqrt_four ha, abs_sq]
  norm := fun _ => by rw [KC.conj_ofK, KC.ofK_pow, sq]
  det := fun p => by rw [← sqrt_four ha]; exact detSq_smul ..
  point := fun θ φ p => ((mix_orth θ φ).linear.map_smul (K.sqrt a) p).symm
  weight := fun _ _ _ => rfl

lemma dil_eq {a : K} (ha : 0 < a) : rdil a = (dil ha).rad := by
  funext x z i; exact KC.smul_def ..

def invariant (q : Sp → K) : Prop :=
  ∀ θ φ p, q (mixPt θ φ p).1 + q (mixPt θ φ p).2 = q p.1 + q p.2

def chirp {q : Sp → K} (hq : invariant q) : Pull 1 where
  e := .refl ..
  w := fun z => KC.phase (q z)
  flip := false
  pos := one_pos
  jac := by simp
  norm := fun z => by rw [KC.conj_phase, ← KC.phase_add]; simp
  det := fun _ => by rw [one_pow, one_mul]; rfl
  point := fun _ _ _ => rfl
  weight := fun _ _ _ => by rw [← KC.phase_add, ← KC.phase_add, hq]

lemma invariant.add {q r : Sp → K} (hq : invariant q) (hr : invariant r) :
    invariant (fun z => q z + r z) := by
  intro θ φ p
  rw [add_add_add_comm, hq, hr, add_add_add_comm]

lemma invariant.mul {q : Sp → K} (hq : invariant q) (c : K) :
    invariant (fun z => c * q z) := by
  intro θ φ p
  rw [← mul_add, hq, mul_add]

lemma invariant_quad (m : CMat 2) :
    invariant (fun z => (z ⬝ᵥ spMat m z) / 4) := by
  intro θ φ p
  have h := mix_orth θ φ p (spMat m p.1, spMat m p.2)
  rw [mixPt_spMat, pairZ_prod, pairZ_prod] at h
  simp only [pairZ_eq_dot] at h
  rw [← add_div, h, add_div]

lemma invariant_erg : invariant erg := by
  have h := invariant_quad 1
  simp only [one_spMat] at h
  exact h

lemma shift_eq (t : K) : rshift t = (chirp (invariant_erg.mul t)).rad := rfl

lemma invariant_sigma (b : Fin 3 → K) : invariant (fun z => (z ⬝ᵥ spSigma b z) / 4) := by
  rw [spSigma_eq]
  exact invariant_quad _

lemma chirp_eq (t : K) (b : Fin 3 → K) :
    rchirp t b = (chirp ((invariant_erg.mul t).add (invariant_sigma b))).rad := rfl

/-! ## Affine dependence -/

lemma weight_shift (L t : K) (p : Duo) :
    afWeight (L+t) p = afWeight L p + t * detHalf p := by
  rw [afWeight, afWeight, detHalf]
  ring

lemma af_shift (L t : K) (x y z : Rad) :
    af (L+t) x y z =
      af L x y z + (↑t : KC) • contract (weightOp detHalf (pairS x y)) z := by
  rw [af, af, ← contract_smul_left, ← contract_add_left]
  congr 1
  funext p i j
  simp only [afOp, weightOp, Pi.add_apply, Pi.smul_apply, weight_shift,
    KC.smul_def, smul_eq_mul, KC.ofK_mul, KC.ofK_add]
  ring

lemma affine (x y z : Rad) (L : K) :
    af L x y z = af 0 x y z + L • (af 1 x y z - af 0 x y z) := by
  have h := af_shift 0 1 x y z
  rw [zero_add, KC.ofK_one, one_smul] at h
  rw [h, add_sub_cancel_left]
  have g := af_shift 0 L x y z
  rw [zero_add] at g
  rw [g]
  congr 1
  funext w i
  exact (KC.smul_def ..).symm

lemma detHalf_antip (v w : Sp) :
    detHalf (v,w) + detHalf (v, antip w) = 2 * (erg v * erg w) := by
  simp only [detHalf, detSq, normSq_spdet, erg_antip]
  by_cases h : w = 0
  · rw [h, show erg 0 = 0 by simp [erg]]; simp
  rw [dir_antip h, show ((-dir w : KS2) : Fin 3 → K) = -(dir w : Fin 3 → K) by rfl,
    dotProduct_neg]
  ring

lemma mAd_one (x : Rad) (v : Sp) :
    mADens 1 x v = erg v • x v := by
  rw [mADens, Pi.one_apply, one_smul]

lemma weight_pairS (x y : Rad) :
    weightOp detHalf (pairS x y) =
      (2 : KC)⁻¹ • (weightOp detHalf (pair x y) + weightOp detHalf (pair y x)) := by
  rw [pairS_eq]
  funext p
  simp only [weightOp, Pi.smul_apply, Pi.add_apply]
  rw [smul_comm, smul_add]

lemma leg_even {x y : Rad} (ey : rflip y = y) (v : Sp) (i : Fin 2) :
    let g : Rad := fun w => weightOp detHalf (pair x y) (v,w) i
    g + rflip g = (2 : KC) •
      (fun w => pair (mADens 1 x) (mADens 1 y) (v,w) i) := by
  funext w j
  have h : y (antip w) j.rev = y w j := congrFun (congrFun ey w) j
  simp only [rflip, weightOp, pair, mAd_one, Pi.add_apply, Pi.smul_apply, h]
  rw [← add_smul, detHalf_antip]
  simp only [KC.smul_def, smul_eq_mul, KC.ofK_mul, KC.ofK_ofNat]
  ring

-- Group contract dependencies for the AF results.

set_option linter.unusedSectionVars false

variable [ElemTheory] [ArcTheory] [IntegrationTheory] [LinChangeTheory] [KIPTheory]
  [GenericTheory] [TransferTheory] [FilterTheory] [PlaneTheory] [AFCutTheory]

lemma kip_flip {z g : Rad} (hz : SoftZ z) (l : Lifts g) :
    kip2 (rflip z) (rflip g) = kip2 z g :=
  (integralZ_congr' fun w _ =>
    kip_perm Fin.revPerm (z (antip w)) (g (antip w))).trans
    (kOrth_antip.integralZ_comp (kip_int hz l))

lemma slope_even {x y z : Rad} (hx : SoftZ x) (hy : SoftZ y) (hz : SoftZ z)
    (ey : rflip y = y) (ez : rflip z = z) :
    contract (weightOp detHalf (pair x y)) z =
      kip2 z (mADens 1 y) • mADens 1 x := by
  rw [← contract_pair]
  funext v i
  let g : Rad := fun w => weightOp detHalf (pair x y) (v,w) i
  have lg : Lifts g :=
    ((lifts_detHalf.smul (lifts_pair' hx.lifts hy.lifts)).comp
      ((LiftsOn.const v).pair .id) (fun _ _ => Set.mem_univ _)).apply i
  have q := kip_flip hz lg
  rw [ez] at q
  apply mul_left_cancel₀ (two_ne_zero' KC)
  rw [contract, contract, ← kip2_smul_right z _ (fun w => pair _ _ (v,w) i),
    ← leg_even ey, kip2_add_right, q, two_mul]

lemma shift_even {x y z : Rad} (hx : SoftZ x) (hy : SoftZ y) (hz : SoftZ z)
    (ex : rflip x = x) (ey : rflip y = y) (ez : rflip z = z) (L t : K) :
    af (L+t) x y z =
      af L x y z + (t/2) • (kip2 z (mADens 1 y) • mADens 1 x +
        kip2 z (mADens 1 x) • mADens 1 y) := by
  rw [af_shift, weight_pairS, contract_smul_left, contract_add_left,
    slope_even hx hy hz ey ez, slope_even hy hx hz ex ez, smul_smul]
  congr 1
  funext v i
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, Pi.smul_apply,
    KC.smul_def, KC.ofK_div, KC.ofK_ofNat, div_eq_mul_inv]

/-! ## Provider -/

variable [FourierTheory]

lemma laws (k : Bool) : AFLaws (result k) where
  helic := result_helic k
  band hp := result_band k hp
  price hp := result_price k hp
  arc := result_arc k
  lifts := result_lifts k
  rflip hx hy hz L := by rw [flip_eq]; exact inversion.invariant k hx hy hz L
  rspin hx hy hz L r := by rw [spin_eq]; exact Pull.invariant _ k hx hy hz L
  rshift hx hy hz L t := by rw [shift_eq]; exact Pull.invariant _ k hx hy hz L
  rlor hx hy hz L _ hm := by rw [lor_eq hm]; exact Pull.invariant _ k hx hy hz L
  rchirp hx hy hz L t b := by rw [chirp_eq]; exact Pull.invariant _ k hx hy hz L
  rdil hx hy hz L _ ha := by rw [dil_eq ha]; exact Pull.covariant _ k hx hy hz L

omit [Zoom] in
lemma provider : AFTheory where
  lifts_mixFM_integrand := by
    intro _ X R _ s a p ha l
    exact kp_eval (s := {u : X × K × Duo | u.1 ∈ s ∧ u.2.1 ∈ Set.uIcc 0 K.pi})
      (a := fun u => a u.1) (k := false) (θ := fun u => u.2.1) (z := fun u => u.2.2)
      (le_max_left 0 p)
      (fun _ h => (ha _ h.1).mono (le_max_right ..) (le_max_right ..))
      (pull l (.fst .id) (fun _ h => h.1))
      (.fst (.snd .id)) (fun _ h => h.2) (.snd (.snd .id))
  band_mixFM _ ha := avg_band_kernel ha false
  mixAvg_reflect ha := mixAvg_reflect' ha.lifts
  mixFM_eq := fold
  lifts_afWeight := lifts_weight (L := Prod.fst) (z := Prod.snd) (.fst .id) (.snd .id)
  kip2_contract ha hw hz := kip2_contract_eq ha hw.integrableZ hz.integrableZ
  afO_swap := result_swap false
  afO_conj := result_adj false
  kip2_af_swap := af_swap
  kip2_af_conj := result_adj true
  af_eq_order := via_order
  af_affine := affine
  af_addL_even := shift_even
  af_laws := laws true
  afOrder_laws := laws false

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Pack.AF.provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.AF
