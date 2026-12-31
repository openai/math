module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIOperator
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.AF
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIFogPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APILogMeasure
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIStrong
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIQuartic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIThroughBridge

/-!
# Strong column estimates (ADS qpack)

Proof of `StrongTheory`.
We give estimates on the radial integral from axis and cone control,
including tails when the axis itself has cancellation. Then we evaluate
the integral on the model Bessel waves and compare with the actual pairing.
This gives the two types of leading terms: a plane symbol multiplier and
(to high accuracy) the AF kernel. See `Scene.same` and `Scene.sep` for
these results. Finally we reassemble the reflecting expressions and deduce
the strong column estimates in action norm.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Strong

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped RealArith

open ZoomCalc Mixer KSpin
open scoped ComplexConjugate

variable [Zoom]

def along (f : K → K → KC) (T : K) : KC :=
  (2 : K)⁻¹ • ∫ᶻ s in 0..T, fog f s

structure Axis (p : ℝ) (f : K → K → KC) : Prop where
  hol (s : K) : Hol (f s) (disc p 0)
  even (s t : K) : f s (-t) = f s t
  lift : Lifts (fog f)

lemma price_half {x : KC} {a : ℝ} (h : Price a x) : Price a ((2 : K)⁻¹ • x) :=
  (AF.low_two.inv.smul h).mono (by simp)

/-! ## Axis, cone and tail -/

section

variable {p a c : ℝ}

namespace Axis

open Set

variable {f g : K → K → KC} {T S : K}
variable [ArcTheory] [GenericTheory] [IntegrationTheory]

lemma basic (hf : Axis p f) (pf : ∀ s t, Price a (f s t)) (hT : 0 ≤ T) :
    Price (a - 2*p) (along f T) :=
  price_half <| price_logMeasure le_rfl hT (hf.lift.mono (subset_univ _)) fun s _ =>
    price_t_fog (hf.hol s) (fun _ _ => pf ..) le_rfl (fun _ => hf.even ..)
      fun l => ((l.pow 2).inv.smul (pf ..)).mono (by rw [Nat.cast_ofNat]; rarith [])

lemma compare (hf : Axis p f) (hg : Axis p g) (hT : 0 ≤ T)
    (pa : ∀ s ∈ Icc 0 T, ∀ t ∈ disc p 0, Price a (f s t - g s t)) (h : c ≤ a - 2*p)
    (pc : ∀ s ∈ Icc 0 T, Low p s → Price c ((s^2)⁻¹ • (f s s - g s s))) :
    Price c (along f T - along g T) := by
  rw [along, along, ← smul_sub, ← integralZ_sub]
  refine price_half (price_logMeasure le_rfl hT ((hf.lift.sub hg.lift).mono (subset_univ _)) ?_)
  rw [uIcc_of_le hT]
  exact fun s hs => price_t_fog_sub (hf.hol _) (hg.hol _) (pa s hs) h
    (fun _ => by rw [hf.even, hg.even]) (pc s hs)

omit [GenericTheory] [IntegrationTheory] in
lemma iter_map {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {j : K → A} (h : Hol j (disc p 0)) (L : A →ₗ[K] KC) :
    iterZ 2 (fun t => L (j t)) 0 1 = L (iterZ 2 j 0 1) := by
  refine (difZ_congr ?_ 1).trans
    (((h.at_disc mem_disc_self).holAt_difZ_const 1).difZ_linear L 1)
  filter_upwards [mem_nhdsZ.mpr (NearZ.disc p (0 : K))] with t ht
  exact (h.at_disc ht).difZ_linear L 1

omit [GenericTheory] [IntegrationTheory] in
lemma split (hf : Axis p f) (s : K) :
    fog f s =
      (-2 : K) • iterZ 2 (fun t => s⁻¹ • f s t) 0 1 -
      s⁻¹ • (4/s^2) • (f s 0 - f s s) := by
  have it := iter_map (hf.hol s) (s⁻¹ • (LinearMap.id : KC →ₗ[K] KC))
  simp only [LinearMap.smul_apply, LinearMap.id_apply] at it
  rw [fog, smul_sub, it, smul_comm]

omit [GenericTheory] [IntegrationTheory] in
lemma price_two {j : K → KC} (h : Hol j (disc p 0)) (q : ∀ t, Price a (j t)) :
    Price (a-2*p) (iterZ 2 j 0 1) :=
  ((h.hol_difZ_const (.disc _ _) 1).price_difZ_disc
    (fun _ ht => h.price_difZ_disc (fun t _ => q t) ht .one)
    mem_disc_self .one).mono (by rarith [])

lemma tail {r b : ℝ} (hf : Axis p f) (l : Lifts (Function.uncurry f))
    (hT : 0 < T) (le : T ≤ S) (pt : Low r T)
    (pf : ∀ s t, Price a (f s t))
    (ptail : ∀ t, Price b (∫ᶻ s in T..S, s⁻¹ • f s t))
    (hb : c ≤ b-2*p) (ha : c ≤ a-2*r) :
    Price c (along f S - along f T) := by
  rw [along, along, ← smul_sub, ← IntegrationTheory.boxZ_add_k
    (b := T) (hf.lift.mono (subset_univ _)), add_sub_cancel_left]
  refine price_half ?_
  rw [funext hf.split, integralZ_sub, integralZ_smul]
  have pos : ∀ s ∈ uIcc T S, T ≤ s := fun _ h => ((uIcc_of_le le) ▸ h : _ ∈ Icc T S).1
  have ne := fun s h => (hT.trans_le (pos s h)).ne'
  have lf (g : K → K) (lg : LiftsOn g (uIcc T S)) :
      LiftsOn (fun s => f s (g s)) (uIcc T S) :=
    l.comp (.pair .id lg) (fun _ _ => mem_univ _)
  apply Price.sub
  · have hol := fun (s : K) (_ : s ∈ (boxZ T S).set) =>
      (Hol.const s⁻¹).smul (hf.hol s)
    have int (t) (_ : t ∈ disc p 0) : IntegrableZ (fun s => s⁻¹ • f s t) (boxZ T S) := by
      apply LiftsOn.integrableZ
      rw [boxZ_set_k]
      exact (LiftsOn.id.inv ne).smul (lf _ (.const t))
    rw [← iter_integral_disc hol int]
    have := price_two (hol_integralZ hol int) ptail
    exact ((Price.ofNat 2).neg.smul this).mono (by rwa [zero_add])
  · apply price_logMeasure hT.le (hT.le.trans le)
    · exact (LiftsOn.id.inv ne).smul
        (((LiftsOn.const _).div (LiftsOn.id.pow 2) (fun s h => pow_ne_zero _ (ne s h))).smul
          ((lf _ (.const 0)).sub (lf _ .id)))
    · intro s hs
      rw [smul_inv_smul₀ (ne s hs)]
      have ps : Low r s := pt.of_abs_le (by
        rw [abs_of_pos hT]; exact (pos s hs).trans (le_abs_self _))
      exact (((Price.ofNat 4).div (ps.pow 2)).smul ((pf ..).sub (pf ..))).mono
        (by rw [Nat.cast_ofNat]; rarith [ha])

end Axis

/-! ## Support, without requiring a frequency cutoff -/

def Holds (p : ℝ) (f : Twin) : Prop := ∀ z : Duo, f z ≠ 0 → Price (-p) z

lemma Holds.sub {f g : Twin} (hf : Holds p f) (hg : Holds p g) : Holds p (f-g) := by
  intro z h
  contrapose! h
  exact sub_eq_zero.mpr ((not_imp_comm.mp (hf z) h).trans (not_imp_comm.mp (hg z) h).symm)

lemma Holds.weight {f : Twin} (hf : Holds p f) (m : Duo → K) : Holds p (weightOp m f) :=
  fun z h => hf z (fun e => h (by rw [weightOp, e, smul_zero]))

lemma card_duo : Nat.card (Cart.Index Duo) = 8 := by
  change Nat.card (Cart.Index Sp ⊕ Cart.Index Sp) = _
  simp [Nat.card_sum, Sp, card_index_pi_k]

lemma disc_price {t : K} (h : t ∈ disc p 0) : Price p t :=
  High.price (by rwa [mem_disc, sub_zero] at h)

lemma J_mul (r t : K) : Plane.J (r * (↑t : KC).abs) = Plane.J (t*r) := by
  rw [KC.abs_ofK, mul_comm t]
  rcases abs_choice t with h | h
  · rw [h]
  · rw [h, mul_neg, Plane.J_neg]

section

variable [IntegrationTheory] {f : Twin}

lemma Holds.int (h : Holds p f) (l : Lifts f) : IntegrableZ f volumeZ :=
  IntegrationTheory.integrableZ_volumeZ.mpr ⟨l, -p, h⟩

lemma Holds.knorm (h : Holds p f) (l : Lifts f) (pf : Price a f) :
    Price (a - 4*p) (knorm2 f) := by
  have b := IntegrationTheory.price_volumeZ (p := -p) (l.pairZ l)
    (fun z => (pf z).pairZ (pf z))
    (fun z h' => h z (fun e => h' (by rw [e, pairZ_zero_left])))
  rw [card_duo, Nat.cast_ofNat] at b
  exact b.sqrt.mono (by rarith [])

end

/-! ## The Bessel model on an axis

`r` is the plane radius in the second direction; `v s` incorporates the
dependence on the first angle parameter. Against any soft bra, this
model satisfies the regularity of `Axis`; its along integral is just
pairing against the `vector` below.
-/

structure Radius (p : ℝ) (r : Duo → K) : Prop where
  lift : Lifts r
  price {z : Duo} (hz : Price (-p) z) : Price (-(2*p)) (r z)

structure Model (p : ℝ) (r : Duo → K) (v : K → Twin) : Prop where
  rad : Radius p r
  lift : Lifts (Function.uncurry v)
  holds (s : K) : Holds p (v s)
  price (s : K) : Price (-2*p) (v s)

def bessel (r : Duo → K) (t : K) : Duo → K := fun z => Plane.J (t * r z)

def wave (r : Duo → K) (v : K → Twin) (b : Twin) (s t : K) :=
  kip2 b (weightOp (bessel r t) (v s))

def num (r : Duo → K) (v : K → Twin) (s : K) :=
  weightOp (fun z => 2 * Plane.hWave (r z) s) (v s)

def vector (r : Duo → K) (v : K → Twin) (T : K) : Twin :=
  fun z => ∫ᶻ s in 0..T, num r v s z

-- Group contract dependencies.

set_option linter.unusedSectionVars false

variable [ElemTheory] [ArcTheory] [IntegrationTheory] [LinChangeTheory] [KIPTheory]
  [GenericTheory] [TransferTheory] [FilterTheory] [PlaneTheory]

open Set

section

variable {r : Duo → K} {v : K → Twin} {b : Twin}

lemma hol_J {u : K} (h : Price (-p) u) : Hol (fun t => Plane.J (t*u)) (disc p 0) := by
  intro x hx m
  have hp (t) (ht : t ∈ delta) := (disc_price (m ht)).ofK
  exact (PlaneTheory.arc_J hx.ofK (fun t ht => (hp t ht).sub (hp 0 zero_mem_delta)) h).congr
    (fun _ _ => J_mul ..)

lemma price_J (u : K) : Price 0 (Plane.J u) :=
  Price.one.of_abs_le (by rw [abs_one]; exact PlaneTheory.abs_J u)

lemma Radius.lift_bessel (hr : Radius p r) : Lifts (Function.uncurry (bessel r)) :=
  PlaneTheory.lifts_J.comp
    ((LiftsOn.fst .id).mul (hr.lift.comp (.snd .id) (fun _ _ => mem_univ _)))
    (fun _ _ => mem_univ _)

lemma price_weight_bessel {f : Twin} (pf : Price a f) (r : Duo → K) (t : K) :
    Price a (weightOp (bessel r t) f) :=
  fun z => ((price_J _).smul (pf z)).mono (by simp)

lemma lift_right {Y R Z S : Type} [Reps Y R] [Reps Z S]
    {g : K → Y → Z} (l : Lifts (Function.uncurry g)) (y : Y) :
    Lifts (fun t => g t y) :=
  l.comp (.pair .id (.const y)) (fun _ _ => mem_univ _)

lemma lift_fiber {Y S D R : Type} [Reps Y S] [Reps D R] {g : K → D → Y}
    (l : Lifts (Function.uncurry g)) (t : K) : Lifts (g t) :=
  l.comp (.pair (.const t) .id) (fun _ _ => mem_univ _)

lemma lift_integral {h : K → Twin} (l : Lifts (Function.uncurry h)) (T : K) :
    Lifts (fun z => ∫ᶻ s in 0..T, h s z) :=
  LiftsOn.integralZ_finite (l.comp (.pair (.snd .id) (.fst .id)) (fun _ _ => mem_univ _))

namespace Model

variable (M : Model p r v)
include M

lemma lift_weight (s t : K) : Lifts (weightOp (bessel r t) (v s)) :=
  (lift_fiber M.rad.lift_bessel t).smul (lift_fiber M.lift s)

lemma price_wave (hb : SoftZ b) (pb : Price a (knorm2 b)) (s t : K) :
    Price (a-6*p) (wave r v b s t) := by
  have h := (M.holds s).weight (bessel r t)
  have l := M.lift_weight s t
  exact (hb.integrableZ.price_kip2 (h.int l) pb
    (h.knorm l (price_weight_bessel (M.price s) r t))).mono (by rarith [])

lemma lift_num : Lifts (Function.uncurry (num r v)) :=
  ((LiftsOn.const _).mul (PlaneTheory.lifts_hWave.comp
    (.pair (M.rad.lift.comp (.snd .id) (fun _ _ => mem_univ _)) (.fst .id))
    (fun _ _ => mem_univ _))).smul M.lift

lemma holds_num (s : K) : Holds p (num r v s) :=
  (M.holds s).weight _

lemma lift_vector (T : K) : Lifts (vector r v T) := lift_integral M.lift_num T

lemma holds_vector (T : K) : Holds p (vector r v T) := by
  intro z h
  contrapose! h
  exact (integralZ_congr' (g := fun _ => 0) (fun s _ =>
    not_imp_comm.mp (M.holds_num s z) h)).trans (integralZ_zero _)

lemma kip_vector (l : Lifts b) (T : K) :
    kip2 b (vector r v T) = ∫ᶻ s in 0..T, kip2 b (num r v s) := by
  refine KIPTheory.kip2_integralZ l (M.lift_num.mono (subset_univ _))
    (SupportFamilyZ.uncurry_of_compact ?_ (MeasureZ.compact_set _))
  obtain ⟨u, hu, hu'⟩ := exists_compactZ_of_price (A := Duo) (-p)
  exact ⟨u, hu, subset_univ _, fun s _ z _ h => hu' z (M.holds_num s z h)⟩

def entry (r : Duo → K) (v : K → Twin) (b : Twin) (z : Duo) (s t : K) :=
  kip (b z) (weightOp (bessel r t) (v s) z)

lemma int_entry (hb : SoftZ b) (s t : K) :
    IntegrableZ (fun z => entry r v b z s t) volumeZ :=
  ⟨hb.integrableZ.lifts.kip ((M.lift_weight s t).mono (subset_univ _)),
    hb.integrableZ.support.of_support (by intro z _ h; rw [entry, h, kip_zero_left])⟩

omit M in
lemma entry_eq (b : Twin) (z : Duo) (s : K) :
    entry r v b z s = fun t => Plane.J (t * r z) • kip (b z) (v s z) :=
  funext fun _ => kip_real_right ..

lemma hol_entry (b : Twin) (z : Duo) (s : K) :
    Hol (entry r v b z s) (disc (2*p) 0) := by
  rw [entry_eq]
  by_cases h : v s z = 0
  · simp only [h, kip_zero_right, smul_zero]; exact .const _
  exact (hol_J (M.rad.price (M.holds s z h))).smul (.const _)

omit M in
lemma iter_J (u : K) (c : KC) :
    iterZ 2 (fun t => Plane.J (t*u) • c) 0 1 = (-u^2/2) • c := by
  obtain ⟨q,hq⟩ := PriceFinite.exists_price u
  have j := hol_J (p := -q) (by rwa [neg_neg] : Price (- -q) u)
  have h := Axis.iter_map j (LinearMap.toSpanSingleton K KC c)
  rw [PlaneTheory.iterZ_two_J] at h
  exact h

omit M in
lemma fog_entry (b : Twin) (z : Duo) (s : K) :
    fog (entry r v b z) s = (2 : K) • kip (b z) (num r v s z) := by
  rw [fog, entry_eq, iter_J]
  beta_reduce
  rw [zero_mul, PlaneTheory.J_zero, num, weightOp, kip_real_right,
    ← sub_smul, smul_smul, smul_smul, ← sub_smul, smul_smul, smul_smul]
  congr 1
  rw [Plane.hWave]
  by_cases h : s = 0
  · simp [h]
  field_simp
  ring

lemma fog_wave (hb : SoftZ b) (s : K) :
    fog (wave r v b) s = (2 : K) • kip2 b (num r v s) := by
  change fog (fun s t => ∫ᶻ z, entry r v b z s t) s = _
  rw [fog_integral (fun z _ => M.hol_entry b z s) (fun t _ => M.int_entry hb s t)]
  simp only [fog_entry, integralZ_smul]
  rfl

lemma along_wave (hb : SoftZ b) (T : K) :
    along (wave r v b) T = kip2 b (vector r v T) := by
  rw [along, funext (M.fog_wave hb), integralZ_smul, inv_smul_smul₀ two_ne_zero,
    M.kip_vector hb.lifts]

lemma axis (hb : SoftZ b) : Axis (2*p) (wave r v b) where
  hol s := hol_integralZ (fun z _ => M.hol_entry b z s) (fun t _ => M.int_entry hb s t)
  even s t := by
    have e : bessel r (-t) = bessel r t :=
      funext fun z => by rw [bessel, bessel, neg_mul, Plane.J_neg]
    rw [wave, wave, e]
  lift := by
    rw [funext (M.fog_wave hb)]
    exact (LiftsOn.const _).smul <|
      KIPTheory.liftsOn_kip2 (p := -p) (f := fun _ => b) (g := num r v)
        (hb.lifts.comp (.snd .id) (fun _ _ => mem_univ _))
        (M.lift_num.mono (subset_univ _)) (fun s _ z _ => M.holds_num s z)

end Model

/-! ## Common chart: radial integral -/

section

lemma near_icc {x y z : K} (h : x < y) (g : y < z) :
    NearZ y (Icc x z) := by
  have hd := lt_min (sub_pos.mpr h) (sub_pos.mpr g)
  obtain ⟨q,hq⟩ := exists_exact hd.ne'
  refine (NearZ.disc q _).mono fun w hw => ?_
  have b := (mem_disc.mp hw).abs_lt hq.low
  rw [abs_of_pos hd] at b
  have l := (neg_le_abs (w-y)).trans (b.le.trans (min_le_left ..))
  have u := (le_abs_self (w-y)).trans (b.le.trans (min_le_right ..))
  rw [neg_sub] at l
  exact ⟨sub_le_sub_iff_left _ |>.mp l, by simpa using u⟩

variable {Y R : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]

lemma chain {f : K → K} {x u : K} {g : K → Y} {y : Y}
    (hf : HasDifZ f x 1 u) (hg : HasDifZ g (f x) 1 y) :
    HasDifZ (fun t => g (f t)) x 1 (u • y) := by
  have h := hf.limZ_value.sub (.const (f x))
  rw [sub_self] at h
  rw [hasDifZ_iff_limZ]
  refine (hf.limZ.smul (hg.limZ_slopeZ.comp h.tendsto)).congr (Filter.Eventually.of_forall ?_)
  intro t
  beta_reduce
  rw [smul_eq_mul, mul_smul, smul_slopeZ, smul_eq_mul, mul_one, add_sub_cancel]

variable [Reps Y R] [AddCommGroup R] [Module ℝ R] [RepsCart Y R]

lemma substitute {x y : K} (h : x ≤ y) {g d : K → K} (hg : Lifts g) (ld : Lifts d)
    (dif : ∀ t, HasDifZ g t 1 (d t)) (mono : StrictMono g)
    {f : K → Y} (hf : LiftsOn f (uIcc (g x) (g y))) :
    ∫ᶻ t in x..y, d t • f (g t) = ∫ᶻ s in g x..g y, f s := by
  let F (t : K) := ∫ᶻ s in g x..t, f s
  have map : MapsTo g (uIcc x y) (uIcc (g x) (g y)) := by
    rw [uIcc_of_le h, uIcc_of_le (mono.monotone h)]
    exact fun _ ht => ⟨mono.monotone ht.1, mono.monotone ht.2⟩
  have sub {z} (hz : z ∈ uIcc x y) : uIcc (g x) (g z) ⊆ uIcc (g x) (g y) :=
    uIcc_subset_uIcc_left (map hz)
  have lg := hg.mono (subset_univ (uIcc x y))
  have l : LiftsOn (fun t => F (g t)) (uIcc x y) :=
    IntegrationTheory.liftsOn_boxZ (.const _) lg (hf.comp (.snd .id)
      fun _ ht => sub ht.1 (by simpa only [boxZ_set_k] using ht.2))
  refine (IntegrationTheory.integralZ_eq_sub l
    ((ld.mono (subset_univ _)).smul (hf.comp lg map)) ?_).trans ?_
  · intro z hz
    have sz := sub (uIoo_subset_uIcc_self hz)
    rw [uIoo_of_le h] at hz
    exact chain (dif z) (IntegrationTheory.hasDifZ_primitive hf sz (by
      rw [uIcc_of_le (mono.monotone h)]
      exact near_icc (mono hz.1) (mono hz.2)))
  · exact sub_eq_of_eq_add' (IntegrationTheory.boxZ_add_k
      (hf.mono (union_subset (sub left_mem_uIcc) Subset.rfl))).symm

end

variable [MixerTheory] {u : K} {U : ℝ}

def beta (u s : K) := bend false (u*s)
def stop (u : K) := 2/u
def den (u s : K) := 1 + (u*s/2)^2
def jac (u s : K) := u * (den u s)⁻¹

lemma den_pos (u s : K) : 0 < den u s :=
  add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)

lemma jac_pos (hu : 0 < u) (s : K) : 0 < jac u s :=
  mul_pos hu (inv_pos.mpr (den_pos ..))

lemma lifts_jac (u : K) : Lifts (jac u) := by
  have l : Lifts (den u) := (LiftsOn.const 1).add
    ((((LiftsOn.const u).mul .id).div (.const _) (fun _ _ => two_ne_zero)).pow _)
  exact (LiftsOn.const _).mul (l.inv fun _ _ => (den_pos ..).ne')

lemma beta_sin (u s : K) : K.sin (beta u s) = s * jac u s := by
  rw [beta, bend_laws.sin_false, div_eq_mul_inv, jac]
  change u*s*(den u s)⁻¹ = _
  rw [mul_comm u s, mul_assoc]

lemma stop_pos (hu : 0 < u) : 0 < stop u := div_pos zero_lt_two hu

lemma beta_zero (u : K) : beta u 0 = 0 := by rw [beta, mul_zero, bend_laws.zero]

lemma beta_stop (hu : 0 < u) : beta u (stop u) = K.pi/2 := by
  rw [beta, stop, mul_div_cancel₀ _ hu.ne']
  exact bend_laws.stop false

lemma beta_mono (hu : 0 < u) : StrictMono (beta u) :=
  fun _ _ h => bend_laws.mono false (mul_lt_mul_of_pos_left h hu)

lemma dif_beta (u s : K) : HasDifZ (beta u) s 1 (jac u s) := by
  have m : HasDifZ (fun x => u*x) s 1 u := by
    simpa only [smul_eq_mul, mul_one] using (HasDifZ.id (v := 1) (x := s)).const_smul u
  have h := chain m (bend_laws.dif false _)
  exact h

lemma lifts_beta (u : K) : Lifts (beta u) :=
  (bend_laws.regular false).liftsOn.comp ((LiftsOn.const _).mul .id)
    (fun _ _ => mem_univ _)

lemma high_mul (pu : Price U u) {s : K} (h : s ∈ disc (p-U) 0) :
    High p (u*s) :=
  (pu.mul_high (by rwa [mem_disc, sub_zero] at h : High (p-U) s)).mono (by rarith [])

lemma beta_hol (pu : Price U u) (hp : 0 ≤ p) :
    Hol (beta u) (disc (p-U) 0) := by
  refine ((bend_laws.regular false).hol 0 (mem_univ _)).comp ((Hol.const _).mul .id) ?_
  intro s hs
  rw [kBall_eq_disc, mem_disc, sub_zero]
  exact (high_mul pu hs).mono hp

lemma beta_map (pu : Price U u) : MapsTo (beta u) (disc (p-U) 0) (disc p 0) := by
  intro s hs
  obtain ⟨q,hq,h⟩ := high_mul pu hs
  rw [mem_disc, beta, ← bend_laws.zero false]
  exact (bend_laws.price_sub false (by simpa using h)).high hq

/-- Uniform second difference estimate (even function). -/
lemma second {g : K → HH} (hg : Hol g (disc p 0))
    (ge : ∀ s, g (-s) = g s) (pg : ∀ s, Price a (g s)) (s : K) :
    Price (a-2*p) ((s^2)⁻¹ • (g s - g 0)) := by
  by_cases hs : High p s
  · by_cases h : s = 0
    · rw [h, sub_self, smul_zero]; exact .zero
    obtain ⟨r, hr⟩ := exists_exact h
    have d := (mem_disc (y := s) (x := 0) (p := p)).mpr (by simpa)
    have m : MapsTo (fun w => w - s) (disc p 0) (disc p 0) := by
      intro w hw
      rw [mem_disc, sub_zero] at hw ⊢
      exact hw.sub hs
    have inc (w) (hw : w ∈ disc p 0) : Price (a + r - p) (g w - g (w-s)) :=
      hg.price_sub_disc (fun _ _ => pg _) hw (m hw) (by simpa using hr.price)
    have reg := hg.sub (hg.comp (Hol.id.sub (.const s)) m)
    have sec := reg.price_sub_disc inc d mem_disc_self (q := r) (by simpa using hr.price)
    rw [sub_self, zero_sub, ge, ← neg_sub (g s), sub_neg_eq_add, ← two_smul K] at sec
    have half := AF.low_two.inv.smul sec
    rw [inv_smul_smul₀ two_ne_zero] at half
    exact ((hr.low.pow 2).inv.smul half).mono (by rw [Nat.cast_ofNat]; rarith [])
  · change Low p s at hs
    exact ((hs.pow 2).inv.smul ((pg s).sub (pg 0))).mono (by rw [Nat.cast_ofNat]; rarith [])

structure Light (p : ℝ) (f : Twin) : Prop where
  hp : 0 ≤ p
  band : Band p f
  price : Price (-2*p) f

def detRadius (z : Duo) := K.sqrt (detSq z)
def mixed (u : K) (f : Twin) (s : K) := mixAvg f (beta u s)
def near (u : K) (f : Twin) := vector detRadius (mixed u f) (stop u)

lemma det_radius : Radius p detRadius where
  lift := lifts_detSq.sqrt
  price hz := (price_detSq hz).sqrt.mono (by rarith [])

namespace Light

variable {f : Twin} (l : Light p f)
include l

lemma soft : SoftZ f := l.band.softZ

lemma mixed_model (u : K) : Model p detRadius (mixed u f) where
  rad := det_radius
  lift := (lifts_mixAvg (LiftPacket.constFamily l.band.lifts) (lifts_beta u)).mono
    (fun _ _ => mem_univ _)
  holds _ := (band_mixAvg l.band _).support
  price _ := AF.mix_price l.soft l.price _

lemma price_mixed (pu : Price U u) (z : Duo) (s : K) :
    Price (2*U - 6*p) ((s^2)⁻¹ • (mixed u f s z - f z)) := by
  have hol : Hol (fun t => mixed u f t z) (disc (2*p-U) 0) :=
    (AF.mix_hol l.hp l.band z 0).comp (beta_hol pu (by rarith [l.hp])) (beta_map pu)
  have e : mixed u f 0 = f := by rw [mixed, beta_zero, AF.mix_zero]
  have h := second hol ?_ (fun t => (l.mixed_model u).price t z) s
  · rw [e] at h
    exact h.mono (by rarith [])
  · intro t
    rw [mixed, beta, mul_neg, bend_laws.neg, mixAvg_neg l.band.lifts]
    rfl

def kick (u : K) (f : Twin) (z : Duo) (s : K) :=
  jac u s • AF.kp true f (beta u s) z

omit l in
lemma kick_eq (hu : 0 < u) (z : Duo) (s : K) :
    kick u f z s = s⁻¹ • (mixed u f s z - f z) := by
  rw [kick, AF.kp, Pi.smul_apply, smul_smul]
  have h : jac u s * AF.factor true (beta u s) = s⁻¹ := by
    change jac u s * (K.sin (beta u s))⁻¹ = _
    rw [beta_sin, mul_inv_rev, mul_inv_cancel_left₀ (jac_pos hu s).ne']
  rw [h]
  rfl

lemma lift_pre (hu : 0 < u) (z : Duo) :
    LiftsOn (fun θ => AF.kp true f θ z) (uIcc (beta u 0) (beta u (stop u))) := by
  have h := AF.kp_at l.soft true z
  rw [boxZ_set_k] at h
  rw [beta_zero, beta_stop hu]
  exact h

lemma lift_kick (hu : 0 < u) (z : Duo) :
    LiftsOn (kick u f z) (uIcc 0 (stop u)) :=
  ((lifts_jac u).mono (subset_univ _)).smul
    ((l.lift_pre hu z).comp ((lifts_beta u).mono (subset_univ _))
      ((beta_mono hu).monotone.mapsTo_uIcc))

lemma kick_integral (hu : 0 < u) (z : Duo) :
    ∫ᶻ s in 0..stop u, kick u f z s = mixFP f z := by
  refine (substitute (stop_pos hu).le (lifts_beta u) (lifts_jac u)
    (dif_beta u) (beta_mono hu) (l.lift_pre hu z)).trans ?_
  rw [beta_zero, beta_stop hu]
  rfl

def scalar (u : K) (z : Duo) := ∫ᶻ s in 0..stop u, 2 * Plane.hWave (detRadius z) s

omit l in
lemma residual (s u : K) :
    s * (2 * Plane.hWave u s - u^2/2 * s⁻¹) =
      (2 * (Plane.J (s*u) - 1)) * (s^2)⁻¹ := by
  by_cases h : s = 0
  · simp [h]
  rw [Plane.hWave]
  field_simp
  ring

omit l in
lemma det_pow (z : Duo) : detRadius z ^ 2 = detSq z :=
  K.sq_sqrt (detSq_nonneg z)

lemma mix_estimate (hu : 0 < u) (pu : Price U u) (z : Duo) :
    Price (2*U-6*p)
      (near u f z - scalar u z • f z - (detSq z / 2) • mixFP f z) := by
  rw [near, vector, scalar, ← integralZ_smul_const,
    ← l.kick_integral hu z, ← integralZ_smul, ← integralZ_sub, ← integralZ_sub]
  apply price_logMeasure le_rfl (stop_pos hu).le
  · have n := (l.mixed_model u).lift_num
    have w : Lifts (fun s => 2 * Plane.hWave (detRadius z) s) :=
      (LiftsOn.const _).mul (lift_fiber PlaneTheory.lifts_hWave _)
    exact (((lift_right n z).mono (subset_univ _)).sub
      ((w.mono (subset_univ _)).smul (.const _))).sub
      ((LiftsOn.const _).smul (l.lift_kick hu z))
  · intro s _
    rw [num, weightOp, ← smul_sub, kick_eq hu, smul_smul, ← sub_smul, smul_smul,
      ← det_pow, residual, mul_smul]
    exact (((Price.ofNat 2).mul ((price_J _).sub .one)).smul
      (l.price_mixed pu z s)).mono (by simp)

omit l in
lemma scalar_estimate (hu : 0 < u) (pu : Price U u) (z : Duo) :
    Price (2*U) (scalar u z - afWeight (-K.log u) z) := by
  have w : scalar u z =
      2*Plane.hCut (stop u) (detRadius z) + detSq z / 2 * K.log (stop u) := by
    rw [scalar, integralZ_const_mul, Plane.hCut, det_pow]
    ring
  rw [w, AF.weight_eq,
    ← sub_eq_add_neg, ← K.log_div two_ne_zero hu.ne', ← stop,
    add_sub_add_right_eq_sub, ← mul_sub]
  have pq : Price (2*U) (1 / stop u ^ 2) := by
    rw [one_div, ← inv_pow, stop, inv_div]
    simpa using (pu.div AF.low_two).pow 2
  have err := PlaneTheory.hCut_error (stop_pos hu) (detRadius z)
  exact ((Price.ofNat 2).mul (pq.of_abs_le (err.trans (le_abs_self _)))).mono (by simp)

lemma near_estimate (hu : 0 < u) (pu : Price U u) :
    Price (2*U - 6*p) (near u f - afOp (-K.log u) f) := by
  intro z
  have e := l.mix_estimate hu pu z
  rw [Pi.sub_apply, afOp, ← sub_sub, sub_right_comm]
  rw [sub_right_comm] at e
  exact e.sub_trans (by
    rw [← sub_smul]
    exact ((scalar_estimate hu pu z).smul (l.price z)).mono (by rarith [l.hp]))

lemma along_near (hu : 0 < u) (pu : Price U u) (hb : SoftZ b) (pb : Price a (knorm2 b)) :
    Price (a + 2*U - 10*p)
      (along (wave detRadius (mixed u f) b) (stop u) - kip2 b (afOp (-K.log u) f)) := by
  have M := l.mixed_model u
  rw [M.along_wave hb, ← kip2_sub_right, ← AF.op_fp]
  have h : Holds p (AF.op true (-K.log u) f) :=
    fun _ hn => by_contra fun e => hn (AF.op_of_large l.band true _ e)
  have s := (M.holds_vector (stop u)).sub h
  have g := (M.lift_vector (stop u)).sub (AF.op_lift l.soft true (-K.log u))
  exact (hb.integrableZ.price_kip2 (s.int g) pb
    (s.knorm g (l.near_estimate hu pu))).mono (by rarith [])

end Light

/-! ## Two-chart plane integral -/

def momentX (q r : K) (z w : Sp) := twX (twBroad q z) (twBroad r w)
def momentY (q r : K) (z w : Sp) := twY (twBroad q z) (twBroad r w)

def radius (m : Sp → Sp → KC) (z : Duo) := (m z.1 z.2).abs
def radiusX (q r : K) := radius (momentX q r)
def radiusY (q r : K) := radius (momentY q r)

def beam (r : Duo → K) (f : Twin) (s : K) := weightOp (bessel r s) f

def farSymbol (q r T : K) (z : Duo) := Plane.fCut T (radiusX q r z) (radiusY q r z) / 2
def far (q r T : K) := weightOp (farSymbol q r T)

lemma free_broad (q : K) : FreeLin (twBroad q) := by
  have h : FreeLin (fun z : Sp => (z,(0 : Sp))) := {
    add := fun _ _ => Prod.ext rfl (add_zero _).symm
    smul := fun t _ => Prod.ext rfl (smul_zero t).symm
    price := fun h => h.pair .zero
  }
  exact (kOrth_twMove q).free.comp h

lemma free_X (q r : K) : FreeBil (momentX q r) :=
  ((free_twX.comp_left (free_broad q)).symm.comp_left (free_broad r)).symm

lemma free_Y (q r : K) : FreeBil (momentY q r) :=
  ((free_twY.comp_left (free_broad q)).symm.comp_left (free_broad r)).symm

lemma radius_free {m : Sp → Sp → KC} (h : FreeBil m) : Radius p (radius m) where
  lift := (h.lifts (.fst .id) (.snd .id)).norm
  price hz := (h.price hz.fst hz.snd).norm.mono (by rarith [])

lemma radius_X (q r : K) : Radius p (radiusX q r) := radius_free (free_X q r)

lemma radius_Y (q r : K) : Radius p (radiusY q r) := radius_free (free_Y q r)

lemma far_band {h : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) (q r : K)
    {f : Twin} (l : Band p f) {T : K} (pt : Price (-h) T) :
    Band (p+h) (far q r T f) := by
  have rx := radius_X (p := p) q r
  have ry := radius_Y (p := p) q r
  have lf : Lifts (farSymbol q r T) :=
    (PlaneTheory.lifts_fCut.comp (.pair (.const T) (rx.lift.pair ry.lift))
      (fun _ _ => mem_univ _)).div (.const _) (fun _ _ => two_ne_zero)
  have le := le_add_of_nonneg_right (a := p) hh
  refine (AF.band_multiplier (by rarith [hp, hh]) (l.mono le_rfl le) lf ?_).mono le le_rfl
  intro z az pz dz
  have den (m : Sp → Sp → KC) (hm : FreeBil m) (t) (ht : t ∈ delta) :
      Price h (m (z t).1 (z t).2 - m (z 0).1 (z 0).2) :=
    hm.price_sub (pz _ zero_mem_delta).fst (pz _ ht).snd
      (dz _ ht).fst (dz _ ht).snd (by rarith []) (by rarith [])
  have mx := free_X q r
  have my := free_Y q r
  exact (PlaneTheory.arc_fCut (mx.arc az.fst az.snd) (my.arc az.fst az.snd)
    (den _ mx) (den _ my) pt).div (.const _) (fun _ _ => .ofNat 2) AF.low_two

lemma beam_model {r' : Duo → K} (hr : Radius p r) (hr' : Radius p r')
    {f : Twin} (l : Light p f) : Model p r' (beam r f) where
  rad := hr'
  lift := hr.lift_bessel.smul (l.band.lifts.comp (.snd .id) (fun _ _ => mem_univ _))
  holds _ := Holds.weight l.band.support _
  price _ := price_weight_bessel l.price _ _

lemma num_beam (Q R : Duo → K) (f : Twin) (s : K) (z : Duo) :
    num R (beam Q f) s z + num Q (beam R f) s z =
      ((2 : K)⁻¹ * Plane.fWave (Q z) (R z) s) • f z := by
  simp only [num, beam, weightOp, bessel, Plane.fWave_eq]
  rw [smul_smul, smul_smul, ← add_smul]
  congr 1
  ring

lemma vector_far (q r T : K) (f : Twin) :
    vector (radiusY q r) (beam (radiusX q r) f) T +
    vector (radiusX q r) (beam (radiusY q r) f) T = far q r T f := by
  funext z
  rw [Pi.add_apply, vector, vector, ← integralZ_add]
  simp only [num_beam, integralZ_smul_const, integralZ_const_mul]
  rw [far, weightOp, farSymbol, Plane.fCut, div_eq_inv_mul]

lemma along_far (q r : K) {f : Twin} (l : Light p f) (hb : SoftZ b) (T : K) :
    along (wave (radiusY q r) (beam (radiusX q r) f) b) T +
    along (wave (radiusX q r) (beam (radiusY q r) f) b) T = kip2 b (far q r T f) := by
  have x := radius_X (p := p) q r
  have y := radius_Y (p := p) q r
  rw [(beam_model x y l).along_wave hb, (beam_model y x l).along_wave hb,
    ← kip2_add_right, vector_far]

end
end

/-!
## Two installations and angular curves

The ket smallness and scale assumptions are grouped as `Frame`.
Here we work with ordered pairs pre-installed at q,u and r,v (no reflection).
With test bra hypotheses too, use `Scene`, and the following shorthand:

* `f` ket tensor, `b` test tensor;
* `A`, `A'` pre-installed ket and bra;
* `g` associated (bent rescaled) curve;
* `W` approximating curve in the given setup;
* `S` upper limit, and for separated centers, `T` intermediate cutoff.
-/

lemma finish {a : ℝ} {x y : KC} (h : Price a (x-y)) (hy : Price a y) : Price a x := by
  simpa only [sub_add_cancel] using h.add hy

lemma add_errors {a : ℝ} {x y z w : KC} (h : Price a (x-y)) (g : Price a (z-w)) :
    Price a (x+z - (y+w)) := by
  rw [add_sub_add_comm]
  exact h.add g

structure Frame (p U V : ℝ) (_q u _r v : K) (x y : Rad) : Prop where
  hp : 0 < p
  hu : Narrow (10^20*p) U u
  hv : Narrow (10^20*p) V v
  hx : RadSmall p x
  hy : RadSmall p y

structure Scene (p U V : ℝ) (q u r v : K) (x y x' y' : Rad) (a : ℝ) : Prop
    extends Frame p U V q u r v x y where
  hx' : SoftZ x'
  hy' : SoftZ y'
  test : Price a (knorm2 (pair x' y'))

def pairing (c q u r v : K) (x y x' y' : Rad) :=
  (u*v) • koKip c (prePair q u r v x y) (prePair q u r v x' y')

def cut (U V : ℝ) := mon (-(2/25 * min U V))

lemma cut_pos (U V : ℝ) : 0 < cut U V := mon_pos _

lemma cut_price (U V : ℝ) : ExactPrice (-(2/25 * min U V)) (cut U V) := ExactPrice.mon _

variable {p U V : ℝ} {q u r v : K} {x y : Rad}

namespace Frame

variable (F : Frame p U V q u r v x y)
include F

lemma hxS : SoftZ x := F.hx.band.softZ
lemma hyS : SoftZ y := F.hy.band.softZ

lemma u0 : Narrow 0 U u := F.hu.mono (by rarith [F.hp])
lemma v0 : Narrow 0 V v := F.hv.mono (by rarith [F.hp])
lemma prod : 0 < u*v := mul_pos F.hu.pos F.hv.pos
lemma eta_pos : 0 < K.sqrt (u*v) := K.sqrt_pos.mpr F.prod

lemma eta : ExactPrice ((U+V)/2) (K.sqrt (u*v)) :=
  (F.hu.exactPrice.mul F.hv.exactPrice).sqrt F.prod.le

omit F in
lemma eta_same (F : Frame p U U q u q u x y) : K.sqrt (u*u) = u := by
  rw [← sq, K.sqrt_sq F.hu.pos.le]

lemma width : 10^20*p ≤ min U V := le_min F.hu.width F.hv.width
lemma gap : 0 ≤ 2/25 * min U V := by rarith [F.hp, F.width]

lemma light : Light p (pair x y) :=
  ⟨F.hp.le, band_pair F.hx.band F.hy.band,
    (price_pair F.hx.price F.hy.price).mono (by rarith [])⟩

end Frame

-- Group contract dependencies.

set_option linter.unusedSectionVars false

variable [ElemTheory] [ArcTheory] [IntegrationTheory] [LinChangeTheory] [KIPTheory]
  [GenericTheory] [TransferTheory] [FilterTheory] [PlaneTheory]
variable [InstallTheory] [MixerTheory] [AngleTheory]

open Set
open Function (swap)

lemma Frame.cut_le (F : Frame p U V q u r v x y) :
    cut U V ≤ stop (K.sqrt (u*v)) := by
  have lo : Low (0 - (U+V)/2) (stop (K.sqrt (u*v))) :=
    AF.low_two.div F.eta.price F.eta_pos.ne'
  have hi := (cut_price U V).price.high
    (show 0 - (U+V)/2 < -(2/25 * min U V) by
      rarith [F.hp, F.width, min_le_left U V, min_le_right U V])
  simpa [abs_of_pos (cut_pos U V), abs_of_pos (stop_pos F.eta_pos)] using (hi.abs_lt lo).le

lemma Frame.cost (F : Frame p U V q u r v x y) :
    Price (-6*p) (knorm2 (pair x y)) :=
  (Holds.knorm F.light.band.support F.light.band.lifts F.light.price).mono (by rarith [])

lemma pre_price (q r : K) (hu : 0 < u) (hv : 0 < v) (hx : SoftZ x) (hy : SoftZ y)
    {a : ℝ} (pa : Price a (knorm2 (pair x y))) :
    Price a (knorm2 (prePair q u r v x y)) := by
  rw [prePair, knorm2_pair (soft_pre hx _ hu) (soft_pre hy _ hv),
    knorm2_pre hx q hu, knorm2_pre hy r hv, ← knorm2_pair hx hy]
  exact pa

lemma reg_swap {g : K → K → KC} (h : RegularZ p (Function.uncurry g) univ) :
    RegularZ p (Function.uncurry (swap g)) univ := by
  refine h.comp (r := p) (s := univ) (f := fun z : K × K => (z.2, z.1))
    (.pair (.snd .id') (.fst .id'))
    (fun _ _ => mem_univ _) ?_
  intro z _ w hw
  rw [kBall_prod] at hw ⊢
  exact ⟨hw.2, hw.1⟩

lemma reg_axis {g : K → K → KC} (h : RegularZ p (Function.uncurry g) univ)
    (e : ∀ s t, g s (-t) = g s t) : Axis p g where
  hol s := by
    have r : RegularZ p (g s) univ := h.right (fun _ _ => mem_univ _)
    rw [← kBall_eq_disc]; exact r.hol 0 (mem_univ _)
  even := e
  lift := (regular_fog h e).liftsOn

lemma model_eq (η : K) (f b : Twin) :
    koModel false η f b =
      along (bent false η f b) (stop η) + along (swap (bent false η f b)) (stop η) := by
  simp only [koModel, bendJac, Bool.false_eq_true, ↓reduceIte, one_smul, haze,
    integralZ_smul, integralZ_add]
  rw [smul_add]
  rfl

namespace Scene

variable {x' y' : Rad} {a : ℝ} {c : K}

local notation "f" => pair x y
local notation "b" => pair x' y'

section

variable (H : Scene p U V q u r v x y x' y' a)
include H

local notation "A" => prePair q u r v x y
local notation "A'" => prePair q u r v x' y'
local notation "g" => bent false (K.sqrt (u*v)) A A'
local notation "S" => stop (K.sqrt (u*v))

lemma test_soft : SoftZ b := soft_pair H.hx' H.hy'

lemma ket_soft : SoftZ A :=
  soft_pair (soft_pre H.hxS q H.hu.pos) (soft_pre H.hyS r H.hv.pos)

lemma bra_soft : SoftZ A' :=
  soft_pair (soft_pre H.hx' q H.hu.pos) (soft_pre H.hy' r H.hv.pos)

lemma ket_price : Price (-6*p) (knorm2 A) :=
  pre_price q r H.hu.pos H.hv.pos H.hxS H.hyS H.cost

lemma bra_price : Price a (knorm2 A') :=
  pre_price q r H.hu.pos H.hv.pos H.hx' H.hy' H.test

lemma reg : RegularZ (2*p) (Function.uncurry g) univ :=
  regular_bent_prePair H.hp.le q r H.u0 H.v0 H.hx.band H.hy.band H.bra_soft

lemma even (s t : K) : g (-s) t = g s t ∧ g s (-t) = g s t :=
  model_laws.even_bent H.ket_soft H.bra_soft _ _ _ _

lemma axis : Axis (2*p) g := reg_axis H.reg fun s t => (H.even s t).2

lemma swap_axis : Axis (2*p) (swap g) :=
  reg_axis (reg_swap H.reg) fun s t => (H.even t s).1

lemma value (s t : K) : Price (a-6*p) (g s t) := by
  rw [bent]
  exact (ko_laws.price_mixShell H.ket_soft H.bra_soft H.ket_price H.bra_price _ _).mono
    (by rarith [])

lemma model (pc : Price 0 c) :
    Price (a + U + V - 6*p) (pairing c q u r v x y x' y' -
      (along g S + along (swap g) S)) := by
  have h := model_laws.price_sub H.ket_soft H.bra_soft H.ket_price H.bra_price
    false H.eta_pos H.eta.price pc
  rw [K.sq_sqrt H.prod.le, model_eq] at h
  exact h.mono (by rarith [])

lemma rough (pc : Price 0 c) :
    Price (a - 10*p) (pairing c q u r v x y x' y') := by
  have st := (stop_pos H.eta_pos).le
  have z := (H.axis.basic H.value st).add (H.swap_axis.basic (fun s t => H.value t s) st)
  exact finish ((H.model pc).mono (by rarith [H.hp, H.u0.width, H.v0.width]))
    (z.mono (by rarith []))

end

/-! ### Same -/

section

variable (H : Scene p U U q u q u x y x' y' a)
include H

local notation "A" => prePair q u q u x y
local notation "A'" => prePair q u q u x' y'
local notation "g" => bent false (K.sqrt (u*u)) A A'
local notation "S" => stop (K.sqrt (u*u))

lemma wide : Axis (2*p - U) (swap g) where
  hol s := by
    have reg := regular_mixShell_horiz H.hp.le q H.u0 H.hx.band H.hy.band H.bra_soft (beta u s)
    have d := reg.hol 0 (mem_univ _)
    rw [kBall_eq_disc] at d
    rw [H.eta_same]
    have h := H.hu.exactPrice.price
    exact d.comp (beta_hol h (by rarith [H.hp])) (beta_map h)
  even := H.swap_axis.even
  lift := H.swap_axis.lift

local notation "W" => wave detRadius (mixed u f) b

lemma compare_near {h : ℝ} (hh : 0 ≤ h) (hu : h ≤ U)
    (s : K) {t : K} (ht : Price (-h) t) :
    Price (a + 2*U - 3*h - 1000*p) (g s t - W s t) := by
  rw [H.eta_same]
  exact price_bent_near H.hp.le q H.u0 H.hx H.hy H.hx' H.hy' H.test hh hu s ht

lemma main_near :
    Price (a + 5/4*U) (along g S - along W S) := by
  have M := H.light.mixed_model u
  refine H.axis.compare (M.axis H.test_soft) (stop_pos H.eta_pos).le
    (fun s _ _ ht => H.compare_near le_rfl H.u0.width s
      ((disc_price ht).mono (by rarith [H.hp])))
    (by rarith [H.hp, H.hu.width]) ?_
  intro s _ ls
  obtain ⟨r, hr⟩ := exists_exact ls.ne_zero
  have inv := (hr.low.pow 2).inv
  rw [Nat.cast_ofNat] at inv
  rcases le_total (- (2/3)*U) r with e | e
  · have rle := hr.low_iff.mp ls
    exact (inv.smul (H.compare_near (h := 2*p-r) (by rarith [rle])
      (by rarith [H.hp, H.hu.width, e]) s (hr.price.mono (by rarith [H.hp])))).mono
      (by rarith [H.hp, H.hu.width, e])
  · exact (inv.smul ((H.value s s).sub (M.price_wave H.test_soft H.test _ _))).mono
      (by rarith [H.hp, H.hu.width, e])

lemma same (pc : Price 0 c) :
    Price (a + 5/4*U)
      (pairing c q u q u x y x' y' - kip2 b (afOp (-K.log u) f)) := by
  refine ((H.model pc).mono (by rarith [H.hp, H.hu.width])).sub_trans ?_
  have w := H.wide.basic (fun s t => H.value t s) (stop_pos H.eta_pos).le
  rw [add_sub_right_comm]
  refine (H.main_near.sub_trans ?_).add (w.mono (by rarith [H.hp, H.hu.width]))
  rw [H.eta_same]
  exact (H.light.along_near H.hu.pos H.hu.exactPrice.price H.test_soft H.test).mono
    (by rarith [H.hp, H.hu.width])

end

/-! ### Separated -/

variable (H : Scene p U V q u r v x y x' y' a)

local notation "A" => prePair q u r v x y
local notation "A'" => prePair q u r v x' y'
local notation "g" => bent false (K.sqrt (u*v)) A A'
local notation "S" => stop (K.sqrt (u*v))
local notation "X" => radiusX q r
local notation "Y" => radiusY q r
local notation "W" => wave Y (beam X f) b
local notation "W'" => wave X (beam Y f) b
local notation "T" => cut U V
local notation "m" => min U V
local notation "h" => 2/25 * min U V

include H

lemma half {G D : K → K → KC}
    (ax : Axis (2*p) G) (l : Lifts (Function.uncurry G))
    (val : ∀ s t, Price (a - 6*p) (G s t)) (ad : Axis (2*p) D)
    (tail : ∀ t, Price (-6*p + a + (h-100*p)/2)
      (∫ᶻ s in T..S, s⁻¹ • G s t))
    (err : ∀ s t, Price (-h) s → Price (-h) t →
      Price (a + m - 3*h - 1000*p) (G s t - D s t)) :
    Price (a + 3/100*m) (along G S - along D T) := by
  refine (ax.tail l (cut_pos U V) H.cut_le (cut_price ..).low val tail
    (by rarith [H.hp, H.width]) (by rarith [H.hp, H.width])).sub_trans ?_
  have st {s} (hs : s ∈ Icc 0 T) := (cut_price U V).price.of_le hs.1 hs.2
  refine ax.compare ad (cut_pos U V).le
    (fun _ hs _ ht => err _ _ (st hs) ((disc_price ht).mono (by rarith [H.hp, H.width])))
    (by rarith [H.hp, H.width]) ?_
  intro s hs ls
  have inv := (ls.pow 2).inv
  rw [Nat.cast_ofNat] at inv
  exact (inv.smul (err s s (st hs) (st hs))).mono (by rarith [H.hp, H.width])

lemma axis_tail (ha : Across p q r) (t : K) :
    Price (-6*p + a + (h-100*p)/2) (∫ᶻ s in T..S, s⁻¹ • g s t) ∧
    Price (-6*p + a + (h-100*p)/2) (∫ᶻ s in T..S, s⁻¹ • g t s) := by
  have pi := (cut_price U V).low.inv
  rw [neg_neg] at pi
  exact model_laws.axis_tail H.hp ha (H.hu.mono (by rarith [H.hp]))
    (H.hv.mono (by rarith [H.hp])) H.hx.toRadBand H.hy.toRadBand H.bra_soft
    H.ket_price H.bra_price (K.sqrt_mul H.hu.pos.le v) (cut_pos ..) H.cut_le pi t

omit H in
lemma wave_swap (s t : K) : W' s t = W t s := by
  rw [wave, wave, beam, beam]
  apply congrArg
  funext z
  exact smul_comm ..

omit H in
lemma wave_far (s t : K) : W s t = farWave q r f b s t := by
  rw [wave, beam, farWave]
  apply congrArg
  funext z
  rw [weightOp, weightOp, smul_comm, smul_smul]
  rfl

lemma compare_far (s t : K) (hs : Price (-h) s) (ht : Price (-h) t) :
    Price (a + m - 3*h - 1000*p) (g s t - W s t) := by
  rw [wave_far]
  exact price_bent_far H.hp.le q r H.u0 H.v0 H.hx H.hy H.hx' H.hy' H.test H.gap
    (by rarith [H.gap]) hs ht

lemma sep (pc : Price 0 c) (ha : Across p q r) :
    Price (a + 3/100*m)
      (pairing c q u r v x y x' y' - kip2 b (far q r T f)) := by
  refine ((H.model pc).mono
    (by rarith [H.hp, H.width, min_le_left U V, min_le_right U V])).sub_trans ?_
  rw [← along_far q r H.light H.test_soft]
  have rx := radius_X (p := p) q r
  have ry := radius_Y (p := p) q r
  exact add_errors
    (H.half H.axis H.reg.liftsOn H.value ((beam_model rx ry H.light).axis H.test_soft)
      (fun t => (H.axis_tail ha t).1) H.compare_far)
    (H.half H.swap_axis (reg_swap H.reg).liftsOn (fun s t => H.value t s)
      ((beam_model ry rx H.light).axis H.test_soft)
      (fun t => (H.axis_tail ha t).2) (fun s t hs ht => by
        rw [wave_swap]
        exact H.compare_far t s ht hs))

end Scene

/-! ## Testing back in wall oscillator variables -/

open Wave

structure Test (a : ℝ) (z : WallOsc) : Prop where
  pos : Pos z
  price : Price a (knorm2 z)

structure Ticket (a : ℝ) (x : Rad) : Prop where
  soft : SoftZ x
  price : Price a (knorm2 x)

variable {a b h : ℝ} {z w : WallOsc} {f : Twin}

lemma pos_smul (h : Pos z) (t : K) : Pos (t • z) :=
  ⟨h.softZ.const_smul t, h.chiral.smul _⟩

lemma pos_sub (hz : Pos z) (hw : Pos w) : Pos (z-w) :=
  ⟨hz.softZ.sub hw.softZ, hz.chiral.sub hw.chiral⟩

lemma tested (hz : Pos z) (h : ∀ w, Test 0 w → Price a (kip2 w z)) :
    Price a (knorm2 z) := by
  rcases (knorm2_nonneg z).eq_or_lt with hz0 | hz0
  · rw [← hz0]; exact .zero
  have p := h ((knorm2 z)⁻¹ • z) ⟨pos_smul hz _, by
    rw [knorm2_smulK, abs_of_pos (inv_pos.mpr hz0), inv_mul_cancel₀ hz0.ne']; exact .one⟩
  rw [kip2_real_left, hz.softZ.integrableZ.kip2_self, KC.smul_def, ← KC.ofK_mul,
    sq, inv_mul_cancel_left₀ hz0.ne'] at p
  simpa using p.re

lemma Test.ticket (hz : Test a z) (q : K) (hu : 0 < u) : Ticket a (instAdj q u z) where
  soft := (install q hu).adj_soft hz.pos.softZ
  price := by
    rw [(install q hu).adj_norm hz.pos.softZ]
    exact ((Price.ofNat 2).sqrt.mul hz.price).mono (by simp)

lemma ticket_small (hx : RadSmall p x) : Ticket (-3*p) x where
  soft := hx.band.softZ
  price := by
    have four : Nat.card (Cart.Index Sp) = 4 := by simp [Sp, card_index_pi_k]
    exact (KIPTheory.price_knorm2 hx.band hx.price).mono
      (by rw [four, Nat.cast_ofNat]; rarith [])

lemma test_inst (q : K) (hu : 0 < u) (hx : RadSmall p x) :
    Test (-3*p) (inst q u x) where
  pos := (install q hu).pos hx.ess
  price := (((Price.ofNat 2).mul (ticket_small hx).price).of_le (knorm2_nonneg _)
    ((install q hu).norm_le hx.band.softZ)).mono (by simp)

lemma Ticket.price_pair (hx : Ticket a x) (hy : Ticket b y) :
    Price (a+b) (knorm2 (pair x y)) := by
  rw [knorm2_pair hx.soft hy.soft]
  exact hx.price.mul hy.price

/-! ### Reflections dropped against moderate bands -/

lemma thin (hp : 0 < p) (hu : Narrow (10^20*p) U u) : Narrow (10^6*p) U u :=
  hu.mono (by rarith [hp])

lemma leg_one (hz : SoftZ z) (q : K) (hu : 0 < u) (hy : SoftZ y)
    (hf : Lifts f) (hc : SoftZ (contract f y)) :
    kip2 (pair (instAdj q u z) y) f = kip2 z (inst q u (contract f y)) := by
  rw [(install q hu).adj hc hz]
  exact (kip2_contract_eq hf ((install q hu).adj_soft hz).integrableZ hy.integrableZ).symm

variable [AFCutTheory]

lemma swap_pair (hx : SoftZ x) (hy : SoftZ y) (hf : Lifts f) :
    kip2 (pair x y) f = kip2 (pair y x) (twSwap f) := by
  rw [← twSwap_pair x y]
  exact (AF.kip_twSwap (soft_pair hx hy) hf).symm

lemma zero_left (hp : 0 < p)
    (hu : Narrow (10^20*p) U u) (hv : Narrow (10^20*p) V v) (ha : Across p q r)
    (hx : RadSmall p x) (hy : SoftZ y) (hf : Band h f)
    (le : h ≤ (U+V)/2 - p - 10*p) :
    kip2 (pair (instAdj q u (inst r v x)) y) f = 0 := by
  have k := band_contract hf hy
  rw [leg_one ((install r hv.pos).soft hx.band.softZ) q hu.pos hy hf.lifts k.softZ]
  exact InstallTheory.kip2_inst_across_wide hp (thin hp hu) (thin hp hv)
    (by rarith [hp, hv.width]) ha (k.mono le le) hx.toRadBand

lemma zero_right (hp : 0 < p)
    (hu : Narrow (10^20*p) U u) (hv : Narrow (10^20*p) V v) (ha : Across p q r)
    (hx : RadSmall p x) (hy : SoftZ y) (hf : Band h f)
    (le : h ≤ (U+V)/2 - p - 10*p) :
    kip2 (pair y (instAdj q u (inst r v x))) f = 0 := by
  have had := (install q hu.pos).adj_soft ((install r hv.pos).soft hx.band.softZ)
  rw [swap_pair hy had hf.lifts]
  exact zero_left hp hu hv ha hx hy (Sweep.band_twSwap hf) le

lemma collapse (hp : 0 < p) (q : K) (hu : Narrow (10^20*p) U u)
    (hx : RadSmall p x) (hy : SoftZ y) (hf : Band h f) (le : h ≤ U-10*p) :
    kip2 (pair y (instAdj q u (inst q u x))) f = kip2 (pair y x) f := by
  have hs := (install q hu.pos).soft hx.band.softZ
  have g := Sweep.band_twSwap hf
  have k := band_contract g hy
  rw [swap_pair hy ((install q hu.pos).adj_soft hs) hf.lifts,
    swap_pair hy hx.band.softZ hf.lifts, leg_one hs q hu.pos hy g.lifts k.softZ,
    ← kip2_contract_eq g.lifts hx.band.softZ.integrableZ hy.integrableZ]
  exact InstallTheory.kip2_inst_wide hp (thin hp hu) q (k.mono le le) hx.toRadBand

/-! ### Both terms in the folding formula -/

variable [OptNorm] [SecNorm] [QuarticTheory] [KernelTheory]

namespace Frame

variable (F : Frame p U V q u r v x y)
include F

local notation "i" => inst q u
local notation "ii" => instAdj q u
local notation "j" => inst r v
local notation "jj" => instAdj r v
local notation "out(" z ")" => (2*u*v) • G3 (i x) (j y) z

lemma left : SoftZ (i x) := (install q F.hu.pos).soft F.hxS
lemma right : SoftZ (j y) := (install r F.hv.pos).soft F.hyS

lemma out_pos (hz : Pos z) : Pos (out(z)) :=
  pos_smul (QuarticTheory.G3_pos F.left F.right hz.softZ) _

lemma scene (hw : Test a w) (hz : Test b z) :
    Scene p U V q u r v x y (ii w) (jj z) (a+b) :=
  have s := hw.ticket q F.hu.pos
  have t := hz.ticket r F.hv.pos
  ⟨F, s.soft, t.soft, s.price_pair t⟩

lemma fold (hw : Pos w) (hz : Pos z) {c : K} (hc : Kernel c) :
    kip2 w (out(z)) =
      pairing c q u r v x y (ii w) (jj z) + pairing c q u r v x y (ii z) (jj w) := by
  rw [kip2_real_right, QuarticTheory.kip2_G3 F.left F.right hz.softZ hw.softZ,
    mul_assoc, mul_comm 2, mul_smul, KC.smul_def (2 : K), KC.ofK_ofNat,
    hc.two q F.hu.pos r F.hv.pos F.hx.ess F.hy.ess hz hw, add_comm, smul_add]
  rfl

lemma rough_kip (hw : Test 0 w) (hz : Test a z) :
    Price (a-10^8*p) (kip2 w (out(z))) := by
  obtain ⟨c,hc⟩ := KernelTheory.kernel
  rw [F.fold hw.pos hz.pos hc]
  exact (((F.scene hw hz).rough hc.price).mono (by rarith [F.hp])).add
    (((F.scene hz hw).rough hc.price).mono (by rarith [F.hp]))

end Frame

/-! ### Same cell

Averaging both leading terms is exactly AF (weight and mixer on
the symmetric pair), by swap symmetry. After obtaining the open-leg
estimate, to specialize to an input bra from some cell we have to
remove the adjoint installation; we approximate the AF vector by a
bandlimited one.
-/

namespace Frame

variable [AFTheory] (F : Frame p U U q u q u x y)
include F

local notation "i" => inst q u
local notation "ii" => instAdj q u
local notation "L" => -K.log u
local notation "OnePair" => AF.op true L (pair x y)
local notation "SymPair" => AF.op true L (AF.ket true x y)
local notation "approx(" h ")" => AF.cutOp true (mon (-(h))) L (AF.ket true x y)
local notation "out(" z ")" => u^2 • G3 (i x) (i y) z

lemma output_pos (hz : Pos z) : Pos (out(z)) :=
  pos_smul (QuarticTheory.G3_pos F.left F.right hz.softZ) _

lemma half_pair (z w : WallOsc) :
    kip2 w (out(z)) =
      (2 : K)⁻¹ • kip2 w ((2*u*u) • G3 (i x) (i y) z) := by
  rw [kip2_real_right, kip2_real_right, smul_smul, mul_assoc 2, inv_mul_cancel_left₀ two_ne_zero,
    sq]

lemma average {x' y' : Rad} (sx : SoftZ x') (sy : SoftZ y') :
    kip2 (pair x' y') SymPair =
      (2 : K)⁻¹ • (kip2 (pair x' y') OnePair + kip2 (pair y' x') OnePair) := by
  have f := F.light.soft
  rw [swap_pair sy sx (AF.op_lift f true L), AF.ket_true, AF.op_smul, AF.op_add,
    ← twSwap_pair x y, AF.op_swap f.lifts, kip2_smul_right, kip2_add_right,
    KC.smul_def, KC.ofK_inv, KC.ofK_ofNat]

lemma sym_estimate (hw : Test 0 w) (hz : Test a z) :
    Price (a + 5/4*U) (kip2 w (out(z)) - kip2 (pair (ii w) (ii z)) SymPair) := by
  obtain ⟨c,hc⟩ := KernelTheory.kernel
  have H := F.scene hw hz
  rw [F.average H.hx' H.hy', F.half_pair, F.fold hw.pos hz.pos hc, ← smul_sub, AF.op_fp]
  exact price_half (add_errors ((H.same hc.price).mono (by rarith []))
    (((F.scene hz hw).same hc.price).mono (by rarith [])))

lemma sym_light : Light p (AF.ket true x y) :=
  ⟨F.hp.le, AF.ket_band _ F.hx.band F.hy.band,
    (AF.ket_price _ F.hx.price F.hy.price).mono (by rarith [])⟩

lemma goal_ess {t : Rad} (st : SoftZ t) : ess (af L x y t) :=
  af_laws.ess F.hx.nice F.hy.nice st L

lemma output_goal {t : Rad} (st : SoftZ t) (hz : Pos z)
    (g : ∀ w, Test 0 w → Price a (kip2 w (out(z)) - kip2 (pair (ii w) t) SymPair)) :
    Price a (knorm2 (out(z) - i (af L x y t))) := by
  have se := F.goal_ess st
  refine tested (pos_sub (F.output_pos hz) ((install q F.hu.pos).pos se)) ?_
  intro w hw
  have pair_eq : kip2 (pair (ii w) t) SymPair = kip2 w (i (af L x y t)) :=
    leg_one hw.pos.softZ q F.hu.pos st (AF.op_lift F.sym_light.soft true L) se.1
  rw [kip2_sub_right, ← pair_eq]
  exact g w hw

lemma approx_band (hh : 0 ≤ h) : Band (p+h) (approx(h)) :=
  (AF.band_cutOp F.hp.le F.sym_light.band (mon_pos _) hh (.mon _) _ _).mono
    (le_add_of_nonneg_right hh) le_rfl

lemma approx_error (h : ℝ) (hw : Test 0 w) {t : Rad} (ht : Ticket a t) :
    Price (-6*p + a - 2*(-h))
      (kip2 (pair (ii w) t) (approx(h)) - kip2 (pair (ii w) t) SymPair) := by
  have ws := hw.ticket q F.hu.pos
  have l := F.sym_light
  have pk := Holds.knorm l.band.support l.band.lifts l.price
  rw [AF.op, AF.cutOp, kip2_add_right, kip2_add_right, add_sub_add_right_eq_sub]
  exact (AFCutTheory.price_kip2_weightCut l.soft (soft_pair ws.soft ht.soft)
    pk (ws.price_pair ht) (mon_pos _) (ExactPrice.mon _).low L).mono (by rarith [])

lemma approx_estimate (hw : Test 0 w) (hz : Test a z) (hb : b ≤ a + 5/4*U)
    (hh : b ≤ -6*p + a - 2*(-h)) :
    Price b (kip2 w (out(z)) - kip2 (pair (ii w) (ii z)) (approx(h))) :=
  ((F.sym_estimate hw hz).mono hb).sub_trans
    ((F.approx_error h hw (hz.ticket q F.hu.pos)).sub_symm.mono hh)

lemma closed {t : Rad} (ht : RadSmall p t) :
    Price (31/25*U) (knorm2 (out(i t) - i (af L x y t))) := by
  have hz := test_inst q F.hu.pos ht
  refine F.output_goal ht.band.softZ hz.pos ?_
  intro w hw
  have d : 31/25*U ≤ -6*p + -3*p - 2*(-(2*U/3)) := by rarith [F.hp, F.hu.width]
  refine (F.approx_estimate hw hz (by rarith [F.hp, F.hu.width]) d).sub_trans ?_
  rw [collapse F.hp q F.hu ht (hw.ticket q F.hu.pos).soft
    (F.approx_band (by rarith [F.hp, F.hu.width])) (by rarith [F.hp, F.hu.width])]
  exact (F.approx_error _ hw (ticket_small ht)).mono d

lemma other (hv : Narrow (10^20*p) V v) (ha : Across p q r) {t : Rad} (ht : RadSmall p t) :
    Price (U + 1/10 * min U V) (knorm2 (out(inst r v t))) := by
  have hz := test_inst r hv.pos ht
  have d : 10^20*p ≤ min U V := le_min F.hu.width hv.width
  have m := min_le_left U V
  have h' : 0 ≤ U/2 + 1/10 * min U V := by rarith [F.hp, d, m]
  refine tested (F.output_pos hz.pos) ?_
  intro w hw
  refine finish (F.approx_estimate (h := U/2 + 1/10 * min U V) hw hz
    (by rarith [F.hp, d, m]) (by rarith [F.hp, d])) ?_
  rw [zero_right F.hp F.hu hv ha ht (hw.ticket q F.hu.pos).soft (F.approx_band h')
    (by rarith [F.hp, d, min_le_right U V])]
  exact .zero

theorem same_law : SameLaw p U q u x y where
  norm hz pz := tested (F.output_pos hz) fun w hw => by
    rw [F.half_pair]
    exact price_half (F.rough_kip hw ⟨hz,pz⟩)
  openLeg hz pz := by
    rw [show (1.24 : ℝ) = 31/25 by norm_num]
    exact F.output_goal ((install q F.hu.pos).adj_soft hz.softZ) hz fun _ hw =>
      (F.sym_estimate hw ⟨hz,pz⟩).mono (by rarith [F.hp, F.hu.width])
  closedLeg ht := by rw [show (1.24 : ℝ) = 31/25 by norm_num]; exact F.closed ht
  foreign hv ha _ ht := by rw [show (0.1 : ℝ) = 1/10 by norm_num]; exact F.other hv ha ht

end Frame

/-! ### Separated cells -/

lemma helic_mADens (m : KS2 → KC) (hx : helic x) : helic (mADens m x) := by
  intro θ z i
  simp only [mADens, Pi.smul_apply, smul_eq_mul, dir_phase, erg_phase, hx θ z i]
  rw [mul_left_comm (m _), mul_smul_comm]

lemma contract_scalar (d : Duo → K) (x y t : Rad) (z : Sp) (i : Fin 2) :
    contract (weightOp d (pair x y)) t z i =
      x z i * ∫ᶻ w, d (z,w) • kip (t w) (y w) := by
  rw [contract, kip2, ← integralZ_const_mul_c]
  refine integralZ_congr' fun w _ => ?_
  change kip (t w) (d (z,w) • x z i • y w) = _
  rw [kip_real_right, kip_smul_right, mul_smul_comm]

namespace Frame

variable (F : Frame p U V q u r v x y)
include F

local notation "i" => inst q u
local notation "ii" => instAdj q u
local notation "j" => inst r v
local notation "jj" => instAdj r v
local notation "out(" z ")" => (2*u*v) • G3 (i x) (j y) z
local notation "Lead" => far q r (cut U V) (pair x y)

lemma band : Band (p + 2/25 * min U V) Lead :=
  far_band F.gap F.hp.le q r F.light.band (cut_price U V).price

variable {S : ℝ} {k s : K} {t : Rad}

lemma single (ha : Across p q r) (hs : Narrow (10^20*p) S s) (hq : Across p q k)
    (ht : RadSmall p t) (hw : Test 0 w) :
    Price (1/50 * min U V) (kip2 w (out(inst k s t)) -
      kip2 (pair (ii w) (jj (inst k s t))) Lead) := by
  obtain ⟨c,hc⟩ := KernelTheory.kernel
  have hz := test_inst k hs.pos ht
  rw [F.fold hw.pos hz.pos hc, add_sub_right_comm]
  apply Price.add (((F.scene hw hz).sep hc.price ha).mono (by rarith [F.hp, F.width]))
  refine finish (((F.scene hz hw).sep hc.price ha).mono (by rarith [F.hp, F.width])) ?_
  rw [zero_left F.hp F.hu hs hq ht (hw.ticket r F.hv.pos).soft F.band
    (by rarith [F.hp, F.width, hs.width, min_le_left U V])]
  exact .zero

lemma third (ha : Across p q r) (hs : Narrow (10^20*p) S s)
    (hq : Across p q k) (hr : Across p r k) (ht : RadSmall p t) :
    Price (1/50 * min U V) (knorm2 (out(inst k s t))) := by
  refine tested (F.out_pos (test_inst k hs.pos ht).pos) fun w hw =>
    finish (F.single ha hs hq ht hw) ?_
  rw [zero_right F.hp F.hv hs hr ht (hw.ticket q F.hu.pos).soft F.band
    (by rarith [F.hp, F.width, hs.width, min_le_right U V])]
  exact .zero

variable [Through] [ThroughBridgeTheory]

lemma symbol (ha : Across p q r) (ht : RadSmall p t) (he : Function.Even (mρ y t)) :
    contract Lead t = mADens (crossVal (q-r) y t) x := by
  funext d l
  rw [far, contract_scalar, mADens, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hx : x d = 0
  · rw [hx, Pi.zero_apply, zero_mul, mul_zero, smul_zero]
  rw [← smul_mul_assoc, ← ThroughBridgeTheory.symbolCut_broad F.hp ha F.hy.toRadBand
    ht.toRadBand he (cut_pos U V) ((cut_price U V).low.mono (by rarith [F.hp, F.width]))
      (F.hx.annular d hx), mul_comm]
  rfl

lemma second (ha : Across p q r) (ht : RadSmall p t) (he : Function.Even (mρ y t)) :
    Price (1/50 * min U V) (knorm2 (out(j t) - i (mADens (crossVal (q-r) y t) x))) := by
  have c := (band_contract F.band ht.band.softZ).softZ
  have e : helic (contract Lead t) := by rw [F.symbol ha ht he]; exact helic_mADens _ F.hx.helic
  rw [← F.symbol ha ht he]
  refine tested (pos_sub (F.out_pos (test_inst r F.hv.pos ht).pos)
    ((install q F.hu.pos).pos ⟨c, e⟩)) fun w hw => ?_
  rw [kip2_sub_right, ← leg_one hw.pos.softZ q F.hu.pos ht.band.softZ F.band.lifts c,
    ← collapse F.hp r F.hv ht (hw.ticket q F.hu.pos).soft F.band
      (by rarith [F.hp, F.width, min_le_right U V])]
  exact F.single ha F.hv ha ht hw

theorem sep_law (ha : Across p q r) : SepLaw p U V q u r v x y where
  norm hz pz := tested (F.out_pos hz) fun _ hw => F.rough_kip hw ⟨hz,pz⟩
  closedLeg ht he := by
    rw [show (0.02 : ℝ) = 1/50 by norm_num]
    exact F.second ha ht he
  foreign hs hq hr _ ht := by
    rw [show (0.02 : ℝ) = 1/50 by norm_num]
    exact F.third ha hs hq hr ht

end Frame

omit [Zoom] in
theorem provider [AFTheory] [Through] [ThroughBridgeTheory] : StrongTheory where
  strong_same hp hu _ _ _ hx hy := Frame.same_law ⟨hp,hu,hu,hx,hy⟩
  strong_sep hp hu hv ha _ _ hx hy := Frame.sep_law ⟨hp,hu,hv,hx,hy⟩ ha

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Pack.Strong.provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Strong
