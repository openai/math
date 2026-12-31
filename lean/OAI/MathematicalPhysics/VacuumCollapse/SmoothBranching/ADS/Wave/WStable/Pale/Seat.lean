module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Pale.Dawn
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Pale.Image
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartTrapQuad
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFRibbon

/-!
# Sideband coordinates on the thin core

Each pins vector here corresponds to pairs of oscillator profiles of
price-zero bandwidth. The `+` slot represents one helicity of the
emitted radiation, the `-` slot likewise but for the negative branch
(it is antilinear). Slot norms are L² action norms. Transverse vectors
are those in the exact orthocomplement of the normalized ground profile
in both slots. The key point is that we **use the same ground profile**
on shifted sidebands. This uses a dilation throughout.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Pale

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped ZoomCalc.KGrow
open ZoomCalc Pack WGeo Mem Fan
open WGeo.Pose (major minor logPlume beta f omega)
open WGeo.Prime (pose stem)
open scoped ComplexConjugate

open Fan.FanTheory

-- The factor converting both mirrored helicities and signed slot pairs.

def root [Zoom] : K := (K.sqrt 2)⁻¹

lemma root_pos [Zoom] : 0 < root := inv_pos.mpr (K.sqrt_pos.mpr (by norm_num))

lemma root_sq [Zoom] : root * root = 2⁻¹ := by
  rw [root, ← sq, inv_pow, K.sq_sqrt (by norm_num : (0 : K) ≤ 2)]

lemma root_add [Zoom] : root • (root • (1 : KC) + root • (1 : KC)) = 1 := by
  rw [smul_add, ← mul_smul, root_sq, ← add_smul,
    show (2 : K)⁻¹ + 2⁻¹ = 1 by norm_num, one_smul]

abbrev Profile [Zoom] := Y → KC

section

variable [Request] [Design] [Book] [Block] [Loom] [Prime]

def dil (i : Side) (k : K) := ((key i 0).bowl (g i k)).D 0

section
variable [Blue] (i : Side) {k : K}

lemma dil_pos (hk : GoodK k) : 0 < dil i k :=
  K.sqrt_pos.2 (mul_pos (abs_pos.2 (beta_ne i)) (freq_pos _ hk))

lemma dil_size (hk : GoodK k) : dil i k ≐ₖ[haze] 1 := by
  change K.sqrt (|beta i| * (g i k / beta i)) ≐ₖ[haze] 1
  kgrow [freq_pos i hk, freq_size i hk, Blue.beta_size i]

end

lemma ray_add (i k b) (u v : Profile) :
    ray i k b (u + v) = ray i k b u + ray i k b v := by
  simp only [ray, Sideband.Key.env, qDil_add_state, wrap_add, smul_add]

lemma ray_smul (i k b) (z : KC) (u : Profile) :
    ray i k b (z • u) = z • ray i k b u := by
  simp only [ray, Sideband.Key.env, qDil_smul, wrap_smul, smul_comm (_ : K) z]

def rayLin (i : Side) (k : K) (b : Bool) : Profile →ₗ[KC] Rad :=
  ⟨⟨ray i k b, ray_add i k b⟩, ray_smul i k b⟩

lemma ray_ksmul (i k b) (z : K) (u : Profile) :
    ray i k b (z • u) = z • ray i k b u :=
  (rayLin i k b).map_smul_of_tower z u

lemma ray_neg (i k b) (u : Profile) : ray i k b (-u) = -ray i k b u :=
  (rayLin i k b).map_neg _

section

variable [Blue] [QuadTheory]
variable (i : Side) {k : K} (hk : GoodK k) (b : Bool) {u v : Profile}
include hk

lemma env_band (hu : Band 0 u) :
    Band 0 ((key i 0).env u (g i k)) := by
  simpa only [add_zero] using!
    band_qDil (s := (dil i k)⁻¹) (a := 0) hu
      (by kgrow [dil_size i hk]) (by kgrow [dil_size i hk])

variable [Rotor] [Through] [FanTheory]

lemma fit_ray (hu : Band 0 u) : Fan.Fit 0 i k b (ray i k b u) := by
  rw [fit_iff hk, ray, ← wrap_ksmul]
  refine ⟨_, ?_, rfl⟩
  exact (env_band i hk hu).const_smul plume⁻¹

lemma kip2_ray (hu : Band 0 u) (hv : Band 0 v) :
    kip2 (ray i k b u) (ray i k b v) = kip2 u v := by
  rw [ray, ray, kip2_real_left, kip2_real_right, kip2_wrap i hk b
    (env_band i hk hu) (env_band i hk hv), ← mul_smul, ← mul_smul]
  rw [plank, ← sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ plume_pos.ne'), one_smul]
  exact kip2_qDil hu.softZ hv.softZ (inv_ne_zero (dil_pos i hk).ne')

lemma decode_fit {x : Rad} (hx : Fan.Fit 0 i k b x) : ∃ u, Band 0 u ∧ x = ray i k b u := by
  rw [fit_iff hk] at hx
  obtain ⟨u, hu, rfl⟩ := hx
  have hd := dil_size i hk
  refine ⟨plume • qDil (dil i k) u, ?_, ?_⟩
  · have hq : Band 0 (qDil (dil i k) u) := by
      simpa only [add_zero] using
        band_qDil (s := dil i k) (a := 0) hu (by kgrow [hd]) (by kgrow [hd])
    exact hq.const_smul plume
  · rw [ray_ksmul, ray, Sideband.Key.env, ← dil, ← qDil_mul,
      inv_mul_cancel₀ (dil_pos i hk).ne', qDil_one, smul_inv_smul₀ plume_pos.ne']

variable [IntegrationTheory] [KIPTheory]

lemma ray_norm (hu : Band 0 u) : knorm2 (ray i k b u) = knorm2 u := by
  have h := kip2_ray i hk b hu hu
  have s := (fit_ray i hk b hu).ess.1
  rw [s.integrableZ.kip2_self, hu.softZ.integrableZ.kip2_self] at h
  exact (sq_eq_sq₀ (knorm2_nonneg _) (knorm2_nonneg _)).mp (KC.ofK_injective h)

end

section
variable [Rotor] [Through] [Blue] [QuadTheory] [FanTheory]

lemma seed_spec (i : Side) :
    Band 0 (seed i) ∧ ray i 0 true (seed i) = (knorm2 (X i))⁻¹ • X i := by
  refine Classical.epsilon_spec (p := fun u =>
    Band 0 u ∧ ray i 0 true u = (knorm2 (X i))⁻¹ • X i) ?_
  obtain ⟨u, hu, h⟩ := decode_fit i .zero true (fit_X i)
  exact ⟨(knorm2 (X i))⁻¹ • u, hu.const_smul (knorm2 (X i))⁻¹,
    by rw [ray_ksmul, ← h]⟩

lemma seed_band (i : Side) : Band 0 (seed i) := (seed_spec _).1

omit [Blue] [QuadTheory] in
lemma X_size_pos (i : Side) : 0 < knorm2 (X i) := by
  kgrow [size_X i, knorm2_nonneg (X i)]

variable [IntegrationTheory] [KIPTheory]

lemma seed_norm (i : Side) : knorm2 (seed i) = 1 := by
  rw [← ray_norm i .zero true (seed_band i), (seed_spec i).2, knorm2_smulK,
    abs_inv, abs_of_nonneg (knorm2_nonneg _), inv_mul_cancel₀ (X_size_pos i).ne']

lemma seed_square (i : Side) : kip2 (seed i) (seed i) = 1 := by
  rw [(seed_band i).softZ.integrableZ.kip2_self, seed_norm]; simp

end

/-! ## Slot pairs -/

variable [Rotor]

/-- Witnesses `v` represented by `x,y` on its two slots. -/
structure Cast (k : K) (b : Bool) (v : pins.V) (x y : Side → Profile) : Prop where
  plus (i) : Band 0 (x i)
  minus (i) : Band 0 (y i)
  emit (i) : Fan.emit k b v i = ray i k b (x i)
  echo (i) : Fan.echo k b v i = ray i (-k) b (y i)

variable [Through] [FanTheory]
variable {k : K} {b : Bool} {v w : pins.V} {x y x' y' : Side → Profile}

namespace Cast
variable (h : Cast k b v x y) (hk : GoodK k)
include h hk

lemma lift : liftPair k b x y = v := by
  simpa only [show Fan.emit k b v = _ from funext h.emit,
    show Fan.echo k b v = _ from funext h.echo] using! recv_emit hk b v

lemma uniq (g : Cast k b w x y) : v = w := (h.lift hk).symm.trans (g.lift hk)

lemma add (g : Cast k b w x' y') : Cast k b (v + w) (x + x') (y + y') where
  plus i := (h.plus i).add (g.plus i)
  minus i := (h.minus i).add (g.minus i)
  emit i := by rw [emit_add hk, Pi.add_apply, h.emit, g.emit, ← ray_add]; rfl
  echo i := by rw [echo_add hk, Pi.add_apply, h.echo, g.echo, ← ray_add]; rfl

lemma ksmul (z : K) : Cast k b (z • v) (z • x) (z • y) where
  plus i := (h.plus i).const_smul z
  minus i := (h.minus i).const_smul z
  emit i := by rw [emit_ksmul hk, Pi.smul_apply, h.emit, ← ray_ksmul]; rfl
  echo i := by rw [echo_ksmul hk, Pi.smul_apply, h.echo, ← ray_ksmul]; rfl

lemma neg : Cast k b (-v) (-x) (-y) := by simpa using h.ksmul hk (-1)

lemma twist : Cast k b (J v) x (-y) where
  plus := h.plus
  minus i := (h.minus i).neg
  emit i := by rw [emit_J hk, h.emit]
  echo i := by rw [echo_J hk, Pi.neg_apply, h.echo, Pi.neg_apply, ray_neg]

omit hk in
lemma flip : Cast (-k) b (sharp v) y x where
  plus := h.minus
  minus := h.plus
  emit i := by rw [emit_sharp, neg_neg, h.echo]
  echo i := by rw [echo_sharp, neg_neg, h.emit]

variable [Blue] [QuadTheory]

lemma thin : Thin v := by
  rw [thin_iff_fit hk b]
  constructor
  · intro i; rw [h.emit]; exact fit_ray i hk b (h.plus i)
  · intro i; rw [h.echo]; exact fit_ray i hk.neg b (h.minus i)

lemma ip (g : Cast k b w x' y') :
    v.ip w = ∑ i, (kip2 (x i) (x' i) + kip2 (y' i) (y i)) := by
  rw [ip_eq hk b]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.emit, h.echo, g.emit, g.echo, kip2_ray i hk b (h.plus i) (g.plus i),
    kip2_ray i hk.neg b (h.minus i) (g.minus i), kip2_conj_symm]

end Cast

variable [Blue] [QuadTheory]

lemma cast (hk : GoodK k) (b : Bool) (hv : Thin v) : ∃ x y, Cast k b v x y := by
  obtain ⟨l, r⟩ := (thin_iff_fit hk b _).mp hv
  choose x hx ex using fun i => decode_fit i hk b (l i)
  choose y hy ey using fun i => decode_fit i hk.neg b (r i)
  exact ⟨x, y, hx, hy, ex, ey⟩

lemma cast_lift (hk : GoodK k) (b : Bool)
    (hx : ∀ i, Band 0 (x i)) (hy : ∀ i, Band 0 (y i)) :
    Cast k b (liftPair k b x y) x y :=
  let e := (recv_fit hk (fun i => fit_ray i hk b (hx i))
    (fun i => fit_ray i hk.neg b (hy i))).2
  ⟨hx, hy, congrFun e.1, congrFun e.2⟩

/-! ## Ground slots -/

def seedSlot (i : Side) : Side → Profile :=
  Pi.single i (root • seed i)

lemma seedSlot_band (i j : Side) : Band 0 (seedSlot i j) := by
  by_cases h : j = i
  · rw [seedSlot, h, Pi.single_eq_same]
    exact (seed_band i).const_smul root
  · rw [seedSlot, Pi.single_eq_of_ne h]
    exact .zero

lemma cast_R (hk : GoodK k) (b i) : Cast k b (R k b i) (seedSlot i) (seedSlot i) :=
  cast_lift hk b (seedSlot_band _) (seedSlot_band _)

lemma cast_P (hk : GoodK k) (b i) : Cast k b (P k b i) (seedSlot i) (-seedSlot i) :=
  (cast_R hk b i).twist hk

lemma J_P (hk : GoodK k) (b i) : J (P k b i) = R k b i := by
  have c := (cast_P hk b i).twist hk
  rw [neg_neg] at c
  exact c.uniq hk (cast_R hk b i)

lemma sharp_R (hk : GoodK k) (b i) : sharp (R k b i) = R (-k) b i :=
  (cast_R hk b i).flip.uniq hk.neg (cast_R hk.neg b i)

lemma sharp_P (hk : GoodK k) (b i) : sharp (P k b i) = -P (-k) b i := by
  rw [P, sharp_J, sharp_R hk]; rfl

lemma Cast.single {u a : Profile} {i : Side}
    (h : Cast k b v x y) (hk : GoodK k)
    (g : Cast k b w (Pi.single i u) (Pi.single i a)) :
    w.ip v = kip2 u (x i) + kip2 (y i) a := by
  rw [g.ip hk h, Finset.sum_eq_single i, Pi.single_eq_same, Pi.single_eq_same]
  · intro j _ hn; simp [Pi.single_eq_of_ne hn]
  · simp

lemma Cast.tone (h : Cast k b v x y) (hk : GoodK k) (i) :
    (R k b i).ip v = root • (kip2 (seed i) (x i) + kip2 (y i) (seed i)) := by
  rw [h.single hk (cast_R hk b i), kip2_real_left, kip2_real_right, smul_add]

lemma Cast.pitch (h : Cast k b v x y) (hk : GoodK k) (i) :
    (P k b i).ip v = root • (kip2 (seed i) (x i) - kip2 (y i) (seed i)) := by
  have c := cast_P hk b i
  rw [seedSlot, ← Pi.single_neg] at c
  rw [h.single hk c, kip2_real_left, kip2_neg_right, kip2_real_right,
    smul_sub, sub_eq_add_neg]

lemma Cast.null (h : Cast k b v x y) (hk : GoodK k) (t : Trans k b v) (i) :
    kip2 (seed i) (x i) = 0 ∧ kip2 (seed i) (y i) = 0 := by
  obtain ⟨l, r⟩ := t i
  rw [h.tone hk, smul_eq_zero_iff_right root_pos.ne'] at l
  rw [h.pitch hk, smul_eq_zero_iff_right root_pos.ne'] at r
  rw [← kip2_conj_symm (seed i) (y i), map_eq_zero]
  constructor
  · linear_combination (l + r) / 2
  · linear_combination (l - r) / 2

variable [IntegrationTheory] [KIPTheory]

lemma ip_R (hk : GoodK k) (b i j) : (R k b i).ip (R k b j) = if i = j then 1 else 0 := by
  rw [(cast_R hk b j).tone hk, seedSlot]
  split
  · subst j; rw [Pi.single_eq_same, kip2_real_left, kip2_real_right, seed_square, root_add]
  · rename_i h; simp [Pi.single_eq_of_ne h]

lemma ip_P (hk : GoodK k) (b i j) : (P k b i).ip (P k b j) = if i = j then 1 else 0 := by
  rw [(cast_P hk b j).pitch hk, ← ip_R hk b, (cast_R hk b j).tone hk, Pi.neg_apply,
    kip2_neg_left, sub_neg_eq_add]

omit [IntegrationTheory] [KIPTheory] in
lemma ip_R_P (hk : GoodK k) (b i j) : (R k b i).ip (P k b j) = 0 := by
  rw [(cast_P hk b j).tone hk, seedSlot, Pi.neg_apply, kip2_neg_left]
  by_cases h : i = j
  · subst j
    rw [Pi.single_eq_same, kip2_real_left, kip2_real_right, add_neg_cancel, smul_zero]
  · simp [Pi.single_eq_of_ne h]

end

/-! ## Sizes -/

section
variable [Zoom] {a : Ultra.Budget}

lemma soft_sum_le {ι : Type} [Fintype ι] {f g : ι → K}
    (h : ∀ i, f i ≲ₖ[a] g i) (hg : ∀ i, 0 ≤ g i) :
    (∑ i, f i) ≲ₖ[a] ∑ i, g i :=
  KBound.sum fun i hi => (h i).trans
    (.of_le (hg _) (Finset.single_le_sum (fun j _ => hg j) hi))

lemma soft_sum {ι : Type} [Fintype ι] {f g : ι → K}
    (h : ∀ i, f i ≐ₖ[a] g i) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    (∑ i, f i) ≐ₖ[a] ∑ i, g i :=
  ⟨soft_sum_le (fun i => (h i).1) hg, soft_sum_le (fun i => (h i).2) hf⟩

end

section

variable [Request] [Design] [Book] [Block] [Loom] [Prime] [Rotor]
variable {k : K} {b : Bool} {v : pins.V}

lemma heat_nonneg [Blue] : 0 ≤ heat k b v :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Blue.mass_pos _).le (by positivity)

variable [Through] [FanTheory] [GenericTheory] [IntegrationTheory] [KIPTheory]

lemma size_eq (hk : GoodK k) (b : Bool) (v : pins.V) :
    v.size ^ 2 = ∑ i, ((knorm2 (emit k b v i)) ^ 2 + (knorm2 (echo k b v i)) ^ 2) := by
  rw [Pins.V.sq_size, ip_eq hk b, KC.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(emit_fit hk b v i).ess.1.integrableZ.kip2_self,
    (echo_fit hk b v i).ess.1.integrableZ.kip2_self,
    KC.conj_ofK, ← KC.ofK_add, KC.ofK_re]

variable [Blue]

lemma thermal (hk : GoodK k) (b : Bool) (v : pins.V) :
    v.size ^ 2 ≐ₖ[thin] heat k b v := by
  rw [size_eq hk b v, heat]
  refine soft_sum ?_ (fun _ => by positivity)
    (fun _ => mul_nonneg (Blue.mass_pos _).le (by positivity))
  intro i
  kgrow [Blue.mass_price (other i)]

variable [QuadTheory]
variable {x y : Side → Profile}

lemma Cast.size (h : Cast k b v x y) (hk : GoodK k) :
    v.size ^ 2 = ∑ i, (knorm2 (x i) ^ 2 + knorm2 (y i) ^ 2) := by
  rw [size_eq hk b v]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.emit, h.echo, ray_norm i hk b (h.plus i), ray_norm i hk.neg b (h.minus i)]

omit [GenericTheory] in
lemma Cast.heat_eq (h : Cast k b v x y) (hk : GoodK k) :
    heat k b v = ∑ i, mass (other i) * (knorm2 (x i) ^ 2 + knorm2 (y i) ^ 2) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.emit, h.echo, ray_norm i hk b (h.plus i), ray_norm i hk.neg b (h.minus i)]

omit [GenericTheory] in
lemma Cast.warm (h : Cast k b v x y) (hk : GoodK k) (i) :
    mass (other i) * (knorm2 (x i) ^ 2 + knorm2 (y i) ^ 2) ≤ heat k b v := by
  rw [h.heat_eq hk]
  exact Finset.single_le_sum (f := fun i => mass (other i) *
    (knorm2 (x i) ^ 2 + knorm2 (y i) ^ 2)) (fun i _ =>
      mul_nonneg (Blue.mass_pos _).le (by positivity)) (Finset.mem_univ i)

lemma Cast.le (h : Cast k b v x y) (hk : GoodK k) (i) :
    knorm2 (x i) ≤ v.size ∧ knorm2 (y i) ≤ v.size := by
  have e : knorm2 (x i) ^ 2 + knorm2 (y i) ^ 2 ≤ v.size ^ 2 := by
    rw [h.size hk]
    exact Finset.single_le_sum (f := fun i => knorm2 (x i) ^ 2 + knorm2 (y i) ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ i)
  constructor <;> refine le_of_sq_le_sq ?_ v.size_nonneg
  · exact (le_add_of_nonneg_right (sq_nonneg _)).trans e
  · exact (le_add_of_nonneg_left (sq_nonneg _)).trans e

end

section
variable [Zoom] [KIPTheory] {u : Profile}

lemma cost_iff (hu : Band 0 u) (a) : Price a u ↔ Price a (knorm2 u) :=
  ⟨fun h => by simpa using hu.price_knorm2 h,
    fun h => by simpa using hu.price_of_price_knorm2 h⟩

lemma fit_of_size (hu : Band 0 u) (h : Price 0 (knorm2 u)) : Sideband.Fit u :=
  ⟨hu, (cost_iff hu _).mpr h⟩

lemma size_of_fit (hu : Sideband.Fit u) : Price 0 (knorm2 u) :=
  (cost_iff hu.band _).mp hu.price

end

section
variable [Request] [Design] [Book] [Block] [Loom] [Prime]
variable [Rotor] [Through] [Blue] [QuadTheory] [FanTheory] [IntegrationTheory] [KIPTheory]

lemma seed_fit (i : Side) : Sideband.Fit (seed i) :=
  fit_of_size (seed_band i) (by rw [seed_norm]; exact .one)

variable [GenericTheory]
variable {k : K} {b : Bool} {v : pins.V} {x y : Side → Profile}

lemma Cast.fit (h : Cast k b v x y) (hk : GoodK k) (pv : Price 0 v) (i) :
    Sideband.Fit (x i) ∧ Sideband.Fit (y i) := by
  have e := h.le hk i
  have p := pv.size
  exact ⟨fit_of_size (h.plus _) (p.of_le (knorm2_nonneg _) e.1),
    fit_of_size (h.minus _) (p.of_le (knorm2_nonneg _) e.2)⟩

lemma Cast.price (h : Cast k b v x y) (hk : GoodK k)
    (hx : ∀ i, Sideband.Fit (x i)) (hy : ∀ i, Sideband.Fit (y i)) :
    Price 0 v := by
  have z : Price 0 (v.size ^ 2) := by
    rw [h.size hk]
    exact Price.sum fun i _ => by kgrow [size_of_fit (hx i), size_of_fit (hy i)]
  rw [← Pins.V.price_size_iff]
  kgrow [z]

end

/-! ## Helicity fold -/

section
variable [Zoom]

def reflect (u : Profile) : Profile := u ∘ yflip

lemma flip_orth : KOrth yflip := by
  intro x y
  simp [pairZ_pi, yflip, Fin.sum_univ_two]

def reflectLin : Profile →ₗ[KC] Profile :=
  ⟨⟨reflect, fun _ _ => rfl⟩, fun _ _ => rfl⟩

lemma reflect_reflect (u : Profile) : reflect (reflect u) = u := by
  funext y
  have : yflip (yflip y) = y := by ext i; fin_cases i <;> simp [yflip]
  exact congrArg u this

lemma reflect_dil (u : Profile) (s) : qDil s (reflect u) = reflect (qDil s u) := by
  funext y
  simp only [reflect, Function.comp_apply, qDil, flip_orth.linear.map_smul]

variable {u v : Profile}

lemma reflect_band (hu : Band 0 u) : Band 0 (reflect u) :=
  hu.precomp flip_orth.equiv.toLinearMap (fun _ => flip_orth.price_iff.mp)
    (fun _ => flip_orth.price_iff.mpr)

lemma reflect_cost {p} (hu : Price p u) : Price p (reflect u) :=
  fun _ => hu _

lemma reflect_fit (hu : Sideband.Fit u) : Sideband.Fit (reflect u) :=
  ⟨reflect_band hu.band, reflect_cost hu.price⟩

lemma reflect_ip [IntegrationTheory] [LinChangeTheory] (hu : SoftZ u) (hv : SoftZ v) :
    kip2 (reflect u) (reflect v) = kip2 u v := by
  refine flip_orth.integralZ_comp (f := fun y => kip (u y) (v y)) ?_
  rw [integrableZ_volumeZ]
  obtain ⟨l, p, h⟩ := integrableZ_volumeZ.mp hu.integrableZ
  refine ⟨l.kip ((integrableZ_volumeZ.mp hv.integrableZ).1), p,
    fun y hn => h y fun e => hn ?_⟩
  simp [e]

end

section
variable [Request] [Design] [Block]

/-- Polarizations of a slot. -/
def pol (b : Bool) (j : Fin 2) : Profile →ₗ[KC] Profile :=
  root • (if j = 0 then LinearMap.id else shade b • reflectLin)

lemma pol_zero (b u) : pol b 0 u = root • u := by rw [pol, ite_eq_left rfl]; rfl
lemma pol_one (b u) : pol b 1 u = root • shade b • reflect u := by
  rw [pol, ite_eq_right one_ne_zero]; rfl

lemma pol_band {u : Profile} (hu : Band 0 u) (b j) : Band 0 (pol b j u) := by
  fin_cases j
  · rw [show (⟨0, _⟩ : Fin 2) = 0 from rfl, pol_zero]; exact hu.const_smul root
  · change Band 0 (pol b 1 u)
    rw [pol_one]; exact ((reflect_band hu).const_smul (shade b)).const_smul root

variable [Book] [Loom] [Prime]

def unscale (i : Side) (k : K) : Profile →ₗ[KC] Profile :=
  qDilLinear (dil i k)⁻¹

/-- Single-helicity packet; position scale adjusted to the slot frequency. -/
def pack (i : Side) (k : K) (j : Fin 2) : Profile →ₗ[KC] Rad :=
  let c : Profile →ₗ[KC] Mem.Pattern KC := LinearMap.pi fun _ => unscale i k
  ((Fan.line i).packOneLinear plume j (fun _ => g i k)).comp c

lemma pack_eq (i k j u) :
    pack i k j u = (key i j).put plume u (g i k) := rfl

/-- The two-helicity packet at specified parity; its action length is `plume` times profile
length. -/
def wavelet (i : Side) (k : K) (b : Bool) : Profile →ₗ[KC] Rad :=
  plume • rayLin i k b

lemma wavelet_eq (i k b u) : wavelet i k b u = plume • ray i k b u := rfl

/-- Stationary amplitude in these conventions; `X` is `vol` times the seed wavelet. -/
def vol (i : Side) : K := plume⁻¹ * knorm2 (X i)

variable [Rotor] [Through] [FanTheory]
variable (i : Side) {k : K} (hk : GoodK k) (b : Bool)

lemma tuned_low (hk : GoodK k) :
    Tuned (row i k) (1 - a₀) (1 - a₀) (1 - a₀) plume (Fan.line i) (fun _ => g i k) := by
  simpa using tuned (s := 0) le_rfl (by norm_num) i hk

variable [Blue] [QuadTheory]

lemma packet_X : X i = wavelet i 0 true (vol i • seed i) := by
  rw [wavelet_eq, ray_ksmul, (seed_spec _).2, ← mul_smul, ← mul_smul, vol, ← mul_assoc,
    mul_inv_cancel₀ plume_pos.ne', one_mul, mul_inv_cancel₀ (X_size_pos i).ne', one_smul]

include hk

omit [Rotor] [Through] [FanTheory] in
lemma cut_sheet {u : Profile} (hu : Band 0 u) :
    CutWeb (1 - a₀) (1 - a₀) (1 - a₀) (fun _ => unscale i k u) := by
  unfold CutWeb
  rw [sub_self, ← two_mul, sub_self]
  exact Web.const (env_band i hk hu)

lemma split_ray {u : Profile} (hu : Band 0 u) :
    wavelet i k b u = ∑ j, pack i k j (pol b j u) := by
  rw [Fin.sum_univ_two, pol_zero, pol_one, LinearMap.map_smul_of_tower,
    LinearMap.map_smul_of_tower _ root, LinearMap.map_smul_of_tower,
    ← smul_add, wavelet_eq, ray, smul_inv_smul₀ plume_pos.ne', wrap_split i hk b (env_band i hk hu)]
  rw [pack_eq i k 1, Sideband.Key.put, Sideband.Key.env, Sideband.Key.env, reflect_dil]
  rfl

lemma recovered [Kinematics] {u : Profile} (hu : Band 0 u) (j : Fin 2) :
    (Fan.line i).unpackOne plume j (fun _ => g i k) (wavelet i k b u) =
      (fun _ => unscale i k (pol b j u)) := by
  rw [split_ray i hk b hu]
  exact congrFun (TunedPair.recover_render (g := fun _ _ => g i k)
    (u := fun j _ => unscale i k (pol b j u))
    (fun _ => tuned_low i hk) (fun _ => cut_sheet i hk (pol_band hu _ _))) j

end

/-! ## Comparison with the binding profiles

The supplied normalization is in amplitude rather than action, so we
also compare lengths.
-/

section

variable [Zoom] [KIPTheory] [IntegrationTheory]

lemma length_diff {u v : Profile} (hu : Band 0 u) (hv : Band 0 v) {p}
    (h : Price p (u - v)) : Price p (knorm2 u - knorm2 v) := by
  have d : Band 0 (u - v) := hu.sub hv
  have i : IntegrableZ (u - v) volumeZ := (hu.sub hv).softZ.integrableZ
  have a := i.knorm2_add_le hv.softZ.integrableZ
  have b := (show IntegrableZ (-(u - v)) volumeZ from i.neg).knorm2_add_le hu.softZ.integrableZ
  rw [sub_add_cancel] at a
  rw [knorm2_neg, neg_sub, sub_add_cancel] at b
  have c := (cost_iff d _).mp h
  refine c.of_abs_le (le_trans ?_ (le_abs_self _))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end

section

variable [Request] [Design] [Book] [Block]

/-- Leading amplitude: square root of mass over temporal frequency. -/
def idealVol (i : Side) [Loom] [Prime] : K := K.sqrt (mass i / f i)

section
variable [Loom] [Prime] [Blue]

lemma f_price (i) : ExactPrice 0 (f i) := by kgrow [Blue.f_size i]
lemma idealVol_pos (i) : 0 < idealVol i := K.sqrt_pos.mpr (div_pos (Blue.mass_pos _) (Blue.f_pos _))
lemma idealVol_price (i) : ExactPrice 0 (idealVol i) := by
  rw [idealVol]; kgrow [f_price i, Blue.f_pos i, Blue.mass_price i, Blue.mass_pos i]
lemma idealVol_sq (i) : idealVol i * idealVol i = mass i / f i := by
  rw [idealVol, ← sq]; exact K.sq_sqrt (div_pos (Blue.mass_pos _) (Blue.f_pos _)).le

end

variable [UniformPair]

/-- The ideal ground profile from the paired chamber. -/
abbrev ideal (i : Side) : Profile := UniformPair.u i

lemma ideal_band (i : Side) : Band 0 (ideal i) := (UniformPair.tame i).band

lemma reflect_ideal (i : Side) : reflect (ideal i) = ideal i :=
  funext fun y => UniformPair.radial i (flip_orth y y)

variable [KIPTheory] [IntegrationTheory]

lemma ideal_norm (i : Side) : knorm2 (ideal i) = 1 := by
  apply (sq_eq_sq₀ (knorm2_nonneg _) zero_le_one).mp
  apply KC.ofK_injective
  rw [← (ideal_band _).softZ.integrableZ.kip2_self, one_pow, KC.ofK_one]
  exact UniformPair.unit _

lemma ideal_fit (i : Side) : Sideband.Fit (ideal i) :=
  fit_of_size (ideal_band _) (by rw [ideal_norm]; exact .one)

end

section

variable [Request] [Design] [Book] [Block] [Loom] [Prime]
variable [Rotor] [Through] [FanTheory]

lemma vol_pos (i) : 0 < vol i := mul_pos (inv_pos.2 plume_pos) (X_size_pos i)

lemma vol_price (i) : ExactPrice 0 (vol i) := by
  rw [vol]; kgrow [plume_price, size_X i]

variable [Blue] [QuadTheory]

lemma image_part [Kinematics] (i) :
    part pose i 0 stem.X 0 = (K.sqrt (f i) * root) • vol i • seed i := by
  let a := vol i • seed i
  have ha : Band 0 a := (seed_band i).const_smul (vol i)
  have p : poseStamp i = fun _ => g i 0 := funext fun _ => by
    rw [poseStamp, center_eq, mul_comm]
  have d : (poseBowl pose i).D 0 = dil i 0 := by
    simp only [dil, Sideband.Key.bowl, Sideband.Key.f, key, Fan.line, poseBowl, center_eq,
      mul_div_cancel_right₀ _ (beta_ne i)]
  rw [part, Bowl.std, d, p]
  change K.sqrt (f i) • qDil (dil i 0) ((Fan.line i).unpackOne plume 0 _ (X i) 0) = _
  rw [packet_X, recovered i .zero true ha, pol_zero]
  change _ • qDil _ (qDil (dil i 0)⁻¹ _) = _
  rw [← qDil_mul, mul_inv_cancel₀ (dil_pos i GoodK.zero).ne', qDil_one, mul_smul]

variable [KIPTheory] [IntegrationTheory] [UniformPair]

private lemma compare (i)
    (h : Price (1 - a₀) (vol i • seed i - idealVol i • ideal i)) :
    Price (1 - a₀) (seed i - ideal i) ∧ Price (1 - a₀) (vol i - idealVol i) := by
  have a : Band 0 (vol i • seed i) := (seed_band i).const_smul (vol i)
  have b : Band 0 (idealVol i • ideal i) := (ideal_band i).const_smul (idealVol i)
  have c := length_diff a b h
  rw [knorm2_smulK, knorm2_smulK, seed_norm, ideal_norm, mul_one, mul_one,
    abs_of_pos (vol_pos _), abs_of_pos (idealVol_pos _)] at c
  refine ⟨?_, c⟩
  have m := c.smul (ideal_fit i).price
  rw [add_zero, sub_smul] at m
  have r := (vol_price i).inv.price.smul (h.sub m)
  rwa [sub_sub_sub_cancel_right, ← smul_sub, inv_smul_smul₀ (vol_pos i).ne',
    neg_zero, zero_add] at r

variable [Kinematics] [PrimeLaws] [Preset] [PrimeOK] [PresetOK]

theorem makeImage : Image := by
  have posed := PresetOK.posed PrimeLaws.valid PrimeOK.raw
  rw [PrimeOK.cell] at posed
  have hi (i) : Price (1 - a₀) (vol i • seed i - idealVol i • ideal i) := by
    have e := posed.error i 0 0
    change Price _ (part _ _ _ _ _ - K.sqrt (mass i / 2) • ideal i) at e
    have hp : 0 < K.sqrt (f i) * root :=
      mul_pos (K.sqrt_pos.mpr (Blue.f_pos _)) root_pos
    have eq : K.sqrt (mass i / 2) = K.sqrt (f i) * root * idealVol i := by
      apply (sq_eq_sq₀ (K.sqrt_nonneg _) (mul_pos hp (idealVol_pos _)).le).mp
      rw [K.sq_sqrt (div_pos (Blue.mass_pos _) (by norm_num)).le, mul_pow, mul_pow,
        K.sq_sqrt (Blue.f_pos i).le, sq root, root_sq, sq, idealVol_sq]
      have := (Blue.f_pos i).ne'
      field_simp
    rw [image_part, eq, mul_smul _ (idealVol i), ← smul_sub] at e
    have q : Price 0 (K.sqrt (f i) * root)⁻¹ := by
      rw [root]; kgrow [Blue.f_pos i, f_price i]
    simpa only [inv_smul_smul₀ hp.ne', zero_add] using q.smul e
  exact ⟨fun i => (compare i (hi i)).1, fun i => (compare i (hi i)).2⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.WStable.Pale.makeImage

/-! ## Normalized slot calculus -/

section
variable [Zoom] {u v : Profile}

lemma diff_band (hu : Band 0 u) (hv : Band 0 v) : Band 0 (u - v) :=
  hu.sub hv

lemma scale_band (hu : Band 0 u) (a : K) : Band 0 (a • u) :=
  hu.const_smul a

lemma diff_fit (hu : Sideband.Fit u) (hv : Sideband.Fit v) :
    Sideband.Fit (u - v) := ⟨diff_band hu.band hv.band, hu.price.sub hv.price⟩

lemma scale_fit (hu : Sideband.Fit u) {a : K} (ha : Price 0 a) :
    Sideband.Fit (a • u) :=
  ⟨scale_band hu.band _, by simpa using ha.smul hu.price⟩

variable [SobTheory]

lemma scale_tame (hu : LowTame u) {a : K} (ha : a ≲ₖ[haze] 1) : LowTame (a • u) := by
  refine schwartzCap_iff_sob.mpr ⟨scale_band hu.band _, fun j => ?_⟩
  rw [sob_smulK]
  kgrow [ha, (schwartzCap_iff_sob.mp hu).2 j]

lemma close_tame [KIPTheory] (hu : Band 0 u) (hv : LowTame v)
    {p : ℝ} (hp : 0 < p) (h : Price p (u - v)) : LowTame u := by
  refine schwartzCap_iff_sob.mpr ⟨hu, fun j => ?_⟩
  have d := diff_band hu hv.band
  have q : Price p (sob j (u - v)) := by
    simpa using price_sob d le_rfl ((cost_iff d _).mp h) j
  have a := sob_add_le d.softZ hv.band.softZ j
  rw [sub_add_cancel] at a
  kgrow [hp, q, a, sob_nonneg j u, (schwartzCap_iff_sob.mp hv).2 j]

end

section
variable [Request] [Design] [Block]

lemma shade_size (b : Bool) : Fan.shade b ≐ₖ[haze] 1 := by
  rw [Fan.shade]; split <;> kgrow []

def sign (b : Bool) (j : Fin 2) : K := if j = 0 then 1 else shade b

lemma sign_true (j) : sign true j = 1 := by simp [sign, shade]

omit [Request] [Design] [Block] in
lemma bit (j : Fin 2) : j = 0 ∨ j = 1 := by fin_cases j <;> decide

lemma pol_cost {u : Profile} {a} (hu : Price a u) (b j) : Price a (pol b j u) := by
  have m : Price 0 root := by rw [root]; kgrow []
  have c : Price 0 (shade b) := by kgrow [shade_size b]
  rcases bit j with rfl | rfl
  · rw [pol_zero]; simpa using m.smul hu
  · rw [pol_one]; simpa using m.smul (c.smul (reflect_cost hu))

lemma pol_fit {u : Profile} (hu : Sideband.Fit u) (b j) : Sideband.Fit (pol b j u) :=
  ⟨pol_band hu.band b j, pol_cost hu.price b j⟩

variable [Book] [UniformPair]

lemma ideal_pol (i : Side) (b j) :
    pol b j (ideal i) = (root * sign b j) • ideal i := by
  rcases bit j with rfl | rfl
  · simp [pol_zero, sign]
  · simp [pol_one, sign, reflect_ideal, mul_smul]

lemma ideal_tame (i : Side) : LowTame (ideal i) where
  band := ideal_band i
  bound m n x v hv := ((UniformPair.tame i).bound m n x v hv).up

end

section
variable [Request] [Design] [Book] [Block] [Loom] [Prime] [UniformPair] [Image]

lemma near_seed (i) : Price (1 - a₀) (seed i - ideal i) := Image.close _

lemma near_pol (b i j) :
    Price (1 - a₀) (pol b j (seed i) - (root * sign b j) • ideal i) := by
  rw [← ideal_pol, ← map_sub]
  exact pol_cost (near_seed _) _ _

lemma even_seed (i) : Price (1 - a₀) (reflect (seed i) - seed i) := by
  have q : Price (1 - a₀) (reflect (seed i) - reflect (ideal i)) :=
    reflect_cost (near_seed i)
  simpa only [reflect_ideal, sub_sub_sub_cancel_right] using q.sub (near_seed i)

variable [Rotor] [Through] [Blue] [QuadTheory] [FanTheory] [KIPTheory] [SobTheory]

lemma seed_tame (i) : LowTame (seed i) :=
  close_tame (seed_band _) (ideal_tame _) expense (near_seed _)

lemma tame_pol (b i j) : LowTame (pol b j (seed i)) := by
  refine close_tame (pol_band (seed_band i) b j) ?_ expense (near_pol b i j)
  refine scale_tame (ideal_tame _) ?_
  rw [sign, root]; split <;> kgrow [shade_size b]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Pale
