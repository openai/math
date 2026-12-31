module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCorePhaseSpace

/-!
# Oscillator rotations

Oscillator calculus over K, in particular for the compact part of the chart
changes in ADS. Time rotation is the exponential of i times number;
thus the phase-space convention is counterclockwise.

* `KUnitary` = orthogonal symplectic.
* `kNumber` = (harmonic oscillator − dimension)/2.
* `RotateTheory`, including the exact vacuum-fixed lifting of `KUnitary`
  transformations by `kRotate` and the action of `phaseRot`.
* The weak criterion for arcs in the packet space (`arc_iff_kip2`). This
  gives a very soft commutation principle: operators admitting L² adjoints
  in this space preserve arcs and commute with their derivatives.

The action here is on scalar packets; apply entrywise for arrays.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

public section
noncomputable section

open scoped FastAdd

section
namespace Pack
open ZoomCalc

/-! ## Unitary transformations -/

variable [Zoom]
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {M N : A × A → A × A}

/-- Orthogonal and symplectic. -/
structure KUnitary (M : A × A → A × A) : Prop where
  orth : KOrth M
  sympl : KSympl M

namespace KUnitary

theorem id : KUnitary (id : A × A → A × A) := ⟨.id, .id⟩

theorem comp (h : KUnitary M) (k : KUnitary N) : KUnitary (M ∘ N) :=
  ⟨h.orth.comp k.orth, h.sympl.comp k.sympl⟩

theorem symm {e : (A × A) ≃ₗ[K] (A × A)} (h : KUnitary e) : KUnitary e.symm :=
  ⟨h.orth.symm, h.sympl.symm⟩

theorem invFun (h : KUnitary M) : KUnitary (Function.invFun M) :=
  ⟨h.orth.invFun, h.sympl.invFun⟩

theorem bijective (h : KUnitary M) : Function.Bijective M := h.orth.bijective

theorem psJ (h : KUnitary M) (v : A × A) : psJ (M v) = M (psJ v) :=
  h.orth.kSympl_iff.mp h.sympl v

theorem phaseRot (h : KUnitary M) (t : K) (v : A × A) :
    phaseRot t (M v) = M (phaseRot t v) :=
  h.orth.phaseRot h.sympl t v

end KUnitary

theorem kUnitary_psJ : KUnitary (psJ (A:=A)) := ⟨kOrth_psJ, kSympl_psJ⟩

theorem kUnitary_phaseRot (t : K) : KUnitary (phaseRot (A:=A) t) :=
  ⟨kOrth_phaseRot t, kSympl_phaseRot t⟩

theorem KOrth.kUnitary {f : A → A} (h : KOrth f) : KUnitary (Prod.map f f) :=
  ⟨fun _ _ => by simp only [pairZ_prod, Prod.map_fst, Prod.map_snd, h _ _],
    fun _ _ => by simp only [psPair, Prod.map_fst, Prod.map_snd, h _ _]⟩

/-! ## Linearity -/

section
variable (M) (x y : A → KC)

theorem kRotate_add : kRotate M (x + y) = kRotate M x + kRotate M y := by
  funext
  simp only [kRotate, kwin_add_right, Pi.add_apply, mul_add, integralZ_add, smul_add]

theorem kRotate_smul (c : KC) (x : A → KC) : kRotate M (c • x) = c • kRotate M x := by
  funext
  simp only [kRotate, kwin_smul_right, Pi.smul_apply, mul_smul_comm, integralZ_csmul]
  exact smul_comm ..

/-- Rotation as a linear map. -/
@[expose] def kRotateLinear : (A → KC) →ₗ[KC] (A → KC) where
  toFun := kRotate M
  map_add' := kRotate_add M
  map_smul' := kRotate_smul M

@[simp] theorem kRotateLinear_apply : kRotateLinear M x = kRotate M x := rfl

@[simp] theorem kRotate_zero : kRotate M 0 = 0 := map_zero (kRotateLinear M)

@[simp] theorem kRotate_neg : kRotate M (-x) = -kRotate M x := map_neg (kRotateLinear M) x

theorem kRotate_sub : kRotate M (x - y) = kRotate M x - kRotate M y :=
  map_sub (kRotateLinear M) x y

theorem kRotate_real (c : K) (x : A → KC) : kRotate M (c • x) = c • kRotate M x :=
  map_smul ((kRotateLinear M).restrictScalars K) c x

end

/-- Oscillator number operator. -/
@[expose] def kNumber (x : A → KC) (q : A) : KC :=
  (1/2 : K) • ((pairZ q q - Nat.card (Cart.Index A)) • x q -
    ∑ᶠ i, difZ (fun r ↦ difZ x r (Cart.unit i)) q (Cart.unit i))

section
variable (ι : Type) [Finite ι]

/-- Coordinates of a K-array. -/
@[expose] def cartIndexPiK : Cart.Index (ι → K) ≃ ι :=
  Equiv.sigmaUnique ι (fun _ ↦ Unit)

theorem card_index_pi_k : Nat.card (Cart.Index (ι → K)) = Nat.card ι :=
  Nat.card_congr (cartIndexPiK ι)

end

section
variable {ι : Type} [Fintype ι]

theorem pairZ_eq_dot (q r : ι → K) : pairZ q r = q ⬝ᵥ r := by
  simp only [pairZ_pi, pairZ_k]
  rfl

theorem cart_unit_pi_k [DecidableEq ι] (i : ι) :
    Cart.unit ((cartIndexPiK ι).symm i) = Pi.single i 1 := by
  apply pairZ_left_ext
  intro z
  rw [pairZ_unit_left, pairZ_eq_dot, single_dotProduct, one_mul]
  rfl

theorem kNumber_pi [DecidableEq ι] (x : (ι → K) → KC) (q : ι → K) :
    kNumber x q = (1/2 : K) • ((q ⬝ᵥ q - Fintype.card ι) • x q -
      ∑ i, difZ (fun r ↦ difZ x r (Pi.single i 1)) q (Pi.single i 1)) := by
  rw [kNumber, card_index_pi_k, Nat.card_eq_fintype_card, pairZ_eq_dot,
    ← finsum_comp_equiv (cartIndexPiK ι).symm, finsum_eq_sum_of_fintype]
  simp only [cart_unit_pi_k]

end

end Pack
end

section
namespace Pack
open ZoomCalc

/-! ## The weak arc criterion -/

variable [Zoom] [IntegrationTheory]
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]

private theorem arc_common_price [GenericTheory] {x : K → A → B} (ha : Arc x)
    (hx : ∀ t ∈ delta, SoftZ (x t)) :
    ∃ p, ∀ t ∈ delta, ∀ q, x t q ≠ 0 → Price p q := by
  obtain ⟨s, hs, -, h⟩ :=
    arc_common_support (fun q _ => ha.apply q) (fun t ht => (hx t ht).integrableZ)
  obtain ⟨p, hp⟩ := hs.exists_price
  exact ⟨p, fun t ht q hq => hp q (h t ht q (Set.mem_univ _) hq)⟩

variable [Module KC B] [IsScalarTower K KC B] [FourierTheory]
variable {x : K → A → B}

theorem arc_common_band [GenericTheory] (ha : Arc x) (hx : ∀ t ∈ delta, SoftZ (x t)) :
    ∃ p, ∀ t ∈ delta, Band p (x t) := by
  have hf : Arc (fun t ↦ fourierZ (x t)) :=
    (arc_iff_fourierZ (fun t ht => (hx t ht).lifts) (fun t ht => (hx t ht).boundSupportZ)).mp ha
  obtain ⟨p, hp⟩ := arc_common_price ha hx
  obtain ⟨r, hr⟩ := arc_common_price hf (fun t ht => (hx t ht).fourierZ)
  exact ⟨-min p r, fun t ht => phaseBand_iff_support.mpr ⟨(hx t ht).lifts,
    fun q h => (hp t ht q h).mono (by rw [neg_neg]; exact min_le_left ..),
    fun q h => (hr t ht q h).mono (by rw [neg_neg]; exact min_le_right ..)⟩⟩

theorem softZ_difZ_arc [GenericTheory] [ArcTheory] (ha : Arc x)
    (hx : ∀ t ∈ delta, SoftZ (x t)) {t} (ht : t ∈ delta) (v : K) :
    SoftZ (fun q ↦ difZ (fun s ↦ x s q) t v) :=
  let ⟨_, hp⟩ := arc_common_band ha hx
  (phaseBand_difZ_arc ha hp ht v).softZ

theorem arc_iff_kip2 [UnitaryCart B] [KIPTheory] [ElemTheory]
    (hx : ∀ t ∈ delta, SoftZ (x t)) :
    Arc x ↔ ∀ y, SoftZ y → Arc (fun t ↦ kip2 y (x t)) := by
  constructor
  · exact fun ha y hy => arc_kip2 (.const _) ha
      (fun _ _ => hy.integrableZ) (fun t ht => (hx t ht).integrableZ)
  intro h
  have hh (y : A → B) (hy : SoftZ y) (q : A) : Arc (fun t ↦ kip (y q) (x t q)) := by
    have hi (t) (ht : t ∈ delta) : SoftZ (fun r ↦ kip (y r) (x t r)) :=
      hy.bilinear (hx t ht) kipLinear
    refine (arc_iff_fourierZ (fun t ht => (hi t ht).lifts)
      (fun t ht => (hi t ht).boundSupportZ)).mpr (fun ξ => ?_) q
    refine ((Arc.const (fourierScale A)).smul (h _ (hy.weylShift (0,ξ)))).congr ?_
    intro t _
    simp only [fourierZ_apply, kip2, weylShift_modulate, kip_smul_left, KC.conj_phase, smul_eq_mul]
  intro q
  rw [Cart.arc_iff]
  intro i
  let l := pairZLinear (Cart.unit i)
  by_cases hz : ∀ t ∈ delta, l (x t q) = 0
  · exact (Arc.const 0).congr fun t ht => (hz t ht).symm.trans (pairZ_unit_left ..)
  push Not at hz
  obtain ⟨t, ht, hn⟩ := hz
  let y (r) := l (x t r) • ((l (x t q))⁻¹ • Cart.unit i)
  have e : y q = Cart.unit i := smul_inv_smul₀ hn _
  have hy : SoftZ y := (hx t ht).linear (l.smulRight _)
  simpa only [kip_re, e, pairZ_unit_left] using (hh y hy q).re

end Pack
end

section
namespace Pack
open ZoomCalc

/-! ## Adjointable operators -/

variable [Zoom]
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
  [Module KC B] [IsScalarTower K KC B] [UnitaryCart B]
variable {D U : Type} [AddCommGroup D] [Module K D] [Prices D] [Arcs D] [Cart D]
  [Reps D U] [AddCommGroup U] [Module ℝ U] [RepsCart D U]
variable {C V : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
  [Reps C V] [AddCommGroup V] [Module ℝ V] [RepsCart C V]
  [Module KC C] [IsScalarTower K KC C] [UnitaryCart C]

/-- An operator admitting an L² adjoint in the soft space. -/
structure PacketOp (T : (A → B) → (D → C)) : Prop where
  soft : ∀ {x}, SoftZ x → SoftZ (T x)
  tester : ∀ {y}, SoftZ y → ∃ z, SoftZ z ∧ ∀ {x}, SoftZ x → kip2 y (T x) = kip2 z x

namespace PacketOp
variable [KIPTheory]
variable {T : (A → B) → (D → C)} {x x' : A → B}

section
omit [AddCommGroup R] [Module ℝ R] [RepsCart A R]

omit [IsScalarTower K KC B] [UnitaryCart B] in
theorem map_add (h : PacketOp T) (hx : SoftZ x) (hx' : SoftZ x') :
    T (x + x') = T x + T x' := by
  have hs : SoftZ (x+x') := hx.add hx'
  refine (h.soft hs).kip2_ext ((h.soft hx).add (h.soft hx')) ?_
  intro y hy
  obtain ⟨z, -, hz⟩ := h.tester hy
  rw [hz hs, kip2_add_right, kip2_add_right, hz hx, hz hx']

omit [IsScalarTower K KC B] [UnitaryCart B] in
theorem map_sub (h : PacketOp T) (hx : SoftZ x) (hx' : SoftZ x') :
    T (x - x') = T x - T x' := by
  have hs : SoftZ (x-x') := hx.sub hx'
  refine (h.soft hs).kip2_ext ((h.soft hx).sub (h.soft hx')) ?_
  intro y hy
  obtain ⟨z, -, hz⟩ := h.tester hy
  rw [hz hs, kip2_sub_right, kip2_sub_right, hz hx, hz hx']

theorem map_smul (h : PacketOp T) (hx : SoftZ x) (c : KC) :
    T (c • x) = c • T x := by
  have hs : SoftZ (c • x) := hx.const_smul _
  refine (h.soft hs).kip2_ext ((h.soft hx).const_smul _) ?_
  intro y hy
  obtain ⟨z, -, hz⟩ := h.tester hy
  rw [hz hs, kip2_smul_right, kip2_smul_right, hz hx]

theorem map_real (h : PacketOp T) (hx : SoftZ x) (c : K) :
    T (c • x) = c • T x := by
  simpa only [IsScalarTower.algebraMap_smul] using h.map_smul hx (algebraMap K KC c)

end

end PacketOp

section

variable [KIPTheory] [IntegrationTheory]

theorem hasDifZ_kip2_right_arc {x : A → B} {y : K → A → B}
    (hx : SoftZ x) (ha : Arc y) (hy : ∀ t ∈ delta, SoftZ (y t))
    {t} (ht : t ∈ delta) (v : K) :
    HasDifZ (fun t ↦ kip2 x (y t)) t v (kip2 x (fun q ↦ difZ (fun s ↦ y s q) t v)) := by
  simpa only [difZ_const, ← Pi.zero_def, kip2_zero_left, zero_add] using
    hasDifZ_kip2_arc (.const x) ha (fun _ _ => hx.integrableZ)
      (fun t ht => (hy t ht).integrableZ) ht v

variable [FourierTheory] [ElemTheory] {T : (A → B) → (D → C)} {x : K → A → B}

theorem PacketOp.arc (h : PacketOp T) (ha : Arc x)
    (hx : ∀ t ∈ delta, SoftZ (x t)) : Arc (fun t ↦ T (x t)) := by
  apply (arc_iff_kip2 (fun t ht => h.soft (hx t ht))).mpr
  intro y hy
  obtain ⟨z, hz, he⟩ := h.tester hy
  exact ((arc_iff_kip2 hx).mp ha z hz).congr (fun t ht => (he (hx t ht)).symm)

variable [GenericTheory] [ArcTheory]

theorem PacketOp.difZ_arc (h : PacketOp T) (ha : Arc x) (hx : ∀ t ∈ delta, SoftZ (x t))
    {t} (ht : t ∈ delta) (v : K) :
    (fun q ↦ difZ (fun s ↦ T (x s) q) t v) =
      T (fun q ↦ difZ (fun s ↦ x s q) t v) := by
  have hb := h.arc ha hx
  have hs := fun s hs => h.soft (hx s hs)
  have hd := softZ_difZ_arc ha hx ht v
  refine (softZ_difZ_arc hb hs ht v).kip2_ext (h.soft hd) ?_
  intro y hy
  obtain ⟨z, hz, he⟩ := h.tester hy
  rw [he hd, ← (hasDifZ_kip2_right_arc hy hb hs ht v).difZ,
    ← (hasDifZ_kip2_right_arc hz ha hx ht v).difZ]
  exact difZ_congr ((WideZ.delta.near ht).mono (fun s hs => he (hx s hs))) v

end

section
variable [IntegrationTheory] {α U' : Type} [Reps α U']

theorem exists_compactZ_of_price (p : ℝ) :
    ∃ s : Set A, CompactZ s ∧ ∀ q : A, Price p q → q ∈ s := by
  classical
  have h : BoundSupportZ (fun q : A ↦ if Price p q then 1 else (0 : K)) :=
    ⟨p, fun _ hn => by_contra fun hq => hn (ite_eq_right hq)⟩
  obtain ⟨s, hs, -, h⟩ := h.hasCompactSupport
  exact ⟨s, hs, fun q hq => h q (Set.mem_univ _) (by simp [hq])⟩

omit [Module KC B] [IsScalarTower K KC B] [UnitaryCart B] [Module K B] [Cart B] [Prices B]
  [AddCommGroup S] [Module ℝ S] [RepsCart B S] in
theorem supportFamilyZ_of_phaseBand {x : α → A → B} {s : Set α} {p r : ℝ}
    (h : ∀ t ∈ s, PhaseBand p r (x t)) :
    SupportFamilyZ x s Set.univ := by
  obtain ⟨u, hu, hs⟩ := exists_compactZ_of_price (A:=A) (-p)
  exact ⟨u, hu, Set.subset_univ _, fun t ht q _ hq => hs q ((h t ht).support q hq)⟩

variable [KIPTheory] {T : (A → B) → (D → C)}

omit [IntegrationTheory] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
  [AddCommGroup S] [Module ℝ S] [RepsCart B S] [IsScalarTower K KC B] [UnitaryCart B] in
theorem PacketOp.map_zero (h : PacketOp T) : T 0 = 0 := by
  refine (h.soft .zero).kip2_ext .zero ?_
  intro y hy
  obtain ⟨z, -, he⟩ := h.tester hy
  exact (he .zero).trans ((kip2_zero_right z).trans (kip2_zero_right y).symm)

theorem PacketOp.integralZ [GenericTheory] {μ : MeasureZ α} [μ.Local]
    {x : α → A → B} {p q : ℝ} (h : PacketOp T)
    (hx : ∀ t ∈ μ.set, Band p (x t))
    (hl : LiftsOn (Function.uncurry x) (μ.set ×ˢ Set.univ))
    (hs : SupportFamilyZ (fun a t ↦ x t a) Set.univ μ.set)
    (hy : ∀ t ∈ μ.set, Band q (T (x t)))
    (hm : LiftsOn (Function.uncurry (fun t ↦ T (x t))) (μ.set ×ˢ Set.univ)) :
    T (fun a ↦ ∫ᶻ t, x t a ∂μ) = fun b ↦ ∫ᶻ t, T (x t) b ∂μ := by
  have hu : SupportFamilyZ (fun b t ↦ T (x t) b) Set.univ μ.set := by
    obtain ⟨u, h₁, h₂, h₃⟩ := hs
    refine ⟨u, h₁, h₂, fun b _ t ht hn => ?_⟩
    by_contra ho
    have e : x t = 0 := funext fun a => by_contra fun ha => ho (h₃ a (Set.mem_univ _) t ht ha)
    exact hn (congrFun ((congrArg T e).trans h.map_zero) b)
  have hi := (phaseBand_integralZ hx hl hs).softZ
  refine (h.soft hi).kip2_ext (phaseBand_integralZ hy hm hu).softZ ?_
  intro y hy'
  obtain ⟨z, hz, he⟩ := h.tester hy'
  rw [he hi, kip2_integralZ hz.lifts hl ((supportFamilyZ_of_phaseBand hx).uncurry hs),
    kip2_integralZ hy'.lifts hm ((supportFamilyZ_of_phaseBand hy).uncurry hu)]
  exact integralZ_congr fun t ht => (he (hx t ht).softZ).symm

end

end Pack
end

section
namespace Pack
open ZoomCalc

/-! ## Oscillator calculus -/

local macro "∀space " A:ident ", " t:term : term =>
  `(∀ [Zoom] {$A R : Type} [AddCommGroup $A] [Module K $A] [Prices $A] [Arcs $A] [Cart $A]
      [Reps $A R] [AddCommGroup R] [Module ℝ R] [RepsCart $A R], $t)

class RotateTheory : Prop where
  -- Vacuum
  band_kVac : ∀space A, Band 0 (kVac : A → KC)
  price_kVac : ∀space A, Price 0 (kVac : A → KC)

  difZ_kVac : ∀space A, ∀ q t : A, difZ kVac q t = -(pairZ q t) • kVac q

  kip2_kVac : ∀space A, kip2 (kVac : A → KC) kVac = 1
  fourierZ_kVac : ∀space A, fourierZ (kVac : A → KC) = kVac

  kwin_kVac : ∀space A, ∀ v : A × A,
    kwin kVac kVac v = K.exp (-pairZ v v / 4)

  kwig_kVac : ∀space A, ∀ v : A × A,
    kwig kVac kVac v = (K.pi⁻¹ ^ Nat.card (Cart.Index A) * K.exp (-pairZ v v) : K)

  -- Number
  kNumber_kVac : ∀space A, kNumber (kVac : A → KC) = 0

  kNumber_eq : ∀space A, ∀ {x : A → KC}, SoftZ x →
    kNumber x = (1/2 : K) • ((∑ᶠ i, weylGen (Cart.unit i) (weylGen (Cart.unit i) x)) -
                              (Nat.card (Cart.Index A) : K) • x)

  kNumber_weylShift : ∀space A, ∀ {x : A → KC}, SoftZ x → ∀ v,
    kNumber (weylShift v x) = weylShift v
      (kNumber x + weylGen (-psJ v) x + (pairZ v v / 2) • x)

  kip2_kNumber : ∀space A, ∀ {x y : A → KC}, SoftZ x → SoftZ y →
    kip2 (kNumber x) y = kip2 x (kNumber y)

  price_knorm2_kNumber : ∀space A, ∀ {x : A → KC} {p a : ℝ}, Band p x → 0 ≤ p →
    Price a (knorm2 x) → Price (a-2*p) (knorm2 (kNumber x))

  liftsOn_kNumber : ∀space A,
    ∀ {α U : Type} [Reps α U] {s : Set α} {x : α → A → KC} {p : ℝ},
    LiftsOn (Function.uncurry x) (s ×ˢ Set.univ) →
    (∀ t ∈ s, Band p (x t)) →
      LiftsOn (Function.uncurry (fun t ↦ kNumber (x t))) (s ×ˢ Set.univ)

  -- Rotations. Here and below, `kRotate` facts assume `KUnitary`.
  kRotate_kVac : ∀space A, ∀ {M : A × A → A × A}, KUnitary M →
    kRotate M kVac = kVac

  kRotate_id : ∀space A, ∀ {x : A → KC}, SoftZ x → kRotate id x = x

  kRotate_comp : ∀space A, ∀ {x : A → KC} {M N},
    SoftZ x → KUnitary M → KUnitary N →
      kRotate (M ∘ N) x = kRotate M (kRotate N x)

  kip2_kRotate : ∀space A, ∀ {x y : A → KC} {M},
    SoftZ x → SoftZ y → KUnitary M →
      kip2 (kRotate M x) (kRotate M y) = kip2 x y

  kRotate_weylShift : ∀space A, ∀ {x : A → KC} {M},
    SoftZ x → KUnitary M → ∀ v,
      kRotate M (weylShift v x) = weylShift (M v) (kRotate M x)

  kRotate_weylGen : ∀space A, ∀ {x : A → KC} {M},
    SoftZ x → KUnitary M → ∀ v,
      kRotate M (weylGen v x) = weylGen (M v) (kRotate M x)

  kRotate_kNumber : ∀space A, ∀ {x : A → KC} {M},
    SoftZ x → KUnitary M →
      kRotate M (kNumber x) = kNumber (kRotate M x)

  kRotate_prod_map : ∀space A, ∀ {x : A → KC} {f},
    SoftZ x → KOrth f → ∀ q, kRotate (Prod.map f f) x (f q) = x q

  liftsOn_kRotate : ∀space A,
    ∀ {α U : Type} [Reps α U] {s : Set α} {M : α → A × A → A × A}
      {x : α → A → KC} {p : ℝ},
    LiftsOn (Function.uncurry M) (s ×ˢ Set.univ) →
    LiftsOn (Function.uncurry x) (s ×ˢ Set.univ) →
    (∀ t ∈ s, Band p (x t)) →
      LiftsOn (Function.uncurry (fun t ↦ kRotate (M t) (x t))) (s ×ˢ Set.univ)

  arc_kRotate : ∀space A, ∀ {M : K → A × A → A × A} {x : K → A → KC} {p : ℝ},
    Arc M → Arc x → 0 ≤ p → (∀ t ∈ delta, Band p (x t)) →
    (∀ t ∈ delta, KUnitary (M t)) →
    (∀ t ∈ delta, ∀ v, Price 0 v → Price (2*p) (M t v - M 0 v)) →
      Arc (fun t ↦ kRotate (M t) (x t))

  -- Time rotation
  kRotate_eq_fourierZ : ∀space A, ∀ {x : A → KC},
    SoftZ x → kRotate (phaseRot (-(K.pi/2))) x = fourierZ x

  kRotate_eigen : ∀space A, ∀ {x : A → KC} {a : K},
    SoftZ x → kNumber x = a • x →
      ∀ t, kRotate (phaseRot t) x = KC.phase (t*a) • x

  arc_kRotate_phaseRot : ∀space A, ∀ {σ : K → K} {x : K → A → KC} {p : ℝ},
    Arc σ → Arc x → 0 ≤ p → (∀ t ∈ delta, Band p (x t)) →
    (∀ t ∈ delta, Price (2*p) (σ t - σ 0)) →
      Arc (fun t ↦ kRotate (phaseRot (σ t)) (x t))

  holAt_kRotate_phaseRot : ∀space A, ∀ {x : A → KC},
    SoftZ x → ∀ q t, HolAt (fun s ↦ kRotate (phaseRot s) x q) t

  hasDifZ_kRotate_phaseRot : ∀space A, ∀ {x : A → KC},
    SoftZ x → ∀ q t v, HasDifZ (fun s ↦ kRotate (phaseRot s) x q) t v
      (v • (KC.I * kNumber (kRotate (phaseRot t) x) q))

  -- Band preservation
  kNumber : ∀space A, ∀ {x : A → KC} {p q : ℝ},
    PhaseBand p q x → PhaseBand p q (kNumber x)

  kRotate : ∀space A, ∀ {x : A → KC} {M} {p : ℝ},
    Band p x → 0 ≤ p → KUnitary M → Band p (kRotate M x)

export RotateTheory (band_kVac price_kVac difZ_kVac kip2_kVac fourierZ_kVac kwin_kVac
  kwig_kVac kNumber_kVac kRotate_kVac liftsOn_kNumber liftsOn_kRotate arc_kRotate
  arc_kRotate_phaseRot)

end Pack
end

section
namespace ZoomCalc
open Pack

namespace PhaseBand

export Pack.RotateTheory (kNumber kRotate price_knorm2_kNumber)

end PhaseBand

namespace SoftZ

export Pack.RotateTheory (kNumber_eq kNumber_weylShift kip2_kNumber kRotate_id kRotate_comp
  kip2_kRotate kRotate_weylShift kRotate_weylGen kRotate_kNumber kRotate_prod_map
  kRotate_eq_fourierZ kRotate_eigen holAt_kRotate_phaseRot hasDifZ_kRotate_phaseRot)

end SoftZ

end ZoomCalc
end

/-! ## Corollaries -/

section
namespace Pack
open ZoomCalc

variable [Zoom] [RotateTheory]
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem softZ_kVac : SoftZ (kVac : A → KC) := band_kVac.softZ

include R

theorem knorm2_kVac : knorm2 (kVac : A → KC) = 1 := by
  rw [knorm2, ← kip2_re, kip2_kVac]
  simp

theorem kip2_coherent_kVac [IntegrationTheory] [ElemTheory] (v w : A × A) :
    kip2 (weylShift v kVac) (weylShift w kVac) =
      KC.phase (psPair v w / 2) * (K.exp (-pairZ (v - w) (v - w) / 4) : KC) := by
  rw [← kwin_kVac]
  exact softZ_kVac.kwin_weylShift_right softZ_kVac w v

theorem kRotate_coherent {M : A × A → A × A} (h : KUnitary M) (v : A × A) :
    kRotate M (weylShift v kVac) = weylShift (M v) kVac := by
  rw [softZ_kVac.kRotate_weylShift h, kRotate_kVac h]

end Pack
end

section
namespace ZoomCalc
open Pack

variable [Zoom] [RotateTheory]
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable {x y : A → KC} {M N : A × A → A × A}

theorem SoftZ.kNumber (hx : SoftZ x) : SoftZ (kNumber x) :=
  let ⟨_, h⟩ := hx
  h.kNumber.softZ

theorem SoftZ.kRotate (hx : SoftZ x) (hm : KUnitary M) : SoftZ (kRotate M x) :=
  let ⟨_, hp, h⟩ := ((Filter.eventually_ge_atTop 0).and hx.bands).exists
  (h.kRotate hp hm).softZ

theorem SoftZ.knorm2_kRotate (hx : SoftZ x) (hm : KUnitary M) :
    knorm2 (Pack.kRotate M x) = knorm2 x := by
  rw [knorm2, knorm2, ← kip2_re, ← kip2_re, hx.kip2_kRotate hx hm]

theorem SoftZ.kwin_kRotate [ElemTheory] (hx : SoftZ x) (hy : SoftZ y)
    (hm : KUnitary M) (v : A × A) :
    Pack.kwin (Pack.kRotate M x) (Pack.kRotate M y) (M v) = Pack.kwin x y v := by
  rw [Pack.kwin, ← hx.kRotate_weylShift hm]
  exact (hx.weylShift v).kip2_kRotate hy hm

theorem SoftZ.kwig_kRotate [ElemTheory] [PhaseTheory] (hx : SoftZ x) (hy : SoftZ y)
    (hm : KUnitary M) (v : A × A) :
    Pack.kwig (Pack.kRotate M x) (Pack.kRotate M y) (M v) = Pack.kwig x y v :=
  hx.kwig_sympl hy (hx.kRotate hm) (hy.kRotate hm) hm.sympl (hy.kwin_kRotate hx hm) v

theorem SoftZ.kRotate_cancel (hx : SoftZ x) (hm : KUnitary M)
    (hn : Function.LeftInverse N M) :
    Pack.kRotate N (Pack.kRotate M x) = x := by
  have h : N = Function.invFun M := by
    funext v
    obtain ⟨w,rfl⟩ := hm.bijective.2 v
    exact (hn w).trans (Function.leftInverse_invFun hm.bijective.1 w).symm
  have hu : KUnitary N := h.symm ▸ hm.invFun
  rw [← hx.kRotate_comp hu hm, hn.id, hx.kRotate_id]

theorem SoftZ.kip2_kRotate_left (hx : SoftZ x) (hy : SoftZ y) (hm : KUnitary M) :
    kip2 (Pack.kRotate M x) y = kip2 x (Pack.kRotate (Function.invFun M) y) := by
  rw [← hx.kip2_kRotate (hy.kRotate hm.invFun) hm,
    hy.kRotate_cancel hm.invFun (Function.rightInverse_invFun hm.bijective.2)]

theorem SoftZ.kRotate_phaseRot_add (hx : SoftZ x) (s t : K) :
    Pack.kRotate (phaseRot (s+t)) x =
      Pack.kRotate (phaseRot s) (Pack.kRotate (phaseRot t) x) := by
  rw [← hx.kRotate_comp (kUnitary_phaseRot _) (kUnitary_phaseRot _)]
  exact congrArg (fun m ↦ Pack.kRotate m x) (funext (phaseRot_add s t))

theorem SoftZ.kRotate_phaseRot_pi (hx : SoftZ x) :
    Pack.kRotate (phaseRot K.pi) x = fun q ↦ x (-q) := by
  have h : KOrth (fun q : A ↦ -q) :=
    fun _ _ => by rw [pairZ_neg_left, pairZ_neg_right, neg_neg]
  have e : phaseRot K.pi = Prod.map (fun q : A ↦ -q) (fun q ↦ -q) :=
    funext phaseRot_pi
  rw [e]
  funext q
  rw [← hx.kRotate_prod_map h (-q), neg_neg]

end ZoomCalc
end

section
namespace Pack
open ZoomCalc

variable [Zoom] [RotateTheory]
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem packetOp_kNumber : PacketOp (kNumber (A:=A)) :=
  ⟨fun hx => hx.kNumber,
    fun hy => ⟨_, hy.kNumber, fun hx => (hy.kip2_kNumber hx).symm⟩⟩

theorem KUnitary.packetOp_kRotate {M : A × A → A × A} (hm : KUnitary M) :
    PacketOp (kRotate M) := by
  refine ⟨fun hx => hx.kRotate hm, fun hy => ⟨_, hy.kRotate hm.invFun, fun hx => ?_⟩⟩
  rw [← kip2_conj_symm, hx.kip2_kRotate_left hy hm, kip2_conj_symm]

end Pack
end

namespace ZoomCalc.SoftZ
open Pack

variable [Zoom] [RotateTheory]
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable {x y : A → KC} {M N : A × A → A × A}

theorem kVac_ext (hx : SoftZ x) (hy : SoftZ y)
    (h : ∀ v, Pack.kwin kVac x v = Pack.kwin kVac y v) : x = y := by
  rw [← hx.kRotate_id, ← hy.kRotate_id]
  funext
  simp only [Pack.kRotate, h]

theorem kRotate_kwin_ext [ElemTheory] (hx : SoftZ x) (hy : SoftZ y) (hm : KUnitary M)
    (h : ∀ v, Pack.kwin kVac x v = Pack.kwin kVac y (M v)) :
    Pack.kRotate M x = y := by
  refine (hx.kRotate hm).kVac_ext hy (fun w => ?_)
  obtain ⟨v,rfl⟩ := hm.bijective.2 w
  rw [← h, ← softZ_kVac.kwin_kRotate hx hm v, kRotate_kVac hm]

end ZoomCalc.SoftZ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
