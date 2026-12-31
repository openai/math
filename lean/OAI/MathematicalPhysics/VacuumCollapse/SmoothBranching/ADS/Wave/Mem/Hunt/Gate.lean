module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCoreOscillator
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFHuntDispatch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Local momentum in Zoom coordinates

Localization and stationary tests, in particular for a pair of spinors.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hunt

set_option autoImplicit false

@[expose] public section

noncomputable section

open Pack ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

theorem point_of_int {A : Type} {μ : MeasureZ A} {f : A → KC}
    (h : (∫ᶻ a, f a ∂μ) ≠ 0) :
    ∃ a ∈ μ.set, f a ≠ 0 := by
  by_contra! hn
  exact h ((integralZ_congr' hn).trans (integralZ_zero _))

section

variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
  [RotateTheory]

include R
private theorem price_vac {u : A} (h : kVac u ≠ 0) : Price 0 u := by
  simpa only [neg_zero] using band_kVac.support u h

private theorem integral_vac :
    (∫ᶻ u : A, kVac u) ≠ 0 := by
  intro h
  have eq := congrFun (fourierZ_kVac (A := A)) 0
  rw [fourierZ_apply] at eq
  simp only [pairZ_zero_left, neg_zero, KC.phase_zero, one_smul, h, smul_zero] at eq
  simp [kVac] at eq
  have hp : 0 < K.pi.sqrt.sqrt := K.sqrt_pos.mpr (K.sqrt_pos.mpr K.pi_pos)
  exact (pow_ne_zero _ (show (K.pi.sqrt.sqrt : KC) ≠ 0 by simpa using hp.ne')) eq.symm

variable [FourierTheory]

private theorem paid_vac {g : A → KC} (l : Lifts g)
    (ne : (∫ᶻ u, kVac u * g u) ≠ 0) (ζ : A)
    (h : ∀ u, Price 0 u → Hol (fun v => KC.phase (-pairZ ζ v) * g v) (disc 0 u)) :
    Price 0 ζ := by
  let b u := kVac u * (KC.phase (-pairZ ζ u) * g u)
  have lb : Lifts b :=
    band_kVac.lifts.mul ((((LiftsOn.const _).pairZ .id).neg).phase.mul l)
  have supp : BoundSupportZ b :=
    ⟨0, fun u hu => price_vac (left_ne_zero_of_mul hu)⟩
  have hb u : Hol b (disc 0 u) := by
    by_cases p : Price 0 u
    · exact (band_kVac.hol u).mul (h u p)
    · refine (Hol.const 0).congr fun v hv => Eq.symm ?_
      by_contra nz
      have pv := price_vac (left_ne_zero_of_mul nz)
      exact p (by simpa using pv.sub (High.price hv))
  have coef : fourierZ b (-ζ) ≠ 0 := by
    rw [fourierZ_apply]
    apply smul_ne_zero (fourierScale_pos _).ne'
    have e (u : A) : KC.phase (-pairZ (-ζ) u) • b u = kVac u * g u := by
      rw [pairZ_neg_left, neg_neg, smul_eq_mul]
      unfold b
      rw [mul_left_comm, ← mul_assoc (KC.phase _), ← KC.phase_add, add_neg_cancel, KC.phase_zero,
        one_mul]
    simp only [e]
    exact ne
  have paid := (hol_iff_fourierZ lb supp).mp hb (-ζ) coef
  simpa using paid.neg

variable [IntegrationTheory] [GenericTheory]

/-- Suppose averaging `g x u` in x gives the same nonzero value for
each u (e.g. by measure-preserving changes). Insert also a Gaussian
average in u. At some fixed x, we have stationarity: to the extent g
is a wave at the unit u scale, its frequency there is bounded. -/
theorem orbit_stationary {X S : Type} [Reps X S] {μ : MeasureZ X} [μ.Local]
    {g : X → A → KC}
    (l : LiftsOn (Function.uncurry g) (μ.set ×ˢ Set.univ))
    (s : SupportZ (fun p : X × A => kVac p.2 * g p.1 p.2) (μ.set ×ˢ Set.univ))
    {c : KC} (h : ∀ u, (∫ᶻ x, g x u ∂μ) = c) (ne : c ≠ 0) :
    ∃ x ∈ μ.set, (∃ u, Price 0 u ∧ g x u ≠ 0) ∧
      ∀ ζ : A, (∀ u, Price 0 u → Hol (fun v => KC.phase (-pairZ ζ v) * g x v) (disc 0 u)) →
        Price 0 ζ := by
  have hn : (∫ᶻ x, (∫ᶻ u, kVac u * g x u) ∂μ) ≠ 0 := by
    rw [integralZ_swap _ s]
    · simp only [integralZ_const_mul_c, h, integralZ_mul_const_c]
      exact mul_ne_zero integral_vac ne
    · exact (band_kVac.lifts.comp (.snd .id) (Set.mapsTo_univ _ _)).mul l
  obtain ⟨x, hx, hn⟩ := point_of_int hn
  obtain ⟨u, _, hu⟩ := point_of_int hn
  have lx : Lifts (g x) := l.comp ((LiftsOn.const x).pair .id) (fun _ _ => ⟨hx, trivial⟩)
  exact ⟨x, hx, ⟨u, price_vac (left_ne_zero_of_mul hu), right_ne_zero_of_mul hu⟩, paid_vac lx hn⟩

/-- Stationarity at a local spatial scale s. -/
theorem stationary {f : A → KC} (hf : IntegrableZ f volumeZ)
    (ne : (∫ᶻ x, f x) ≠ 0) (s : ℝ) :
    ∃ y, f y ≠ 0 ∧
      ∀ ζ : A,
      (∀ u, Price s (u-y) → Hol (fun v => KC.phase (-pairZ ζ v) * f v) (disc s u)) →
        Price (-s) ζ := by
  obtain ⟨l, p, h⟩ := integrableZ_volumeZ.mp hf
  let g (x u : A) := f (x + mon s • u)
  have supp : BoundSupportZ (fun z : A × A => kVac z.2 * g z.1 z.2) := by
    use min (min p s) 0
    rintro ⟨x, u⟩ nz
    change kVac u * f (x + mon s • u) ≠ 0 at nz
    have pu := price_vac (left_ne_zero_of_mul nz)
    have px := h _ (right_ne_zero_of_mul nz)
    have eq : x = (x + mon s • u) - mon s • u := (add_sub_cancel_right ..).symm
    rw [eq]
    zprice [pu, px]
  obtain ⟨x, _, ⟨v, pv, hn⟩, stat⟩ := orbit_stationary (g := g)
    (l.comp (.add (.fst .id) (.smul (.const _) (.snd .id))) (Set.mapsTo_univ _ _))
    (by rw [volumeZ_set, Set.univ_prod_univ]; exact supp.hasCompactSupport)
    (fun u => volumeZ_translate _ hf) ne
  refine ⟨_, hn, ?_⟩
  intro ζ hz
  suffices Price 0 (mon s • ζ) by zprice [this]
  apply stat
  intro u pu
  have close : Price s ((x + mon s • u) - (x + mon s • v)) := by
    rw [add_sub_add_left_eq_sub]
    zprice [pu, pv]
  have d : Set.MapsTo (fun w => x + mon s • w) (disc 0 u) (disc s (x + mon s • u)) := by
    intro w hw
    change High 0 (w-u) at hw
    change High s ((x + mon s • w) - _)
    rw [add_sub_add_left_eq_sub, ← smul_sub]
    zprice [hw]
  refine ((Hol.const (KC.phase (pairZ ζ x))).mul
    ((hz _ close).comp (.add (.const _) (.smul (.const _) .id)) d)).congr ?_
  intro w _
  dsimp only [g]
  rw [← mul_assoc, ← KC.phase_add, pairZ_add_right, neg_add, ← add_assoc, add_neg_cancel,
    zero_add, pairZ_smul_left, pairZ_smul_right]

end

/-! ## Spinor-pair momentum -/

/-- Local phase linear with momentum ζ near z. -/
def momentum {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Arcs B] [SMul KC B] (s : ℝ) (x : A → B) (ζ z : A) : Prop :=
  ∀ u, Price s (u-z) →
    Hol (fun v => KC.phase (-pairZ ζ v) • x v) (disc s u)

/-- Local twistor labels on a packet, satisfying predicate P.
s is the spatial resolution for testing momentum. -/
def Tagged (s : ℝ) (P : Zond → Prop) (x : Rad) : Prop :=
  ∀ z, x z ≠ 0 → ∃ Z, P Z ∧ Price (-s) (z-Z.1) ∧ momentum s x Z.2 z

variable {s : ℝ}

private theorem momentum_pair {x y : Rad} {ζ p : Duo}
    (hx : momentum s x ζ.1 p.1) (hy : momentum s y ζ.2 p.2) :
    momentum s (pair x y) ζ p := by
  intro u pu
  refine hol_pi_iff.mpr fun i => hol_pi_iff.mpr fun j => ?_
  have a := (hx u.1 pu.fst).comp (Hol.id (U := disc s u)).fst
    (fun _ h => (High.fst h))
  have b := (hy u.2 pu.snd).comp (Hol.id (U := disc s u)).snd
    (fun _ h => (High.snd h))
  refine ((a.apply i).mul (b.apply j)).congr fun v _ => ?_
  simp only [pair, Pi.smul_apply, smul_eq_mul, pairZ_prod, neg_add, KC.phase_add]
  exact mul_mul_mul_comm ..

variable {L : Duo → Duo} {M : HH → HH} {d : Duo → K}

/-- Rotation and a scalar position multiplier, in the ket slots. -/
def blade (d : Duo → K) (L : Duo → Duo) (M : HH → HH) (a : Twin) : Twin :=
  fun p => d p • M (a (L p))

theorem lifts_blade (hl : KOrth L) (hm : IsLinearMap KC M) (hd : Lifts d)
    {a : Twin} (ha : Lifts a) : Lifts (blade d L M a) :=
  hd.smul ((ha.comp ((LiftsOn.id).linear hl.equiv.toLinearMap)
    (Set.mapsTo_univ _ _)).linear (hm.mk' M |>.restrictScalars K))

theorem price_L (hl : KOrth L) {u v : Duo} :
    Price s (L u - L v) ↔ Price s (u-v) := by
  rw [← hl.linear.map_sub, hl.price_iff]

private theorem momentum_blade (hl : KOrth L) (hm : IsLinearMap KC M) (hd : Hol d Set.univ)
    {a : Twin} {ζ p : Duo} (ha : momentum s a (L ζ) (L p)) :
    momentum s (blade d L M a) ζ p := by
  intro u pu
  have ortho : Hol L (disc s u) := Hol.id.linear hl.equiv.toLinearMap
  have maps : Set.MapsTo L (disc s u) (disc s (L u)) := by
    rintro v ⟨t, ht, h⟩
    exact ⟨t, ht, (price_L hl).mpr h⟩
  have h := (ha _ ((price_L hl).mpr pu)).comp ortho maps
  refine ((hd.mono (Set.subset_univ _)).smul (h.linear ((hm.mk' M).restrictScalars K))).congr
    fun v _ => ?_
  change d v • M (_ • _) = _ • d v • M _
  rw [hm.map_smul, hl, smul_comm]

private theorem momentum_kip {a b : Twin} {ζ η p : Duo}
    (ha : momentum s a ζ p) (hb : momentum s b η p) :
    momentum s (fun p => kip (b p) (a p)) (ζ-η) p := by
  intro u pu
  refine ((hb u pu).bilinear (ha u pu) kipLinear).congr fun v _ => ?_
  change kip (_ • _) (_ • _) = _
  rw [kip_smul_right, kip_smul_left, smul_eq_mul, ← mul_assoc,
    KC.conj_phase, ← KC.phase_add, pairZ_sub_left]
  rw [sub_eq_add_neg, neg_add, neg_neg]

variable {x y w z : Rad}

theorem pair_ne {p : Duo} (h : pair x y p ≠ 0) : x p.1 ≠ 0 ∧ y p.2 ≠ 0 := by
  constructor <;> intro e <;> apply h <;> funext i j <;> simp [pair, e]

private theorem Tagged.pair {P Q} (hx : Tagged s P x) (hy : Tagged s Q y)
    {p : Duo} (nz : pair x y p ≠ 0) :
    ∃ X Y, P X ∧ Q Y ∧ Price (-s) (p-(X.1,Y.1)) ∧ momentum s (pair x y) (X.2,Y.2) p := by
  obtain ⟨hn, hh⟩ := pair_ne nz
  obtain ⟨X, hX, px, mx⟩ := hx _ hn
  obtain ⟨Y, hY, py, my⟩ := hy _ hh
  exact ⟨X, Y, hX, hY, ⟨px, py⟩, momentum_pair mx my⟩

/-- Simultaneous matching of both coordinates (position and momentum). -/
def Aligned (s : ℝ) (L : Duo → Duo) (X Y W Z : Zond) : Prop :=
  Price s (L (W.1,Z.1) - (X.1,Y.1)) ∧ Price s (L (W.2,Z.2) - (X.2,Y.2))

/-- A fixed mixer-rotation matrix element. -/
def meet (d : Duo → K) (L : Duo → Duo) (M : HH → HH) (a b : Twin) : KC :=
  kip2 b (blade d L M a)

/-- Incidence from nonvanishing of the matrix element, using tags. -/
theorem gate [RotateTheory] [FourierTheory] [IntegrationTheory] [GenericTheory]
    (hl : KOrth L) (hm : IsLinearMap KC M) (ld : Lifts d) (hd : Hol d Set.univ)
    (ha : Lifts (pair x y)) (hb : SoftZ (pair w z))
    {P Q R S} (hx : Tagged s P x) (hy : Tagged s Q y)
    (hw : Tagged s R w) (hz : Tagged s S z)
    (ne : meet d L M (pair x y) (pair w z) ≠ 0) :
    ∃ X Y W Z, P X ∧ Q Y ∧ R W ∧ S Z ∧ Aligned (-s) L X Y W Z := by
  let f p := kip (pair w z p) (blade d L M (pair x y) p)
  have nb {p} (n : f p ≠ 0) : pair w z p ≠ 0 :=
    fun e => n (by unfold f; rw [e, kip_zero_left])
  have hf : IntegrableZ f volumeZ := by
    obtain ⟨p, b⟩ := hb
    exact integrableZ_volumeZ.mpr
      ⟨b.lifts.bilinear (lifts_blade hl hm ld ha) kipLinear,
        -p, fun _ n => b.support _ (nb n)⟩
  obtain ⟨p, n, h⟩ := stationary hf ne s
  have na : pair x y (L p) ≠ 0 := fun e => n (by
    unfold f; rw [blade, e, hm.map_zero, smul_zero, kip_zero_right])
  obtain ⟨X, Y, eX, eY, pXY, mXY⟩ := hx.pair hy na
  obtain ⟨W, Z, eW, eZ, pWZ, mWZ⟩ := hw.pair hz (nb n)
  refine ⟨X, Y, W, Z, eX, eY, eW, eZ, ?_, ?_⟩
  · simpa using pXY.sub ((price_L hl).mpr pWZ)
  · obtain ⟨ζ, he⟩ := hl.bijective.2 (X.2, Y.2)
    rw [← he] at mXY ⊢
    apply (price_L hl).mpr
    rw [← neg_sub]
    exact (h _ (momentum_kip (momentum_blade hl hm hd mXY) mWZ)).neg

theorem Tagged.mono {P} (h : Tagged s P x) {t} (le : s ≤ t) :
    Tagged t P x := by
  intro z hz
  obtain ⟨Z, a, b, c⟩ := h z hz
  exact ⟨Z, a, b.mono (neg_le_neg le), fun u hu => (c u (hu.mono le)).mono
    (fun _ hv => High.mono hv le)⟩

/-- Detect an open leg by a test with a local phase. -/
theorem probe [RotateTheory] [ElemTheory] (hs : 0 ≤ s) (hx : SoftZ x) (ne : x ≠ 0) :
    ∃ w, SoftZ w ∧ Tagged s (fun _ => True) w ∧ kip2 w x ≠ 0 := by
  obtain ⟨p, n⟩ := Function.ne_iff.mp ne
  obtain ⟨i, n⟩ := Function.ne_iff.mp n
  obtain ⟨Z, h⟩ : ∃ Z, kwin kVac (fun u => x u i) Z ≠ 0 := by
    by_contra! hz
    exact n (congrFun ((hx.apply i).kVac_ext .zero (by
      intro v
      rw [hz, kwin]; exact (kip2_zero_right _).symm)) p)
  let w u : Fin 2 → KC := Pi.single i (weylShift Z kVac u)
  refine ⟨w, (softZ_kVac.weylShift Z).linear (LinearMap.single K (fun _ => KC) i), Tagged.mono ?_ hs, ?_⟩
  · intro z hn
    have nv : kVac (z-Z.1) ≠ 0 :=
      fun e => hn (by simp [w, weylShift, e])
    refine ⟨Z, trivial, by simpa using price_vac nv, ?_⟩
    intro u _
    let c := KC.phase (- pairZ Z.2 ((1/2 : K) • Z.1))
    have ma : Set.MapsTo (fun v => v-Z.1) (disc 0 u) (disc 0 (u-Z.1)) := by
      intro v hv
      change High 0 ((v-Z.1)-(u-Z.1))
      simpa [disc] using hv
    have g := (band_kVac.hol _).comp (Hol.id.sub (.const _)) ma
    refine (((Hol.const c).mul g).linear (LinearMap.single K (fun _ => KC) i)).congr fun v _ => ?_
    change Pi.single _ _ = _ • Pi.single _ _
    rw [weylShift, pairZ_sub_right, ← Pi.single_smul, smul_smul, ← KC.phase_add, ← add_sub_assoc,
      neg_add_cancel, zero_sub]
    rfl
  · rw [kip2_pi, Finset.sum_eq_single i]
    · simpa [w, kwin] using h
    · intro j _ hj
      simp [w, hj]
      exact kip2_zero_left _
    · simp

/-! ## Calculus for twin operators

Closure of `MixLaws` for the operations used in passing from angular
integrals to incidence tests. Also a few rules for matrix elements against
a second twin.
-/

section

variable {X R : Type} [Reps X R]

/-- Average of twins. -/
def avg (μ : MeasureZ X) (a : X → Twin) : Twin :=
  fun k => ∫ᶻ t, a t k ∂μ

/-- Position multiplier. -/
def veil (d : Duo → K) (a : Twin) : Twin :=
  fun k => d k • a k

/-- Bare pullback including the action on helicities. -/
def pull (L : Duo → Duo) (M : HH → HH) (a : Twin) : Twin :=
  fun k => M (a (L k))

variable {U : Set X}

private theorem packet_fixed {a : Twin} (h : Lifts a) :
    LiftPacket (fun _ => a) U :=
  h.comp (.snd .id) (Set.mapsTo_univ _ _)

theorem packet_eval {Y S : Type} [Reps Y S] {V : Set Y} {a : X → Twin}
    (h : LiftPacket a U)
    {x : Y → X} (hx : LiftsOn x V) (hx' : Set.MapsTo x V U)
    {p : Y → Duo} (hp : LiftsOn p V) :
    LiftsOn (fun t => a (x t) (p t)) V :=
  h.comp (hx.pair hp) (fun _ ht => hx' ht)

end

namespace MixLaws

variable {T : Twin → Twin}

theorem left_avg (h : MixLaws T)
    {X R : Type} [Reps X R] {μ : MeasureZ X} [μ.Finite] {a : X → Twin}
    (ha : LiftPacket a μ.set) :
    T (avg μ a) = avg μ (fun t => T (a t)) :=
  h.fubini ha

theorem soft (h : MixLaws T) {a} (ha : SoftZ a) : SoftZ (T a) := by
  obtain ⟨p, hp⟩ := ha
  exact (h.band (le_max_right p 0) (hp.mono (le_max_left ..) (le_max_left ..))).softZ

theorem lift (h : MixLaws T) {a} (ha : Lifts a) : Lifts (T a) :=
  packet_eval (h.lifts (packet_fixed (U := Set.univ (α := K)) ha))
    (.const 0) (Set.mapsTo_univ _ _) .id

theorem comp {U} (h : MixLaws T) (g : MixLaws U) :
    MixLaws (fun a => T (U a)) where
  lifts ha := h.lifts (g.lifts ha)
  arc ha hl := h.arc (g.arc ha hl) (fun t ht => g.lift (hl t ht))
  band hp ha := h.band hp (g.band hp ha)
  fubini ha := by rw [g.fubini ha, h.fubini (g.lifts ha)]

theorem of_veil (ld : Lifts d) (hd : Hol d Set.univ) :
    MixLaws (veil d) where
  lifts ha := (ld.comp (.snd .id) (Set.mapsTo_univ _ _)).smul ha
  arc ha _ := arc_pi_iff.mpr fun k => (Arc.const _).smul (ha.apply k)
  band _ ha :=
    ⟨ld.smul ha.lifts,
      fun k ne => ha.support k (fun e => ne (by rw [veil, e, smul_zero])),
      fun k => (hd.mono (Set.subset_univ _)).smul (ha.hol k)⟩
  fubini _ := funext fun _ => (integralZ_smul ..).symm

theorem of_pull (hl : KOrth L) (hm : IsLinearMap KC M) :
    MixLaws (pull L M) := by
  let m := (hm.mk' M).restrictScalars K
  let l := hl.equiv.toLinearMap
  constructor
  · intro X R _ U a ha
    exact (packet_eval ha (.fst .id) (fun _ e => e) ((LiftsOn.id.snd).linear l)).linear m
  · intro a ha _
    exact arc_pi_iff.mpr fun _ => (ha.apply _).linear m
  · intro p a _ ha
    refine ⟨(ha.lifts.comp (.linear .id l) (Set.mapsTo_univ _ _)).linear m, ?_, ?_⟩
    · intro k ne
      exact hl.price_iff.mp (ha.support _ (fun z => ne (by rw [pull, z, hm.map_zero])))
    · intro k
      refine ((ha.hol (L k)).comp (.linear .id l) ?_).linear m
      rintro v ⟨t, ht, h⟩
      exact ⟨t, ht, (price_L hl).mpr h⟩
  · intro X R _ μ _ a _
    exact funext fun _ => map_integralZ _ _ m

end MixLaws

section

variable [GenericTheory] [IntegrationTheory]
  {X R : Type} [Reps X R] {μ : MeasureZ X} [μ.Finite]

theorem band_avg {p} {a : X → Twin} (ha : LiftPacket a μ.set)
    (h : ∀ t ∈ μ.set, Band p (a t)) : Band p (avg μ a) where
  lifts :=
    LiftsOn.integralZ_finite (packet_eval ha (.snd .id) (fun _ hu => hu.2) (.fst .id))
  support k ne := by
    by_contra no
    have hk t (ht : t ∈ μ.set) : a t k = 0 := by
      by_contra n
      exact no ((h t ht).support k n)
    exact ne ((integralZ_congr' hk).trans (integralZ_zero _))
  hol k :=
    hol_integralZ (fun t ht => (h t ht).hol k)
      (fun _ _ => (packet_eval ha .id (fun _ hu => hu) (.const _)).integrableZ)

theorem MixLaws.average {T : X → Twin → Twin}
    (h : ∀ t ∈ μ.set, MixLaws (T t))
    (l : ∀ {Y S : Type} [Reps Y S] {U : Set Y} {x : Y → X} {a : Y → Twin},
      LiftsOn x U → Set.MapsTo x U μ.set → LiftPacket a U →
      LiftPacket (fun t => T (x t) (a t)) U) :
    MixLaws (fun a => avg μ (fun x => T x a)) := by
  have joint {Y S : Type} [Reps Y S] {U : Set Y} {a : Y → Twin}
      (ha : LiftPacket a U) : LiftPacket (fun p : X × Y => T p.1 (a p.2)) (μ.set ×ˢ U) :=
    l (.fst .id) (fun _ e => e.1)
      (packet_eval ha (.snd (.fst .id)) (fun _ e => e.2) (.snd .id))
  have fix {a : Twin} (ha : Lifts a) : LiftPacket (fun x => T x a) μ.set :=
    l .id (fun _ e => e) (packet_fixed ha)
  constructor
  · intro Y S _ U a ha
    exact LiftsOn.integralZ_finite (packet_eval (joint ha)
      ((LiftsOn.id.snd).pair (.fst (.fst .id))) (fun _ e => ⟨e.2, e.1⟩) (.snd (.fst .id)))
  · intro a ha hl
    exact arc_pi_iff.mpr fun k =>
      arc_integralZ_finite (fun t ht => ((h t ht).arc ha hl).apply k)
        (fun t ht => packet_eval (fix (hl t ht)) .id (fun _ e => e) (.const _))
  · intro p a hp ha
    exact band_avg (fix ha.lifts) (fun x hx => (h x hx).band hp ha)
  · intro Y S _ ν _ a ha
    funext k
    exact (integralZ_congr' (fun t ht => congrFun ((h t ht).fubini ha) k)).trans
      (integralZ_swap_finite (packet_eval (joint ha) .id (fun _ e => e) (.const _)))

end

section

variable [GenericTheory] [IntegrationTheory]
  {X R : Type} [Reps X R] {μ : MeasureZ X} [μ.Finite]

/-- The fixed twin keeps the pairing compactly supported, so we don't
need support conditions on the family. -/
theorem kip_avg {b : Twin} (hb : SoftZ b) {a : X → Twin}
    (ha : LiftPacket a μ.set) :
    kip2 b (avg μ a) = ∫ᶻ t, kip2 b (a t) ∂μ := by
  simp only [kip2, avg, kip_integralZ_right]
  apply integralZ_swap
  · exact (hb.lifts.comp (.fst .id) (Set.mapsTo_univ _ _)).bilinear
      (packet_eval ha (.snd .id) (fun _ e => e.2) (.fst .id)) kipLinear
  · obtain ⟨V, c, sub, h⟩ := hb.integrableZ.support
    refine ⟨_, c.prod μ.compact_set, Set.prod_mono sub le_rfl, ?_⟩
    rintro ⟨p, t⟩ ⟨hp, ht⟩ ne
    change kip (b p) (a t p) ≠ 0 at ne
    exact ⟨h _ hp (fun e => ne (by rw [e, kip_zero_left])), ht⟩

theorem avg_kip {b : Twin} (hb : SoftZ b) {a : X → Twin}
    (ha : LiftPacket a μ.set) :
    kip2 (avg μ a) b = ∫ᶻ t, kip2 (a t) b ∂μ := by
  rw [← kip2_conj_symm, kip_avg hb ha, conj_integralZ]
  simp only [kip2_conj_symm]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hunt
