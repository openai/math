module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.WaveEchoBoxChange
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCoreAnalysis

/-!
# Proof of change of variables

Change of variables for Cartesian volume in the zoom universe.
See `Box.Change` for the contract. The proof is internal (no
approximation by genuinely invertible lifts).

The idea is to couple the variables x, y using a mollifier, namely

```
 b((G y - x) / c)
```

where G is the inverse of the coordinate change F. Integrate this
against a liftable compactly supported f(y). Integrating x first
is easy. On the other hand, writing y = F x + c v, we get a
formula which can be specialized liftably to c = 0 (after factoring
out the power of |c| from the substitution). The differential
of G appears then, giving the answer by the linear formula.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace ChangeProof

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Zoom] {A R B S X T : Type} [Reps X T]
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

/-! ## The determinant -/

variable {F G : A → A} {U V : Set A}

theorem jac_eq_det [ArcTheory] {x} (h : HolAt F x) :
    jacZ F x = LinearMap.det h.difZLinear := by
  classical
  let := Fintype.ofFinite (Cart.Index A)
  rw [← LinearMap.det_conj _ Cart.coord, ← LinearMap.det_toMatrix']
  unfold jacZ
  apply congrArg Matrix.det
  ext i j
  rw [LinearMap.toMatrix'_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe, ← Cart.coord_unit, LinearEquiv.symm_apply_apply]
  rfl

theorem product_arc {ι : Type} (s : Finset ι) (f : K → ι → K)
    (h : ∀ i, Arc (fun t => f t i)) : Arc (fun t => ∏ i ∈ s, f t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .const _
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).mul ih

theorem jac_hol [ArcTheory] (hw : WideZ U) (h : Hol F U) : Hol (jacZ F) U := by
  classical
  let := Fintype.ofFinite (Cart.Index A)
  intro x hx hm
  simp only [jacZ, Matrix.det_apply', Matrix.of_apply]
  refine Arc.sum fun σ _ => (Arc.const _).mul (product_arc _ _ fun i => ?_)
  exact Cart.arc_iff.mp (h.hol_difZ_const hw _ hx hm) _

variable [Reps A R]

omit [AddCommGroup B] [Module K B] [Prices B] [Cart B] in
theorem holAt [Reps B S] {f : A → B} (h : SmoothZ f U) {x} (hx : x ∈ U) : HolAt f x :=
  let ⟨_, h⟩ := h
  ⟨_, h.hol _ hx⟩

theorem left_dif [ArcTheory] (h : ChangeZ F G U V) {x} (hx : x ∈ U) (v) :
    difZ G (F x) (difZ F x v) = v := by
  rw [← (holAt h.smooth' (h.maps hx)).difZ_comp (holAt h.smooth hx)]
  exact (HasDifZ.id.congr ((h.wide.near hx).mono fun _ hx => (h.left hx).symm)).difZ

theorem right_dif [ArcTheory] (h : ChangeZ F G U V) {x} (hx : x ∈ U) (w) :
    difZ F x (difZ G (F x) w) = w := by
  simpa only [h.left hx] using left_dif h.symm (h.maps hx) w

theorem jac_mul [ArcTheory] (h : ChangeZ F G U V) {x} (hx : x ∈ U) :
    jacZ G (F x) * jacZ F x = 1 := by
  rw [jac_eq_det (holAt h.smooth' (h.maps hx)), jac_eq_det (holAt h.smooth hx),
    ← LinearMap.det_comp, ← LinearMap.det_id (M := A) (A := K)]
  exact congrArg _ (LinearMap.ext (left_dif h hx))

variable [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]

theorem jac_smooth [KCartDiff] (h : SmoothZ F U) : SmoothZ (jacZ F) U := by
  classical
  let := Fintype.ofFinite (Cart.Index A)
  change SmoothZ (fun x => jacZ F x) U
  simp only [jacZ, Matrix.det_apply', Matrix.of_apply]
  exact .sum fun _ _ => (SmoothZ.const _).mul (.prod fun _ _ =>
    (h.difZ_self (.const _)).coord.apply _)

/-! ## Slope liftability -/

theorem lifts_dif [KCartDiff] {f : A → B} (hf : SmoothZ f U)
    {x v : X → A} {D} (hx : LiftsOn x D) (hv : LiftsOn v D)
    (hm : Set.MapsTo x D U) :
    LiftsOn (fun a => difZ f (x a) (v a)) D := by
  have h : SmoothZ (fun p : A × A => f p.2) (Set.univ ×ˢ U) :=
    hf.pre_snd fun _ hp => hp.2
  exact (h.difZ_snd SmoothZ.id'.fst).liftsOn.comp (hv.pair hx)
    (fun _ ha => ⟨trivial, hm ha⟩)

theorem slope_eq [ArcTheory] [IntegrationTheory] [KCartDiff]
    {f : A → B} (hf : SmoothZ f U) {x v : A} {c : K}
    (m : ∀ t ∈ Set.uIcc (0 : K) 1, x + t • c • v ∈ U) :
    (∫ᶻ t, difZ f (x + t • c • v) v ∂boxZ (0 : K) 1) = slopeZ f x v c := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [integralZ_const, boxZ_mass_k]
  have hl : LiftsOn (fun t => x + t • c • v) (Set.uIcc (0 : K) 1) :=
    (LiftsOn.const _).add (.smul .id (.const _))
  apply smul_right_injective _ hc
  dsimp only
  rw [smul_slopeZ, ← integralZ_smul]
  have a := hf.liftsOn.comp hl (fun t ht => m t ht)
  have b := (LiftsOn.const c).smul (lifts_dif hf hl (.const v) (fun t ht => m t ht))
  refine (integralZ_eq_sub a b ?_).trans (by simp)
  intro t ht
  have h := holAt hf (m t ⟨ht.1.le, ht.2.le⟩)
  rw [← h.difZ_dir_smul]
  refine HasDifZ.comp ?_ h
  simpa using (HasDifZ.const x).add
    ((HasDifZ.id (x := t) (v := 1)).smul (.const (c • v)))

/-- Liftability of the slope for an arbitrary step with both endpoints
in the domain, not just the shortest steps. -/
theorem lifts_slope [ArcTheory] [IntegrationTheory] [GenericTheory] [KCartDiff]
    {f : A → B} (hf : SmoothZ f U) (hw : WideZ U)
    {x v : X → A} {c : X → K} {D}
    (hx : LiftsOn x D) (hv : LiftsOn v D) (hc : LiftsOn c D)
    (m : Set.MapsTo x D U)
    (m' : Set.MapsTo (fun a => x a + c a • v a) D U) :
    LiftsOn (fun a => slopeZ f (x a) (v a) (c a)) D := by
  obtain ⟨p, hw⟩ := hw
  have hy := hx.add (hc.smul hv)
  refine LiftsOn.glue₂ (.neK hc (.const 0)) (.kModel_kBall hy hx p) ?_ ?_ ?_
  · intro a _
    rcases ne_or_eq (c a) 0 with h | h
    · exact .inl h
    · right; rw [h, zero_smul, add_zero]; exact mem_kBall
  · have hf' := (hf.liftsOn.comp hy m').sub (hf.liftsOn.comp hx m)
    exact (((hc.mono (fun _ ha => ha.1)).inv (fun _ ha => ha.2)).smul
      (hf'.mono fun _ ha => ha.1)).congr
      (fun _ ha => (slopeZ_of_ne _ _ _ ha.2).symm)
  let D' := {a | a ∈ D ∧ x a + c a • v a ∈ kBall p (x a)}
  have mem a (ha : a ∈ D') (t : K) (ht : t ∈ Set.uIcc (0 : K) 1) :
      x a + t • c a • v a ∈ U := by
    apply hw _ (m ha.1)
    have h : High p (x a + c a • v a - x a) := ha.2
    change High p (_ - x a)
    rw [add_sub_cancel_left] at h ⊢
    rw [Set.uIcc_of_le zero_le_one] at ht
    simpa only [zero_add] using (Price.one.of_le ht.1 ht.2).smul_high h
  have l : LiftsOn (fun a => ∫ᶻ t, difZ f (x a + t • c a • v a) (v a) ∂boxZ (0 : K) 1) D' := by
    apply LiftsOn.integralZ_finite
    rw [boxZ_set_k]
    have hm : Set.MapsTo Prod.fst (D' ×ˢ Set.uIcc (0 : K) 1) D := fun _ h => h.1.1
    exact lifts_dif hf ((hx.comp (.fst .id) hm).add
      (.smul (.snd .id) ((hc.smul hv).comp (.fst .id) hm))) (hv.comp (.fst .id) hm)
      (fun _ h => mem _ h.1 _ h.2)
  exact l.congr fun a ha => slope_eq hf (mem a ha)

/-! ## Two-variable helpers -/

theorem affine [GenericTheory] [IntegrationTheory] (f : A → B) (hl : Lifts f)
    {s} (hs : CompactZ s) (hm : ∀ x, f x ≠ 0 → x ∈ s)
    (a) {c : K} (hc : c ≠ 0) :
    |c| ^ Nat.card (Cart.Index A) • (∫ᶻ x, f (a + c • x)) = ∫ᶻ x, f x := by
  have hf : IntegrableZ f volumeZ :=
    ⟨hl, _, hs, Set.subset_univ _, fun _ _ => hm _⟩
  have hg : IntegrableZ (fun x => f (x+a)) volumeZ :=
    ⟨hl.comp (.add .id (.const _)) (Set.mapsTo_univ ..),
      _, hs.image (.sub .id (.const a)), Set.subset_univ _,
      fun _ _ hn => ⟨_, hm _ hn, add_sub_cancel_right ..⟩⟩
  simp_rw [add_comm a]
  exact (volumeZ_scale hg hc).trans (volumeZ_translate a hf)

/-- A two-way affine substitution; the two sides parametrize the
same pair of points. -/
theorem affine_swap [GenericTheory] [IntegrationTheory]
    (H : A → A → B) (hl : Lifts (Function.uncurry H))
    {s t : Set A} (hs : CompactZ s) (ht : CompactZ t)
    (hm : ∀ x y, H x y ≠ 0 → x ∈ s ∧ y ∈ t)
    (F G : A → A) {c : K} (hc : c ≠ 0) :
    (∫ᶻ x, ∫ᶻ v, H x (F x + c • v)) = ∫ᶻ y, ∫ᶻ w, H (G y + (-c) • w) y := by
  apply smul_right_injective _ (pow_ne_zero (Nat.card (Cart.Index A)) (abs_ne_zero.mpr hc))
  dsimp only
  rw [← integralZ_smul, ← integralZ_smul volumeZ _ (fun y => ∫ᶻ w, H (G y + (-c) • w) y)]
  calc
    _ = ∫ᶻ x, ∫ᶻ y, H x y :=
      integralZ_congr' fun x _ => affine (H x)
        (hl.comp (.pair (.const x) .id) (Set.mapsTo_univ ..)) ht
        (fun y hn => (hm x y hn).2) _ hc
    _ = ∫ᶻ y, ∫ᶻ x, H x y :=
      integralZ_swap (hl.mono (Set.subset_univ _))
        ⟨_, hs.prod ht, fun _ _ => ⟨trivial, trivial⟩, fun _ _ => hm _ _⟩
    _ = _ := by
      refine integralZ_congr' fun y _ => ?_
      rw [← abs_neg]
      exact (affine (fun x => H x y)
        (hl.comp (.pair .id (.const y)) (Set.mapsTo_univ ..)) hs
        (fun x hn => (hm x y hn).1) _ (neg_ne_zero.mpr hc)).symm

theorem lifts_two [GenericTheory] [IntegrationTheory] {D : Set X}
    (f : X → A → A → B)
    (hl : LiftsOn (fun p : X × A × A => f p.1 p.2.1 p.2.2) (D ×ˢ Set.univ))
    {s t} (hs : CompactZ s) (ht : CompactZ t)
    (hm : ∀ a ∈ D, ∀ x y, f a x y ≠ 0 → x ∈ s ∧ y ∈ t) :
    LiftsOn (fun a => ∫ᶻ x, ∫ᶻ y, f a x y) D := by
  refine LiftsOn.integralZ ?_ ⟨_, hs, Set.subset_univ _, fun a ha x _ hn => ?_⟩
  · change LiftsOn (fun p : X × A => ∫ᶻ y, f p.1 p.2 y) _
    refine LiftsOn.integralZ ?_ ⟨_, ht, Set.subset_univ _,
      fun _ ha _ _ hn => (hm _ ha.1 _ _ hn).2⟩
    exact hl.comp (.pair (.fst (.fst .id)) (.pair (.snd (.fst .id)) (.snd .id)))
      (fun _ hp => ⟨hp.1.1, trivial⟩)
  · by_contra hx
    apply hn
    exact (integralZ_congr' fun y _ => not_ne_iff.mp fun h =>
      hx (hm a ha x y h).1).trans (integralZ_zero _)

/-- Specialization: equality off the endpoint implies equality there. -/
theorem specialize_zero [IntegrationTheory] {f : K → B} {b : B} {c : K} (hc : c ≠ 0)
    (hl : LiftsOn f (Set.uIcc 0 c)) (h : ∀ x ∈ Set.uIcc 0 c, x ≠ 0 → f x = b) :
    f 0 = b := by
  rw [← h c Set.right_mem_uIcc hc]
  refine Cart.coord.injective (funext fun i => ?_)
  by_contra hn
  obtain ⟨y, hy⟩ := Set.nonempty_uIoo.mpr hn
  obtain ⟨x, hx, rfl⟩ := intermediate_valueZ (hl.coord.apply i) ⟨hy.1.le, hy.2.le⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · simp at hy
  rw [h x hx hx0, h c Set.right_mem_uIcc hc] at hy
  simp at hy

/-! ## Coupling scheme -/

open Pack in
theorem mollifier [IntegrationTheory] :
    ∃ (b : A → K), Lifts b ∧ HasCompactSupportZ b ∧ integralZ volumeZ b = 1 := by
  let f (x : A) := max (1 - knorm x) 0
  have l : Lifts f := .max (.sub (.const _) LiftsOn.id.knorm) (.const _)
  have s : HasCompactSupportZ f := by
    apply hasCompactSupportZ_iff_bound.mpr
    refine ⟨0, fun x hx => price_knorm_iff.mp (Price.one.of_le (knorm_nonneg _) ?_)⟩
    exact le_of_not_gt fun h => hx (max_eq_right (sub_nonpos.mpr h.le))
  have p : 0 < integralZ volumeZ f :=
    volumeZ_pos ⟨l, s⟩ (fun _ => le_max_right ..) (show 0 < f 0 by simp [f])
  refine ⟨fun x => (integralZ volumeZ f)⁻¹ * f x, (LiftsOn.const _).mul l,
    s.of_support (fun _ _ e => by rw [e, mul_zero]), ?_⟩
  rw [integralZ_const_mul, inv_mul_cancel₀ p.ne']

omit [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R] in
theorem thick (h : WideZ U) : ∃ p, kThick p U ⊆ U :=
  let ⟨_, h⟩ := h
  ⟨_, fun _ ⟨_, hx, hb⟩ => h _ hx hb⟩

/-- The input data augmented with a mollifier and the derived
bounds on supports and displacement. -/
structure Scheme [Zoom]
    {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
    (F G : A → A) (U V : Set A) (f : A → B) (b : A → K) (s t : Set A) (d : K) : Prop where
  h : ChangeZ F G U V
  lf : LiftsOn f V
  lb : Lifts b
  ks : CompactZ s
  kt : CompactZ t
  kd : CompactZ (Set.uIcc 0 d)
  sf : ∀ y, f y ≠ 0 → y ∈ s
  tb : ∀ w, b w ≠ 0 → w ∈ t
  sub : s ⊆ V
  mass : integralZ volumeZ b = 1
  nz : d ≠ 0
  move : ∀ c ∈ Set.uIcc 0 d, ∀ y ∈ s, ∀ w ∈ t, G y + (-c) • w ∈ U

variable {f : A → B}

theorem scheme [IntegrationTheory] [GenericTheory] (h : ChangeZ F G U V)
    (l : LiftsOn f V) (k : PackedZ f V) :
    ∃ b s t d, Scheme F G U V f b s t d := by
  obtain ⟨s, ks, sub, sf⟩ := k
  obtain ⟨b, lb, ⟨t, kt, _, tb⟩, mass⟩ := mollifier (A := A)
  obtain ⟨p, hp⟩ := h.wide
  obtain ⟨q, hq⟩ := kt.exists_price
  obtain ⟨r, hr⟩ := exists_gt (p - q)
  refine ⟨b, s, t, mon r, h, l, lb, ks, kt, ?_, sf, fun w => tb w trivial,
    sub, mass, (mon_pos r).ne', ?_⟩
  · rw [← boxZ_set_k]
    exact MeasureZ.compact_set _
  · intro c hc y hy w hw
    apply hp _ (h.maps' (sub hy))
    change High p (_ - G y)
    rw [add_sub_cancel_left]
    rw [Set.uIcc_of_le (mon_pos _).le] at hc
    have pc := (Price.mon r).of_le hc.1 hc.2
    exact (pc.neg.smul (hq w hw)).high (sub_lt_iff_lt_add.mp hr)

namespace Scheme

variable {b : A → K} {s t : Set A} {d : K}

section
variable (P : Scheme F G U V f b s t d)

/-- Possible x's for nonzero weight. -/
def xs (_P : Scheme F G U V f b s t d) : Set A :=
  (fun p : K × A × A => G p.2.1 + (-p.1) • p.2.2) '' (Set.uIcc 0 d ×ˢ s ×ˢ t)

/-- Possible v's. -/
def vs (_P : Scheme F G U V f b s t d) : Set A :=
  (fun p : K × A × A => slopeZ F (G p.2.1) p.2.2 (-p.1)) '' (Set.uIcc 0 d ×ˢ s ×ˢ t)

theorem xs_sub : P.xs ⊆ U := by
  rintro _ ⟨⟨c,y,w⟩, ⟨hc, hy, hw⟩, rfl⟩
  exact P.move c hc y hy w hw

include P in
theorem lifts_G :
    LiftsOn (fun p : K × A × A => G p.2.1) (Set.uIcc 0 d ×ˢ s ×ˢ t) :=
  P.h.smooth'.liftsOn.comp (.fst (.snd .id)) (fun _ hp => P.sub hp.2.1)

theorem xs_compact [GenericTheory] : CompactZ P.xs :=
  (P.kd.prod (P.ks.prod P.kt)).image
    (P.lifts_G.add (.smul (.neg (.fst .id)) (.snd (.snd .id))))

theorem vs_compact [ArcTheory] [GenericTheory] [IntegrationTheory] [KCartDiff] :
    CompactZ P.vs :=
  (P.kd.prod (P.ks.prod P.kt)).image
    (lifts_slope P.h.smooth P.h.wide P.lifts_G (.snd (.snd .id)) (.neg (.fst .id))
      (fun _ hp => P.h.maps' (P.sub hp.2.1))
      (fun _ hp => P.move _ hp.1 _ hp.2.1 _ hp.2.2))

/-! ## Specializable integral -/

/-- Integrand regular as c specializes. -/
def J (_P : Scheme F G U V f b s t d) (c : K) (x v : A) : B :=
  U.indicator (fun x => b (slopeZ G (F x) v c) • f (F x + c • v)) x

theorem J_nonzero {c x v} (hn : P.J c x v ≠ 0) :
    x ∈ U ∧ F x + c • v ∈ s ∧ slopeZ G (F x) v c ∈ t := by
  by_cases hx : x ∈ U
  · rw [J, Set.indicator_of_mem hx] at hn
    refine ⟨hx, P.sf _ ?_, P.tb _ ?_⟩
    · exact fun e => hn (by rw [e, smul_zero])
    · exact fun e => hn (by rw [e, zero_smul])
  · exact (hn (Set.indicator_of_notMem hx _)).elim

theorem J_support [ArcTheory] {c} (hc : c ∈ Set.uIcc 0 d) {x v} (hn : P.J c x v ≠ 0) :
    x ∈ P.xs ∧ v ∈ P.vs := by
  obtain ⟨hx, hy, hw⟩ := P.J_nonzero hn
  let y := F x + c • v
  let w := slopeZ G (F x) v c
  have e : G y + (-c) • w = x := by
    unfold w y
    rw [neg_smul, smul_slopeZ, P.h.left hx]
    abel
  refine ⟨⟨(c,y,w), ⟨hc, hy, hw⟩, e⟩, (c,y,w), ⟨hc, hy, hw⟩, ?_⟩
  change slopeZ F (G y) w (-c) = v
  rcases eq_or_ne c 0 with rfl | hc
  · simpa only [y, w, neg_zero, zero_smul, add_zero, slopeZ_zero, P.h.left hx] using
      right_dif P.h hx v
  apply smul_right_injective _ (neg_ne_zero.mpr hc)
  dsimp only
  rw [smul_slopeZ, e, P.h.right (P.sub hy), neg_smul]
  abel

def I (c : K) : B := ∫ᶻ x, ∫ᶻ v, P.J c x v

theorem lifts_I [ArcTheory] [GenericTheory] [IntegrationTheory] [KCartDiff] :
    LiftsOn P.I (Set.uIcc 0 d) := by
  refine lifts_two _ ?_ P.xs_compact P.vs_compact (fun _ hc _ _ => P.J_support hc)
  refine LiftsOn.unpack (.fst (.snd .id)) ?_ (thick P.h.wide) P.xs_compact P.xs_sub
    (fun _ hp hn => (P.J_support hp.1 hn).1)
  let D := {p : K × A × A | p ∈ Set.uIcc 0 d ×ˢ Set.univ ∧ p.2.1 ∈ U}
  have l : LiftsOn (fun p => F p.2.1) D :=
    P.h.smooth.liftsOn.comp (.fst (.snd .id)) (fun _ hp => hp.2)
  have l' : LiftsOn (fun p => F p.2.1 + p.1 • p.2.2) D :=
    l.add (.smul (.fst .id) (.snd (.snd .id)))
  refine LiftsOn.unpack l' ?_ (thick P.h.wide') P.ks P.sub
    (fun _ _ hn => (P.J_nonzero hn).2.1)
  let D' := {p | p ∈ D ∧ F p.2.1 + p.1 • p.2.2 ∈ V}
  have m : D' ⊆ D := fun _ hp => hp.1
  have ls := lifts_slope P.h.smooth' P.h.wide' (l.mono m)
    (.snd (.snd .id)) (.fst .id) (fun _ hp => P.h.maps hp.1.2) (fun _ hp => hp.2)
  exact ((P.lb.comp ls (Set.mapsTo_univ ..)).smul
    (P.lf.comp (l'.mono m) (fun _ hp => hp.2))).congr fun _ hp =>
    by rw [J, Set.indicator_of_mem hp.1.2]

/-! ## Computation off zero -/

/-- An integrand in independent x, y coordinates (for c nonzero). -/
def H (_P : Scheme F G U V f b s t d) (c : K) (x y : A) : B :=
  b (c⁻¹ • (G y - x)) • f y

theorem H_nonzero {c x y} (hn : P.H c x y ≠ 0) :
    y ∈ s ∧ c⁻¹ • (G y - x) ∈ t := by
  refine ⟨P.sf _ ?_, P.tb _ ?_⟩
  · exact fun e => hn (by rw [H, e, smul_zero])
  · exact fun e => hn (by rw [H, e, zero_smul])

theorem H_support {c} (hc : c ∈ Set.uIcc 0 d) (nz : c ≠ 0) (x y)
    (hn : P.H c x y ≠ 0) : x ∈ P.xs ∧ y ∈ s := by
  obtain ⟨hy, hw⟩ := P.H_nonzero hn
  refine ⟨⟨(c, y, _), ⟨hc, hy, hw⟩, ?_⟩, hy⟩
  dsimp only
  rw [neg_smul, smul_inv_smul₀ nz]
  abel

theorem lifts_H [GenericTheory] (c) : Lifts (Function.uncurry (P.H c)) := by
  refine LiftsOn.unpack (.snd .id) ?_ (thick P.h.wide') P.ks P.sub
    (fun _ _ hn => (P.H_nonzero hn).1)
  exact (P.lb.comp (.smul (.const _) (.sub
    (P.h.smooth'.liftsOn.comp (.snd .id) (fun _ hp => hp.2)) (.fst .id)))
    (Set.mapsTo_univ ..)).smul (P.lf.comp (.snd .id) (fun _ hp => hp.2))

theorem J_eq {c} (hc : c ∈ Set.uIcc 0 d) (nz : c ≠ 0) (x v) :
    P.J c x v = P.H c x (F x + c • v) := by
  by_cases hx : x ∈ U
  · rw [J, Set.indicator_of_mem hx, H, slopeZ_of_ne _ _ _ nz, P.h.left hx]
  · rw [J, Set.indicator_of_notMem hx]
    exact (not_ne_iff.mp fun hn => hx (P.xs_sub (P.H_support hc nz _ _ hn).1)).symm

theorem I_eq [GenericTheory] [IntegrationTheory] {c}
    (hc : c ∈ Set.uIcc 0 d) (nz : c ≠ 0) :
    P.I c = integralZ volumeZ f := by
  have eq (y w) : P.H c (G y + (-c) • w) y = b w • f y := by
    have : G y - (G y + (-c) • w) = c • w := by rw [neg_smul]; abel
    rw [H, this, inv_smul_smul₀ nz]
  unfold I
  simp_rw [P.J_eq hc nz]
  rw [affine_swap _ (P.lifts_H _) P.xs_compact P.ks (P.H_support hc nz) F G nz]
  simp only [eq, integralZ_smul_const, P.mass, one_smul]

/-! ## Computation at zero -/

include P in
theorem mollifier_dif [ArcTheory] [Pack.LinChangeTheory] {x} (hx : x ∈ U) :
    (∫ᶻ v, b (difZ G (F x) v)) = |jacZ F x| := by
  let h := holAt P.h.smooth' (P.h.maps hx)
  let e : A ≃ₗ[K] A := { h.difZLinear with
    invFun := difZ F x
    left_inv := right_dif P.h hx
    right_inv := left_dif P.h hx }
  have ib : IntegrableZ b volumeZ :=
    ⟨P.lb, _, P.kt, Set.subset_univ _, fun _ _ => P.tb _⟩
  have ed : LinearMap.det e.toLinearMap = jacZ G (F x) := (jac_eq_det h).symm
  refine (Pack.volumeZ_comp_linearEquiv ib e).trans ?_
  rw [P.mass, ed, smul_eq_mul, mul_one, ← abs_inv,
    inv_eq_of_mul_eq_one_right (jac_mul P.h hx)]

theorem I_zero [ArcTheory] [Pack.LinChangeTheory] :
    P.I 0 = integralZ volumeZ (U.indicator fun x => |jacZ F x| • f (F x)) := by
  refine integralZ_congr' fun x _ => ?_
  by_cases hx : x ∈ U
  · simp only [J, Set.indicator_of_mem hx, slopeZ_zero, zero_smul, add_zero,
      integralZ_smul_const, P.mollifier_dif hx]
  · simp only [J, Set.indicator_of_notMem hx, integralZ_zero]

end
end Scheme

theorem cov [ArcTheory] [KCartDiff] [IntegrationTheory] [GenericTheory]
    [Pack.LinChangeTheory] (h : ChangeZ F G U V) (hl : LiftsOn f V) (hk : PackedZ f V) :
    integralZ volumeZ f =
      integralZ volumeZ (U.indicator fun x => |jacZ F x| • f (F x)) := by
  obtain ⟨_, _, _, _, P⟩ := scheme h hl hk
  exact (specialize_zero P.nz P.lifts_I (fun _ => P.I_eq)).symm.trans P.I_zero

/-! ## Absolute determinant -/

variable [ArcTheory]

/-- Together analytic with its inverse (multiplicative): the price bounds
at zero work on the whole infinitesimal disc, by simultaneous test point. -/
theorem unit_price {f g : K → K} (hf : Arc f) (hg : Arc g)
    (h : ∀ t ∈ delta, g t * f t = 1) {p} (hp : Price p (f 0)) :
    ∀ t ∈ delta, Price p (f t) := by
  rintro t ⟨r, hr, ht⟩
  have a (i : Bool) : Arc (cond i f g) := by
    cases i
    · exact hg
    · exact hf
  obtain ⟨s, hs, test⟩ := arc_exists_test a hr
  have h0 : Low (-p) (g 0) := by
    rw [← inv_eq_of_mul_eq_one_left (h _ zero_mem_delta)]
    exact hp.inv (right_ne_zero_of_mul_eq_one (h _ zero_mem_delta))
  have ls : Low (-p) (g s) := by
    rintro ⟨q, hq, pq⟩
    exact h0 ⟨q, hq, test false q pq _ .zero⟩
  apply test true p _ _ ht
  change Price p (f s)
  simpa only [neg_neg, inv_eq_of_mul_eq_one_right (h _ (hs.price.high hr))] using ls.inv

theorem unit_abs {f g : K → K} (hf : Arc f) (hg : Arc g)
    (h : ∀ t ∈ delta, g t * f t = 1) :
    Arc (fun t => |f t|) := by
  obtain ⟨p, hp⟩ := exists_exact (right_ne_zero_of_mul_eq_one (h _ zero_mem_delta))
  have b (t) (ht : t ∈ delta) :=
    abs_lt.mp ((hf.high_sub (unit_price hf hg h hp.price) ht zero_mem_delta).abs_lt hp.low)
  rcases le_total 0 (f 0) with h0 | h0
  · refine hf.congr fun t ht => (abs_of_nonneg ?_).symm
    have a := (b t ht).1
    rw [abs_of_nonneg h0] at a
    linarith
  · refine hf.neg.congr fun t ht => (abs_of_nonpos ?_).symm
    have a := (b t ht).2
    rw [abs_of_nonpos h0] at a
    linarith

end ChangeProof

theorem provideChange [ArcTheory] [GenericTheory] [IntegrationTheory] [KmanTheory]
    [Pack.LinChangeTheory] : ChangeTheory where
  cov h := ChangeProof.cov h
  mul_jac h := ChangeProof.jac_mul h
  lifts_jac h := (ChangeProof.jac_smooth h.smooth).liftsOn
  hol_abs_jac h hf hg := fun _ hx hm =>
    ChangeProof.unit_abs (ChangeProof.jac_hol h.wide hf hx hm)
      (ChangeProof.jac_hol h.wide' hg (hf hx hm) (fun _ ht => h.maps (hm ht)))
      (fun _ ht => ChangeProof.jac_mul h (hm ht))

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.ZoomCalc.provideChange

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
