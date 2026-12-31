module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.CollarThrough
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin.CabinTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry

/-!
# Weak testing of gauge covariance in the cabin

We develop the work characterization underlying both compatibility of the
off-shell loads (ADS) and divergence repair.

* `Faith P c F`: gauge variations of `c` pair to zero with `F`.
* `faith_iff`: equivalent to `Compat c F` (divergence
  and both charges).
* `faith_var`: the weak form is convenient for getting
  linearized compatibility at zeros of the load.
* `test_iff`: a more general form with a divergence defect.

We do not require fitting or time-independence anywhere in this file.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
## Slab calculus

We use this calculus in converting weak gauge identities in
the cabin to pointwise compatibility. Here a slab integral
is just a sequence of definite integrals, with time the outermost.

There is no specified width required for these results; see also
the cabin width theory.
-/

section

open ZoomCalc AxK StageFloor Kiosk Set
open scoped Matrix

variable [Zoom] {P : K}

/-! ## Using width theory without temporal width -/

namespace Slab

def quiet (P : K) (w : ℝ) (hw : 0 ≤ w) : Reel K where
  w := w
  p _ := w
  era _ := univ
  legs := ∅
  sync _ T _ S := ∃ j, IntK j ∧ S = T + P*j
  probe _ _ _ := False
  hw := hw
  hp _ := hw
  thick _ := subset_univ _
  legs_era g := False.elim g
  sync_era _ := ⟨trivial, trivial⟩
  probe_ok h := h.elim

variable {A A' : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Reps A A']
variable {f : KV 4 → A} {w v : ℝ}

theorem quiet_neat {hw}
    (h : (quiet P w hw).F .base v (fun _ => f)) : NeatF P f where
  smooth := ((h.reg 0).mono fun _ hu => ⟨hu, trivial⟩).smoothZ
  per := Plain.per_iff.mpr fun x hx t j hj => by
    simpa only [add_zero] using (h.eq 0 t 0 _ ⟨_, hj, rfl⟩ 0 .zero x (tx_cabin.mpr hx)).symm

variable [KGeom] [AxK.Theory] [ArcTheory]

theorem quiet_field (hw : 0 ≤ w) (h : RegularZ w f cabin) (hp : PerF P f) (hc : CostF v f) :
    (quiet P w hw).F .base v (fun _ => f) where
  reg _ := h.mono fun _ hu => hu.1
  price _ _ hu := hc _ hu.1
  joint := h.liftsOn.comp (.snd .id) fun _ hu => hu.1
  yaw _ _ hu := Shelf.yaw_reg h hw _ hu.1
  arc _ _ g := False.elim g
  eq := by
    rintro _ t _ _ ⟨j, hj, rfl⟩ d _ x hx
    rw [add_right_comm t _ d]
    exact (Plain.per_iff.mp hp x (tx_cabin.mp hx) _ j hj).symm
  probe _ _ _ g := False.elim g

theorem quiet_exists [WidthTheory]
    [AddCommGroup A'] [Module ℝ A'] [RepsCart A A']
    (hP : 0 < P) (h : NeatF P f) :
    ∃ w hw v, (quiet P w hw).F .base v (fun _ => f) := by
  obtain ⟨_, hc⟩ := cost_bulk h hP
  obtain ⟨_, r⟩ := h.smooth
  exact ⟨_, _, _, quiet_field (le_max_left ..) (r.weaken (le_max_right ..)) h.per hc⟩

omit [AxK.Theory] [ArcTheory] in
theorem display_neat {a} : NeatF P (display a) ↔ NeatK P a := by
  constructor
  · rintro ⟨⟨r, h⟩, p⟩
    have hw : 0 ≤ max 0 r := le_max_left ..
    refine ⟨?_, fun t j hj => ?_⟩
    · exact (((h.weaken (le_max_right ..)).comp (Shelf.face_tight.regularZ hw)
        (fun _ _ => face_in ..) (Shelf.face_tight.mapsTo hw)).congr
          (fun _ _ => Shelf.display_face ..)).smoothZ
    · apply Shelf.knob_ext
      intro n
      change readK _ (t+P*j, n) = readK _ (t, n)
      rw [← Shelf.display_face, ← Shelf.display_face]
      exact Plain.per_iff.mp p _ (tx_cabin.mp (face_in t n)) _ j hj
  · rintro ⟨⟨r, h⟩, p⟩
    have hw : 0 ≤ max 0 r := le_max_left ..
    refine ⟨?_, Plain.per_iff.mpr ?_⟩
    · exact ((h.weaken (le_max_right ..)).comp (Shelf.ptr_tight.regularZ hw)
        (mapsTo_univ ..) (Shelf.ptr_tight.mapsTo hw)).smoothZ
    · intro x _ t j hj
      simp only [Shelf.display_tx, readK, p _ j hj]

end Slab

open Slab

/-! ## Field algebra -/

namespace NeatF

variable {A A' : Type} [Reps A A'] [Arcs A]
variable {f g : KV 4 → A}

theorem const (a : A) : NeatF P (fun _ => a) :=
  ⟨.const a, fun _ _ _ _ => rfl⟩

variable {B B' : Type} [Reps B B'] [Arcs B]

theorem pair {q : KV 4 → B} (h : NeatF P f) (k : NeatF P q) :
    NeatF P (fun x => (f x, q x)) :=
  ⟨h.smooth.pair k.smooth, fun _ hx _ hj => Prod.ext (h.per _ hx _ hj) (k.per _ hx _ hj)⟩

theorem fst {f : KV 4 → A × B} (h : NeatF P f) : NeatF P (fun x => (f x).1) :=
  ⟨h.smooth.fst, fun _ hx _ hj => congrArg Prod.fst (h.per _ hx _ hj)⟩

theorem snd {f : KV 4 → A × B} (h : NeatF P f) : NeatF P (fun x => (f x).2) :=
  ⟨h.smooth.snd, fun _ hx _ hj => congrArg Prod.snd (h.per _ hx _ hj)⟩

theorem pi {ι : Type} [Finite ι] {f : KV 4 → ι → A}
    (h : ∀ i, NeatF P (fun x => f x i)) : NeatF P f :=
  ⟨.pi fun i => (h i).smooth, fun _ hx _ hj => funext fun i => (h i).per _ hx _ hj⟩

theorem apply {ι : Type} {f : KV 4 → ι → A}
    (h : NeatF P f) (i : ι) : NeatF P (fun x => f x i) :=
  ⟨h.smooth.apply i, fun _ hx _ hj => congrFun (h.per _ hx _ hj) i⟩

variable {m n : Type}

theorem matrix [Finite m] [Finite n] {f : KV 4 → Matrix m n A}
    (h : ∀ i j, NeatF P (fun x => f x i j)) : NeatF P f :=
  ⟨.matrix fun i j => (h i j).smooth,
   fun _ hx _ hj => Matrix.ext fun i j => (h i j).per _ hx _ hj⟩

theorem entry {f : KV 4 → Matrix m n A}
    (h : NeatF P f) (i j) : NeatF P (fun x => f x i j) :=
  ⟨h.smooth.entry i j, fun _ hx _ hj => congrArg (· i j) (h.per _ hx _ hj)⟩

variable [AddCommGroup A] [Module K A] [Prices A] [Cart A]
  [AddCommGroup A'] [Module ℝ A'] [RepsCart A A']

theorem add (h : NeatF P f) (k : NeatF P g) :
    NeatF P (fun x => f x + g x) :=
  ⟨h.smooth.add k.smooth, fun _ hx _ hj =>
    congrArg₂ (· + ·) (h.per _ hx _ hj) (k.per _ hx _ hj)⟩

theorem sub (h : NeatF P f) (k : NeatF P g) :
    NeatF P (fun x => f x - g x) :=
  ⟨h.smooth.sub k.smooth, fun _ hx _ hj =>
    congrArg₂ (· - ·) (h.per _ hx _ hj) (k.per _ hx _ hj)⟩

theorem smul {f : KV 4 → K} (h : NeatF P f) (k : NeatF P g) :
    NeatF P (fun x => f x • g x) :=
  ⟨h.smooth.smul k.smooth, fun _ hx _ hj =>
    congrArg₂ (· • ·) (h.per _ hx _ hj) (k.per _ hx _ hj)⟩

theorem mul {f g : KV 4 → K} (h : NeatF P f) (k : NeatF P g) :
    NeatF P (fun x => f x * g x) :=
  ⟨h.smooth.mul k.smooth, fun _ hx _ hj =>
    congrArg₂ (· * ·) (h.per _ hx _ hj) (k.per _ hx _ hj)⟩

theorem sum_all [Fintype n] {f : n → KV 4 → A} (h : ∀ i, NeatF P (f i)) :
    NeatF P (fun x => ∑ i, f i x) :=
  ⟨.sum fun i _ => (h i).smooth,
   fun _ hx _ hj => Finset.sum_congr rfl fun i _ => (h i).per _ hx _ hj⟩

theorem dot [Fintype n] {f g : KV 4 → n → K} (h : NeatF P f) (k : NeatF P g) :
    NeatF P (fun x => f x ⬝ᵥ g x) :=
  sum_all fun i => (h.apply i).mul (k.apply i)

theorem mulVec [Finite m] [Fintype n] {f : KV 4 → Matrix m n K} {g : KV 4 → n → K}
    (h : NeatF P f) (k : NeatF P g) :
    NeatF P (fun x => f x *ᵥ g x) :=
  pi fun i => sum_all fun j => (h.entry i j).mul (k.apply j)

theorem radius [WidthTheory] : NeatF P srad :=
  quiet_neat (w := 0) (hw := le_rfl) Reel.F.radius

theorem radial [WidthTheory] : NeatF P dr :=
  quiet_neat (w := 0) (hw := le_rfl) Reel.F.radial_form

theorem axial [WidthTheory] : NeatF P axis :=
  quiet_neat (w := 0) (hw := le_rfl) Reel.F.axial

variable [KGeom] [AxK.Theory] [ArcTheory] [WidthTheory]

theorem deriv (h : NeatF P f) (hP : 0 < P) (i) :
    NeatF P (kDderiv i f) :=
  let ⟨_, _, _, g⟩ := quiet_exists hP h
  quiet_neat (g.deriv i)

theorem mean_face (h : NeatF P f) (hP : 0 < P) :
    NeatF P (fun x => ∫ᶻ n, f (face (x 0) n) ∂kArea2) :=
  let ⟨_, _, _, g⟩ := quiet_exists hP h
  quiet_neat g.mean_face

end NeatF

/-! ## Temporal fields -/

structure Loop {A A' : Type} [Reps A A'] [Arcs A] (P : K) (f : K → A) : Prop where
  smooth : SmoothZ f univ
  per : PerK P f

variable {A A' : Type} [Reps A A'] [Arcs A]

theorem NeatF.atColumn {f : KV 4 → A} (h : NeatF P f) {y} (hy : y ∈ annulus) :
    Loop P (fun t => f (ktx t y)) where
  per := Plain.per_iff.mp h.per y hy
  smooth := by
    obtain ⟨w, r⟩ := h.smooth
    exact (r.comp {
      lifts := lifts_tx .id (.const y)
      hol := fun _ _ _ ha _ => ha.ktx (.const y)
    } (fun _ _ => tx_cabin.mpr hy) (by
      intro t _ a g
      change High _ (_ - _)
      rw [← ktx_sub, sub_self]
      exact High.ktx g .zero)).smoothZ

namespace Loop

variable {f : K → A}

theorem unfoldTime (h : Loop P f) : NeatF P (fun x => f (x 0)) where
  per _ _ _ hj := h.per _ _ hj
  smooth := by
    obtain ⟨w, r⟩ := h.smooth
    exact (r.comp (r := w) (f := fun x : KV 4 => x 0) (RegularZ.id'.apply 0) (mapsTo_univ ..)
      (fun _ _ _ g => High.apply g 0)).smoothZ

theorem of_field (h : NeatF P (fun x => f (x 0))) : Loop P f :=
  h.atColumn (tx_cabin.mp (face_in 0 (KSph.toSph 0)))

theorem const (a : A) : Loop P (fun _ => a) := of_field (.const a)

theorem holAt (h : Loop P f) (t) : HolAt f t :=
  let ⟨_, r⟩ := h.smooth
  ⟨_, r.hol _ (mem_univ t)⟩

theorem lifts (h : Loop P f) : Lifts f := h.smooth.liftsOn

variable [AddCommGroup A] [Module K A] [Prices A] [Cart A]

omit [Reps A A'] in
theorem kD_time (f : K → A) (x) :
    kDderiv 0 (fun x => f (x 0)) x = difZ f (x 0) 1 := by
  rw [kDderiv, ← difZ_line]
  exact difZ_line (f := f) (x := x 0) (v := 1)

theorem deriv [AddCommGroup A'] [Module ℝ A'] [RepsCart A A']
    [KGeom] [AxK.Theory] [ArcTheory] [WidthTheory]
    (h : Loop P f) (hP : 0 < P) :
    Loop P (fun t => difZ f t 1) := by
  apply of_field
  simp only [← kD_time]
  exact h.unfoldTime.deriv hP _

end Loop

/-! ## Regularity of the gauge surface terms -/

section
variable [KGeom]

theorem NeatK.field {a} (h : NeatK P a) : NeatF P (display a) :=
  display_neat.mpr h

theorem NeatK.levels {a} (h : NeatK P a) :
    NeatK P (fun t => lev (a t)) :=
  display_neat.mp ((NeatF.const 0).pair h.field.snd)

variable [AxK.Theory] [ArcTheory] [WidthTheory]

theorem NeatK.time {a} (h : NeatK P a) (hP : 0 < P) :
    NeatK P (dTime a) :=
  let ⟨_, _, _, g⟩ := quiet_exists hP h.field
  display_neat.mp (quiet_neat (Reel.ScreenF.time_knob g))

theorem NeatK.yaw {a} (h : NeatK P a) (hP : 0 < P) :
    NeatK P (fun t => angular (a t)) :=
  let ⟨_, _, _, g⟩ := quiet_exists hP h.field
  display_neat.mp (quiet_neat (Reel.ScreenF.angular_knob g))

theorem neat_gauge_knob {a α β} (h : NeatK P a) (hP : 0 < P)
    (ha : Loop P α) (hb : Loop P β) : NeatK P (gaugeKnob a α β) :=
  display_neat.mp ((((ha.unfoldTime.smul (h.time hP).field).add
    (hb.unfoldTime.smul (h.yaw hP).field)).add
      ((ha.deriv hP).unfoldTime.smul h.levels.field)).add
        ((hb.deriv hP).unfoldTime.smul (.const (0, 0, 1))))

theorem pair_loop {a b} (ha : NeatK P a) (hb : NeatK P b) (hP : 0 < P) :
    Loop P (fun t => pair (a t) (b t)) := by
  apply Loop.of_field
  have h := (ha.field.fst.mul hb.field.fst).mean_face hP
  simp only [Shelf.display_face] at h
  exact (h.add (ha.field.snd.fst.mul hb.field.snd.fst)).add (ha.field.snd.snd.mul hb.field.snd.snd)

theorem flux_loop {g f : Inn} (hg : NeatF P g) (hf : NeatF P f)
    {X} (hX : NeatF P X) (hP : 0 < P) :
    Loop P (flux g f X) := by
  have h : NeatF P conormal := by
    simpa only [zero_sub] using! ((NeatF.const 0).sub NeatF.radial)
  exact Loop.of_field ((NeatF.const 18).mul ((h.dot (hf.mulVec (hg.mulVec hX))).mean_face hP))

end

/-! ## The divergence theorem

Application to gauge work doesn't need a general divergence theorem.
We simply combine annular Stokes with 1D time integration.
-/

namespace Slab

def spoke (t r : K) (n : KS2) := ktx t (r • n.val)

theorem spoke_rad (t) {r} (hr : 0 ≤ r) (n) : srad (spoke t r n) = r :=
  spoke_srad t hr n

theorem spoke_dr (t) {r} (hr : 0 < r) (n) : dr (spoke t r n) = ktx 0 n.val := by
  rw [dr, spoke_rad _ hr.le, spoke, ksp_ktx, inv_smul_smul₀ hr.ne']

def ringAvg (f : KV 4 → K) (t r : K) := ∫ᶻ n, f (spoke t r n) ∂kArea2

def timeDiv (V : KV 4 → KV 4) := kDderiv 0 (fun x => V x 0)

def sideDiv (V : KV 4 → KV 4) (x) :=
  ∑ i : Fin 3, kDderiv i.succ (fun x => V x i.succ) x

def divAll (V : KV 4 → KV 4) (x) :=
  ∑ i, kDderiv i (fun x => V x i) x

theorem split (V) (x) : divAll V x = timeDiv V x + sideDiv V x :=
  Fin.sum_univ_succ _

variable {V : KV 4 → KV 4} {D : Set (KV 4)} {f : KV 4 → K}

theorem time_smooth [KCartDiff] (h : SmoothZ V D) : SmoothZ (timeDiv V) D :=
  (h.apply 0).difZ_self (.const _)

theorem side_smooth [KCartDiff] (h : SmoothZ V D) : SmoothZ (sideDiv V) D :=
  .sum fun _ _ => (h.apply _).difZ_self (.const _)

variable {X X' : Type} [Reps X X'] {S : Set X} {τ ρ : X → K}

theorem lifts_spoke (h : LiftsOn f D)
    (ht : LiftsOn τ S) (hr : LiftsOn ρ S) {n} (hn : LiftsOn n S)
    (g : ∀ x ∈ S, spoke (τ x) (ρ x) (n x) ∈ D) :
    LiftsOn (fun x => f (spoke (τ x) (ρ x) (n x))) S :=
  h.comp (lifts_tx ht (hr.smul hn.ksph_val)) fun x => g x

theorem lifts_ring [KAreaRender] [GenericTheory] (h : LiftsOn f D)
    (ht : LiftsOn τ S) (hr : LiftsOn ρ S)
    (g : ∀ x ∈ S, ∀ n, spoke (τ x) (ρ x) n ∈ D) :
    LiftsOn (fun x => ringAvg f (τ x) (ρ x)) S :=
  .integralZ_finite (lifts_spoke h (ht.comp (.fst .id) fun _ z => z.1)
    (hr.comp (.fst .id) fun _ z => z.1) (.snd .id) fun _ z => g _ z.1 _)

variable [ArcTheory]

theorem d_time (h : SmoothZ V D) {t r n} (hx : spoke t r n ∈ D) :
    HasDifZ (fun t => V (spoke t r n) 0) t 1 (timeDiv V (spoke t r n)) := by
  obtain ⟨_, g⟩ := h.apply 0
  have h' : HolAt (fun x => V x 0) _ := ⟨_, g.hol _ hx⟩
  have hs : HolAt (fun t => spoke t r n) t :=
    ⟨0, fun _ ha _ => ha.ktx (.const _)⟩
  have d := (h'.comp (f := fun t => spoke t r n) hs).hasDifZ 1
  have hs' (a : K) : spoke (t+a • (1 : K)) r n = spoke t r n + a • Pi.single 0 1 := by
    funext i
    cases i using Fin.cases <;> simp [spoke]
  rw [←difZ_line] at d
  simp only [hs'] at d
  rw [timeDiv, kDderiv, ←difZ_line]
  exact d

def side (V : KV 4 → KV 4) (t : K) (x : KV 3) := ksp (V (ktx t x))

omit [ArcTheory] in
theorem smooth_side (h : SmoothZ V D) (t) :
    SmoothZ (side V t) ((ktx t) ⁻¹' D) := by
  obtain ⟨_, g⟩ := h
  have gx := g.comp (f := ktx t) (s := ((ktx t) ⁻¹' D)) {
    lifts := lifts_tx (.const t) .id
    hol := fun _ _ _ ha _ => (Arc.const t).ktx ha
  } (fun _ z => z) (by
    intro x _ y hy
    change High _ (_ - _)
    rw [←ktx_sub, sub_self]
    exact High.ktx .zero hy)
  exact .pi fun i => gx.smoothZ.apply i.succ

theorem d_side (h : SmoothZ V D) {t x} (hx : ktx t x ∈ D) :
    (∑ i, difZ (side V t) x (Pi.single i 1) i) = sideDiv V (ktx t x) := by
  obtain ⟨_, g⟩ := smooth_side h t
  have hs : HolAt (side V t) x := ⟨_, g.hol x hx⟩
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [←hs.difZ_apply, kDderiv, ←difZ_line, ←difZ_line (x := ktx t x)]
  have hn (a : K) : ktx t x + a • Pi.single i.succ 1 =
      ktx t (x + a • Pi.single i 1) := by
    funext j
    cases j using Fin.cases <;> simp [Pi.single_apply]
  simp only [hn]
  rfl

variable [KAnnulus]

theorem side_stokes (h : SmoothZ V D)
    {a b : K} (ha : 0 < a) (hb : a ≤ b) (g : srad ⁻¹' Icc a b ⊆ D) (t) :
    (∫ᶻ r in a..b, r ^ 2 * ringAvg (sideDiv V) t r) =
      b ^ 2 * ringAvg (fun x => dr x ⬝ᵥ V x) t b -
      a ^ 2 * ringAvg (fun x => dr x ⬝ᵥ V x) t a := by
  refine Eq.trans ?_ ((kAnnulus_div (n := 2)
    ((smooth_side h t).mono ?_) ha.le hb).trans ?_)
  · refine integralZ_congr fun r hr => congrArg (r^2 * ·) (integralZ_congr fun n _ =>
      (d_side h (g ?_)).symm)
    rw [boxZ_set_k, uIcc_of_le hb] at hr
    change srad (spoke t r n) ∈ Icc a b
    rwa [spoke_rad t (ha.le.trans hr.1)]
  · intro x hx
    apply g
    rw [mem_preimage, srad_tx]
    exact hx
  · have hq (r) (hr : 0 < r) (n : KS2) :
        dr (spoke t r n) ⬝ᵥ V (spoke t r n) = ∑ i, n.val i * side V t (r • n.val) i := by
      rw [spoke_dr t hr, dotProduct, Fin.sum_univ_succ, ktx_zero, zero_mul, zero_add]
      rfl
    simp only [smul_eq_mul, ringAvg, hq a ha, hq b (ha.trans_le hb)]

variable [GenericTheory] [IntegrationTheory] [KAreaRender] [KCartDiff]

omit [KAnnulus] in
theorem ring_time (h : SmoothZ V D) (r P)
    (g : ∀ t n, spoke t r n ∈ D)
    (hp : ∀ n, V (spoke P r n) 0 = V (spoke 0 r n) 0) :
    (∫ᶻ t in 0..P, ringAvg (timeDiv V) t r) = 0 := by
  have hd := (time_smooth h).liftsOn
  unfold ringAvg
  rw [integralZ_swap_finite]
  · refine Eq.trans (integralZ_congr fun n _ => integralZ_eq_sub
      (lifts_spoke (h.liftsOn.apply 0) .id (.const r) (.const n) fun _ _ => g ..)
      (lifts_spoke hd .id (.const r) (.const n) fun _ _ => g ..)
      fun _ _ => d_time h (g ..)) ?_
    simp only [hp, sub_self, integralZ_zero]
  · exact lifts_spoke hd (.fst .id) (.const r) (.snd .id) fun _ _ => g ..

omit [KAnnulus] [GenericTheory] [IntegrationTheory] [KAreaRender] [KCartDiff] [ArcTheory] in
theorem box_spoke (t) {r} (hr : r ∈ (boxZ (3 : K) 4).set) (n) :
    spoke t r n ∈ cabin := by
  rw [boxZ_set_k, uIcc_of_le (by norm_num)] at hr
  exact spoke_mem t hr n

omit [KAnnulus] [IntegrationTheory] [KCartDiff] [ArcTheory] in
theorem lifts_weight (h : LiftsOn f cabin)
    (ht : LiftsOn τ S) (hr : LiftsOn ρ S) (hm : MapsTo ρ S (boxZ 3 4).set) :
    LiftsOn (fun x => ρ x ^ 2 * ringAvg f (τ x) (ρ x)) S :=
  (hr.pow _).mul (lifts_ring h ht hr fun _ hx => box_spoke _ (hm hx))

omit [KAnnulus] [KCartDiff] [ArcTheory] in
theorem lifts_ann (h : LiftsOn f cabin) : Lifts (fun t => ann t f) :=
  .integralZ_finite (lifts_weight h (.fst .id) (.snd .id) fun _ hx => hx.2)

omit [KAnnulus] in
theorem time_slab (h : NeatF P V) : slab P (timeDiv V) = 0 := by
  change (∫ᶻ t in 0..P, ∫ᶻ r in 3..4, r ^ 2 * ringAvg (timeDiv V) t r) = 0
  rw [integralZ_swap_finite]
  · refine Eq.trans (integralZ_congr fun r hr => ?_) (integralZ_zero _)
    rw [integralZ_const_mul, ring_time h.smooth, mul_zero]
    · exact fun t => box_spoke t hr
    · intro n
      have hm := Plain.per_iff.mp h.per _ (tx_cabin.mp (box_spoke 0 hr n)) 0 1 .one
      rw [mul_one, zero_add] at hm
      exact congrFun hm 0
  · exact lifts_weight (time_smooth h.smooth).liftsOn (.fst .id) (.snd .id) fun _ hx => hx.2

theorem divergence (h : NeatF P V) :
    slab P (divAll V) = ∫ᶻ t in 0..P,
      4 ^ 2 * ringAvg (fun x => dr x ⬝ᵥ V x) t 4 -
      3 ^ 2 * ringAvg (fun x => dr x ⬝ᵥ V x) t 3 := by
  rw [funext (split V), slab_add, time_slab h, zero_add]
  exact integralZ_congr fun t _ => side_stokes h.smooth (by norm_num) (by norm_num)
    (Subset.refl _) t

end Slab

/-! ## At one face

Skin Stokes: tangent field. We can get this from shell Stokes
without calculating a tangential frame. We extend tangency
across a shell and vary its radius.
-/

namespace Slab

open Filter

theorem recover (x) : spoke (x 0) (srad x) (pointer x) = x := by
  rw [spoke, srad_eq, pointer, KSph.krad_smul_toSph, ktx_ksp]

variable [KGeom] {w : ℝ} {r : K} {V : KV 4 → KV 4}

theorem spoke_close (hr : r ∈ disc w 3) (t n) :
    spoke t r n ∈ kBall w (face t n) := by
  change High _ (_ - _)
  rw [spoke, face, ← ktx_sub, sub_self, ← sub_smul]
  apply High.ktx .zero
  simpa only [add_zero] using High.smul_price hr (exactPrice_ksph_val n).price

omit [KGeom] in
theorem spoke_pos (hw : 0 ≤ w) (hr : r ∈ disc w 3) : 0 < r :=
  floor_pos hw ⟨3, three_mem, hr⟩

variable [ArcTheory]

theorem extendTangent (hw : 0 ≤ w)
    (h : RegularZ w V {x | srad x = 3}) (t n)
    (hv : ∀ᶠ x in nhdsZ (face t n), dr x ⬝ᵥ V x = 0)
    (hr : r ∈ disc w 3) :
    dr (spoke t r n) ⬝ᵥ V (spoke t r n) = 0 := by
  rw [spoke_dr t (spoke_pos hw hr)]
  have hh : Hol (fun s => ktx 0 n.val ⬝ᵥ V (spoke t s n)) (disc w 3) := by
    intro a ha hm
    have hV : Arc (fun z => V (spoke t (a z) n)) :=
      h.hol _ (srad_face t n) ((Arc.const t).ktx (ha.smul (.const n.val)))
        fun _ hz => spoke_close (hm hz) _ _
    exact .sum fun i _ => (Arc.const _).mul (hV.apply i)
  refine hh.eqOn_disc_of_eventuallyEq (.const 0) ?_ hr
  have hc : HolAt (fun s => spoke t s n) 3 :=
    ⟨0, fun _ ha _ => (Arc.const t).ktx (ha.smul (.const n.val))⟩
  filter_upwards [hc.contAtZ.tendsto.eventually hv, disc_mem_nhdsZ w] with s hs hsw
  rwa [←spoke_dr t (spoke_pos hw hsw)]

omit [ArcTheory] [KGeom] in
theorem disc_vanish [IntegrationTheory] {f : K → K} {x}
    (hf : LiftsOn f (disc w x))
    (h : ∀ a ∈ disc w x, ∀ b ∈ disc w x, Icc a b ⊆ disc w x → a ≤ b →
      (∫ᶻ r in a..b, f r) = 0) :
    f x = 0 := by
  have hd := hasDifZ_primitive (a := x) (b := x) hf (by
    simp only [uIcc_self, singleton_subset_iff]
    exact mem_disc_self)
    (mem_nhdsZ.mp (disc_mem_nhdsZ w))
  rw [←(hd.congr (g := fun _ => 0) _).difZ, difZ_const]
  filter_upwards [disc_mem_nhdsZ w] with y hy
  have hs : uIcc x y ⊆ disc w x := fun _ g =>
    High.of_abs_le hy (abs_sub_left_of_mem_uIcc g)
  rcases le_total x y with g|g
  · rw [uIcc_of_le g] at hs
    exact h x mem_disc_self y hy hs g
  · rw [uIcc_comm] at hs
    rw [boxZ_symm_k (hf.mono hs)]
    rw [uIcc_of_le g] at hs
    rw [h y hy x mem_disc_self hs g, neg_zero]

variable [KCartDiff] [GenericTheory] [IntegrationTheory] [KAreaRender] [KAnnulus]

theorem sideTangent (hw : 0 ≤ w)
    (h : RegularZ w V {x | srad x = 3}) (t)
    (hv : ∀ n, ∀ᶠ x in nhdsZ (face t n), dr x ⬝ᵥ V x = 0) :
    ringAvg (sideDiv V) t 3 = 0 := by
  have hs : SmoothZ V (srad ⁻¹' disc w 3) := by
    apply h.thick.smoothZ.mono
    intro x hx
    rw [←recover x]
    exact ⟨_, srad_face .., spoke_close hx _ _⟩
  have hl : LiftsOn (fun r => r ^ 2 * ringAvg (sideDiv V) t r) (disc w 3) := by
    refine (.pow .id 2 : LiftsOn _ _).mul
      (lifts_ring (side_smooth hs).liftsOn (.const t) .id fun r hr n => ?_)
    rwa [mem_preimage, spoke_rad _ (spoke_pos hw hr).le]
  have hz (r) (hr : r ∈ disc w 3) : ringAvg (fun x => dr x ⬝ᵥ V x) t r = 0 :=
    (integralZ_congr fun n _ => extendTangent hw h t n (hv n) hr).trans (integralZ_zero _)
  refine (mul_eq_zero.mp (disc_vanish (f := fun r => r ^ 2 * ringAvg (sideDiv V) t r)
    (x := 3) hl ?_)).resolve_left (by norm_num)
  intro a ha b hb hi g
  rw [side_stokes hs (spoke_pos hw ha) g (preimage_mono hi), hz b hb, hz a ha]
  simp only [mul_zero, sub_self]

end Slab

/-- Surface Stokes in the form used with the skin's tangential currents.

`Slab.divAll` is plain coordinate divergence, i.e., `Skin.divergence`
over K.
-/
theorem skin_IBP [KmanTheory] [KBridgeTheory] [ArcTheory] [GenericTheory] [IntegrationTheory]
    {V : KV 4 → KV 4}
    (h : SmoothZ V {x | srad x = 3})
    (ht : ∀ t n, ∀ᶠ x in nhdsZ (face t n), conormal x ⬝ᵥ V x = 0)
    (hp : ∀ n, V (face P n) 0 = V (face 0 n) 0) :
    (∫ᶻ t in 0..P, ∫ᶻ n, divAll V (face t n) ∂kArea2) = 0 := by
  refine Eq.trans ?_ (ring_time h 3 P (fun t n => srad_face t n) hp)
  obtain ⟨w, g⟩ := h
  refine integralZ_congr fun t _ => ?_
  have hs := sideTangent (le_max_left 0 w) (g.weaken (le_max_right ..)) t
    (by simpa only [conormal, neg_dotProduct, neg_eq_zero] using ht t)
  simp only [split, integralZ_add]
  exact (congrArg (_ + ·) hs).trans (add_zero _)

/-! ## Detection -/

namespace Slab

structure Detect (a : K) (p : Prop) : Prop where
  nonneg : 0 ≤ a
  detect : a = 0 → p

namespace Detect

theorem square (a : K) : Detect (a * a) (a = 0) :=
  ⟨mul_self_nonneg _, mul_self_eq_zero.mp⟩

theorem scale {a b : K} {p} (h : Detect a p) (hb : 0 < b) : Detect (b * a) p :=
  ⟨mul_nonneg hb.le h.nonneg, fun g => h.detect ((mul_eq_zero.mp g).resolve_left hb.ne')⟩

theorem integral {X : Type} {μ : MeasureZ X} {f : X → K} {p : X → Prop}
    (hp : (∀ x ∈ μ.set, 0 ≤ f x) → ∀ x ∈ μ.set, 0 < f x → 0 < integralZ μ f)
    (h : ∀ x ∈ μ.set, Detect (f x) (p x)) :
    Detect (integralZ μ f) (∀ x ∈ μ.set, p x) := by
  by_cases g : ∀ x ∈ μ.set, f x = 0
  · rw [integralZ_congr g, integralZ_zero]
    exact ⟨le_rfl, fun _ x hx => (h x hx).detect (g x hx)⟩
  · push Not at g
    obtain ⟨x, hx, g⟩ := g
    have hz := hp (fun y hy => (h y hy).nonneg) x hx ((h x hx).nonneg.lt_of_ne g.symm)
    exact ⟨hz.le, fun e => (hz.ne' e).elim⟩

theorem box [IntegrationTheory] {a b : K} {f} {p : K → Prop} (hab : a < b)
    (hf : LiftsOn f (boxZ a b).set)
    (h : ∀ x ∈ Icc a b, Detect (f x) (p x)) :
    Detect (integralZ (boxZ a b) f) (∀ x ∈ Icc a b, p x) := by
  rw [← uIcc_of_le hab.le, ← boxZ_set_k] at h ⊢
  exact integral (fun g _ => boxZ_pos hf (by rw [Cart.content_k]; exact sub_pos.mpr hab) g) h

theorem sphere [KAreaDetect] {f} {p : KS2 → Prop}
    (hf : Lifts f)
    (h : ∀ n, Detect (f n) (p n)) :
    Detect (integralZ kArea2 f) (∀ n, p n) := by
  simpa only [kArea_set, mem_univ, true_implies] using
    (integral (μ := kArea2) (fun g _ _ => kArea_pos hf fun _ => g _ trivial) fun n _ => h n)

end Detect

variable [IntegrationTheory]

theorem period_detect {f : K → K} (hP : 0 < P) (h : Loop P f)
    (g : (∫ᶻ t in 0..P, f t * f t) = 0) (t) : f t = 0 := by
  obtain ⟨t, ht, j, hj, rfl⟩ := Shelf.wind hP t
  rw [h.per _ j hj]
  exact (Detect.box hP ((h.lifts.mul h.lifts).mono (subset_univ _))
    (fun t _ => .square (f t))).detect g t ht

theorem endpoints {a b : K} {f : K → K} (hab : a < b) (h : LiftsOn f (Icc a b))
    (g : ∀ x ∈ Ioo a b, f x = 0) :
    ∀ x ∈ Icc a b, f x = 0 := by
  intro x hx
  obtain ⟨c, hc⟩ := nonempty_Ioo.mpr hab
  rw [←g c hc]
  by_contra ne
  obtain ⟨y, hy⟩ := nonempty_uIoo.mpr ne
  obtain ⟨z, hz, rfl⟩ := intermediate_valueZ
    (h.mono (uIcc_subset_Icc hx (Ioo_subset_Icc_self hc))) (Ioo_subset_Icc_self hy)
  have zx : z ≠ x := by rintro rfl; exact left_notMem_uIoo hy
  have zc : f z ≠ f c := fun e => right_notMem_uIoo (e ▸ hy)
  have zc' : z ≠ c := ne_of_apply_ne _ zc
  have hz' : z ∈ uIoo x c :=
    ⟨hz.1.lt_of_ne ((min_choice x c).elim (·.symm ▸ zx.symm) (·.symm ▸ zc'.symm)),
     hz.2.lt_of_ne ((max_choice x c).elim (·.symm ▸ zx) (·.symm ▸ zc'))⟩
  rw [g c hc] at zc
  exact zc (g z (uIoo_subset_Ioo hx (Ioo_subset_Icc_self hc) hz'))

variable [GenericTheory] [KAreaRender] [KAreaDetect]

theorem slab_detect {f : KV 4 → K} (hP : 0 < P) (h : NeatF P f)
    (g : slab P (fun x => f x * f x) = 0) :
    ∀ x ∈ cabin, f x = 0 := by
  have hd : Detect (slab P (fun x => f x * f x))
      (∀ t ∈ Icc 0 P, ∀ r ∈ Icc (3 : K) 4, ∀ n, f (spoke t r n) = 0) := by
    have hh := (h.mul h).smooth.liftsOn
    refine .box hP ((lifts_ann hh).mono (subset_univ _)) fun t _ =>
      .box (by norm_num) (lifts_weight hh (.const t) .id (mapsTo_id _)) fun r hr =>
        .scale (.sphere ?_ fun n => .square _) ?_
    · exact lifts_spoke hh (.const t) (.const r) .id fun _ _ => spoke_mem t hr _
    · exact pow_pos (lt_of_lt_of_le (by norm_num) hr.1) _
  intro x hx
  obtain ⟨t, ht, j, hj, e⟩ := Shelf.wind hP (x 0)
  rw [←recover x, e]
  have hr : srad x ∈ Icc 3 4 := hx
  exact (Plain.per_iff.mp h.per _ (tx_cabin.mp (spoke_mem t hr _)) _ j hj).trans
    (hd.detect g t ht _ hr _)

end Slab

namespace Slab

def taper (x : KV 4) := (srad x - 3) * (4 - srad x)

theorem neat_taper [WidthTheory] : NeatF P taper :=
  .mul (.sub .radius (.const 3)) (.sub (.const 4) .radius)

theorem untaper [IntegrationTheory] {f : KV 4 → K} (h : LiftsOn f cabin)
    (g : ∀ x ∈ cabin, taper x * f x = 0) :
    ∀ x ∈ cabin, f x = 0 := by
  have hz (t n) : ∀ r ∈ Icc (3 : K) 4, f (spoke t r n) = 0 := by
    refine endpoints (by norm_num)
      (lifts_spoke h (.const t) .id (.const n) fun _ hr => spoke_mem t hr n) ?_
    intro r hr
    apply (mul_eq_zero.mp (g (spoke t r n) (spoke_mem t (Ioo_subset_Icc_self hr) n))).resolve_left
    rw [taper, spoke_rad _ ((by norm_num : (0:K) ≤ 3).trans hr.1.le)]
    exact (mul_pos (sub_pos.mpr hr.1) (sub_pos.mpr hr.2)).ne'
  intro x hx
  rw [←recover x]
  exact hz _ _ _ hx

end Slab

end

section

open ZoomCalc AxK StageFloor Kiosk Set Slab Ext
open scoped Matrix

variable [Zoom] {P : K}

/-! ## Arc variations

`Shoots f a` combines path analyticity and a value for its derivative at zero.
-/

structure Shoots {A : Type} [Arcs A] [Sub A] [SMul K A] [Prices A]
    (f : K → A) (a : A) : Prop where
  arc : Arc f
  dif : HasDifZ f 0 1 a

namespace Shoots

section
variable {A B : Type}
  [Arcs A] [Sub A] [SMul K A] [Prices A]
  [Arcs B] [Sub B] [SMul K B] [Prices B]

theorem pair {f : K → A} {g : K → B} {a b}
    (h : Shoots f a) (k : Shoots g b) :
    Shoots (fun z => (f z, g z)) (a, b) :=
  ⟨h.arc.pair k.arc, h.dif.pair k.dif⟩

theorem fst {f : K → A × B} {a} (h : Shoots f a) :
    Shoots (fun z => (f z).1) a.1 :=
  ⟨h.arc.fst, h.dif.fst⟩

theorem snd {f : K → A × B} {a} (h : Shoots f a) :
    Shoots (fun z => (f z).2) a.2 :=
  ⟨h.arc.snd, h.dif.snd⟩

theorem apply {ι : Type} {f : K → ι → A} {a} (h : Shoots f a) (i) :
    Shoots (fun z => f z i) (a i) :=
  ⟨h.arc.apply i, h.dif.apply i⟩

theorem pi {ι : Type} [Finite ι] {f : K → ι → A} {a : ι → A}
    (h : ∀ i, Shoots (fun z => f z i) (a i)) : Shoots f a :=
  ⟨fun i => (h i).arc, hasDifZ_pi_iff.mpr fun i => (h i).dif⟩

theorem entry {m n : Type} {f : K → Matrix m n A} {a} (h : Shoots f a) (i j) :
    Shoots (fun z => f z i j) (a i j) :=
  ((h : Shoots (A := m → n → A) f a).apply i).apply j

theorem matrix {m n : Type} [Finite m] [Finite n] {f : K → Matrix m n A} {a : Matrix m n A}
    (h : ∀ i j, Shoots (fun z => f z i j) (a i j)) : Shoots f a :=
  pi (ι := m) fun i => pi fun j => h i j

theorem congr {f g : K → A} {a} (h : Shoots f a) (e : EqOn f g delta) : Shoots g a :=
  ⟨h.arc.congr e,
   h.dif.congr (Filter.eventuallyEq_of_mem (disc_mem_nhdsZ 0) (by rwa [←delta_eq_disc]))⟩

end

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {f g : K → A} {a b : A}

theorem val (h : Shoots f a) : difZ f 0 1 = a := h.dif.difZ

theorem of_arc [ArcTheory] (h : Arc f) : Shoots f (difZ f 0 1) :=
  ⟨h, h.hasDifZ zero_mem_delta 1⟩

theorem const (a : A) : Shoots (fun _ => a) 0 :=
  ⟨.const a, .const a⟩

theorem id : Shoots (fun z => z) (1 : K) := ⟨.id, .id⟩

theorem add (h : Shoots f a) (k : Shoots g b) :
    Shoots (fun z => f z + g z) (a+b) :=
  ⟨h.arc.add k.arc, h.dif.add k.dif⟩

theorem sub (h : Shoots f a) (k : Shoots g b) :
    Shoots (fun z => f z - g z) (a-b) :=
  ⟨h.arc.sub k.arc, h.dif.sub k.dif⟩

theorem smul {f : K → K} {a} (h : Shoots f a) (k : Shoots g b) :
    Shoots (fun z => f z • g z) (a • g 0 + f 0 • b) :=
  ⟨h.arc.smul k.arc, h.dif.smul k.dif⟩

theorem mul {f g : K → K} {a b} (h : Shoots f a) (k : Shoots g b) :
    Shoots (fun z => f z * g z) (a * g 0 + f 0 * b) :=
  h.smul k

theorem sum {ι : Type} [Fintype ι] {f : K → ι → A} {a : ι → A}
    (h : ∀ i, Shoots (fun z => f z i) (a i)) :
    Shoots (fun z => ∑ i, f z i) (∑ i, a i) :=
  ⟨.sum fun i _ => (h i).arc, .sum fun i _ => (h i).dif⟩

theorem integral {A' X X' : Type} [Reps A A'] [AddCommGroup A'] [Module ℝ A'] [RepsCart A A']
    [IntegrationTheory] [Reps X X'] {μ : MeasureZ X} [μ.Finite]
    {f : K → X → A} {a : X → A}
    (h : ∀ x ∈ μ.set, Shoots (fun z => f z x) (a x))
    (hl : ∀ z ∈ delta, LiftsOn (f z) μ.set) :
    Shoots (fun z => integralZ μ (f z)) (integralZ μ a) where
  arc := arc_integralZ_finite (fun x hx => (h x hx).arc) hl
  dif := by
    rw [←integralZ_congr fun x hx => (h x hx).val]
    exact hasDifZ_integralZ_arc 1 (fun x hx => (h x hx).arc)
      (fun z hz => (hl z hz).integrableZ) zero_mem_delta

end Shoots

section
variable [ArcTheory]

theorem PathF.shoots {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {f : K → KV 4 → A} (h : PathF f) {x} (hx : x ∈ cabin) :
    Shoots (fun z => f z x) (varF f x) :=
  .of_arc (h x hx)

theorem PathK.shoots {a} (h : PathK a) (p) :
    Shoots (fun z => readK (a z) p) (readK (varK a) p) :=
  (Shoots.of_arc (h p).fst).pair
    ((Shoots.of_arc (h p).snd.fst).pair (Shoots.of_arc (h p).snd.snd))

end

structure Runs (f : K → Pair) (a : Pair) : Prop where
  bulk {x} : x ∈ cabin → Shoots (fun z => (f z).1 x) (a.1 x)
  screen (p) : Shoots (fun z => readK (f z).2 p) (readK a.2 p)

variable {f g : K → Pair} {a b : Pair}

theorem PathPair.runs [ArcTheory] (h : PathPair f) : Runs f (vary f) :=
  ⟨h.bulk.shoots, h.screen.shoots⟩

namespace Runs

theorem path (h : Runs f a) : PathPair f :=
  ⟨fun _ hx => (h.bulk hx).arc, fun p => (h.screen p).arc⟩

theorem unique (h : Runs f a) (k : Runs f b) : Same a b :=
  ⟨fun _ hx => (h.bulk hx).val.symm.trans (k.bulk hx).val,
    funext fun t => Shelf.knob_ext fun n =>
      (h.screen (t, n)).val.symm.trans (k.screen (t, n)).val⟩

theorem varies [ArcTheory] (h : Runs f a) : Same (vary f) a :=
  h.path.runs.unique h

theorem congr (h : Runs f a) (e : ∀ z ∈ delta, Same (f z) (g z)) : Runs g a :=
  ⟨fun hx => (h.bulk hx).congr fun _ hz => (e _ hz).1 hx,
   fun p => (h.screen p).congr fun _ hz => congrArg (fun c => readK c p) (e _ hz).2⟩

theorem change (h : Runs f a) (e : Same a b) : Runs f b where
  bulk hx := e.1 hx ▸ h.bulk hx
  screen p := e.2 ▸ h.screen p

theorem const (a : Pair) : Runs (fun _ => a) 0 :=
  ⟨fun _ => .const _, fun _ => .const _⟩

theorem add (h : Runs f a) (k : Runs g b) : Runs (fun z => f z + g z) (a+b) :=
  ⟨fun hx => (h.bulk hx).add (k.bulk hx), fun p => (h.screen p).add (k.screen p)⟩

theorem sub (h : Runs f a) (k : Runs g b) : Runs (fun z => f z - g z) (a-b) :=
  ⟨fun hx => (h.bulk hx).sub (k.bulk hx), fun p => (h.screen p).sub (k.screen p)⟩

theorem smul (h : Runs f a) {q : K → K} {t} (k : Shoots q t) :
    Runs (fun z => q z • f z) (t • f 0 + q 0 • a) :=
  ⟨fun hx => k.smul (h.bulk hx), fun p => k.smul (h.screen p)⟩

end Runs

/-! ## Varying the work -/

theorem NeatF.eePair {f g : Inn} (h : NeatF P f) (k : NeatF P g) :
    NeatF P (fun x => EE.pair (f x) (g x)) :=
  .sum_all fun i => .sum_all fun j => (h.entry i j).mul (k.entry i j)

variable [IntegrationTheory] [GenericTheory] [KAreaRender]

theorem shoots_slab (P) {f : K → KV 4 → K} {a : KV 4 → K}
    (h : ∀ x ∈ cabin, Shoots (fun z => f z x) (a x))
    (hl : ∀ z ∈ delta, LiftsOn (f z) cabin) :
    Shoots (fun z => slab P (f z)) (slab P a) := by
  refine .integral (fun t _ => ?_) (fun z hz => (lifts_ann (hl z hz)).mono (subset_univ _))
  refine .integral (fun r hr => ?_)
    (fun z hz => lifts_weight (hl z hz) (.const t) .id (mapsTo_id _))
  have hs : Shoots (fun z => ringAvg (f z) t r) (ringAvg a t r) :=
    .integral (fun n _ => h _ (box_spoke t hr n))
      (fun z hz => lifts_spoke (hl z hz) (.const t) (.const r) .id fun n _ => box_spoke t hr n)
  simpa only [zero_mul, zero_add] using! (Shoots.const (r^2)).mul hs

omit [IntegrationTheory] in
theorem lifts_pair {f g : Dials}
    (h : Lifts (readK f)) (k : Lifts (readK g)) :
    Lifts (fun t => pair (f t) (g t)) := by
  have hf := h.snd.comp (.pair .id (.const (KSph.toSph 0))) (mapsTo_univ _ univ)
  have hg := k.snd.comp (.pair .id (.const (KSph.toSph 0))) (mapsTo_univ _ univ)
  exact .add (.add (.integralZ_finite ((h.fst.mul k.fst).mono (subset_univ _)))
    (hf.fst.mul hg.fst)) (hf.snd.mul hg.snd)

omit [GenericTheory] in
theorem shoots_pair {f g : K → Knob} {a b : Knob}
    (h : ∀ n, Shoots (fun z => Knob.point n (f z)) (Knob.point n a))
    (k : ∀ n, Shoots (fun z => Knob.point n (g z)) (Knob.point n b))
    (hf : ∀ z ∈ delta, Lifts (f z).1)
    (hg : ∀ z ∈ delta, Lifts (g z).1) :
    Shoots (fun z => pair (f z) (g z)) (pair a (g 0) + pair (f 0) b) := by
  have hf2 := (h (KSph.toSph 0)).snd
  have hg2 := (k (KSph.toSph 0)).snd
  unfold pair
  rw [add_add_add_comm, add_add_add_comm (∫ᶻ _, _ ∂_) _ (∫ᶻ _, _ ∂_), ←integralZ_add]
  exact .add (.add (.integral (fun n _ => (h n).fst.mul (k n).fst)
    (fun z hz => (hf z hz).mul (hg z hz))) (hf2.fst.mul hg2.fst)) (hf2.snd.mul hg2.snd)

theorem Runs.shoots_work (P) (h : Runs f a) (k : Runs g b)
    (hf : ∀ z ∈ delta, LiftsOn (f z).1 cabin ∧ Lifts (readK (f z).2))
    (hg : ∀ z ∈ delta, LiftsOn (g z).1 cabin ∧ Lifts (readK (g z).2)) :
    Shoots (fun z => work P (f z) (g z)) (work P a (g 0) + work P (f 0) b) := by
  unfold work
  rw [add_add_add_comm, ←slab_add, ←integralZ_add]
  refine .add (shoots_slab P ?_ ?_) (.integral ?_ ?_)
  · intro x hx
    simp only [EE.pair, ← Finset.sum_add_distrib]
    exact .sum fun i => .sum fun j => ((h.bulk hx).entry i j).mul ((k.bulk hx).entry i j)
  · intro z hz
    exact .sum fun i _ => .sum fun j _ => ((hf z hz).1.entry i j).mul ((hg z hz).1.entry i j)
  · intro t _
    exact shoots_pair (fun n => h.screen (t, n)) (fun n => k.screen (t, n))
      (fun z hz => (hf z hz).2.fst.comp (.pair (.const t) .id) (mapsTo_univ ..))
      (fun z hz => (hg z hz).2.fst.comp (.pair (.const t) .id) (mapsTo_univ ..))
  · exact fun z hz => (lifts_pair (hf z hz).2 (hg z hz).2).mono (subset_univ _)

end

/-! ## Weak identities -/

open AxK ZoomCalc StageFloor Slab Kiosk Ext Set Filter
open scoped Matrix

variable [Zoom] {P : K}

structure Probe (P : K) (X : KV 4 → KV 4) (α β : K → K) : Prop where
  field : NeatF P X
  alpha : Loop P α
  beta : Loop P β
  outer (x) : srad x = 4 → X x = 0
  trace : gaugeTrace X α β

def Faith (P : K) (c F : Pair) : Prop :=
  ∀ X α β, Probe P X α β → work P F (gauge c X α β) = 0

def Tests (P : K) (c F : Pair) (D : KV 4 → KV 4) : Prop :=
  ∀ X α β, Probe P X α β → work P F (gauge c X α β) = slab P (fun x => D x ⬝ᵥ X x)

structure Balances (c F : Pair) (D : KV 4 → KV 4) : Prop where
  div (x) : x ∈ cabin → (2 : K) • (c.1 x *ᵥ EE.Spot.divDen c.1 F.1 x) = -D x
  time (T) : timeCharge c F T = 0
  axis (T) : axisCharge c F T = 0

/-! ## Local regularity -/

variable {x : KV 4} {c F : Pair} {X D : KV 4 → KV 4} {g f : Inn} {α β : K → K}

theorem NeatF.holAt {A A' : Type} [Reps A A'] [Arcs A] {f : KV 4 → A}
    (h : NeatF P f) (hx : x ∈ cabin) : HolAt f x :=
  let ⟨_, r⟩ := h.smooth
  ⟨_, r.hol x hx⟩

theorem NeatF.niceV (h : NeatF P X) (hx : x ∈ cabin) :
    Cal.niceV X x :=
  fun i => (h.apply i).holAt hx

theorem NeatF.niceM (h : NeatF P g) (hx : x ∈ cabin) :
    Cal.niceM g x :=
  fun i j => (h.entry i j).holAt hx

section
variable [KShellTheory]

theorem cabin_spread {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {f g : KV 4 → A} (hx : x ∈ cabin) (h : HolAt f x) (k : HolAt g x)
    (e : EqOn f g cabin) : f =ᶠ[nhdsZ x] g := by
  obtain ⟨r, h⟩ := h
  obtain ⟨s, k⟩ := k
  apply eventuallyEq_of_mem (disc_mem_nhdsZ (max 0 (max r s)))
  exact (((Sole.cabin_rule (le_max_left ..)).through x hx).unique
    (h.mono (disc_anti (le_max_of_le_right (le_max_left ..))))
    (k.mono (disc_anti (le_max_of_le_right (le_max_right ..))))
    (fun _ hu => e hu.2))

theorem NeatF.symmAt (h : NeatF P g) (hs : SymF g) (hx : x ∈ cabin) :
    EE.Spot.IsSymmAt g x where
  nice := h.niceM hx
  eventually_isSymm :=
    have ht : NeatF P (fun x => (g x)ᵀ) := .matrix fun i j => h.entry j i
    cabin_spread hx (ht.holAt hx) (h.holAt hx) (fun _ h => hs _ h)

theorem NeatF.metricAt (h : NeatF P g) (hs : SymF g) (hx : x ∈ cabin)
    (hd : (g x).det ≠ 0) : EE.Spot.IsMetricAt g x :=
  ⟨h.niceM hx, (h.symmAt hs hx).eventually_isSymm, hd⟩

end

section
variable [KmanTheory] [WidthTheory] [AxK.Theory] [ArcTheory]

theorem NeatF.lie (h : NeatF P g) (hX : NeatF P X) (hP : 0 < P) :
    NeatF P (EE.Spot.lieCov X g) :=
  .matrix fun i j => .sum_all fun a =>
    .add (.add ((hX.apply a).mul ((h.entry i j).deriv hP a))
           (((hX.apply a).deriv hP i).mul (h.entry a j)))
         (((hX.apply a).deriv hP j).mul (h.entry i a))

theorem NeatF.divAll (h : NeatF P X) (hP : 0 < P) :
    NeatF P (Slab.divAll X) :=
  .sum_all fun i => (h.apply i).deriv hP i

end

/-! ## Integrating the Lie variation of the metric -/

namespace Weak

def lowerDiv (g f : Inn) (x) := (2 : K) • (g x *ᵥ EE.Spot.divDen g f x)

structure Bulk (P : K) (g f : Inn) : Prop where
  neat_g : NeatF P g
  neat_f : NeatF P f
  sym_g : SymF g
  sym_f : SymF f
  det_g : ∀ x ∈ cabin, (g x).det ≠ 0

variable [Cal.ZoomTheory] [EE.Theory] [KShellTheory]

theorem local_ibp (h : Bulk P g f) (hX : NeatF P X) (hx : x ∈ cabin) :
    EE.pair (f x) (EE.Spot.lieCov X g x) + lowerDiv g f x ⬝ᵥ X x =
      2 * divAll (fun x => f x *ᵥ g x *ᵥ X x) x := by
  rw [(h.neat_g.metricAt h.sym_g hx (h.det_g x hx)).pair_lieCov
      (h.neat_f.symmAt h.sym_f hx) (hX.niceV hx),
      Matrix.dotProduct_mulVec, lowerDiv, smul_dotProduct,
      ←Matrix.vecMul_transpose (g x) (EE.Spot.divDen g f x), (h.sym_g x hx).eq,
      smul_eq_mul, mul_sub, sub_add_cancel]
  rfl

/-- We can read the components of the divergence into neat fields
without needing estimates for any inverse metric. -/
theorem neat_div [ArcTheory] [AxK.Theory] [KmanTheory] [WidthTheory]
    (hP : 0 < P) (h : Bulk P g f) (i) :
    ∃ l : KV 4 → K, NeatF P l ∧ ∀ x ∈ cabin, lowerDiv g f x i = l x := by
  have hx : NeatF P (fun _ => (Pi.single i 1 : KV 4)) := .const _
  refine ⟨_, ((NeatF.const 2).mul ((h.neat_f.mulVec (h.neat_g.mulVec hx)).divAll hP)).sub
    (h.neat_f.eePair (h.neat_g.lie hx hP)), fun x hm => ?_⟩
  rw [←local_ibp h hx hm, add_sub_cancel_left, dotProduct_single, mul_one]

variable [KmanTheory] [KBridgeTheory] [GenericTheory] [IntegrationTheory] [ArcTheory]

theorem flux_ibp (h : Bulk P g f) (hX : NeatF P X)
    (ho : ∀ x, srad x = 4 → X x = 0) :
    slab P (fun x => EE.pair (f x) (EE.Spot.lieCov X g x)) +
      slab P (fun x => lowerDiv g f x ⬝ᵥ X x) =
    ∫ᶻ t in 0..P, flux g f X t := by
  rw [←slab_add, slab_congr P (fun _ hx => local_ibp h hX hx),
      slab_mul, divergence (h.neat_f.mulVec (h.neat_g.mulVec hX)),
      ←integralZ_const_mul]
  refine integralZ_congr fun t _ => ?_
  have hz : ringAvg (fun x => dr x ⬝ᵥ f x *ᵥ g x *ᵥ X x) t 4 = 0 := by
    refine Eq.trans (integralZ_congr (fun n _ => ?_)) (integralZ_zero _)
    beta_reduce
    rw [ho _ (spoke_rad _ (by norm_num) _), Matrix.mulVec_zero, Matrix.mulVec_zero,
      dotProduct_zero]
  rw [hz, mul_zero, zero_sub, mul_neg, ←mul_assoc, show (2 : K)*3^2 = 18 by norm_num]
  simp only [ringAvg, flux, conormal, neg_dotProduct, integralZ_neg, mul_neg]
  rfl

end Weak

open Weak

theorem slab_zero (P) : slab P (fun _ => 0) = 0 := by
  simp [slab, ann]

theorem flux_work [Cal.ZoomTheory] [EE.Theory] [KShellTheory]
    [KmanTheory] [KBridgeTheory] [GenericTheory] [IntegrationTheory] [ArcTheory]
    (hg : NeatF P g) (hf : NeatF P f) (hsg : SymF g) (hsf : SymF f)
    (hd : ∀ x ∈ cabin, (g x).det ≠ 0)
    (hv : ∀ x ∈ cabin, EE.Spot.divDen g f x = 0)
    (hX : NeatF P X) (ho : ∀ x, srad x = 4 → X x = 0) :
    slab P (fun x => EE.pair (f x) (EE.Spot.lieCov X g x)) =
      ∫ᶻ t in 0..P, flux g f X t := by
  have hz : EqOn (fun x => lowerDiv g f x ⬝ᵥ X x) (fun _ => 0) cabin := by
    intro x hx
    beta_reduce
    rw [lowerDiv, hv x hx, Matrix.mulVec_zero, smul_zero, zero_dotProduct]
  rw [←flux_ibp ⟨hg, hf, hsg, hsf, hd⟩ hX ho, slab_congr P hz, slab_zero, add_zero]

/-! ## Charging the gauge variation of kinematic slots -/

namespace Weak

def elapsed (c F : Pair) (t : K) := pair (F.2 t) (lev (c.2 t))
def spun (F : Pair) (t : K) := (F.2 t).2.2

theorem flux_trace (ht : gaugeTrace X α β) (g f t) :
    flux g f X t = α t * flux g f (fun _ => dt) t + β t * flux g f axis t := by
  simp only [flux, ht t, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
    smul_eq_mul, integralZ_add, integralZ_const_mul, mul_add]
  rw [mul_left_comm _ (α t), mul_left_comm _ (β t)]

theorem pair_spin (a) : pair spinSlot a = a.2.2 := by
  simp [pair, spinSlot]

/-- Pointwise, surface work plus flux is the charge tested against the
gauge rates plus two total derivatives written by product rule. -/
theorem trace_charge (ht : gaugeTrace X α β) (c F t) :
    flux c.1 F.1 X t + pair (F.2 t) (gaugeKnob c.2 α β t) =
      α t * timeCharge c F t + β t * axisCharge c F t +
      (difZ α t 1 * elapsed c F t + α t * difZ (elapsed c F) t 1) +
      (difZ β t 1 * spun F t + β t * difZ (spun F) t 1) := by
  rw [pair_comm, flux_trace ht]
  unfold elapsed spun
  simp only [gaugeKnob, pair_add, pair_smul, pair_spin, timeCharge, axisCharge, mul_sub, mul_add]
  simp only [pair_comm]
  ring

end Weak

namespace Loop

variable {f g : K → K}

theorem add (h : Loop P f) (k : Loop P g) : Loop P (fun t => f t + g t) :=
  of_field (h.unfoldTime.add k.unfoldTime)

theorem sub (h : Loop P f) (k : Loop P g) : Loop P (fun t => f t - g t) :=
  of_field (h.unfoldTime.sub k.unfoldTime)

theorem mul (h : Loop P f) (k : Loop P g) : Loop P (fun t => f t * g t) :=
  of_field (h.unfoldTime.mul k.unfoldTime)

variable [ArcTheory] [IntegrationTheory] [KCartDiff]

theorem integral_dif (h : Loop P f) : (∫ᶻ t in 0..P, difZ f t 1) = 0 := by
  have he : f P = f 0 := by simpa only [mul_one, zero_add] using h.per 0 1 .one
  rw [integralZ_eq_sub (h.lifts.mono (subset_univ _)) _ (fun t _ => (h.holAt t).hasDifZ _),
      he, sub_self]
  exact (h.smooth.difZ_self (.const 1)).liftsOn.mono (subset_univ _)

theorem integral_product (h : Loop P f) (k : Loop P g) :
    (∫ᶻ t in 0..P, difZ f t 1 * g t + f t * difZ g t 1) = 0 := by
  refine Eq.trans ?_ (h.mul k).integral_dif
  exact integralZ_congr fun t _ => ((h.holAt t).difZ_mul (k.holAt t) _).symm

end Loop

namespace Weak

theorem spun_loop [KGeom] (h : Neat P F) : Loop P (spun F) :=
  Loop.of_field h.screen.field.snd.snd

variable [KmanTheory] [ArcTheory] [AxK.Theory] [WidthTheory]

theorem elapsed_loop (h : Neat P F) (hc : Neat P c) (hP : 0 < P) :
    Loop P (elapsed c F) :=
  pair_loop h.screen hc.screen.levels hP

theorem time_loop (h : Neat P F) (hc : Neat P c) (hP : 0 < P) :
    Loop P (timeCharge c F) :=
  ((flux_loop hc.bulk h.bulk (.const dt) hP).add
    (pair_loop h.screen (hc.screen.time hP) hP)).sub ((elapsed_loop h hc hP).deriv hP)

theorem axis_loop (h : Neat P F) (hc : Neat P c) (hP : 0 < P) :
    Loop P (axisCharge c F) :=
  ((flux_loop hc.bulk h.bulk .axial hP).add
    (pair_loop h.screen (hc.screen.yaw hP) hP)).sub ((spun_loop h).deriv hP)

theorem charge_integral [IntegrationTheory] (h : Neat P F) (hc : Neat P c) (hP : 0 < P)
    (ht : gaugeTrace X α β) (ha : Loop P α) (hb : Loop P β) :
    (∫ᶻ t in 0..P, flux c.1 F.1 X t + pair (F.2 t) (gaugeKnob c.2 α β t)) =
      ∫ᶻ t in 0..P, α t * timeCharge c F t + β t * axisCharge c F t := by
  simp only [trace_charge ht]
  rw [integralZ_add, hb.integral_product (spun_loop h), add_zero,
      integralZ_add, ha.integral_product (elapsed_loop h hc hP), add_zero]

end Weak

/-! ## Separating the tests -/

theorem interior_probe [WidthTheory] (h : NeatF P X) :
    Probe P (fun x => taper x • X x) (fun _ => 0) (fun _ => 0) where
  field := neat_taper.smul h
  alpha := .const 0
  beta := .const 0
  outer _ hx := by simp [taper, hx]
  trace := by intro t n; simp [taper, srad_face]

theorem boundary_probe [WidthTheory] (ha : Loop P α) (hb : Loop P β) :
    Probe P (fun x => (4-srad x) • (α (x 0) • dt + β (x 0) • axis x)) α β where
  field := ((NeatF.const 4).sub .radius).smul
    ((ha.unfoldTime.smul (.const dt)).add (hb.unfoldTime.smul .axial))
  alpha := ha
  beta := hb
  outer _ hx := by simp [hx]
  trace := by
    intro t n
    beta_reduce
    rw [srad_face, show (4 : K)-3 = 1 by norm_num, one_smul]
    rfl

namespace Weak

def Matches (P : K) (D : KV 4 → KV 4) (A B : K → K) : Prop :=
  ∀ X α β, Probe P X α β → slab P (fun x => D x ⬝ᵥ X x) =
    ∫ᶻ t in 0..P, α t * A t + β t * B t

variable {A B : K → K}

theorem work_zero_bulk (hd : ∀ x ∈ cabin, D x = 0) (P) (X : KV 4 → KV 4) :
    slab P (fun x => D x ⬝ᵥ X x) = 0 :=
  Eq.trans (slab_congr P fun x hx => by simp only [hd x hx, zero_dotProduct]) (slab_zero P)

theorem matches_zero (hd : ∀ x ∈ cabin, D x = 0) (ha : ∀ t, A t = 0)
    (hb : ∀ t, B t = 0) : Matches P D A B := by
  intro X α β _
  simp only [ha, hb, mul_zero, add_zero, integralZ_zero]
  exact work_zero_bulk hd _ _

variable [IntegrationTheory] [WidthTheory]

theorem exterior (hP : 0 < P) (h : Matches P D A B)
    (hd : ∀ x ∈ cabin, D x = 0) (ha : Loop P A) (hb : Loop P B) :
    (∀ t, A t = 0) ∧ (∀ t, B t = 0) := by
  constructor
  · apply period_detect hP ha
    have he := h _ _ _ (boundary_probe ha (.const 0))
    simpa only [zero_mul, add_zero, work_zero_bulk hd] using he.symm
  · apply period_detect hP hb
    have he := h _ _ _ (boundary_probe (.const 0) hb)
    simpa only [zero_mul, zero_add, work_zero_bulk hd] using he.symm

theorem volume [GenericTheory] [KBridgeTheory]
    (hP : 0 < P) (h : Matches P D A B)
    (hd : ∀ i, ∃ l : KV 4 → K, NeatF P l ∧ ∀ x ∈ cabin, D x i = l x) :
    ∀ x ∈ cabin, D x = 0 := by
  intro x hx
  funext i
  obtain ⟨l, hl, he⟩ := hd i
  have hp := interior_probe ((neat_taper.mul hl).smul (.const (Pi.single i 1)))
  rw [he x hx]
  refine untaper hl.smooth.liftsOn (slab_detect hP (neat_taper.mul hl) ?_) x hx
  refine Eq.trans ?_ ((h _ _ _ hp).trans (by simp))
  refine slab_congr P fun y hy => ?_
  rw [dotProduct_smul, dotProduct_smul, dotProduct_single, mul_one, he y hy,
    smul_eq_mul, smul_eq_mul]
  rw [mul_comm (taper y*l y) (l y), mul_assoc (taper y) (l y) (taper y * l y)]

end Weak

section
variable [IntegrationTheory] [GenericTheory] [ArcTheory]
    [KmanTheory] [KBridgeTheory] [KShellTheory] [Cal.ZoomTheory] [EE.Theory]
    [AxK.Theory] [WidthTheory]

theorem work_probe (hP : 0 < P) (hc : Neat P c) (h : Neat P F)
    (hd : ∀ x ∈ cabin, (c.1 x).det ≠ 0)
    (hp : Probe P X α β) :
    work P F (gauge c X α β) + slab P (fun x => lowerDiv c.1 F.1 x ⬝ᵥ X x) =
      ∫ᶻ t in 0..P, α t * timeCharge c F t + β t * axisCharge c F t := by
  rw [←charge_integral h hc hP hp.trace hp.alpha hp.beta, integralZ_add,
      ←flux_ibp ⟨hc.bulk, h.bulk, hc.sym, h.sym, hd⟩ hp.field hp.outer]
  exact add_right_comm ..

theorem test_iff (hP : 0 < P) (hc : Neat P c) (h : Neat P F)
    (hd : ∀ x ∈ cabin, (c.1 x).det ≠ 0) (hD : NeatF P D) :
    Tests P c F D ↔ Balances c F D := by
  let L := lowerDiv c.1 F.1
  have hm : Tests P c F D ↔ Matches P (fun x => L x + D x) (timeCharge c F) (axisCharge c F) := by
    unfold Tests Matches
    refine forall_congr' fun X => forall_congr' fun α => forall_congr' fun β =>
      forall_congr' fun hp => ?_
    simp only [add_dotProduct]
    rw [slab_add, ← work_probe hP hc h hd hp, add_comm (slab P (fun x => L x ⬝ᵥ X x))]
    exact eq_comm.trans (add_left_inj _).symm
  rw [hm]
  constructor
  · intro m
    have hb : Bulk P c.1 F.1 := ⟨hc.bulk, h.bulk, hc.sym, h.sym, hd⟩
    have hz := volume hP m fun i => by
      obtain ⟨l, hl, he⟩ := neat_div hP hb i
      exact ⟨_, hl.add (hD.apply i), fun x hx => congrArg (· + _) (he x hx)⟩
    have ⟨t, a⟩ := exterior hP m hz (time_loop h hc hP) (axis_loop h hc hP)
    exact ⟨fun x hx => eq_neg_of_add_eq_zero_left (hz x hx), t, a⟩
  · intro b
    exact matches_zero (fun x hx => eq_neg_iff_add_eq_zero.mp (b.div x hx)) b.time b.axis

theorem faith_iff (hP : 0 < P) (hc : Neat P c) (h : Neat P F)
    (hd : ∀ x ∈ cabin, (c.1 x).det ≠ 0) :
    Faith P c F ↔ Compat c F := by
  have he : Tests P c F (fun _ => 0) ↔ Faith P c F := by
    simp only [Tests, Faith, zero_dotProduct, slab_zero]
  rw [←he, test_iff hP hc h hd (.const 0)]
  constructor
  · intro b
    refine ⟨fun x hx => ?_, b.time, b.axis⟩
    have z := b.div x hx
    rw [neg_zero] at z
    have ez := (smul_eq_zero.mp z).resolve_left (by norm_num)
    replace ez := congrArg ((c.1 x)⁻¹ *ᵥ ·) ez
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hd x hx)),
         Matrix.one_mulVec, Matrix.mulVec_zero] at ez
  · intro b
    refine ⟨fun x hx => ?_, b.time, b.axis⟩
    rw [b.div x hx, Matrix.mulVec_zero, smul_zero, neg_zero]

end

/-! ## Weak variations -/

theorem Faith.congr {G : Pair} (h : Faith P c F) (e : Same F G) : Faith P c G :=
  fun X α β hp => (work_congr P e.symm (.refl _)).trans (h X α β hp)

theorem Faith.add {G : Pair} (h : Faith P c F) (k : Faith P c G) : Faith P c (F+G) := by
  intro X α β hp
  rw [work_add, h _ _ _ hp, k _ _ _ hp, add_zero]

theorem Faith.smul (h : Faith P c F) (a : K) : Faith P c (a • F) := by
  intro X α β hp
  rw [work_smul, h _ _ _ hp, mul_zero]

namespace Weak

variable [ArcTheory]

/-- Pass arc dependence to derivatives on unrestricted domains
by a pointwise limit. -/
theorem arc_dif {A B : Type} [Add A] [SMul K A]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    {f : K → A → B} (ha : ∀ x, Arc (fun z => f z x))
    {d : K → B} {x v : A} (hd : ∀ z ∈ delta, HasDifZ (f z) x v (d z)) :
    Arc d :=
  arc_of_limZ (.of_forall fun _ => (Arc.const _).smul ((ha _).sub (ha x)))
    (fun z hz => (hd z hz).limZ)

theorem path_knob [KGeom] {a} (ha : PathK a)
    (h : ∀ z ∈ delta, NeatK P (a z)) (α β) :
    PathK (fun z => gaugeKnob (a z) α β) := by
  rintro ⟨t, n⟩
  have hh z hz := (h z hz).field.holAt (face_in t n)
  have hp : 0 < srad (face t n) := by rw [srad_face]; norm_num
  have hd (v) : Arc (fun z => difZ (display (a z)) (face t n) v) :=
    arc_dif (f := fun z => display (a z)) (fun _ => ha _)
      fun z hz => (hh z hz).hasDifZ v
  have ht : Arc (fun z => readK (dTime (a z)) (t, n)) :=
    (hd (Pi.single 0 1)).congr fun z hz =>
      (Shelf.time_display (hh z hz)).trans (Shelf.display_face ..)
  have hy : Arc (fun z => readK (fun s => angular (a z s)) (t, n)) :=
    (hd _).congr fun z hz =>
      (Shelf.angular_display hp (hh z hz)).trans (Shelf.display_face ..)
  exact ((((Arc.const (α t)).smul ht).add
    ((Arc.const (β t)).smul hy)).add
      ((Arc.const (difZ α t 1)).smul ((Arc.const 0).pair (ha (t, n)).snd))).add
        (.const (difZ β t 1 • ((0, 0, 1) : K × K × K)))

end Weak

variable [KShellTheory]

theorem PathF.through
    {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {f : K → KV 4 → A}
    (h : PathF f) {w} (hw : 0 ≤ w) (hx : x ∈ cabin)
    (g : ∀ z ∈ delta, Hol (f z) (kBall w x)) :
    ∀ y ∈ kBall w x, Arc (fun z => f z y) :=
  ((Sole.cabin_rule hw).through x hx).arc_of g fun y hy => h y hy.2

theorem PathF.deriv [KmanTheory]
    {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {f : K → KV 4 → A}
    (h : PathF f) {w} (hw : 0 ≤ w)
    (g : ∀ x ∈ cabin, ∀ z ∈ delta, Hol (f z) (kBall w x)) (i) :
    PathF (fun z => kDderiv i (f z)) :=
  fun x hx => WidthOp.arc (D := kDderiv i) hw (g x hx)
    (h.through hw hx (g x hx)) x mem_kBall

variable [KmanTheory] [ArcTheory]

theorem PathPair.gauge {c : K → Pair} {w} (h : PathPair c) (hw : 0 ≤ w)
    (g : ∀ z ∈ delta, Wide P w (c z)) (X α β) :
    PathPair (fun z => Kin.gauge (c z) X α β) where
  screen := path_knob h.screen (fun z hz => (g z hz).neat.screen) _ _
  bulk x hx := by
    have he (i j) : PathF (fun z x => (c z).1 x i j) :=
      fun y hy => (h.bulk y hy).entry i j
    have hd (i j a) := (he i j).deriv hw
      (fun y hy z hz => ((g z hz).bulk.reg.entry i j).hol y hy) a x hx
    exact fun i j => Arc.sum (s := Finset.univ) fun a _ =>
      .add (.add ((Arc.const (X x a)).mul (hd i j a))
         ((Arc.const (EE.Spot.dv X x i a)).mul (he a j x hx)))
        ((Arc.const (EE.Spot.dv X x j a)).mul (he i a x hx))

variable [IntegrationTheory] [GenericTheory] [KBridgeTheory] [AxK.Theory] [WidthTheory]

/-- Vary the test about a zero load. -/
theorem probe_shoots {c F : K → Pair} {F' : Pair} {w}
    (hP : 0 < P) (hw : 0 ≤ w)
    (hc : PathPair c) (h : Runs F F')
    (gc : ∀ z ∈ delta, Wide P w (c z))
    (g : ∀ z ∈ delta, Neat P (F z))
    (hz : Same (F 0) 0) (hp : Probe P X α β) :
    Shoots (fun z => work P (F z) (gauge (c z) X α β)) (work P F' (gauge (c 0) X α β)) := by
  have k := h.shoots_work P (hc.gauge hw gc X α β).runs
    (fun z hz => ⟨(g z hz).bulk.smooth.liftsOn, (g z hz).screen.smooth.liftsOn⟩)
    (fun z hz => ⟨((gc z hz).neat.bulk.lie hp.field hP).smooth.liftsOn,
      (neat_gauge_knob (gc z hz).neat.screen hP hp.alpha hp.beta).smooth.liftsOn⟩)
  rwa [work_congr P hz (.refl _), work_zero, add_zero] at k

theorem faith_var {c F : K → Pair} {F' : Pair} {w}
    (hP : 0 < P) (hw : 0 ≤ w)
    (hc : PathPair c) (h : Runs F F')
    (gc : ∀ z ∈ delta, Wide P w (c z))
    (g : ∀ z ∈ delta, Neat P (F z))
    (hz : Same (F 0) 0)
    (faith : ∀ z ∈ delta, Faith P (c z) (F z)) :
    Faith P (c 0) F' := by
  intro X α β hp
  rw [← ((probe_shoots hP hw hc h gc g hz hp).congr (g := fun _ => 0)
        (fun z hg => faith z hg X α β hp)).val, difZ_const]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin
