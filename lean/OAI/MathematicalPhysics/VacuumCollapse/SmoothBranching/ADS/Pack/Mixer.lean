module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.WeakAxis
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# The angular kernel

Completes `MixerTheory`.

## Removing radial singularities

The combination in the quartic kernel cancels a second derivative against
a difference quotient, and is then divided once more by the sine. We keep
the combination intact when proving lifting properties (no finite-part
prescription). Similarly for its Euclidean model with radius replacing
sine.

Slice-wise calculus, for the transverse angle `t ↦ G s t`. In particular
we can work pointwise on kernel densities and through integral signs.

### Proof idea

"Peel" off Taylor coefficients with `shiftZ`. Three peelings, plus regular
scalar factors, recover the whole radial expression. The only parity input
is evenness of the slice. The representation also prices the operation: on
slices at width p we can pay 3p. Crucial for analytic families that lifting
is joint even across s=0; represent a peeling by integrating the derivative
and use derivative rendering.

## Vector form

The same singular combination applied to the averaged vector rotation,
at each position, costs three transverse derivatives = 6p on `Band p`
twin states. This gives a vector version of the ordered kernel,
preserving the band. We check it really tests by `koKip`;
sesquilinearity etc. follow from this and symmetries at fixed angles.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Mixer

set_option autoImplicit false
noncomputable section

@[expose] public section
open scoped Ultra.Auction

section
namespace Peel
open ZoomCalc Set

variable [Zoom]
variable {A R : Type} [Arcs A] [Reps A R]
  {p : ℝ} {f : K → A} {X S : Type} [Reps X S] {U : Set X}

/-- Regular line, spelled out at univ. -/
structure Filament (p : ℝ) (f : K → A) : Prop where
  lifts : Lifts f
  hol : ∀ x, Hol f (disc p x)

/-- Path in one price disc. -/
structure InDisc (p : ℝ) (x : K → K) : Prop where
  arc : Arc x
  high : ∀ t ∈ delta, High p (x t - x 0)

namespace InDisc

theorem mk' {x : K → K} (h : Arc x) {y : K} (m : MapsTo x delta (disc p y)) : InDisc p x :=
  ⟨h, fun _ ht => by simpa using (m ht).sub (m zero_mem_delta)⟩

theorem const (a : K) : InDisc p (fun _ => a) := ⟨.const _, by simp⟩

theorem add_right {x : K → K} (h : InDisc p x) (a : K) :
    InDisc p (fun t => x t + a) :=
  ⟨h.arc.add (.const _), fun t ht => by rw [add_sub_add_right_eq_sub]; exact h.high t ht⟩

theorem mul_left {x : K → K} (h : InDisc p x) {a : K} (ha : Price 0 a) :
    InDisc p (fun t => a * x t) :=
  ⟨(Arc.const a).mul h.arc, fun t ht => by
    rw [← mul_sub]
    simpa using ha.mul_high (h.high t ht)⟩

end InDisc

/-- Evaluation even with the filament varying. -/
def ArcAlong (p : ℝ) (f : K → K → A) : Prop :=
  ∀ x, InDisc p x → Arc (fun t => f t (x t))

namespace Filament

theorem along (h : Filament p f) : ArcAlong p (fun _ => f) := fun _ hx =>
  (h.hol _).arc hx.arc (fun _ ht => hx.high _ ht)

theorem atPoint (h : Filament p f) (x : K) : HolAt f x := ⟨_,h.hol x⟩

end Filament

variable [AddCommGroup A] [Module K A] [Prices A] [Cart A]

section

variable [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable [FilterTheory] [TransferTheory]

private theorem lifts_der {g : X → K → A}
    (hf : ∀ x ∈ U, Filament p (g x))
    (hl : LiftPacket g U) :
    LiftPacket (fun x y => difZ (g x) y 1) U :=
  LiftsOn.difZ_family
    (hl.comp (LiftsOn.id.fst.fst.pair LiftsOn.id.snd) (fun _ h => h.1))
    (fun i hi => (hf i.1 hi).hol i.2) LiftsOn.id.snd (.const 1)

theorem Filament.lifts_der (h : Filament p f) : Lifts (fun x => difZ f x 1) :=
  LiftsOn.difZ_family (LiftsOn.id.snd.post h.lifts)
    (fun _ _ => h.hol _) .id (.const 1)

variable [ArcTheory] [IntegrationTheory]

theorem Filament.peel (h : Filament p f) (t : K) :
    shiftZ f t = ∫ᶻ x, difZ f (x*t) 1 ∂unitZ := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [shiftZ, integralZ_const]
  apply smul_right_injective _ ht
  beta_reduce
  rw [smul_shiftZ, ← integralZ_eq_sub
    (h.lifts.mono (subset_univ _)) (h.lifts_der.mono (subset_univ _))
    (fun x _ => (h.atPoint x).hasDifZ 1),
    boxZ_eq_unitZ (h.lifts_der.mono (subset_univ _)), Cart.content_k]
  change _ • (∫ᶻ x, difZ f (0 + (t-0)*x) 1 ∂unitZ) = _
  simp only [sub_zero, zero_add, mul_comm t]

omit [FilterTheory] [TransferTheory] [IntegrationTheory] [AddCommGroup R] [Module ℝ R]
  [RepsCart A R] in
theorem ArcAlong.der {g : K → K → A} (h : ArcAlong p g)
    (hf : ∀ t ∈ delta, Filament p (g t)) :
    ArcAlong p (fun t y => difZ (g t) y 1) := by
  intro x hx
  have a : Arc (fun t => difZ (g t) (x t) (mon p)) :=
    arc_difZ (fun t ht => ((hf t ht).hol _).line (.mon p)) (fun _ _ => h _ (hx.add_right _))
  exact ((Arc.const (mon p)⁻¹).smul a).congr (fun t ht => by
    beta_reduce
    rw [((hf t ht).atPoint _).difZ_eq_smul, inv_smul_smul₀ (mon_pos p).ne'])

theorem ArcAlong.shift {g : K → K → A} (h : ArcAlong p g)
    (hf : ∀ t ∈ delta, Filament p (g t)) :
    ArcAlong p (fun t => shiftZ (g t)) := by
  intro x hx
  refine Arc.congr (arc_integralZ_finite ?_ ?_) (fun t ht => ((hf t ht).peel _).symm)
  · intro y hy
    rw [unitZ_set_k] at hy
    exact h.der hf _ (hx.mul_left (Price.one.of_le hy.1 hy.2))
  · exact fun t ht => (LiftsOn.id.mul (.const _)).post (hf t ht).lifts_der

variable [GenericTheory]

theorem lifts_shift {g : X → K → A} (hf : ∀ x ∈ U, Filament p (g x))
    (hl : LiftPacket g U) :
    LiftPacket (fun x => shiftZ (g x)) U := by
  refine LiftsOn.congr (LiftsOn.integralZ_finite ?_) (fun x hx => ((hf x.1 hx).peel _).symm)
  exact (lifts_der hf hl).comp
    (LiftsOn.id.fst.fst.pair (LiftsOn.id.snd.mul LiftsOn.id.fst.snd)) (fun _ h => h.1)

theorem Filament.shift (h : Filament p f) : Filament p (shiftZ f) := by
  constructor
  · have l := lifts_shift (U := (univ : Set K)) (fun _ _ => h) (LiftsOn.id.snd.post h.lifts)
    exact l.comp (LiftsOn.id.pair .id) (fun _ => id)
  · intro x g ag mg
    exact h.along.shift (fun _ _ => h) _ (.mk' ag mg)

theorem Filament.price_shift (h : Filament p f) {m : ℝ} (pf : Price m f) :
    Price (m-p) (shiftZ f) := by
  intro t
  have pd y : Price (m-p) (difZ f y 1) := by
    simpa only [add_zero] using
      (h.hol y).price_difZ_disc (fun _ _ => pf _) mem_disc_self Price.one
  rw [h.peel, ← zero_add (m-p)]
  exact price_integralZ_finite (by rw [unitZ_mass]; exact Price.one)
    ((LiftsOn.id.mul (.const t)).post h.lifts_der) (fun _ _ => pd _)

end

/-! ### Parity -/

section
variable [ArcTheory]

theorem Filament.shift_zero (h : Filament p f) (he : ∀ x, f (-x) = f x) :
    shiftZ f 0 = 0 := by
  let a := difZ f 0 1
  have d : HasDifZ f 0 1 a := (h.atPoint _).hasDifZ _
  have e : HasDifZ (fun x => f (-x)) 0 1 ((-1 : K) • a) :=
    Bender.chain (g := f) HasDifZ.id.neg (by rw [neg_zero]; exact d)
  simp only [he] at e
  unfold shiftZ
  rw [slopeZ_zero]
  exact (smul_eq_zero.mp (show ((1:K)-(-1)) • a = 0 by
    rw [sub_smul, one_smul, ← d.uniq e, sub_self])).resolve_left (by norm_num)

theorem Filament.twice_even (h : Filament p f) (he : ∀ x, f (-x) = f x) (x : K) :
    shiftZ (shiftZ f) (-x) = shiftZ (shiftZ f) x := by
  rcases eq_or_ne x 0 with rfl|hx
  · simp
  have e t : t^2 • shiftZ (shiftZ f) t = f t - f 0 := by
    rw [sq, mul_smul, smul_shiftZ, h.shift_zero he, sub_zero, smul_shiftZ]
  exact smul_right_injective A (pow_ne_zero 2 hx) (by
    beta_reduce; rw [e x, ← neg_sq, e (-x), he])

variable [AddCommGroup R] [Module ℝ R] [RepsCart A R]
  [FilterTheory] [TransferTheory] [IntegrationTheory] [GenericTheory]

theorem Filament.lap (h : Filament p f) :
    iterZ 2 f 0 1 = (2 : K) • shiftZ (shiftZ f) 0 := by
  have hg := h.shift
  let g := shiftZ f
  let d x := difZ g x 1
  have dg x : HasDifZ g x 1 (d x) := (hg.atPoint x).hasDifZ _
  have hd : HolAt d 0 := ⟨_,(hg.hol 0).hol_difZ_const (.disc ..) 1⟩
  have e x : difZ f x 1 = g x + x • d x := by
    have df := (HasDifZ.id.smul (dg x)).add (.const (f 0))
    simp only [g, smul_shiftZ, sub_add_cancel, one_smul, add_zero] at df
    exact df.difZ
  change difZ (fun x => difZ f x 1) 0 1 = (2 : K) • slopeZ g 0 1 0
  rw [slopeZ_zero]
  change _ = (2 : K) • d 0
  rw [funext e, ((dg 0).add (HasDifZ.id.smul (hd.hasDifZ 1))).difZ]
  rw [one_smul, zero_smul, add_zero, two_smul]

end

/-! ## Geometry in the radial operator

`sine`: sine or identity.
`σ`: corresponding sinc.
`χ`: shift of 1−σ².
-/

abbrev sector : Set K := Icc 0 (K.pi/2)

/-- An angular frame on the radial interval S. -/
structure Frame (p : ℝ) (sine : K → K) (S : Set K) where
  (σ χ : K → K)
  roll (t : K) : t * σ t = sine t
  residual (t : K) : t * χ t = 1 - (σ t)^2
  zero : χ 0 = 0
  σ_ok : Filament p σ
  χ_ok : Filament p χ
  exactPrice {t} : t ∈ kThick p S → ExactPrice 0 (σ t)
  bound : Price 0 χ

def flat (p : ℝ) : Frame p id univ where
  σ _ := 1
  χ _ := 0
  roll _ := mul_one _
  residual _ := by simp
  zero := rfl
  σ_ok := ⟨.const _, fun _ => .const _⟩
  χ_ok := ⟨.const _, fun _ => .const _⟩
  exactPrice _ := ExactPrice.one
  bound _ := Price.zero

section

def sinc := shiftZ K.sin

theorem sinc_eq (x : K) : x * sinc x = K.sin x := by
  simpa [sinc] using smul_shiftZ K.sin x

theorem sinc_zero [ElemTheory] : sinc 0 = 1 := by
  unfold sinc shiftZ
  rw [slopeZ_zero, HasDifZ.id.sin.difZ, K.cos_zero, mul_one]

theorem sinc_neg (x : K) : sinc (-x) = sinc x := by
  rcases eq_or_ne x 0 with rfl|hx
  · simp
  have h := sinc_eq (-x)
  rw [neg_mul, K.sin_neg, ← sinc_eq x] at h
  exact mul_left_cancel₀ hx (neg_inj.mp h)

theorem low_sinc [ElemTheory] {x : K} (hx : x ∈ sector) : Low 0 (sinc x) := by
  rcases eq_or_ne x 0 with rfl|hne
  · rw [sinc_zero]; exact ExactPrice.one.low
  have ax : |x| ≤ K.pi/2 := by rw [abs_of_nonneg hx.1]; exact hx.2
  have l := Bender.abs_le_pi_sin ax
  rw [← sinc_eq, abs_mul, mul_left_comm] at l
  have pp : Low 0 (K.pi/2)⁻¹ := by zprice []
  refine pp.of_abs_le ?_
  rw [abs_of_nonneg (inv_nonneg.mpr (half_pos K.pi_pos).le), inv_le_iff_one_le_mul₀' (half_pos K.pi_pos)]
  exact (le_mul_iff_one_le_right (abs_pos.mpr hne)).mp l

variable [ElemTheory]

theorem filament_sin : Filament 0 K.sin := by
  refine ⟨LiftsOn.id.sin, fun _ _ h m => ?_⟩
  exact h.sin (fun t ht => ((InDisc.mk' h m).high t ht).price)

variable [ArcTheory] [FilterTheory] [TransferTheory] [IntegrationTheory] [GenericTheory]

theorem price_sinc : Price 0 sinc :=
  sub_zero (0:ℝ) ▸ filament_sin.price_shift (fun _ => Price.sin _)

theorem exact_sinc (hp : 0 ≤ p) {t : K} (ht : t ∈ kThick p sector) :
    ExactPrice 0 (sinc t) := by
  obtain ⟨x,hx,k⟩ := ht
  have c := (show High p (t-x) from k).mono hp
  have ex : ExactPrice 0 (sinc x) := ⟨price_sinc x, low_sinc hx⟩
  have sub : High 0 (sinc t - sinc x) := by
    simpa [sinc] using (filament_sin.shift.hol x).high_sub_disc
      (fun _ _ => price_sinc _) c mem_disc_self c
  simpa using ex.add sub

def defect (t : K) := 1 - sinc t ^ 2

private theorem defect_ok : Filament 0 defect :=
  ⟨(LiftsOn.const _).sub (filament_sin.shift.lifts.pow _),
    fun x => (Hol.const _).sub ((filament_sin.shift.hol x).pow _)⟩

omit [ElemTheory] [ArcTheory] [FilterTheory] [TransferTheory]
  [IntegrationTheory] [GenericTheory] in
private theorem widen {s : K → K} (hs : Filament 0 s) (hp : 0 ≤ p) : Filament p s :=
  ⟨hs.lifts, fun x => (hs.hol x).mono (fun _ h => h.mono hp)⟩

@[no_expose] def sphere (hp : 0 ≤ p) : Frame p K.sin sector where
  σ := sinc
  χ := shiftZ defect
  roll := sinc_eq
  residual t := by
    have e : defect 0 = 0 := by simp [defect, sinc_zero]
    rw [← smul_eq_mul, smul_shiftZ, e, sub_zero]
    rfl
  zero := defect_ok.shift_zero (by simp [defect, sinc_neg])
  σ_ok := widen filament_sin.shift hp
  χ_ok := widen defect_ok.shift hp
  exactPrice := exact_sinc hp
  bound := sub_zero (0:ℝ) ▸ defect_ok.price_shift (m := 0) (fun t => by
    unfold defect
    zprice [price_sinc t])

end

/-- One wing of a radial kernel at radius t: input the slice in the
transverse angle. -/
def wing (sine : K → K) (t : K) (f : K → A) :=
  (sine t)⁻¹ •
    ((-2:K) • iterZ 2 f 0 1 - (4/(sine t)^2) • (f 0 - f t))

/-! ### Regular formula -/

variable {sine : K → K} {S₀ : Set K}

section

variable [AddCommGroup R] [Module ℝ R] [RepsCart A R]
  [ArcTheory] [FilterTheory] [TransferTheory] [IntegrationTheory] [GenericTheory]

theorem recipe (F : Frame p sine S₀) (hf : Filament p f) (he : ∀ x, f (-x) = f x)
    {t : K} (ht : t ∈ kThick p S₀) :
    wing sine t f = (4 / F.σ t ^ 3) •
      (shiftZ (shiftZ (shiftZ f)) t + F.χ t • shiftZ (shiftZ f) 0) := by
  rcases eq_or_ne t 0 with rfl | h
  · have e := hf.shift.shift.shift_zero (hf.twice_even he)
    simp [wing, ← F.roll, e, F.zero]
  let g := shiftZ (shiftZ f)
  have eq : f 0 - f t = -(t^2 • (t • shiftZ g t + g 0)) := by
    rw [smul_shiftZ, sub_add_cancel, sq, mul_smul]
    unfold g
    rw [smul_shiftZ, hf.shift_zero he, sub_zero, smul_shiftZ, neg_sub]
  rw [wing, hf.lap, eq, ← F.roll]
  have hs := (F.exactPrice ht).ne_zero
  rw [show F.χ t = _ from (eq_div_iff h).mpr ((mul_comm _ t).trans (F.residual t))]
  match_scalars <;> field_simp
  ring

variable {g : X → K → A}

omit [ArcTheory] [FilterTheory] [TransferTheory] [IntegrationTheory] [GenericTheory]
  [AddCommGroup A] [Module K A] [Prices A] [Cart A] [Arcs A]
  [AddCommGroup R] [Module ℝ R] [RepsCart A R] in
private theorem lift_at (hl : LiftPacket g U) {x : X → K} (hx : LiftsOn x U) :
    LiftsOn (fun z => g z (x z)) U :=
  hl.comp (LiftsOn.id.pair hx) (fun _ => id)

theorem lifts (F : Frame p sine S₀)
    (hf : ∀ x ∈ U, Filament p (g x))
    (he : ∀ x ∈ U, ∀ y, g x (-y) = g x y)
    (hl : LiftPacket g U)
    {t : X → K} (lt : LiftsOn t U) (m : MapsTo t U (kThick p S₀)) :
    LiftsOn (fun x => wing sine (t x) (g x)) U := by
  have l₁ := lifts_shift hf hl
  have l₂ := lifts_shift (fun x hx => (hf x hx).shift) l₁
  have l₃ := lifts_shift (fun x hx => (hf x hx).shift.shift) l₂
  exact LiftsOn.congr
    (((LiftsOn.const _).div ((lt.post F.σ_ok.lifts).pow _)
      (fun _ h => pow_ne_zero _ (F.exactPrice (m h)).ne_zero)).smul
      ((lift_at l₃ lt).add ((lt.post F.χ_ok.lifts).smul (lift_at l₂ (.const 0)))))
    (fun x hx => (recipe F (hf x hx) (he x hx) (m hx)).symm)

theorem arc (F : Frame p sine S₀)
    {f : K → K → A}
    (hf : ∀ x ∈ delta, Filament p (f x))
    (he : ∀ x ∈ delta, ∀ y, f x (-y) = f x y)
    (ha : ArcAlong p f)
    {t : K → K} (ht : InDisc p t) (m : MapsTo t delta (kThick p S₀)) :
    Arc (fun x => wing sine (t x) (f x)) := by
  have a₂ := (ha.shift hf).shift (fun x hx => (hf x hx).shift)
  have a₃ := a₂.shift (fun x hx => (hf x hx).shift.shift)
  have e := fun x hx => (F.exactPrice (m (x := x) hx)).pow 3
  exact Arc.congr
    (((Arc.const _).div ((F.σ_ok.along _ ht).pow _)
      (fun x hx => (e x hx).price) (e 0 zero_mem_delta).low).smul
      ((a₃ _ ht).add ((F.χ_ok.along _ ht).smul (a₂ _ (.const 0)))))
    (fun x hx => (recipe F (hf x hx) (he x hx) (m hx)).symm)

theorem price (F : Frame p sine S₀) (hp : 0 ≤ p)
    (hf : Filament p f) (he : ∀ y, f (-y) = f y)
    {m : ℝ} (pf : Price m f)
    {t : K} (ht : t ∈ kThick p S₀) :
    Price (m-3*p) (wing sine t f) := by
  rw [recipe F hf he ht]
  have p₂ := hf.shift.price_shift (hf.price_shift pf)
  have p₃ := hf.shift.shift.price_shift p₂
  have c : Price 0 (4 / F.σ t ^ 3) := by zprice [F.exactPrice ht]
  rw [← zero_add (m-3*p)]
  exact c.smul (((p₃ t).mono (by aprice [])).add
    (((F.bound t).smul (p₂ 0)).mono (by aprice [hp])))

end

/-! ## Shell corollaries, for scalar values -/

variable {G : K → K → KC}

abbrev Clean (p : ℝ) (G : K → K → KC) : Prop :=
  RegularZ p (Function.uncurry G) univ

theorem clean_swap (h : Clean p G) : Clean p (Function.swap G) where
  lifts := (LiftsOn.id.snd.pair LiftsOn.id.fst).post h.liftsOn
  hol x _ :=
    (h.hol (x.2,x.1) trivial).comp (Hol.id.snd.pair Hol.id.fst)
      (fun y (k : High p (y-x)) => k.snd.pair k.fst)

theorem clean_slice (h : Clean p G) (x : K) : Filament p (G x) where
  lifts := ((LiftsOn.const _).pair LiftsOn.id).post h.liftsOn
  hol y :=
    (h.hol (x,y) trivial).comp ((Hol.const _).pair Hol.id)
      (fun _ k => (show High p (x-x) by simp).pair k)

section
variable [ArcTheory] [FilterTheory] [TransferTheory] [IntegrationTheory] [GenericTheory]

theorem regular (F : Frame p sine S₀) (h : Clean p G) (he : ∀ x y, G x (-y) = G x y) :
    RegularZ p (fun x => wing sine x (G x)) S₀ where
  lifts := lifts F (fun _ _ => clean_slice h _) (fun _ _ => he _)
    (LiftsOn.id.post h.liftsOn) .id (fun _ => id)
  hol x hx _ a m :=
    arc F (fun _ _ => clean_slice h _) (fun _ _ => he _)
      (fun y hy => (h.hol (x,y 0) trivial).arc (a.pair hy.arc)
        (fun _ ht => High.pair (m ht) (hy.high _ ht)))
      (.mk' a m) (fun _ ht => ⟨_,hx,m ht⟩)

theorem smooth (F : Frame p sine S₀) (h : Clean p G) (he : Bender.EvenShell G) :
    SmoothZ (fun t => (2⁻¹:K) • (wing sine t (G t) + wing sine t (Function.swap G t))) S₀ :=
  have l := regular F h (fun t x => (he t x).2)
  have r := regular F (clean_swap h) (fun t x => (he x t).1)
  ⟨p, (LiftsOn.const _).smul (l.lifts.add r.lifts),
    fun _ hx => (Hol.const _).smul ((l.hol _ hx).add (r.hol _ hx))⟩

theorem regular_fog (h : Clean p G) (he : ∀ x y, G x (-y) = G x y) :
    RegularZ p (fog G) univ :=
  regular (flat _) h he

theorem smooth_haze (h : SmoothZ (Function.uncurry G) univ) (he : Bender.EvenShell G) :
    SmoothZ (haze G) univ :=
  let ⟨_,c⟩ := h
  smooth (flat _) c he

theorem lifts_fog {G : X → K → K → KC}
    (h : ∀ x ∈ U, Clean p (G x)) (he : ∀ x ∈ U, ∀ t s, G x t (-s) = G x t s)
    (l : LiftPacket (fun x => Function.uncurry (G x)) U) :
    LiftPacket (fun x => fog (G x)) U :=
  lifts (flat p) (fun z hz => clean_slice (h z.1 hz) z.2)
    (fun z hz => he z.1 hz z.2)
    (l.comp (LiftsOn.id.fst.fst.pair (LiftsOn.id.fst.snd.pair LiftsOn.id.snd)) (fun _ => id))
    LiftsOn.id.snd (fun _ _ => subset_kThick trivial)

end

/-! ## Naturality -/

omit [Reps A R] in
theorem linear [ArcTheory] {B : Type} [AddCommGroup B] [Module K B]
    [Prices B] [Arcs B] [Cart B]
    (h : HolAt f 0) (L : A →ₗ[K] B) (sine : K → K) (t : K) :
    wing sine t (fun x => L (f x)) = L (wing sine t f) := by
  simp only [wing, h.iterZ_linear, map_smul, map_sub]

omit [Reps A R] in
theorem wing_zero (sine : K → K) (t : K) :
    wing sine t (fun _ => (0 : A)) = 0 := by
  simp [wing, show 2=0+1+1 from rfl, iterZ_succ]

variable [ArcTheory]

theorem koOp_linear (h : Clean p G) (L : KC →ₗ[K] KC) (t : K) :
    koOp (fun x y => L (G x y)) t = L (koOp G t) := by
  rw [koOp, koOp, map_smul, map_add]
  congr 2
  · exact linear ((clean_slice h t).atPoint 0) L _ _
  · exact linear ((clean_slice (clean_swap h) t).atPoint 0) L _ _

theorem integral [IntegrationTheory] {μ : MeasureZ X} [μ.Local] [μ.Exhaust]
    {g : X → K → KC}
    (h : ∀ x ∈ μ.set, Hol (g x) (disc p 0))
    (hi : ∀ t ∈ disc p 0, IntegrableZ (fun x => g x t) μ)
    (sine : K → K) (t : K) :
    wing sine t (fun s => ∫ᶻ x, g x s ∂μ) = ∫ᶻ x, wing sine t (g x) ∂μ := by
  simp only [wing, iter_integral_disc h hi, integralZ_smul, integralZ_sub]

end Peel
end

section
namespace Engine
open ZoomCalc Set Peel Sweep
open scoped ComplexConjugate

variable [Zoom]

/-! ## The two-angle vector `field`

Convention: primary angle in colour d first. Later we take two
derivatives in the second (transverse) angle.
-/

def field (d : Bool) (a : Twin) (t s : K) : Twin :=
  avgRot d t (avgRot (!d) s a)

/-- One singular-looking combination applied to the field. -/
def chop (d : Bool) (a : Twin) (t : K) : Twin :=
  fun z => Peel.wing K.sin t (fun s => field d a t s z)

/-- Vector version of `koOp`. -/
def density (a : Twin) (t : K) : Twin :=
  (2⁻¹:K) • (chop false a t + chop true a t)

abbrev sectorZ := boxZ 0 (K.pi/2)

/-- Vector representing the kernel pairing. -/
def output (c : K) (a : Twin) : Twin :=
  c • a + fun z => ∫ᶻ t, density a t z ∂sectorZ

variable (d : Bool) {a b : Twin} {p m n : ℝ} {X R : Type} [Reps X R] {U : Set X}

private theorem angle_in {t : K} (h : t ∈ sectorZ.set) : t ∈ kThick p sector := by
  rw [sectorZ, boxZ_set_k, uIcc_of_le (half_pos K.pi_pos).le] at h
  exact subset_kThick h

private theorem angle_mass : Price 0 sectorZ.mass := by
  rw [sectorZ, boxZ_mass, Cart.content_k]
  zprice []

private theorem band' (h : SoftZ a) : ∃ p : ℝ, 0 ≤ p ∧ Band p a :=
  let ⟨_,k⟩ := h
  ⟨_, le_max_right .., k.mono (le_max_left ..) (le_max_left ..)⟩

def cj : KC →ₗ[K] KC where
  toFun := conj
  map_add' := map_add _
  map_smul' := conj_smul

private theorem combo (ha : SoftZ a) (hb : SoftZ b) (u v : KC) : SoftZ (u • a + v • b) :=
  (ha.const_smul u).add (hb.const_smul v)

private theorem sz : SoftZ (0 : Twin) := .zero

variable [ElemTheory] [ArcTheory] [IntegrationTheory] [LinChangeTheory] [KIPTheory]

theorem lifts_raw (ha : SoftZ a) (hb : SoftZ b) :
    Lifts (fun z : (K × K) × (K × K) => raw a b z.1.1 z.1.2 z.2.1 z.2.2) := by
  have e (θ φ τ ψ) : rotBoth θ φ τ ψ a = rot true τ ψ (rot false θ φ a) := rfl
  simp only [raw, e]
  exact lift_pairing hb ((compressed true).lifts
    ((compressed false).lifts (lift_const ha) LiftsOn.id.fst.fst LiftsOn.id.fst.snd)
    LiftsOn.id.snd.fst LiftsOn.id.snd.snd)

theorem even_field (ha : SoftZ a) (t s : K) :
    field d a t (-s) = field d a t s := by
  rw [field, field, avg_neg _ ha]

variable [GenericTheory]

theorem band_field (ha : Band p a) (t s : K) : Band p (field d a t s) :=
  avg_band d (avg_band _ ha s) t

theorem lift_field {f : X → Twin} {t s : X → K}
    (hf : LiftPacket f U) (ht : LiftsOn t U) (hs : LiftsOn s U) :
    LiftPacket (fun x => field d (f x) (t x) (s x)) U :=
  avg_lifts _ ht (avg_lifts _ hs hf)

theorem arc_field (hp : 0 ≤ p) {f : K → Twin} {t s : K → K}
    (hf : ∀ x ∈ delta, Band p (f x)) (af : Arc f)
    (ht : InDisc (2*p) t) (hs : InDisc (2*p) s) :
    Arc (fun x => field d (f x) (t x) (s x)) :=
  avg_arc _ hp (fun x hx => avg_band _ (hf x hx) _)
    (avg_arc _ hp hf af hs.arc hs.high) ht.arc ht.high

theorem filament (hp : 0 ≤ p) (ha : Band p a) (t : K) (z : Duo) :
    Filament (2*p) (fun s => field d a t s z) where
  lifts := lift_at (lift_field d (lift_const ha.softZ) (.const t) .id) z
  hol _ _ aa ma :=
    arc_field d hp (fun _ _ => ha) (.const a) (.const t) (.mk' aa ma) z

/-! ## Scalar shells -/

theorem regular (hp : 0 ≤ p) (ha : Band p a) (hb : SoftZ b) :
    Clean (2*p) (mixShell a b) := by
  rw [show mixShell a b = fun t s => kip2 b (field false a t s) from
    funext fun _ => funext fun _ => shell ha.softZ hb ..]
  refine ⟨lift_pairing hb (lift_field _ (lift_const ha.softZ) LiftsOn.id.fst LiftsOn.id.snd), ?_⟩
  intro y _ g ag mg
  exact arc_kip2 (.const b) (arc_field false hp (fun _ _ => ha) (.const a)
    (.mk' ag.fst (y := y.1) (fun _ h => (mem_disc.mp (mg h)).fst))
    (.mk' ag.snd (y := y.2) (fun _ h => (mem_disc.mp (mg h)).snd)))
    (fun _ _ => hb.integrableZ) (fun _ _ => (band_field _ ha ..).softZ.integrableZ)

theorem smooth_shell (ha : SoftZ a) (hb : SoftZ b) :
    SmoothZ (Function.uncurry (mixShell a b)) univ :=
  let ⟨_,hp,h⟩ := band' ha
  ⟨_,regular hp h hb⟩

theorem even (ha : SoftZ a) (hb : SoftZ b) :
    Bender.EvenShell (mixShell a b) := by
  intro t s
  simp only [shell ha hb, avg_neg _ (avg_soft _ ha s), avg_neg _ ha, and_self]

theorem price_shell (ha : SoftZ a) (hb : SoftZ b)
    (pa : Price m (knorm2 a)) (pb : Price n (knorm2 b)) (t s : K) :
    Price (m+n) (mixShell a b t s) := by
  rw [shell ha hb, add_comm]
  have h := avg_soft true ha s
  exact hb.integrableZ.price_kip2 (avg_soft _ h t).integrableZ pb
    (avg_price_norm _ h (avg_price_norm _ ha pa s) t)

/-! ## Symmetries -/

theorem swap (ha : SoftZ a) (hb : SoftZ b) (c : K) :
    koKip c (twSwap a) (twSwap b) = koKip c a b := by
  have e : mixShell (twSwap a) (twSwap b) = mixShell a b := by
    funext t s
    have h := avg_soft true ha s
    rw [shell (soft_twSwap ha) (soft_twSwap hb), shell ha hb, avg_twSwap _ ha,
      avg_twSwap _ h, kip2_twSwap hb (avg_soft _ h _)]
  rw [koKip, koKip, kip2_twSwap hb ha, e]

theorem reflect (ha : SoftZ a) (hb : SoftZ b) (c : K) :
    koKip c (mirRight a) (mirRight b) = koKip c a b := by
  have e : mixShell (mirRight a) (mirRight b) = Function.swap (mixShell a b) := by
    funext t s
    have h := avg_soft false ha s
    rw [Function.swap, shell (soft_mirRight ha) (soft_mirRight hb), shell ha hb,
      avg_reflect _ ha]
    rw [Bool.not_true, avg_reflect _ h, Bool.not_false, kip2_mirRight hb (avg_soft _ h _), avg_comm ha]
  have k (G) : koOp (Function.swap G) = koOp G := by
    funext t
    rw [koOp, koOp, add_comm]
  rw [koKip, koKip, kip2_mirRight hb ha, e, k]

theorem hermitian (ha : SoftZ a) (hb : SoftZ b) (c : K) :
    conj (koKip c a b) = koKip c b a := by
  have e : mixShell b a = fun t s => cj (mixShell a b t s) := by
    funext t s
    change _ = conj _
    rw [shell hb ha, shell ha hb, kip2_conj_symm,
      avg_kip _ (avg_soft _ hb _) ha, avg_kip _ hb (avg_soft _ ha _), avg_comm ha]
  obtain ⟨_,r⟩ := smooth_shell ha hb
  rw [koKip, koKip, map_add, conj_smul, kip2_conj_symm, conj_integralZ, e]
  exact congrArg (_ + ·) (integralZ_congr fun t _ => (koOp_linear r cj t).symm)

/-! ## Vector density -/

theorem kip_chop (hp : 0 ≤ p) (ha : Band p a) (hb : SoftZ b) (t : K) :
    kip2 b (chop d a t) = Peel.wing K.sin t (fun s => kip2 b (field d a t s)) := by
  let g z s := kipLinear (b z) (field d a t s z)
  change _ = Peel.wing _ _ (fun s => ∫ᶻ z, g z s)
  have f := filament d hp ha t
  rw [Peel.integral (p := 2*p)]
  · exact integralZ_congr (fun z _ => (Peel.linear ((f z).atPoint 0) (kipLinear (b z)) K.sin t).symm)
  · exact fun z _ => ((f z).hol 0).linear _
  · exact fun s _ => (hb.bilinear (band_field d ha t s).softZ kipLinear).integrableZ

theorem kip_density (hp : 0 ≤ p) (ha : Band p a) (hb : SoftZ b) (t : K) :
    kip2 b (density a t) = koOp (mixShell a b) t := by
  have y (s) : kip2 b (field true a t s) = mixShell a b s t := by
    rw [shell ha.softZ hb, avg_comm ha.softZ]; rfl
  have x (s) : kip2 b (field false a t s) = mixShell a b t s := (shell ha.softZ hb ..).symm
  rw [density, kip2_real_right, kip2_add_right, kip_chop _ hp ha hb, kip_chop _ hp ha hb]
  simp only [x, y]
  rfl

variable [FilterTheory] [TransferTheory]

theorem lift_chop (hp : 0 ≤ p) {f : X → Twin} {t : X → K}
    (bf : ∀ x ∈ U, Band p (f x)) (hf : LiftPacket f U)
    (lt : LiftsOn t U) (mt : MapsTo t U sectorZ.set) :
    LiftPacket (fun x => chop d (f x) (t x)) U := by
  have F : LiftPacket (fun y : X × K => field d (f y.1) (t y.1) y.2) (Prod.fst ⁻¹' U) :=
    lift_field d (lift_pull hf LiftsOn.id.fst (fun _ => id))
      (lt.comp LiftsOn.id.fst (fun _ => id)) LiftsOn.id.snd
  exact Peel.lifts (sphere (mul_nonneg zero_le_two hp))
    (fun y h => filament d hp (bf y.1 h) _ _)
    (fun y h s => congrFun (even_field d (bf y.1 h).softZ _ s) y.2)
    (F.comp ((LiftsOn.id.fst.fst.pair LiftsOn.id.snd).pair LiftsOn.id.fst.snd) (fun _ => id))
    (lt.comp LiftsOn.id.fst (fun _ => id)) (fun _ h => angle_in (mt h))

theorem arc_chop (hp : 0 ≤ p) {f : K → Twin} {z : K → Duo}
    (bf : ∀ x ∈ delta, Band p (f x)) (af : Arc f)
    (az : Arc z) {w : Duo} (mz : MapsTo z delta (disc p w))
    {t : K} (ht : t ∈ sectorZ.set) :
    Arc (fun x => chop d (f x) t (z x)) := by
  refine Peel.arc (sphere (mul_nonneg zero_le_two hp))
    (fun x h => filament d hp (bf x h) _ _)
    (fun x h s => congrFun (even_field d (bf x h).softZ _ s) _)
    ?_ (.const t) (fun _ _ => angle_in ht)
  intro s hs
  exact arc_diag (fun x y => field d (f x) t (s x) (z y))
    (fun x h => ((band_field _ (bf x h) _ _).hol w).arc az mz)
    (fun _ _ => arc_field d hp bf af (.const t) hs _)

theorem band_chop (hp : 0 ≤ p) (ha : Band p a) {t : K} (ht : t ∈ sectorZ.set) :
    Band p (chop d a t) where
  lifts := (lift_chop d hp (U := sectorZ.set) (fun _ _ => ha)
    (lift_const ha.softZ) .id (fun _ => id)).comp
    ((LiftsOn.const t).pair LiftsOn.id) (fun _ _ => ht)
  support z nz := by
    by_contra h
    have e (s) : field d a t s z = 0 :=
      not_ne_iff.mp (fun k => h ((band_field d ha t s).support z k))
    exact nz (by rw [chop, funext e, Peel.wing_zero])
  hol _ _ az mz := arc_chop d hp (fun _ _ => ha) (.const a) az mz ht

theorem price_chop (hp : 0 ≤ p) (ha : Band p a) (pa : Price m a)
    {t : K} (ht : t ∈ sectorZ.set) :
    Price (m-3*(2*p)) (chop d a t) :=
  have k := mul_nonneg zero_le_two hp
  fun z => Peel.price (sphere k) k (filament d hp ha t z)
    (fun s => congrFun (even_field _ ha.softZ _ s) z)
    (fun s => avg_price d (avg_soft _ ha.softZ _) (avg_price _ ha.softZ pa s) t z)
    (angle_in ht)

theorem band_density (hp : 0 ≤ p) (ha : Band p a) (t : K) (ht : t ∈ sectorZ.set) :
    Band p (density a t) :=
  ((band_chop _ hp ha ht).add (band_chop _ hp ha ht)).const_smul (2⁻¹:K)

theorem lift_density (hp : 0 ≤ p) {f : X → Twin} {t : X → K}
    (bf : ∀ x ∈ U, Band p (f x)) (hf : LiftPacket f U)
    (lt : LiftsOn t U) (mt : MapsTo t U sectorZ.set) :
    LiftPacket (fun x => density (f x) (t x)) U :=
  (LiftsOn.const (2⁻¹:K)).smul
    ((lift_chop false hp bf hf lt mt).add (lift_chop true hp bf hf lt mt))

theorem lift_density_one (hp : 0 ≤ p) (ha : Band p a) : LiftPacket (density a) sectorZ.set :=
  lift_density hp (fun _ _ => ha) (lift_const ha.softZ) .id (fun _ => id)

/-! ## Output and identification -/

theorem band_output (hp : 0 ≤ p) (ha : Band p a) (c : K) : Band p (output c a) :=
  (ha.const_smul c).add (band_integral (band_density hp ha) (lift_density_one hp ha))

theorem soft_output (ha : SoftZ a) (c : K) : SoftZ (output c a) :=
  let ⟨_,hp,h⟩ := band' ha
  (band_output hp h c).softZ

theorem kip_output (ha : SoftZ a) (hb : SoftZ b) (c : K) :
    kip2 b (output c a) = koKip c a b := by
  obtain ⟨_,hp,h⟩ := band' ha
  rw [output, kip2_add_right, kip2_real_right,
    kip_integral hb (band_density hp h) (lift_density_one hp h)]
  simp_rw [kip_density hp h hb]
  rfl

/-- Identify the abstract vector form with its pointwise formula. -/
theorem identify (ha : SoftZ a) (c : K) : koTwin c a = output c a := by
  have sat : SoftZ (koTwin c a) ∧ ∀ b, SoftZ b → kip2 b (koTwin c a) = koKip c a b := by
    unfold koTwin
    have e : ∃ w, SoftZ w ∧ ∀ b, SoftZ b → kip2 b w = koKip c a b :=
      ⟨_,soft_output ha c, fun _ hb => kip_output ha hb c⟩
    exact Classical.epsilon_spec e
  exact sat.1.kip2_ext (soft_output ha c) (fun b hb => (sat.2 b hb).trans (kip_output ha hb c).symm)

theorem kip_twin (ha : SoftZ a) (hb : SoftZ b) (c : K) :
    kip2 b (koTwin c a) = koKip c a b := by rw [identify ha, kip_output ha hb]

theorem soft (ha : SoftZ a) (c : K) : SoftZ (koTwin c a) := by rw [identify ha]; exact soft_output ha c

theorem anti_right (ha : SoftZ a) (c : K) : CAntiOn SoftZ (koKip c a) where
  zero := by rw [← kip_twin ha sz, kip2_zero_left]
  combo hx hy u v := by
    rw [← kip_twin ha (combo hx hy u v), kip2_add_left, kip2_smul_left, kip2_smul_left,
      kip_twin ha hx, kip_twin ha hy]
    rfl

theorem flip_kip (ha : SoftZ a) (hb : SoftZ b) (c : K) :
    koKip c a b = kip2 (koTwin c b) a := by
  rw [← hermitian hb ha, ← kip_twin hb ha, kip2_conj_symm]

theorem lin_left (hb : SoftZ b) (c : K) : CLinOn SoftZ (fun a => koKip c a b) where
  zero := by rw [flip_kip sz hb, kip2_zero_right]
  combo hx hy u v := by
    rw [flip_kip (combo hx hy u v) hb, kip2_add_right, kip2_smul_right, kip2_smul_right,
      flip_kip hx hb, flip_kip hy hb]
    rfl

theorem lin (c : K) : CLinOn SoftZ (koTwin c) where
  zero := (soft sz c).kip2_ext sz (fun b hb => by
    rw [kip_twin sz hb, flip_kip sz hb, kip2_zero_right, kip2_zero_right])
  combo hx hy u v := by
    have h := combo hx hy u v
    refine (soft h c).kip2_ext (combo (soft hx c) (soft hy c) u v) (fun b hb => ?_)
    rw [kip_twin h hb, kip2_add_right, kip2_smul_right, kip2_smul_right,
      kip_twin hx hb, kip_twin hy hb]
    exact (lin_left hb c).combo hx hy u v

theorem price_twin (hp : 0 ≤ p) (ha : Band p a) {c : K} (hc : Price 0 c) (pa : Price m a) :
    Price (m-8*p) (koTwin c a) := by
  rw [identify ha.softZ]
  intro z
  refine ((hc.smul (pa z)).mono (by aprice [hp])).add
    ((price_integralZ_finite angle_mass (lift_at (lift_density_one hp ha) z)
      (fun t ht => (show Price 0 (2⁻¹:K) by zprice []).smul
        ((price_chop false hp ha pa ht z).add (price_chop true hp ha pa ht z)))).mono
      (by aprice [hp]))

theorem arc_twin {f : K → Twin} (bf : ∀ x ∈ delta, Band p (f x)) (af : Arc f) (c : K) :
    Arc (fun x => koTwin c (f x)) := by
  have hp := le_max_left 0 p
  have g := fun x h => (bf x h).mono (le_max_right 0 _) (le_max_right 0 _)
  refine Arc.congr ?_ (fun x h => (identify (bf x h).softZ c).symm)
  intro z
  refine ((Arc.const c).smul (af z)).add (arc_integralZ_finite (fun t ht => ?_)
    (fun x h => lift_at (lift_density_one hp (g x h)) z))
  have a d := arc_chop d hp g af (.const z) (fun _ _ => mem_disc_self) ht
  exact (Arc.const (2⁻¹:K)).smul ((a false).add (a true))

theorem lifts_twin {f : X → Twin} (bf : ∀ x ∈ U, Band p (f x)) (hf : LiftPacket f U) (c : K) :
    LiftPacket (fun x => koTwin c (f x)) U := by
  have l : LiftPacket (fun x => density (f x.1) x.2) (U ×ˢ sectorZ.set) :=
    lift_density (U := U ×ˢ sectorZ.set) (t := Prod.snd) (f := fun x => f x.1) (le_max_left 0 p)
      (fun x h => (bf x.1 h.1).mono (le_max_right 0 _) (le_max_right 0 _))
      (lift_pull hf LiftsOn.id.fst (fun _ h => h.1)) LiftsOn.id.snd (fun _ h => h.2)
  have lo : LiftPacket (fun x => output c (f x)) U :=
    ((LiftsOn.const c).smul hf).add (lift_integral (μ := sectorZ) (f := fun x => density (f x.1) x.2) l)
  exact lo.congr (fun x h => congrFun (identify (bf x.1 h).softZ c).symm x.2)

theorem laws : KoLaws where
  lifts_raw := lifts_raw
  regular_mixShell := regular
  smooth_mixShell := smooth_shell
  even_mixShell := even
  price_mixShell ha hb _ _ pa pb := price_shell ha hb pa pb
  smooth_kernel ha hb :=
    let ⟨_,hp,h⟩ := band' ha
    Peel.smooth (sphere (mul_nonneg zero_le_two hp)) (regular hp h hb) (even ha hb)
  swap := swap
  reflect := reflect
  hermitian := hermitian
  lin_left := lin_left
  anti_right := anti_right
  kip := kip_twin
  soft := soft
  band hp ha c := by rw [identify ha.softZ]; exact band_output hp ha c
  price hp ha _ hc _ pa := price_twin hp ha hc pa
  lin := lin
  arc := arc_twin
  lifts := lifts_twin

end Engine
end

section
open ZoomCalc

/-! ## Mixer theory -/

variable [TransferTheory] [FilterTheory] [GenericTheory] [IntegrationTheory]
  [ElemTheory] [ArcTheory] [LinChangeTheory] [KIPTheory]
  [PhaseTheory] [RotateTheory] [InstallTheory]

theorem model [Zoom] : ModelLaws where
  smooth_bent ha hb k η := Bender.smooth_pull k η (Engine.smooth_shell ha hb)
  even_bent ha hb k η := Bender.even_pull k η (Engine.even ha hb)
  price_sub ha hb _ _ pa pb k η _ hη _ pη pc :=
    Bender.price_sub Engine.laws ha hb pa pb k hη pη pc
      (Peel.smooth_haze
        (Bender.smooth_pull k η (Engine.smooth_shell ha hb))
        (Bender.even_pull k η (Engine.even ha hb))).liftsOn
  axis_tail hp _ _ _ _ ha hu hv _ _ hx hy _ hb _ _ pa pb _ _ hη hT leT _ pT t :=
    Weak.Tail.axis (S := ⟨_, _, _, _, _, _, _, hp, hu, hv, ha⟩)
      hx hy hb pa pb hη hT leT pT t

theorem theory : MixerTheory where
  rotation_laws := Sweep.laws
  ko_laws := Engine.laws
  bend_laws := Bender.laws
  model_laws := model
  regular_fog := Peel.regular_fog
  smooth_haze := Peel.smooth_haze
  lifts_fog := Peel.lifts_fog

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Pack.Mixer.theory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Mixer
