module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Sun.Zenith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Sun.Hour
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Road.WaveSpectra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.Card

/-!
# Axial and spectator multipliers

A field (complexification of an optical film on optical phase space)
may have a complicated axial spectrum at one end of its strip and a
short joint stamp/axial spectrum at the other. Use uniform operators
on it without having to make sharp decisions separating regions.

* Kernel methods for projections and axial primitive.
* Wear conditions down to leap of the axial primitive on the East.
* Patterns: how symmetry and support propagate.
* Moving derivatives into pocket chambers.
* Screening on short spectra.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Sun

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra
open scoped ComplexConjugate

variable [Zoom]

abbrev Color := Param → Pt → KC
abbrev Duo := K × K

/-- Either average a turn, or take the mean-zero primitive
(multiplier `1/(i n)`, as for angular frequencies). -/
inductive DialOp
  | average
  | primitive

namespace DialOp

open Classical

def tone (j : K) : DialOp → KC
 | average => if j = 0 then 1 else 0
 | primitive => (KC.I * ↑j)⁻¹

def weight (t : K) : DialOp → KC
 | average => 1
 | primitive => ↑(K.pi * (2*t-1))

variable (m : DialOp)

theorem lifts : Lifts (fun t => m.weight t) := by
  cases m
  · exact .const _
  · exact ((LiftsOn.const _).mul (((LiftsOn.const _).mul .id).sub (.const _))).ofK

theorem price {t : K} (h : t ∈ unitZ.set) : Price 0 (m.weight t) := by
  rw [unitZ_set_k] at h
  cases m
  · exact Price.one
  · apply Price.ofK; zprice +sign [h.1,h.2]

theorem intmul {α : Type} (μ : MeasureZ α) (f : α → KC) (c : KC) :
    ∫ᶻ x, c * f x ∂μ = c * integralZ μ f :=
  (map_integralZ μ f (LinearMap.mul K KC c)).symm

section
variable [IntegrationTheory]

private theorem zero_int : ∫ᶻ x, primitive.weight x ∂unitZ = 0 := by
  let f (x : K) : KC := ↑(K.pi*x*(x-1))
  change integralZ (boxZ 0 1) _ = _
  rw [integralZ_eq_sub (f := f)]
  · simp [f]
  · exact ((LiftsOn.const _).mul .id |>.mul (.sub .id (.const _))).ofK
  · exact primitive.lifts.mono (Set.subset_univ _)
  · intro x _
    refine HasDifZ.linear (f := fun t => K.pi*t*(t-1)) (a := K.pi*(2*x-1)) ?_ (Algebra.linearMap K KC)
    convert! ((HasDifZ.const K.pi).mul .id).mul (HasDifZ.id.sub (.const 1)) using 1
    ring

variable [FourierTheory] [ElemTheory]

theorem receipt {j} (hj : IntK j) :
    ∫ᶻ x, m.weight x * waveZ j x ∂unitZ = m.tone j := by
  have i := cartInt_k.mpr hj
  cases m
  · simp only [weight,one_mul,unitZ_waveZ i,tone]; split_ifs <;> rfl
  by_cases e : j = 0
  · subst j
    simpa [tone] using zero_int
  let c : KC := KC.I * ↑j
  suffices h : (∫ᶻ x, (waveZ j x + c * (primitive.weight x * waveZ j x)) ∂unitZ) = 1 by
    rw [integralZ_add,unitZ_waveZ i,ite_eq_right e,zero_add,intmul] at h
    exact eq_inv_of_mul_eq_one_right h
  have l : Lifts (waveZ j) := by
    change Lifts (fun x => waveZ j x)
    simp only [waveZ,pairZ_k]; exact ((LiftsOn.const _).mul .id).wave
  let f (x : K) := ((x:KC) - 2⁻¹) * waveZ j x
  change integralZ (boxZ 0 1) _ = _
  rw [integralZ_eq_sub (f := f)]
  · have d := periodicZ_waveZ i 0 1 (cartInt_k.mpr IntK.one)
    simp only [zero_add] at d
    simp [f,d]
  · exact (LiftsOn.id.ofK.sub (.const _) |>.mul l).mono (Set.subset_univ _)
  · exact (l.add ((LiftsOn.const _).mul (primitive.lifts.mul l))).mono (Set.subset_univ _)
  · intro x _
    have t : HasDifZ (fun x : K => (x:KC)) x 1 ↑(1:K) :=
      HasDifZ.id.linear (Algebra.linearMap K KC)
    simp only [f,waveZ,pairZ_k,weight]
    convert! (t.sub (.const _)).mul (((HasDifZ.const j).mul .id).wave) using 1
    simp [c]
    ring

end

section Filter

variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable [IntegrationTheory]

variable [GenericAPI.FubiniTheory]

theorem comm {f : A → K → KC} (l : Lifts (Function.uncurry f)) (a : A) :
    fourierCoeffZ (fun x => ∫ᶻ t, f x t ∂unitZ) a =
      ∫ᶻ t : K, fourierCoeffZ (fun x => f x t) a ∂unitZ := by
  simp only [fourierCoeffZ_apply, smul_eq_mul, ← intmul]
  refine integralZ_swap_finite ?_
  exact ((((LiftsOn.const _).pairZ LiftsOn.id.fst).wave).mul l).mono (Set.subset_univ _)

variable [FourierTheory] [ElemTheory]

/-- Fourier multiplier rule for convolution in a subcircle. -/
theorem symbol {f : A → KC} (l : Lifts f) (p : PeriodicZ f)
    {φ : K → A} (lφ : Lifts φ)
    {k : A} (i : CartInt k) {j : K} (h : IntK j) (ray : ∀ x, waveZ k (φ x) = waveZ j x) :
    fourierCoeffZ (fun x => ∫ᶻ t, m.weight t * f (x + φ t) ∂unitZ) k =
      m.tone j * fourierCoeffZ f k := by
  rw [comm]
  · have e (t) : fourierCoeffZ (fun x => m.weight t * f (x + φ t)) k =
        fourierCoeffZ f k * (m.weight t * waveZ j t) := by
      rw [show (fun x => m.weight t * f (x + φ t)) = (fun x => m.weight t • f (x + φ t)) from rfl,
        fourierCoeffZ_smul, fourierCoeffZ_translate l p _ i, ray, smul_eq_mul, smul_eq_mul]
      ring
    simp only [e, intmul, m.receipt h]
    rw [mul_comm]
  · exact (m.lifts.comp LiftsOn.id.snd (fun _ _ => trivial)).mul
      (l.comp (LiftsOn.id.fst.add (lφ.comp LiftsOn.id.snd (fun _ _ => trivial)))
        (fun _ _ => trivial))
end Filter
end DialOp

/-! ## Scroll on film parameters -/

def ink (ζ : K) : Param := (0,Pi.single 1 ζ)
def veil (t : K) : Param := (t,0)

theorem ink_add (u v) : ink (u+v) = ink u + ink v := by simp [ink,Pi.single_add]
@[simp] theorem ink_zero : ink 0 = 0 := by simp [ink]

section

variable (q : K)

def trail (x : Duo) : Param := (q*x.2, Pi.single 1 (2*K.pi*x.1))

@[simp] theorem trail_zero : trail q 0 = 0 := by simp [trail]

theorem trail_add (x y) : trail q (x+y) = trail q x + trail q y := by
  simp [trail,mul_add,Pi.single_add]

theorem lifts_trail : Lifts (trail q) :=
  (LiftsOn.mul (.const _) LiftsOn.id.snd).pair (.pi fun i => by
    simp only [Pi.single_apply]
    by_cases e : i = 1
    · simp only [ite_eq_left e]; exact .mul (.const _) LiftsOn.id.fst
    · simp only [ite_eq_right e]; exact .const _)

def stripe (f : Color) (τ : Param) (z : Pt) (ζ : K) := f (τ + ink ζ) z

/-- Orbit along the scroll. -/
def ray (f : Color) (τ : Param) (z : Pt) (x : Duo) := f (τ + trail q x) z

@[simp] theorem ray_zero (f τ z) : ray q f τ z 0 = f τ z := by simp [ray]

theorem ray_add (f τ z x y) : ray q f τ z (x+y) = ray q f (τ + trail q y) z x := by
  rw [ray,trail_add,add_comm (trail q x),←add_assoc]; rfl

inductive Axis | axial | stamp

namespace Axis

def run (x : K) : Axis → Duo
  | axial => (x,0)
  | stamp => (0,x)

def read (x : Duo) : Axis → K
  | axial => x.1
  | stamp => x.2

variable (a : Axis)

theorem lifts : Lifts (fun x => a.run x) := by
  cases a
  · exact .pair .id (.const _)
  · exact .pair (.const _) .id

theorem reads {k} (i : CartInt k) : IntK (a.read k) := by
  cases a
  · exact cartInt_k.mp (cartInt_prod.mp i).1
  · exact cartInt_k.mp (cartInt_prod.mp i).2

theorem wave (k x) : waveZ k (a.run x) = waveZ (a.read k) x := by
  cases a <;> simp [read,run,waveZ,pairZ_prod,pairZ_k]

theorem long (x) : trail q (axial.run x) = ink (2*K.pi*x) := by
  simp [trail,run,ink]

theorem short (x) : trail q (stamp.run x) = veil (q*x) := by
  simp [trail,run,veil]

end Axis

/-- Convolution along one axis. -/
def swivel (a : Axis) (m : DialOp) (f : Color) : Color :=
  fun τ z => ∫ᶻ x, m.weight x * ray q f τ z (a.run x) ∂unitZ

variable (a : Axis) (m : DialOp) {f : Color} {τ : Param} {z : Pt}

theorem swivel_ray (x) :
    ray q (swivel q a m f) τ z x =
      ∫ᶻ t, m.weight t * ray q f τ z (x + a.run t) ∂unitZ := by
  simp [ray,swivel,trail_add,add_assoc]

/-- Pointwise respecting scalar correspondences of orbits.
Use this to get cyclic, calm, pose, station-zero facts. -/
def Tracks (f g : Color) (τ σ : Param) (z y : Pt) (u : KC) :=
  (∀ x, ray q f τ z x = u * ray q f σ y x) →
    g τ z = u * g σ y

def Follows (f g : Color) :=
  ∀ τ σ z y u, Tracks q f g τ σ z y u

variable {q}

theorem follows_swivel : Follows q f (swivel q a m f) := by
  intro τ σ z y u e
  simp only [swivel,e,mul_left_comm _ u,DialOp.intmul]

/-- Lifts with parameters. -/
def Raises (f : Color) (s : Set Pt) :=
  LiftsOn (Function.uncurry f) (Set.univ ×ˢ s)

variable {s : Set Pt}

theorem Raises.ray (l : Raises f s) (hz : z ∈ s) : Lifts (ray q f τ z) :=
  l.comp ((LiftsOn.add (.const _) (lifts_trail _)).pair (.const _))
    (fun _ _ => ⟨trivial,hz⟩)

variable [IntegrationTheory] [GenericTheory]

theorem Raises.swivel (l : Raises f s) : Raises (swivel q a m f) s := by
  show LiftsOn (fun z : Param × Pt => ∫ᶻ x, _ ∂unitZ) _
  refine LiftsOn.integralZ_finite ?_
  refine (m.lifts.comp LiftsOn.id.snd (fun _ _ => trivial)).mul ?_
  exact l.comp ((LiftsOn.id.fst.fst.add ((lifts_trail _).comp
    (a.lifts.comp LiftsOn.id.snd (fun _ _ => trivial)) (fun _ _ => trivial))).pair
      LiftsOn.id.fst.snd) (fun _ hx => ⟨trivial,hx.1.2⟩)

theorem price_swivel (l : Lifts (ray q f τ z)) {p}
    (h : ∀ x, Price p (ray q f τ z x)) : Price p (swivel q a m f τ z) := by
  rw [← zero_add p]
  exact price_integralZ_finite (by rw [unitZ_mass]; exact Price.one)
    ((m.lifts.mul (l.comp a.lifts (fun _ _ => trivial))).mono (Set.subset_univ _))
    (fun _ hx => by simpa only [zero_add] using (m.price hx).mul (h _))

omit [GenericTheory] in
theorem hol_swivel (l : ∀ z ∈ s, Lifts (ray q f τ z)) (h : ∀ τ, Hol (f τ) s) :
    Hol (swivel q a m f τ) s :=
  fun _ b d => arc_integralZ_finite (fun _ _ => (Arc.const _).mul (h _ b d))
    fun _ hx => (m.lifts.mul ((l _ (d hx)).comp a.lifts (fun _ _ => trivial))).mono
      (Set.subset_univ _)

variable [FourierTheory] [ElemTheory]

theorem coeff_swivel (l : Lifts (ray q f τ z)) (p : PeriodicZ (ray q f τ z))
    {k} (i : CartInt k) :
    fourierCoeffZ (ray q (swivel q a m f) τ z) k =
      m.tone (a.read k) * fourierCoeffZ (ray q f τ z) k := by
  rw [funext (swivel_ray _ _ _)]
  exact m.symbol l p a.lifts i (a.reads i) (a.wave _)

open Fan.Card

/-- Effect on the fan axial stripe. -/
theorem long_coeff (h : Regular (stripe f τ z)) {j} (hj : IntK j) :
    coeff (stripe (swivel q .axial m f) τ z) j = m.tone j * coeff (stripe f τ z) j := by
  have r (x : K) : beat (stripe (swivel q .axial m f) τ z) x =
      ∫ᶻ t, m.weight t * beat (stripe f τ z) (x+t) ∂unitZ := by
    simp only [beat,stripe,swivel,ray,Axis.long,mul_add,ink_add,add_assoc]
  change fourierCoeffZ (beat (stripe (swivel q .axial m f) τ z)) j = _
  rw [funext r]
  exact m.symbol h.lifts_beat h.periodic LiftsOn.id (cartInt_k.mpr hj) hj (fun _ => rfl)

omit [ElemTheory] [FourierTheory] in
theorem long_regular (h : Regular (stripe f τ z)) :
    Regular (stripe (swivel q .axial m f) τ z) := by
  have r (x) : stripe (swivel q .axial m f) τ z x =
      ∫ᶻ t, m.weight t * stripe f τ z (x + 2*K.pi*t) ∂unitZ := by
    simp only [stripe,swivel,ray,Axis.long,ink_add,add_assoc]
  rw [funext r]
  refine ⟨fun x u hu => ?_, LiftsOn.integralZ_finite ?_⟩
  · simp only [add_right_comm x u, h.turn _ hu]
  · exact (m.lifts.comp LiftsOn.id.snd (fun _ _ => trivial)).mul (h.lifts.comp
      (LiftsOn.id.fst.add (.mul (.const _) LiftsOn.id.snd)) (fun _ _ => trivial))

theorem long_primitive (h : Regular (stripe f τ z)) :
    Primitive (stripe (swivel q .axial .primitive f) τ z) (stripe f τ z) :=
  ⟨long_regular _ h,fun i => by rw [long_coeff _ h i, DialOp.tone,div_eq_mul_inv,mul_comm]⟩

theorem long_average (h : Regular (stripe f τ z)) :
    stripe (swivel q .axial .average f) τ z = fun _ => coeff (stripe f τ z) 0 :=
  (long_regular _ h).unique (.const _) fun _ i => by
    rw [long_coeff _ h i, DialOp.tone, coeff_const _ i]
    split
    · next e => rw [e,one_mul]
    · exact zero_mul _

theorem paint_long {b : Fan.Card} {k} (h : b.Paint k s (stripe f τ)) :
    b.Paint k s (stripe (swivel q .axial m f) τ) :=
  h.schur (fun j _ => m.tone j) (fun _ _ => .const _)
    (fun _ hz => long_regular _ (h.regular _ hz))
    (fun _ hz _ => long_coeff _ (h.regular _ hz))

def FlatStamp (f : Color) (z : Pt) : Prop :=
  ∀ τ s, f (τ + veil s) z = f τ z

omit [GenericTheory] [ElemTheory] [IntegrationTheory] [FourierTheory] in
theorem FlatStamp.average (h : FlatStamp f z) :
    swivel q .stamp .average f τ z = f τ z := by
  simp [swivel,DialOp.weight,ray,Axis.short,h τ,integralZ_const,unitZ_mass]

end

/-! ## Common conditions on packets

Together with the observations on the full strip and on the East,
*before* enforcing the station spectrum. -/

open Fan.Card

variable [Request] [Design] [Forecast] (c : Chance)

def Hot := {z ∈ ribbon c | East c (depth c z.1)}
abbrev fee (z : Pt) := driftFee c (depth c z.1)

/-- Normalize away the initial axial angle. -/
def Base (τ : Param) := τ.2 1 = 0

/-- Postcard attached to each East disc and base parameter. -/
structure Badge where
  lamp : E.Place.Lamp
  card : Param → Pt → Fan.Card
  printed {τ z} : z ∈ Hot c → Base τ →
    (card τ z).Printed (allowance c.y) lamp c.b z.1 (fee c z) c.db
  price : ExactPrice (0.4*c.db) lamp.h

/-- Required periods. -/
inductive Pause (x : K) : Param → Prop
 | cyclic {a} : Beat .merged c.y.time c.mz a → Pause x (0,still a)
 | calm (ζ) : Calm c x → Pause x (ink ζ)
 | east (t) : East c x → Pause x (veil t)

variable {c}

/-- Width through the East and ordinary width on the strip.
`n`: literal word length budget for the fan records. -/
structure Wear (b : Badge c) (n : ℕ) (f : Color) : Prop where
  lifts : Raises f (ribbon c)
  wide {z} : z ∈ ribbon c → ∀ τ, Hol (f τ) (disc (baud c) z)
  rest {z d} : z ∈ ribbon c → Pause c (depth c z.1) d → ∀ τ, f (τ+d) z = f τ z
  paint {z τ} : z ∈ Hot c → Base τ → (b.card τ z).Paint n (disc (fee c z) z) (stripe f τ)

omit [Request] [Design] [Forecast] in
theorem base_exists (τ : Param) : ∃ σ ζ, Base σ ∧ τ = σ + ink ζ :=
  ⟨τ - ink (τ.2 1), τ.2 1, by simp [Base,ink],(sub_add_cancel _ _).symm⟩

variable {b : Badge c} {z : Pt} {τ : Param}

theorem Step.pause {x y d} (s : Step x y) : Pause c x d → Pause c y d
 | .cyclic h => .cyclic h
 | .calm _ h => .calm _ (s.calm h)
 | .east _ h => .east _ (s.east h)

theorem Clock.hot (h : Clock c) (hz : z ∈ Hot c) :
    disc (fee c z) z ⊆ Hot c :=
  fun _ hy => ⟨h.disc_fan hz.1 hy,(h.step_east' hz.1 hy).east hz.2⟩

theorem Badge.coherent (b : Badge c) (hz : z ∈ Hot c) (p : Base τ) :
    (b.card τ z).Coherent (allowance c.y) (disc (fee c z) z.1) :=
  (b.printed hz p).toCoherent

def flip (f : Color) : Color := fun τ z => conj (f τ z)
def diff (f : Color) (v : Pt) : Color := fun τ z => difZ (f τ) z v
def plain (u : Pt → KC) : Color := fun _ => u

namespace Wear

variable {m n : ℕ} {f g : Color}
variable (hf : Wear b m f)
include hf

theorem flat (hz : z ∈ Hot c) : FlatStamp f z :=
  fun τ _ => hf.rest hz.1 (.east _ hz.2) τ

theorem mono (le : m ≤ n) : Wear b n f :=
  { hf with paint := fun hz p => (hf.paint hz p).widen (b.coherent hz p) le }

theorem add (hg : Wear b m g) : Wear b m (f+g) :=
  ⟨LiftsOn.add hf.lifts hg.lifts,
    fun hz τ => (hf.wide hz τ).add (hg.wide hz τ),
    fun hz d τ => congrArg₂ (· + ·) (hf.rest hz d τ) (hg.rest hz d τ),
    fun hz p => (hf.paint hz p).add (hg.paint hz p)⟩

theorem flip : Wear b m (flip f) :=
  ⟨LiftsOn.conj hf.lifts,
    fun hz τ => (hf.wide hz τ).linear (starLinearEquiv K).toLinearMap,
    fun hz d τ => congrArg _ (hf.rest hz d τ),
    fun hz p => (hf.paint hz p).conj (b.coherent hz p)⟩

theorem congr (h : Clock c) (e : ∀ τ, ∀ z ∈ ribbon c, f τ z = g τ z) : Wear b m g :=
  ⟨LiftsOn.congr hf.lifts (fun _ hz => e _ _ hz.2),
    fun hz τ => (hf.wide hz τ).congr (fun _ hy => e _ _ (h.disc_ribbon hz hy)),
    fun hz d τ => by rw [←e _ _ hz,←e _ _ hz,hf.rest hz d],
    fun hz p => (hf.paint hz p).congr (fun _ hy => funext fun _ => e _ _ (h.disc_fan hz.1 hy))⟩

variable [FourierTheory]

omit hf in
theorem plain {u} (l : LiftsOn u (ribbon c))
    (w : ∀ z ∈ ribbon c, Hol u (disc (baud c) z))
    (e : ∀ z ∈ Hot c, Hol u (disc (fee c z) z)) : Wear b n (plain u) :=
  ⟨l.comp LiftsOn.id.snd (fun _ hz => hz.2),fun hz _ => w _ hz,
   by intros; rfl,fun hz p => Raw.scalar (b.coherent hz p) (e _ hz)⟩

variable [IntegrationTheory]

theorem mul (hg : Wear b n g) (cap : m+n ≤ allowance c.y) : Wear b (m+n) (f*g) :=
  ⟨LiftsOn.mul hf.lifts hg.lifts,
    fun hz τ => (hf.wide hz τ).mul (hg.wide hz τ),
    fun hz d τ => congrArg₂ (· * ·) (hf.rest hz d τ) (hg.rest hz d τ),
    fun hz p => (hf.paint hz p).mul (hg.paint hz p) (b.coherent hz p) cap⟩

variable [ElemTheory] [GenericTheory]

theorem axial (h : Clock c) (q k) : Wear b m (swivel q .axial k f) :=
  ⟨hf.lifts.swivel _ _,
    fun hz τ => hol_swivel _ _ (fun _ hy => hf.lifts.ray (h.disc_ribbon hz hy)) (hf.wide hz),
    fun hz d τ => by
      rw [swivel,swivel]
      simp only [ray,add_right_comm τ _ (trail q _),hf.rest hz d],
    fun hz p => paint_long k (hf.paint hz p)⟩

omit [FourierTheory] [ElemTheory] in
theorem stamp (h : Clock c) (q) : Wear b m (swivel q .stamp .average f) :=
  ⟨hf.lifts.swivel _ _,
    fun hz τ => hol_swivel _ _ (fun _ hy => hf.lifts.ray (h.disc_ribbon hz hy)) (hf.wide hz),
    fun hz d τ => by
      rw [swivel,swivel]
      simp only [ray,add_right_comm τ _ (trail q _),hf.rest hz d],
    fun hz p => (hf.paint hz p).congr
      (fun _ hy => funext fun _ => (hf.flat (h.hot hz hy)).average.symm)⟩

omit [GenericTheory] in
theorem diff [TransferTheory] [FilterTheory] [ArcTheory] (h : Clock c) (v) :
    Wear b m (diff f v) where
  lifts :=
    LiftsOn.difZ_family (f := fun z : Param × Pt => f z.1)
      (r := baud c)
      (LiftsOn.comp hf.lifts (.pair LiftsOn.id.fst.fst LiftsOn.id.snd)
        (fun _ hx => ⟨trivial,h.disc_ribbon hx.1.2 hx.2⟩))
      (fun _ hx => hf.wide hx.2 _) LiftsOn.id.snd (.const _)
  wide hz τ := (hf.wide hz τ).hol_difZ_const (.disc ..) _
  rest {z _} hz d τ := by
    refine difZ_congr ?_ v
    filter_upwards [mem_nhdsZ.mpr (.disc (baud c) z)] with y hy
    exact hf.rest (h.disc_ribbon hz hy) ((h.step_baud' hz hy).pause d) τ
  paint hz p :=
    (hf.paint hz p).dif (b.coherent hz p) Hol.id.fst
      (fun _ hy => (mem_disc.mp hy).fst) (.disc ..) v

end Wear

/-! ## East: divisor for an arbitrary fan postcard -/

abbrev vector (c : Chance) := Plate.charVec (pilot c.b.gCart)

def swish (c : Chance) (s : Color) : Color :=
  fun τ z => difZ (s τ) z (vector c z)

def royaltyRate (b : Badge c) (z : Pt) :=
  b.lamp.h * Coin.fan.pay c z

/-- The part of the divisor for stamp-independent oscillations. -/
def bonus (b : Badge c) (f : Color) : Color :=
  fun τ z => royaltyRate b z • f τ z

open Geo Geo.Meridian T.Glide

section

variable [IntegrationTheory] [FourierTheory] [ElemTheory] [GenericTheory]

omit [Request] [Design] [Forecast] [IntegrationTheory] [FourierTheory] [ElemTheory] [GenericTheory] in
private theorem pair {r} {X Y : Posn} {p q : Mom}
    (x : Y ∈ disc r X) (y : q ∈ disc r p) : (Y,q) ∈ disc r (X,p) := High.pair x y

variable {F : Color} {n : ℕ} (q : K)

local notation "D" => disc (fee c z)
local notation "ψ" => swivel q Axis.axial DialOp.primitive F

namespace Wear

variable (hf : Wear b n F)
include hf

/-- Leap applied at current site while varying the momentum. -/

private theorem leap (hz : z ∈ Hot c) (base : Base τ)
    {u} (hu : u ∈ c.b.pocketBand) (e : c.b.pocketChart u = z.1) {a}
    (pr : ∀ τ, ∀ y ∈ D z, Price a (F τ y))
    {p} (hp : p ∈ D z.2) (ζ : K) :
    Price (a + fee c z + c.db) (ψ (τ + ink ζ) (z.1,p)) ∧
    ∀ {M}, E.Place.Lamp.Triad (c.b.gPocket u) M → ∀ {v}, Price 0 v →
      Price (a + 0.29*c.db)
        (pitch b.lamp c.b M • difZ (fun X => ψ (τ + ink ζ) (X,p)) z.1
            (difZ c.b.pocketChart u (Matrix.mulVec M v)) -
          (v 0 - v 3) •
            (F (τ + ink ζ) (z.1,p) - swivel q .axial .average F (τ + ink ζ) (z.1,p))) := by
  have t := hf.paint hz base
  rw [show swivel q .axial .average F (τ + ink ζ) (z.1,p) =
      coeff (stripe F τ (z.1,p)) 0 from
    congrFun (long_average (q := q) (t.regular _ (pair mem_disc_self hp))) ζ]
  have k : (b.card τ z).Leap .. := (b.printed hz base).leap hu (by rw [e]; exact mem_disc_self)
  unfold Leap at k; rw [e] at k
  exact k (g := fun X => stripe ψ τ (X,p)) (t.comp (Hol.id.pair (.const p))
      (fun _ hx => pair hx hp))
    (fun _ hx => long_primitive (t.regular _ (pair hx hp))) (fun _ hx _ => pr _ _ (pair hx hp)) ζ

open Yard

variable [ArcTheory] [Silo.Warden.LowTheory]

private theorem pocket (h : Clock c) (hz : z ∈ Hot c) {a}
    (pr : ∀ τ, ∀ y ∈ D z, Price a (F τ y)) (τ) :
    Price (a + 0.3*c.db) (swish c ψ τ z - difZ (ψ τ) z ((vector c z).1,0)) := by
  obtain ⟨τ,ζ,p,rfl⟩ := base_exists τ
  let σ := τ + ink ζ
  have k : Wear b n ψ := hf.axial h q _
  have w := (k.wide hz.1 σ).at_disc mem_disc_self
  rw [swish,←w.difZ_dir_sub]
  let v := (vector c z).2
  rw [show vector c z - ((vector c z).1,0) = (0,v) by simp [v,Prod.ext_iff],
    ← (((HasDifZ.const (x := z.2) (v := v) z.1).pair HasDifZ.id).comp w).difZ]
  have hc : Hol (fun p => ψ σ (z.1,p)) (D z.2) :=
    ((k.paint hz p).comp ((Hol.const _).pair .id) (fun _ hp => pair mem_disc_self hp)).hol_pure ζ
  have s := h.turf hz.1.1
  obtain ⟨u,hu,e⟩ := h.yard.onto_site s
  exact (hc.price_difZ_disc (fun _ hy =>
    (hf.leap q hz p (h.yard.site_band hu) e pr hy ζ).1) mem_disc_self
    ((h.yard.world s le_rfl).char_price hz.1.2 _ mem_disc_self).snd).mono
      (by price [clock_ranks c])

variable [StaffTheory] [OrthoTheory]

private theorem launch (h : Clock c) (hz : z ∈ Hot c)
    {u} (hu : u ∈ site c.b (g c)) (e : c.b.pocketChart u = z.1) {a}
    (pr : ∀ τ, ∀ y ∈ D z, Price a (F τ y)) (τ) :
    let v := projection c.b u z.2
    Price (a + 0.29*c.db)
      ((pitch b.lamp c.b (squareFrame c.b u) * c.b.pocketUnit) •
        difZ (ψ τ) z ((vector c z).1,0) -
          (v 0 - v 3) • (F τ z - swivel q .axial .average F τ z)) := by
  obtain ⟨τ,ζ,p,rfl⟩ := base_exists τ
  obtain ⟨X,s⟩ := z; change _ = X at e; subst X
  have n := hz.1.2.ne_zero
  have t := (hf.leap q hz p (h.yard.site_band hu) rfl pr mem_disc_self ζ).2
    (h.yard.triad hu) (h.yard.projection_price hu n)
  rw [← jac_mulVec (h.yard.sight.atZ hu),h.yard.jac_projection hu] at t
  have w := ((hf.axial h q .primitive).wide hz.1 (τ + ink ζ)).at_disc mem_disc_self
  rw [(((HasDifZ.id (x := c.b.pocketChart u)).pair (.const s)).comp w).difZ,
    ←smul_zero (A := Mom) c.b.pocketUnit,
    ← Prod.smul_mk,w.difZ_dir_smul,←mul_smul] at t
  rw [vector,(h.well hz.1.1).charVec n]
  exact t

end Wear
end

open Yard

theorem bonus_swivel (q a k f τ z) :
    swivel q a k (bonus b f) τ z = royaltyRate b z • swivel q a k f τ z := by
  simp only [swivel,ray,bonus,KC.smul_def,mul_left_comm _ (royaltyRate b z : KC),DialOp.intmul]

section

variable [ArcTheory] [Silo.Warden.LowTheory] [StaffTheory] [OrthoTheory]

theorem Clock.royalty (h : Clock c) (hz : z ∈ ribbon c) :
    Price (0.4*c.db) (royaltyRate b z) := by
  have k := h.pay_price .fan (h.turf hz.1) hz.2.ne_zero
  simpa only [Coin.cost,neg_zero,add_zero,royaltyRate] using b.price.price.mul k

variable [IntegrationTheory] [FourierTheory] [ElemTheory] [GenericTheory]

theorem Wear.leaps (h : Clock c) (q) {f n} (hf : Wear b n (bonus b f))
    (hz : z ∈ Hot c) {a}
    (pr : ∀ τ, ∀ y ∈ disc (fee c z) z, Price a (f τ y)) (τ) :
    Price (a + raise c)
      (swish c (swivel q .axial .primitive (bonus b f)) τ z -
        stop z.1 z.2 • (f τ z - swivel q .axial .average f τ z)) := by
  obtain ⟨X,p⟩ := z
  obtain ⟨u,hu,e⟩ := h.yard.onto_site (h.turf hz.1.1)
  change _ = X at e; subst X
  let z := (c.b.pocketChart u,p)
  have p' (τ) (y) (hy : y ∈ disc (fee c z) z) :
      Price (0.4*c.db + a) (bonus b f τ y) :=
    (h.royalty (b := b) (h.hot hz hy).1).smul (pr _ _ hy)

  have t := hf.launch q h hz hu rfl p' τ
  let k := pitch b.lamp c.b (squareFrame c.b u) * c.b.pocketUnit
  have w : ExactPrice (0.4*c.db) k := by
    rw [show k = b.lamp.h*3/squareFrame c.b u 1 1 by
      unfold k pitch
      rw [div_mul_eq_div_div_swap,div_mul_cancel₀ _ h.yard.pu.pos.ne']]
    zprice [b.price,h.yard.frame_exact hu 1]
  have e : royaltyRate b z = k * leapShare c.b u p := by
    rw [royaltyRate,h.pay_eq .fan hu,Coin.localPay,h.yard.royalty_eq, mul_assoc,mul_comm]
    rfl
  dsimp only at t
  rw [bonus_swivel, show bonus b f τ z = royaltyRate b z • f τ z from rfl,
    ← smul_sub,e,← mul_smul,
    mul_left_comm _ k,mul_comm _ (leapShare _ _ _),h.yard.leapShare_eq hu hz.1.2.ne_zero,
    mul_smul k (stop _ _),← smul_sub] at t
  have s := w.inv.price.smul t
  rw [inv_smul_smul₀ w.ne_zero] at s
  rw [← sub_add_sub_cancel _ (difZ (swivel q .axial .primitive (bonus b f) τ) z ((vector c z).1,0))]
  exact ((hf.pocket q h hz p' τ).mono (by price [clock_ranks c])).add
    (s.mono (by price [clock_ranks c]))

end

/-! ## Supplies of ordinary analytic functions -/

section

variable (c)

/-- No oscillations or parameters. -/
structure Still (f : Pt → K) : Prop where
  lifts : LiftsOn f (ribbon c)
  wide {z : Pt} : z ∈ ribbon c → Hol f (disc (baud c) z)
  fan {z : Pt} : z ∈ Hot c → Hol f (disc (fee c z) z)
  station {z : Pt} : Place c z → Hol (f ∘ view c) (room c z)

abbrev wash (f : Pt → K) : Color := fun _ z => ↑(f z)

variable {c}

theorem Still.wear [FourierTheory] {f} (s : Still c f) (b : Badge c) (n) :
    Wear b n (wash f) :=
  Wear.plain s.lifts.ofK
    (fun _ hz => (s.wide hz).linear (Algebra.linearMap K KC))
    (fun _ hz => (s.fan hz).linear (Algebra.linearMap K KC))

theorem Still.mul_const {f} (s : Still c f) (x) : Still c (fun z => x * f z) :=
  ⟨.mul (.const _) s.lifts,fun hz => .mul (.const _) (s.wide hz),
    fun hz => .mul (.const _) (s.fan hz),fun hz => .mul (.const _) (s.station hz)⟩

namespace Clock

variable (h : Clock c)
include h

theorem still_profile {f} (s : Profile f) : Still c (fun z => f (depth c z.1)) where
  lifts := s.lifts.comp (h.depth_lifts.comp LiftsOn.id.fst (fun _ _ => trivial)) (fun _ _ => trivial)
  wide := h.profile_baud s
  fan hz := h.profile_east s hz.1
  station hz := (s.room hz).congr fun _ hy => congrArg f (h.depth_view (hz.move hy)).symm

variable [ArcTheory] [TransferTheory] [FilterTheory] [Silo.Warden.LowTheory]

theorem still_pilot : Still c (pilot c.b.gCart) :=
  ⟨J.Eye.lifts_root
    (h.yard.cart_inv_reg.lifts.comp LiftsOn.id.fst (fun _ hz => h.yard.tube (h.turf hz.1)))
    (fun _ hz => (h.well hz.1).base) LiftsOn.id.snd,
    fun hz => (h.well hz.1).pilot_hol hz.2,
    fun hz => (h.yard.world (h.turf hz.1.1) (by
      price [Strip.east_fee hz.1.1 hz.2,clock_ranks c])).pilot_hol hz.1.2,
    fun hz => h.pilot_hol hz⟩

variable [StaffTheory] [OrthoTheory] [ElemTheory] [Locate]

theorem still_coin {j : Coin} (s : j.sharp = false) : Still c (j.pay c) where
  lifts := (h.pay_lifts _).mono (fun _ hz => ⟨h.turf hz.1,hz.2.ne_zero⟩)
  wide hz := (h.pay_hol _ (h.turf hz.1) hz.2).mono (disc_anti (by
    simp only [Coin.radius,s, Bool.false_eq_true, ite_false]; price [clock_ranks c]))
  fan hz := (h.pay_hol _ (h.turf hz.1.1) hz.1.2).mono (disc_anti (by
    simp only [Coin.radius,s, Bool.false_eq_true, ite_false]
    price [Strip.east_fee hz.1.1 hz.2,clock_ranks c]))
  station hz := h.pay_room _ hz

theorem still_rate : Still c (royaltyRate b) :=
  (h.still_coin (j := .fan) rfl).mul_const _

end Clock
end

/-! ## Patterns for spectral operations

In addition to wear and spectral laws we must deliver the divided
pieces back as *real* fields with the pose symmetry and support facts.
All our operators are linear along orbits. Record this to handle
pose, tip, and assorted pointwise zeroes simultaneously.
-/

abbrev dye (f : Film) : Color := fun τ z => ↑(f τ z)
abbrev read (f : Color) : Film := fun τ z => (f τ z).re

variable (c)

/-- All point-local data for the operators agree. -/
def Copies (z y : Pt) :=
  depth c z.1 = depth c y.1 ∧ ∀ j : Coin, j.pay c z = j.pay c y

def Pattern (q : K) (f g : Color) :=
  ∀ z y, Copies c z y → ∀ τ σ u, Tracks q f g τ σ z y u

variable {c}

namespace Pattern

variable {f g k : Color} {q : K}

theorem refl : Pattern c q f f :=
  fun _ _ _ _ _ _ e => by simpa using e 0

theorem add (p : Pattern c q f g) (h : Pattern c q f k) : Pattern c q f (g+k) :=
  fun _ _ m _ _ _ e => by
    simp only [Pi.add_apply]; rw [p _ _ m _ _ _ e,h _ _ m _ _ _ e,mul_add]

theorem sub (p : Pattern c q f g) (h : Pattern c q f k) : Pattern c q f (g-k) :=
  fun _ _ m _ _ _ e => by
    simp only [Pi.sub_apply]; rw [p _ _ m _ _ _ e,h _ _ m _ _ _ e,mul_sub]

variable (p : Pattern c q f g)
include p

theorem trans (h : Pattern c q g k) : Pattern c q f k :=
  fun _ _ m _ _ _ e => h _ _ m _ _ _ fun _ =>
    p _ _ m _ _ _ fun _ => by rw [←ray_add, ←ray_add, e]

theorem swivel (a m) : Pattern c q f (Sun.swivel q a m g) :=
  p.trans fun _ _ _ _ _ _ => follows_swivel _ _ _ _ _ _ _

theorem wash {s} (h : ∀ z y, Copies c z y → s z = s y) :
    Pattern c q f (wash s * g) :=
  fun _ _ m _ _ _ e => by
    simp only [Pi.mul_apply,Sun.wash]; rw [p _ _ m _ _ _ e,h _ _ m,mul_left_comm]

theorem nil (h : ∀ τ, f τ z = 0) (τ) : g τ z = 0 := by
  rw [p z z ⟨rfl,fun _ => rfl⟩ τ τ 0 (fun _ => by simp [ray,h]),zero_mul]

theorem shift {d} (h : ∀ τ, f (τ+d) z = f τ z) (τ) :
    g (τ+d) z = g τ z := by
  rw [p z z ⟨rfl,fun _ => rfl⟩ _ τ 1,one_mul]
  intro _; rw [ray,one_mul,add_right_comm,h]; rfl

omit p

theorem tip {f : Film} (p : Pattern c q (dye f) g) (t : TipZero c f) : TipZero c (read g) :=
  fun _ _ hz e => by rw [read,p.nil (fun _ => by simp [dye,t _ _ hz e]),KC.zero_re]

variable [ArcTheory] [StaffTheory] [Silo.Warden.LowTheory]

theorem pose (h : Clock c) {f : Film} (p : Pattern c q (dye f) g) (u : Pose c f) :
    Pose c (read g) where
  conic τ z hz a ha ea := by
    have m : Copies c (Plate.zoom a z) z :=
      ⟨rfl,fun _ => h.pay_zoom _ (h.turf hz.1) ha⟩
    simp [read,p _ _ m τ τ ↑a (fun _ => by simp [ray,dye,u.conic _ hz ha ea]),KC.mul_re]
  yaw τ z hz a := by
    have m : Copies c z (J.Eye.yaw a z) :=
      ⟨by rw [J.Eye.yaw_eq,h.depth_turn], fun _ => (h.pay_yaw _ (h.turf hz.1) _).symm⟩
    rw [read,p _ _ m _ τ 1,one_mul]
    intro x
    rw [ray,dye,show act a τ + trail q x = act a (τ + trail q x) from
      Prod.ext rfl (add_assoc ..),u.yaw _ hz,one_mul]
    rfl

end Pattern

/-! ## Station-free price notation -/

def Profit (c : Chance) (t : ℝ) (f : Color) :=
  ∀ τ, ∀ z ∈ ribbon c, Price (risk c (depth c z.1) + t) (f τ z)

namespace Profit

variable {f g : Color} {t : ℝ} (h : Profit c t f)

theorem dye {f : Film} (p : Bid c t f) : Profit c t (dye f) :=
  fun _ _ hz => (p _ _ hz).ofK

include h

theorem read : Bid c t (read f) :=
  fun _ _ hz => (h _ _ hz).re

theorem add (p : Profit c t g) : Profit c t (f+g) :=
  fun _ _ hz => (h _ _ hz).add (p _ _ hz)

theorem sub (p : Profit c t g) : Profit c t (f-g) := fun _ _ hz => (h _ _ hz).sub (p _ _ hz)

theorem wash {s} (p : ∀ z ∈ ribbon c, Price 0 (s z)) : Profit c t (wash s * f) :=
  fun _ _ hz => ((p _ hz).ofK.mul (h _ _ hz)).mono (by simp)

theorem fan (k : Clock c) (hz : z ∈ ribbon c) (τ) :
    ∀ y ∈ disc (fee c z) z, Price (risk c (depth c z.1) + t) (f τ y) := by
  intro y hy
  rw [←(k.step_east' hz hy).risk_eq]
  exact h _ _ (k.disc_fan hz hy)

variable [IntegrationTheory] [GenericTheory]

theorem swivel {n} (w : Wear b n f) (q a m) : Profit c t (swivel q a m f) :=
  fun _ _ hz => price_swivel a m (w.lifts.ray hz) (fun _ => h _ _ hz)

end Profit

theorem read_profit [ArcTheory] {f g o s n t} (w : Wear b n s)
    (p : Profit c t (dye f - (g + o + swish c s))) :
    Bid c t (f - (read g + read o + stir c (read s))) := by
  intro τ z hz
  have e : stir c (read s) τ z = read (swish c s) τ z :=
    ((w.wide hz τ).at_disc mem_disc_self).difZ_linear KC.reₗ _
  simp only [Pi.add_apply,Pi.sub_apply,e,read]
  simpa [dye] using (p τ z hz).re

/-! ## Low-level spectral work for stations

The station spectrum will be expressed through pocket coordinates,
but width and differentiation are desired in Cartesian coordinates.
First commute derivatives with Fourier analysis there, then transfer
to the chamber.
-/

abbrev shell (q : K) (f : Color) (τ : Param) (k : Duo) (z : Pt) :=
  fourierCoeffZ (ray q f τ z) k

namespace Wear

open Filter

variable [IntegrationTheory]
variable {f : Color} {q : K} {m : ℕ} (s : Wear b m f) (h : Clock c)
include s

omit [IntegrationTheory] in
private theorem integrand (k) (hz : z ∈ ribbon c) :
    LiftsOn (fun x => waveZ (-k) x • ray q f τ z x) unitZ.set :=
  ((((LiftsOn.const _).pairZ .id).wave).mul (s.lifts.ray hz)).mono (Set.subset_univ _)

include h

theorem shell_hol (hz : z ∈ ribbon c) (k) :
    Hol (shell q f τ k) (disc (baud c) z) := by
  unfold shell; simp only [fourierCoeffZ_apply]
  exact fun _ a d => arc_integralZ_finite
    (fun _ _ => (Arc.const _).mul (s.wide hz _ a d))
    (fun _ hx => s.integrand k (h.disc_ribbon hz (d hx)))

variable [ArcTheory]

theorem shell_diff (hz : z ∈ ribbon c) (k v) :
    shell q (Sun.diff f v) τ k z = difZ (shell q f τ k) z v := by
  unfold shell; simp only [fourierCoeffZ_apply]
  rw [(hasDifZ_integralZ_finite_hol _ _ (.disc (baud c) z) v).difZ]
  · exact congrArg _ (funext fun _ => (((s.wide hz _).at_disc mem_disc_self).difZ_linear
      (LinearMap.mul K KC _) _).symm)
  · exact fun _ _ => .mul (.const _) (s.wide hz _)
  · exact fun _ hx => s.integrand k (h.disc_ribbon hz hx)

variable [TransferTheory] [FilterTheory] [FourierTheory] [ElemTheory]

theorem diff_hums {r : Road} {p n} (hz : z ∈ ribbon c)
    (a : ∀ y ∈ disc (baud c) z, r.Hums n p (ray q f τ y)) (v) :
    r.Hums n p (ray q (Sun.diff f v) τ z) where
  lifts := (s.diff h v).lifts.ray hz
  period x y hy := by
    refine difZ_congr ?_ _
    filter_upwards [mem_nhdsZ.mpr (.disc (baud c) z)] with u hu
    exact (a _ hu).period _ _ hy
  spectrum k hk e := by
    contrapose! e
    change shell .. = 0
    rw [s.shell_diff h hz]
    refine (difZ_congr ?_ _).trans (difZ_const 0 ..)
    filter_upwards [mem_nhdsZ.mpr (.disc (baud c) z)] with u hu
    by_contra he
    obtain ⟨l,t,d⟩ := (a _ hu).spectrum hk he
    exact e l t d

end Wear

section

variable [ArcTheory]

open scoped Matrix

/-- Cartesian direction in the pocket coordinates (still Cartesian
momenta). -/
def peel (c : Chance) (z v : Pt) : Pt := (undo c.b z.1 *ᵥ v.1,v.2)

namespace Clock

variable (h : Clock c) (hz : Place c z)
include h hz

theorem peek (v) : HasDifZ (view c) z (peel c z v) v := by
  have w := HasDifZ.id (x := z) (v := peel c z v)
  convert! (w.fst.comp (h.yard.sight.atZ (h.site hz.watch))).pair w.snd using 1
  exact Prod.ext (h.yard.rolls (h.site hz.watch) _).symm rfl

theorem peel_hol [TransferTheory] [FilterTheory] (v) : Hol (fun y => peel c y v) (room c z) := by
  have d : 14*g c ≤ range c (z.1 2) :=
    le_trans (by price [cheap c]) (crest_le_range ..)
  intro _ a m
  have u := h.yard.undo_rate.hol _ (h.site hz.watch) a.fst
    (fun _ t => (Pair.wide (m t)).mono d)
  refine ⟨fun i => ?_,Arc.const _⟩
  simp only [peel,Matrix.mulVec,dotProduct]
  exact Arc.sum fun j _ => (u i j).mul (.const _)

variable [TransferTheory] [FilterTheory] [Silo.Warden.LowTheory]

theorem room_onto {X} (hx : X ∈ disc (baud c) (view c z)) :
    ∃ y ∈ room c z, view c y = X := by
  obtain ⟨a,b⟩ := high_prod_iff.mp hx
  have d : 11*g c ≤ baud c := by price [clock_ranks c]
  have e : radial c ≤ baud c - 3*g c := by price [clock_ranks c,cheap c]
  have k := h.site hz.watch
  exact ⟨(_,X.2),h.disc_room hz (high_prod_iff.mpr
    ⟨(h.yard.rev_high k d a).mono e,b.mono (by price [e,clock_ranks c])⟩),
    Prod.ext (h.yard.rev_chart k (a.mono d)) rfl⟩

end Clock

theorem Wear.shell_peek [IntegrationTheory] {q f m} (s : Wear b m f) (h : Clock c)
    (hz : Place c z) (k v) :
    HasDifZ (fun y => shell q f τ k (view c y)) z (peel c z v)
      (shell q (Sun.diff f v) τ k (view c z)) := by
  rw [s.shell_diff h (h.ribbon_place hz)]
  exact (h.peek hz v).comp ((s.shell_hol h (h.ribbon_place hz) k).at_disc mem_disc_self)

end

/-! ## Screening

On short joint spectra, arbitrary spectral cutoffs. Applications
will verify liftability on tickets.
-/

variable (r : Road)
abbrev Screen := r.r.Label → Pt → KC

namespace Screen

open Spool Road Classical Function

variable {r} (s : Screen r) (q : K) (f : Color)

def chip (ℓ : r.r.Label) : Color := fun τ z =>
  if r.Tickets ℓ then s ℓ z * r.chime (ray q f τ z) ℓ else 0

def run : Color := fun τ z => ∑ᶠ ℓ, s.chip q f ℓ τ z

theorem pattern (h : ∀ z y, Copies c z y → ∀ ℓ, s ℓ z = s ℓ y) :
    Pattern c q f (s.run q f) := by
  intro z y m τ σ u e
  rw [run,run,mul_finsum]
  refine finsum_congr fun ℓ => ?_
  simp only [chip,chime,show ray q f τ z = fun x => u • ray q f σ y x from funext e,
    fourierCoeffZ_smul,h _ _ m]
  split
  · rw [smul_eq_mul,mul_left_comm]
  · rw [mul_zero]

variable {q f} {p : Spool.Place} {n : ℕ} {ℓ : r.r.Label}

theorem tickets (k : s.chip q f ℓ τ z ≠ 0) :
    r.Tickets ℓ ∧ r.chime (ray q f τ z) ℓ ≠ 0 := by
  simp only [chip,ne_eq,ite_eq_right_iff,mul_eq_zero,Classical.not_imp,not_or] at k
  exact ⟨k.1,k.2.2⟩

variable (a : r.Chamber p) (le : n ≤ r.c.wall) (h : r.Hums n p (ray q f τ z))
include a le h

theorem plays (k : s.chip q f ℓ τ z ≠ 0) : r.Plays n p ℓ :=
  h.plays a.toKeyed le (s.tickets k).1 (s.tickets k).2

theorem short : support (fun ℓ => s.chip q f ℓ τ z) ⊆ ↑(r.roll p) :=
  fun _ k => a.mem_of (s.plays a le h k) le

theorem finite : HasFiniteSupport (fun ℓ => s.chip q f ℓ τ z) :=
  (r.roll p).finite_toSet.subset (s.short a le h)

theorem run_sum : s.run q f τ z = ∑ ℓ ∈ r.roll p, s ℓ z * r.chime (ray q f τ z) ℓ := by
  rw [run,finsum_eq_sum_of_support_subset _ (s.short a le h)]
  exact Finset.sum_congr rfl fun _ hk => ite_eq_left (a.tickets hk)

variable [FourierTheory]

theorem run_ray :
    ray q (s.run q f) τ z = fun x =>
      ∑ ℓ ∈ r.roll p, waveZ (r.pairFreq ℓ) x • s.chip q f ℓ τ z := by
  funext x
  have e : ray q f (τ + trail q x) z = fun t => ray q f τ z (t+x) :=
    funext fun _ => (ray_add ..).symm
  rw [ray,s.run_sum a le (e.symm ▸ h.translate x),e]
  exact Finset.sum_congr rfl fun _ hk => by
    rw [h.chime_translate a.toKeyed,chip,ite_eq_left (a.tickets hk),mul_smul_comm]

theorem run_hums : r.Hums n p (ray q (s.run q f) τ z) := by
  rw [s.run_ray a le h]
  exact .sum fun _ _ => .single a.toKeyed _ (s.plays a le h)

theorem chime_run (t : r.Tickets ℓ) :
    r.chime (ray q (s.run q f) τ z) ℓ = s ℓ z * r.chime (ray q f τ z) ℓ := by
  rw [s.run_ray a le h,chime_roll a _ t]
  split
  · exact ite_eq_left t
  · rename_i e
    rw [not_ne_iff.mp (fun ne => e (a.mem_of (h.plays a.toKeyed le t ne) le)), mul_zero]

end Screen

/-! ## More on scroll operators -/

section
variable {r} {q : K}

omit [Request] [Design] [Forecast] in
theorem Raises.shell [IntegrationTheory] [GenericTheory]
    {f : Color} {S} (l : Raises f S) :
    LiftsOn (fun x : (Param × Pt) × Duo => shell q f x.1.1 x.2 x.1.2)
      ((Set.univ ×ˢ S) ×ˢ Set.univ) := by
  unfold Sun.shell; simp only [fourierCoeffZ_apply]
  refine LiftsOn.integralZ_finite ?_
  refine (((LiftsOn.id.fst.snd.neg).pairZ LiftsOn.id.snd).wave).mul ?_
  exact l.comp ((LiftsOn.id.fst.fst.fst.add
    ((lifts_trail _).comp LiftsOn.id.snd (fun _ _ => trivial))).pair
      LiftsOn.id.fst.fst.snd) (fun _ hx => ⟨trivial,hx.1.1.2⟩)

open Road

variable {p : Spool.Place} {n : ℕ} {f : Color} (a : Axis) (m : DialOp)

variable [IntegrationTheory] [GenericTheory] [FourierTheory] [ElemTheory]

theorem hums_swivel (h : r.Hums n p (ray q f τ z)) :
    r.Hums n p (ray q (swivel q a m f) τ z) where
  lifts := by
    rw [funext (swivel_ray q a m)]
    exact LiftsOn.integralZ_finite ((m.lifts.comp LiftsOn.id.snd (fun _ _ => trivial)).mul
      (h.lifts.comp (LiftsOn.id.fst.add
        (a.lifts.comp LiftsOn.id.snd (fun _ _ => trivial))) (fun _ _ => trivial)))
  period x y hy := by simp [swivel_ray,add_right_comm x y,h.period _ _ hy]
  spectrum k i e := by
    rw [coeff_swivel a m h.lifts h.period i] at e
    exact h.spectrum i (right_ne_zero_of_mul e)

end

namespace Wear

variable {n : ℕ} {f : Color}

theorem ink_pause (v : c.Valid) {ζ} (h : Turn ζ) (x) :
    Pause c x (ink ζ) := by
  let a : Sky := Pi.single 1 ζ
  have e : still a = a := by ext i; fin_cases i <;> simp [a,still]
  rw [show ink ζ = (0,still a) by rw [e]; rfl]
  refine .cyclic ⟨?_,?_,?_⟩
  · simpa [a,mul_div_assoc] using v.mz_int.mul h
  · simp [a]
  · simp [a]

theorem regular (v : c.Valid) (s : Wear b n f) (hz : z ∈ ribbon c) :
    Regular (stripe f τ z) where
  turn _ _ h := by simp [stripe,ink_add,←add_assoc,s.rest hz (ink_pause v h _)]
  lifts := by
    have l : Lifts ink := (.pair (.const _) (.pi fun i => by
      simp only [Pi.single_apply]; by_cases e : i = 1
      · simp only [ite_eq_left e]; exact .id
      · simp only [ite_eq_right e]; exact .const _))
    exact s.lifts.comp ((LiftsOn.add (.const _) l).pair (.const _)) (fun _ _ => ⟨trivial,hz⟩)

variable [IntegrationTheory] [GenericTheory] [FourierTheory] [ElemTheory]

theorem hold (v : c.Valid) (s : Wear b n f) (hz : z ∈ ribbon c) (q ζ) :
    swivel q .axial .average f (τ + ink ζ) z = swivel q .axial .average f τ z := by
  have h := long_average (q := q) (s.regular (τ := τ) v hz)
  exact (congrFun h ζ).trans (by simpa [stripe] using congrFun h.symm 0)

end Wear

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Sun
