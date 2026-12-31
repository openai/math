module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Unary.Boost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.WavesLocal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.CanvasAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.WaveWBaseActionTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# The exterior correction

Reflecting proof (ADS G-end), monophonic response. Given an Einstein
wave solution near the wall we correct to one through the leg,
still controlled in the leg regularity spaces and agreeing on
the badge. Summary:

* With the oscillatory normalization, both wave operators of the
  de Donder reduction are optical transport plus a strictly
  contracting perturbation (`Chips`).
* Work on the outer patch, physical metric. Here the leg algebra
  allows poles, but the poles are removable on fields vanishing
  through the badge overlap.
* Thus via the boost, solving both waves with sources off the badge
  reduces to repeated application of the Euler primitive preserving
  full leg regularity. We use a Neumann series to solve exactly,
  directly in our full spaces, including parameters.
* Apply de Donder cancellation, including gauge adjustment for a slice.
* Result in compact variables: `Hum.sing`.

# Oscillations and differential operators

Reflecting proof (ADS G-end). Adapters to cook differential operators
in the field algebras, and use the normalized operators with the
phases on legs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Unary

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open ZoomCalc Filter
open scoped Matrix
open scoped FastAdd

namespace Garden

set_option linter.unusedSectionVars false

variable [Zoom] [ArcTheory] {Z : Type}
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable [Module KC A] [IsScalarTower K KC A] [Bins A] [Binned A] [Racked A]
variable [Module KC B] [IsScalarTower K KC B] [Bins B] [Binned B] [Racked B]
variable {D : Garden Z} {p q : ℝ} {f : Plant Z A}

/-- Oven of the algebra of fields, optionally with an increased cost
(to budget also for derivatives hitting an oscillation). -/
def hot {r : ℝ} (hr : D.rate ≤ r) : Oven Z X where
  Holds := D.Crop
  cost := r
  mono := Crop.mono
  const := Crop.const
  add := Crop.add
  mul := Crop.mul
  diff h hv := (h.dif hv).mono (by rw [add_zero]; gcongr)

abbrev stove (D : Garden Z) := hot (D:=D) le_rfl

variable {r : ℝ} {hr : D.rate ≤ r} {z : Z} {x : X}

theorem Crop.bin (h : D.Crop p f) (i : Belt A) : D.Crop p (fun z x => bin i (f z x)) :=
  h.linear (G.binL i) fun _ ha => Racked.price_iff.mp ha i

theorem Crop.keepHot (h : D.Crop p f) : (hot hr).Keeps p f := h.bin

theorem Crop.keeps (h : D.Crop p f) : D.stove.Keeps p f := h.bin

theorem of_bin (h : ∀ i, D.Crop p (fun z x => bin i (f z x))) : D.Crop p f := by
  have e : D.Crop p (fun z x => binEquiv (f z x)) := .pi h
  refine ⟨?_,fun hx => Racked.price_iff.mpr (fun i => (h i).price hx)⟩
  exact (e.rich.linear binEquiv.symm.toLinearMap).congr fun _ => binEquiv.symm_apply_apply _

theorem tame (hx : D.patch z x) : (hot hr).Tame z x := fun _ _ h => Crop.holAt h hx

variable {F : Z → (X → A) → X → B}

theorem Crop.cook (hf : D.Crop p f) (hc : Cooks (hot hr) q F) :
    D.Crop (q+p) (fun z => F z (f z)) := of_bin (hc.eval hf.keepHot)

theorem Seed.cook {W : D.Weed} (hf : Seed W p f) (hc : Cooks (hot hr) q F) :
    Seed W (q+p) (fun z => F z (f z)) :=
  ⟨hf.toCrop.cook hc, fun hx ho => hc.of_eventually_zero _ (hf.off_near hx ho)⟩

theorem cook_gain {W : D.Weed} {G : Z → (X → A) → X → A} (hc : Cooks (hot hr) q G) :
    Gains W q (fun g z => G z (g z)) :=
  ⟨fun h => (h.cook hc).mono (add_comm ..).le,
    fun h k _ _ hx => hc.map_sub (tame hx) (h.holAt hx) (k.holAt hx)⟩

/-- The field after stripping the wave is regular with this price. -/
def Chroma (D : Garden Z) (φ : Plant Z K) (p : ℝ) (f : Plant Z A) : Prop :=
  D.Crop p (fun z x => (KC.wave (φ z x))⁻¹ • f z x)

variable {φ : Plant Z K}

theorem Crop.chroma (hf : D.Crop p f) (φ : Plant Z K) :
    D.Chroma φ p (fun z x => KC.wave (φ z x) • f z x) :=
  hf.congr fun _ => (inv_smul_smul₀ (KC.wave_ne_zero _) _).symm

variable [ElemTheory]

/-- Two pi. -/
def twopi : K := 2*K.pi

theorem wave_hol {a : X → K} (ha : HolAt a x) :
    HolAt (fun y => KC.wave (a y)) x := HolAt.comp ⟨_, hol_wave _⟩ ha

theorem wave_dif {a : X → K} (ha : HolAt a x) (v : X) :
    difZ (fun y => KC.wave (a y)) x v =
      KC.wave (a x) * (KC.I * (twopi : KC) * difZ a x v) := by
  rw [HolAt.difZ_comp (show HolAt KC.wave _ from ⟨_,hol_wave _⟩) ha, (hasDifZ_wave _ _).difZ]
  simp only [twopi, KC.ofK_mul, KC.ofK_ofNat, mul_assoc]

omit [ElemTheory] [ArcTheory] in
theorem twopi_price : ExactPrice 0 twopi := by
  unfold twopi
  zprice []

namespace Chroma
open scoped RealArith

theorem crop (h : D.Chroma φ p f) :
    D.Crop p (fun z x => (KC.wave (φ z x))⁻¹ • f z x) := h

theorem mono (h : D.Chroma φ p f) (le : q ≤ p) : D.Chroma φ q f := h.crop.mono le

theorem bin (h : D.Chroma φ p f) (i : Belt A) :
    D.Chroma φ p (fun z x => bin i (f z x)) :=
  (h.crop.bin i).congr fun _ => bin_smul ..

theorem of_bin (h : ∀ i, D.Chroma φ p (fun z x => G.bin i (f z x))) : D.Chroma φ p f :=
  Garden.of_bin fun i => (h i).crop.congr fun _ => (bin_smul ..).symm

theorem add {g} (h : D.Chroma φ p f) (k : D.Chroma φ p g) :
    D.Chroma φ p (fun z x => f z x + g z x) :=
  (h.crop.add k.crop).congr fun _ => (smul_add ..).symm

theorem zero : D.Chroma φ p (fun _ _ => (0:A)) :=
  Crop.zero.congr fun _ => (smul_zero _).symm

variable {a b : Plant Z KC}

theorem mul_left (ha : D.Crop p a) (hb : D.Chroma φ q b) :
    D.Chroma φ (p+q) (fun z x => a z x * b z x) :=
  (ha.mul hb.crop).congr fun _ => mul_left_comm ..

/-- Phase price hypothesis: derivative costs at most r, even
when it hits the wave. -/
theorem dif (hr : D.rate ≤ r) (hp : D.Crop (D.rate-r) φ)
    (ha : D.Chroma φ p a) {v : X} (hv : Price 0 v) :
    D.Chroma φ (p-r) (fun z x => difZ (a z) x v) := by
  have hi : Price 0 (KC.I * (twopi : KC)) := by
    simpa using Price.I.mul twopi_price.price.ofK
  let g := ha.crop
  refine (((Crop.const hi |>.mul (hp.dif hv).ofK).mul g).addm (g.dif hv)).congr
    (fun {z x} hx => ?_) |>.mono (by rw [le_min_iff]; constructor <;> rarith [hr])
  let e y := KC.wave (φ z y)
  let t y := (e y)⁻¹ * a z y
  have eq : (fun y => e y * t y) = a z :=
    funext fun _ => mul_inv_cancel_left₀ (KC.wave_ne_zero _) _
  have d := (wave_hol (hp.holAt hx)).difZ_mul (show HolAt t x from g.holAt hx) v
  rw [eq, wave_dif (hp.holAt hx)] at d
  dsimp only
  rw [d, mul_assoc (KC.wave _), ← mul_add]
  exact (inv_mul_cancel_left₀ (KC.wave_ne_zero _) _).symm

theorem mix (hp : D.Crop (D.rate-r) φ) (hf : D.Chroma φ p f)
    {G : Z → (X → A) → X → KC} (hc : Mixes (hot hr) q G) :
    D.Chroma φ (q+p) (fun z => G z (f z)) := by
  induction hc with
  | input i => rw [zero_add]; exact hf.bin i
  | zero => exact zero
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | mul hc _ ih => rw [add_assoc]; exact ih.mul_left hc
  | diff _ hv ih => rw [sub_add_eq_add_sub]; exact ih.dif hr hp hv
  | mono _ hq ih => exact ih.mono (by gcongr)

theorem cook (hf : D.Chroma φ p f) (hp : D.Crop (D.rate-r) φ)
    (hc : Cooks (hot hr) q F) :
    D.Chroma φ (q+p) (fun z => F z (f z)) :=
  of_bin fun i => hf.mix hp (hc i)

end Chroma

end Garden

/-! ## Modes on legs -/

open Tint (wash)
open Garden

section
variable [Zoom]

def sharpNote (φ : X → K) : X → Cord := fun x => wash (twopi • ds φ x)

def softNote (f : K) (φ : X → K) : X → Cord := fun x => wash (f⁻¹ • ds φ x)

def pulseStep (f : K) : KC := ↑(twopi⁻¹ * f⁻¹ : K)

theorem note_eq (f : K) (φ : X → K) (x) :
    softNote f φ x = pulseStep f • sharpNote φ x := by
  funext i
  rw [softNote, wash_i, Pi.smul_apply, Pi.smul_apply, sharpNote, wash_i, Pi.smul_apply]
  simp only [pulseStep, smul_eq_mul, ← KC.ofK_mul]
  rw [← mul_assoc, mul_right_comm twopi⁻¹, inv_mul_cancel₀ twopi_price.ne_zero, one_mul]

theorem note_dif [ElemTheory] [ArcTheory] {φ : X → K} {x} (h : HolAt φ x) (i) :
    Cal.D i (fun y => KC.wave (φ y)) x = KC.I * KC.wave (φ x) * sharpNote φ x i := by
  rw [sharpNote, wash_i, Pi.smul_apply, smul_eq_mul, KC.ofK_mul]
  exact (wave_dif h _).trans (by unfold ds; ring)

theorem sharp_pair (g : Table) (φ : X → K) (x) :
    sharpNote φ x ⬝ᵥ wash g *ᵥ sharpNote φ x =
      ↑(twopi * (twopi * (ds φ x ⬝ᵥ g *ᵥ ds φ x))) := by
  rw [← smul_eq_mul twopi, ← smul_eq_mul twopi, ← smul_dotProduct, ← dotProduct_smul,
    ← Matrix.mulVec_smul]
  simp [sharpNote, Matrix.mulVec, dotProduct, wash_i, wash_ij, KC.ofK_sum]
end

open ZoomCalc Wave Wave.Pr Screen Filter Garden AxK
open Catalyst (Recipe Boll)
open scoped Matrix
open scoped FastAdd

variable [Request] [Design] [Block] [Loom] [Dress] [Beacon] [Lens] [Shade]

-- Internal development towards RibbonTheory: we use a common workspace
-- (including calculus theories) in a group of lemmas.

set_option linter.unusedSectionVars false

variable [StrandTheory] [ArcTheory]

variable [Spoke] [ElemTheory] [IntegrationTheory] [GenericTheory]
variable [Wire] [WireOK] [DressBasic] [Batten]
variable {σ k : Bool} {z : Bobbin} {x : X}

open Tint (wash)
variable [Cal.ZoomTheory] [Capsule] [Hertz]

variable {phys : Bool}

def note (σ : Bool) (z : Bobbin) := softNote (freq z.recp) (tune σ z)

def buzz (σ : Bool) : Plant Bobbin KC := fun z x => KC.wave (tune σ z x)

def invFast (z : Bobbin) := pulseStep (freq z.recp)

def tailNote (σ : Bool) : Plant Bobbin Cord :=
  fun z x => note σ z x - spokeCov σ z x

def notch (σ phys : Bool) : Plant Bobbin KC :=
  fun z x => invFast z *
    (sharpNote (tune σ z) x ⬝ᵥ grid phys z x *ᵥ sharpNote (tune σ z) x)

theorem tail_note : (leg σ).Crop (0.48 * J) (tailNote σ) := by
  refine (((freq_inv_crop.smul drift_crop.ds).mono ?_).wash).congr fun hx => ?_
  · rw [row_rate]; price [Hertz.high]
  · dsimp only [tailNote,note,spokeCov,softNote]
    rw [hx.ds_tune, smul_add, inv_smul_smul₀ (freq_price hx.boll).ne_zero]
    exact (eq_sub_iff_add_eq').mpr (map_add washL _ _).symm

theorem invFast_crop : (leg σ).Crop J (fun z _ => invFast z) :=
  (((Crop.const twopi_price.inv.price).mul freq_inv_crop).mono (by simp)).ofK

theorem note_crop : (leg σ).Crop 0 (note σ) :=
  ((tail_note.mono (by price [Hertz.high])).add spoke_crop).congr fun _ => sub_add_cancel ..

theorem Garden.patch.invFast_ne (hx : (leg σ).patch z x) : invFast z ≠ 0 :=
  (twopi_price.inv.mul (freq_price hx.boll).inv).ofK.ne_zero

theorem notch_crop : (scope σ phys).Crop (0.45 * J) (notch σ phys) := by
  let t := Crop.const (D:=scope σ phys) twopi_price.price
  refine ((invFast_crop.scope.mul
    (t.mul (t.mul ((weight_crop.mul weight_crop).mul eikonal_crop.scope))).ofK).mono
    (by price [Hertz.high])).congr fun {z x} hx => ?_
  dsimp only [notch,grid]
  rw [show net phys z x = wash (coat phys z x) from rfl, ← Waves.wash_inv, sharp_pair,
    hx.coat_inv, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, sq]

theorem authentic {u : Set X} (hx : (leg σ).patch z x)
    (hu : u ⊆ {y | (leg σ).patch z y}) :
    Waves.Genuine u (grid phys z) (invFast z) 1 (note σ z) (notch σ phys z)
      (buzz σ z) (sharpNote (tune σ z)) :=
  ⟨hx.invFast_ne, one_ne_zero, fun _ _ => note_eq .., fun _ h => note_crop.holAt (hu h),
   fun _ _ => by rw [mul_one]; rfl,
   fun _ _ => KC.wave_ne_zero _, fun _ h => wave_hol (tune_crop.holAt (hu h)),
   fun _ i h => note_dif (tune_crop.holAt (hu h)) i⟩

/-- Overall scalar normalization for the oscillatory wave operators. -/
def scaleNote (σ phys : Bool) : Plant Bobbin KC :=
  fun z x => (slowBy σ phys z x : KC) * (-KC.I)

theorem scale_note : (scope σ phys).Crop (-(s 862 : ℝ)) (scaleNote σ phys) :=
  (slowBy_crop.ofK.mul (.const (.neg .I))).mono (by simp)

theorem Garden.patch.scale_note_ne (hx : (scope σ phys).patch z x) :
    scaleNote σ phys z x ≠ 0 := by
  unfold scaleNote
  simp [hx.slow_ne]

theorem fetch : Waves.Fetch (scope σ phys).stove (s 862) (net phys) :=
  ⟨by price [], scope_rate, net_crop.keeps, (grid_crop.mono (by price [])).keeps⟩

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable [Module KC A] [IsScalarTower K KC A] [Bins A] [Binned A] [Racked A]

/-- Operator on fields, parameterized. -/
abbrev Part (A : Type) := Bobbin → (X → A) → X → A

/-- Cooked small error between a normalized wave and optical transport. -/
structure Chips (σ phys : Bool) (wave transport : Part A) where
  crumb : Part A
  cost : Cooks (scope σ phys).stove (0.4 * J) crumb
  cut {z : Bobbin} {x : X} (hx : (scope σ phys).patch z x) (f : X → A) :
    scaleNote σ phys z x • wave z f x =
      slowBy σ phys z x • transport z f x + crumb z f x

private theorem rearrange (s : K) (j k t e : A) :
    ((s : KC)*(-KC.I)) • (j + KC.I • t - k) =
      s • e + ((s : KC)*(-KC.I)) • (j + KC.I • (t - e) - k) := by
  rw [smul_sub KC.I, ← add_sub_assoc, sub_right_comm (_ + _) _ k,
    smul_sub _ _ (KC.I • _)]
  rw [smul_smul _ KC.I, mul_assoc, neg_mul, KC.I_mul_I, neg_neg, mul_one,
    show (s : KC) • e = s • e from algebraMap_smul _ _ _, add_sub_cancel]

/-- Split an oscillatory wave into Euler-scale optical transport
and a remainder. -/
def chisel {op wave tr tilted diff : Part A} {p q : ℝ}
    (wave_eq : ∀ (z : Bobbin) f x, wave z f x = (invFast z * 1) • op z f x +
      (KC.I * 1) • tilted z f x - notch σ phys z x • f x)
    (hw : Cooks (scope σ phys).stove p op)
    (hd : Cooks (scope σ phys).stove q diff)
    (delta : ∀ {z x}, (scope σ phys).patch z x → ∀ f,
      diff z f x = tilted z f x - tr z f x)
    (hp : -(s 870 : ℝ) ≤ p) (hq : 0.45 * J ≤ q) :
    Chips σ phys wave tr where
  crumb z f x := scaleNote σ phys z x •
    (invFast z • op z f x + KC.I • diff z f x - notch σ phys z x • f x)
  cut hx f := by rw [wave_eq,mul_one,mul_one,delta hx]; exact rearrange ..
  cost :=
    let i : (scope σ phys).stove.Holds J (fun z _ => invFast z) := invFast_crop.scope
    let d : (scope σ phys).stove.Holds (0.45*J) (notch σ phys) := notch_crop
    (((((hw.smul i).mono (by price [Hertz.high,hp])).add
      ((hd.mono hq).pref .I)).sub
        ((Cooks.input.smul d).mono (by simp))).smul
          (p:=-(s 862 : ℝ)) scale_note).mono (by price [Hertz.high])

def hitV (σ : Bool) : Part Cord :=
  fun z => Waves.nP (net true z) (invFast z) 1 (note σ z) (notch σ true z)

def chipsV (σ : Bool) :
    Chips σ true (hitV σ) (fun z => Waves.trV (net true z) (spokeCov σ z)) :=
  chisel (tilted := fun z => Waves.trV (net true z) (note σ z))
    (fun _ _ _ => rfl) fetch.waveP (fetch.trV tail_note.scope.keeps)
    (fun hx => Waves.trV_sub _ (note_crop.holAt hx.in_leg) (spoke_crop.holAt hx.in_leg))
    (by price []) (by price [Hertz.high])

def hitM (σ : Bool) : Part Quad :=
  fun z => Waves.nF (net true z) (invFast z) 1 (note σ z) (notch σ true z)

def chipsM (σ : Bool) :
    Chips σ true (hitM σ) (fun z => Waves.trM (net true z) (spokeCov σ z)) :=
  chisel (tilted := fun z => Waves.trM (net true z) (note σ z))
    (fun _ _ _ => rfl) fetch.waveF (fetch.trM tail_note.scope.keeps)
    (fun hx => Waves.trM_sub _ (note_crop.holAt hx.in_leg) (spoke_crop.holAt hx.in_leg))
    (by price []) (by price [Hertz.high])

end

/-!
# Meromorphic matching

Reflecting proof (ADS G-end). In the monophonic response the exterior
correction is made using the physical metric, in an algebra allowing
poles at the wall. We work with fields vanishing on the tiny rim overlap.
Thus any poles are actually removable, using wall division from the leg
palette, restoring full width control as well as completeness.
-/

section

open ZoomCalc Wave Wave.Pr Screen Filter Garden AxK
open Catalyst (Recipe Boll)
open scoped Matrix
open scoped FastAdd

variable [Request] [Design] [Block] [Loom] [Dress] [Beacon] [Lens] [Shade]

-- Internal development towards RibbonTheory: we use a common workspace
-- (including calculus theories) in a group of lemmas.

set_option linter.unusedSectionVars false

variable [StrandTheory] [ArcTheory]

variable [Spoke] [ElemTheory] [IntegrationTheory] [GenericTheory]
variable [Wire] [WireOK] [DressBasic] [Batten]
variable {σ k : Bool} {z : Bobbin} {x : X}

open Screen.Pulse

variable [GlyphTheory]
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

def rim (x : X) : Prop := High (s 860) (kZ x)

theorem Garden.patch.depth_val (hx : (row σ k).patch z x) :
    valZ (kZ x) = valZ (chi x - wallAngle) := by
  rw [hx.depth, sector_val_cos hx.afloat.sector]
  unfold Pulse.depth
  zprice []

theorem Garden.patch.rim_wall (hx : (row σ k).patch z x) (he : chi x = wallAngle) :
    rim x := by
  have h := hx.depth_val
  rw [he, sub_self] at h
  unfold rim
  zprice [h]

/-! ## Radial continuation -/

/-- Patch lookup at fixed parameters and pulse. -/
def stitchAt (σ k : Bool) (z : Bobbin) (u : K) (n : KS2) (χ : K) : X :=
  pack σ k z.dial u z.angle χ n

structure Key (z : Bobbin) : Prop where
  volume : Vol z.dial
  boll : z.recp ∈ Boll

variable {u χ : K} {n : KS2}

theorem Garden.patch.key (hx : (row σ k).patch z x) : Key z := ⟨hx.volume,hx.boll⟩

theorem Key.lookup (hz : Key z) (hu : Price 0 u) (hχ : χ ∈ strip) :
    (row σ k).patch z (stitchAt σ k z u n χ) :=
  ⟨hz.volume,hz.boll,StrandTheory.pack_rect _ _ _ _ _ _ _ hu hχ⟩

theorem lookup_chi (hχ : χ ∈ strip) :
    chi (stitchAt σ k z u n χ) = χ :=
  StrandTheory.chi_pack _ _ _ _ _ _ _ hχ

variable {f g : Plant Bobbin A}

theorem lookup_hol (hf : (row σ k).Rich f) (hz : Key z) (hu : Price 0 u) :
    Hol (fun χ => f z (stitchAt σ k z u n χ)) (disc (c 180) wallAngle) := by
  rw [← kBall_eq_disc]
  have hf : Sew σ k (unwind f) := hf
  exact ((hf.strung hz.boll).glyph _ hz.volume _ (DialTier.top _)).wall_hol
    (glyphOK hz.volume (DialTier.top _)) _ hu _ n

theorem in_lane (hc : χ ∈ disc (c 180) wallAngle) : χ ∈ strip :=
  lane_wallBall pilot_nonneg (by rwa [kBall_eq_disc])

/-- Zero on rim overlap implies zero on rim. -/
theorem total_zero (hf : (leg σ).Rich f)
    (h : ∀ {z x}, away σ z x → rim x → f z x = 0)
    (hx : (leg σ).patch z x) (hr : rim x) : f z x = 0 := by
  let b := wallAngle + mon (s 861)

  have hb : ExactPrice (s 861) (b - wallAngle) := by
    rw [show b - wallAngle = _ from add_sub_cancel_left ..]
    exact .mon _
  have he : disc (c 180 : ℝ) b = disc (c 180) wallAngle :=
    disc_eq (hb.price.high (by price []))

  rw [← StrandTheory.pack_off σ true z.dial z.angle x hx.lane]
  let g := stitchAt σ true z (off σ true z.dial z.angle x) (rayUnit x)
  have hh : Hol (fun χ => f z (g χ)) (disc (c 180) b) :=
    he.symm ▸ lookup_hol hf hx.key hx.ticket
  refine hh.eqOn_disc_of_eventuallyEq (.const 0) ?_ (show chi x ∈ _ from ?_)
  · filter_upwards [disc_mem_nhdsZ (s 861)] with χ hχ
    have hp : ExactPrice (s 861) (χ-wallAngle) := by
      rw [← sub_add_sub_cancel χ b wallAngle]
      rw [add_comm]
      exact hb.add hχ
    have hl := in_lane (mem_disc.mpr (hp.price.high (by price [])))
    have hy : (leg σ).patch z (g χ) := hx.key.lookup hx.ticket hl
    have e := hy.depth_val
    rw [show chi (g χ) = χ from lookup_chi hl] at e
    exact h ⟨hy,by zprice [e,hp]⟩ (by unfold rim; zprice [e,hp])
  · rw [he,mem_disc]
    unfold rim at hr
    zprice [hx.depth_val,hr]

/-! ## Criterion to build rich fields -/

variable {p q : ℝ}

theorem Garden.Rich.sew (hf : (row σ k).Rich f) : Sew σ k (unwind f) := hf

theorem Garden.Rich.crop (hf : (row σ k).Rich f) : ∃ p, (row σ k).Crop p f :=
  let ⟨p,hp⟩ := hf.sew.bound
  ⟨p,hf,fun hx => hp _ hx.volume _ hx.boll _ _ hx.mem⟩

def rail (σ k : Bool) (f : Plant Bobbin A) (ξ : Dial) (R : Recipe) : Rail A :=
  stow σ k ξ (unwind f ξ R)

/-- Criterion, with regularity in recipe and liftability stated
on the leg directly, and glyph, arc and twist conditions on the rail. -/
theorem lace
    (hp : ∀ {z x}, (row σ k).patch z x → Price p (f z x))
    (hol : ∀ {ξ}, Vol ξ → ∀ {R}, R ∈ Boll → ∀ {θ x}, (θ,x) ∈ rect σ k ξ →
      Hol (fun S => f ⟨ξ,S,θ⟩ x) (disc 0 R))
    (lifts : ∀ {ξ}, Vol ξ → ∀ i,
      LiftsOn (fun w => Cart.coord (f ⟨ξ,w.1,w.2.1⟩ w.2.2) i) (Boll ×ˢ rect σ k ξ))
    (glyph : ∀ {R}, R ∈ Boll → ∀ {ξ}, Vol ξ → ∀ {a}, DialTier a ξ →
      Glyph (Shade.plan a) Lens.tri Beacon.pilot.width (way σ) (rail σ k f ξ R))
    (line : ∀ {R}, R ∈ Boll → ∀ {d}, FullLine d → ∀ {u}, Price 0 u →
      ∀ θ {χ}, χ ∈ strip → ∀ n, Arc (fun t => rail σ k f (d t) R u θ χ n))

    (twist : ∀ {R}, R ∈ Boll → ∀ {φ ξ ξ'}, Vol ξ → Vol ξ' → Twist φ ξ ξ' →
      ∀ {u}, Price 0 u → ∀ θ {χ}, χ ∈ strip → ∀ n,
        rail σ k f ξ' R u θ χ n = rail σ k f ξ R u (θ+φ) χ n) :
    (row σ k).Crop p f := by
  refine ⟨⟨⟨p,fun _ hv _ hr _ _ hx => hp ⟨hv,hr,hx⟩⟩,lifts,hol,fun {R} hr => ?_⟩,hp⟩
  exact ⟨⟨p,fun _ hv _ hu _ _ hχ _ => hp ((Key.mk hv hr).lookup hu hχ)⟩,
    fun _ hv _ => glyph hr hv,
    fun _ hd _ hu θ _ => line hr hd hu θ,
    fun _ _ _ hv hv' ht _ hu θ _ => twist hr hv hv' ht hu θ⟩

variable {ξ : Dial} {R : Recipe}

theorem Garden.Rich.strand (hf : (row σ k).Rich f) (hr : R ∈ Boll) :
    Strand σ (fun ξ => rail σ k f ξ R) := hf.sew.strung hr

/-! ## Division by depth -/

theorem edge_value (hz : Key z) (hu : Price 0 u) (hχ : χ ∈ strip) :
    kZ (stitchAt σ k z u n χ) = K.cos χ := by
  rw [(hz.lookup hu hχ).depth, lookup_chi hχ]

section
variable (van : ∀ {z x}, (row σ k).patch z x → rim x → f z x = 0)
include van

private theorem wall_z (hv : Vol ξ) (hr : R ∈ Boll) :
    WallZero (rail σ k f ξ R) := by
  intro u hu θ n
  have hz : Key ⟨ξ,R,θ⟩ := ⟨hv,hr⟩
  have hw := lane_wall pilot_nonneg
  exact van (hz.lookup hu hw) ((hz.lookup hu hw).rim_wall (lookup_chi hw))

private theorem peel (hv : Vol ξ) (hr : R ∈ Boll) (hu : Price 0 u) (θ : Phase) :
    (rail σ k f ξ R).peelCos u θ χ n = (K.cos χ)⁻¹ • rail σ k f ξ R u θ χ n := by
  unfold Rail.peelCos Channel.peelCos
  split
  next he =>
    subst χ
    have hz : Key ⟨ξ,R,θ⟩ := ⟨hv,hr⟩
    have e : (fun y => rail σ k f ξ R u θ y n) =ᶠ[nhdsZ wallAngle] (fun _ => 0) := by
      filter_upwards [disc_mem_nhdsZ (s 860)] with y hy
      have hl := in_lane (disc_anti (by price []) hy)
      apply van (hz.lookup hu hl)
      have hd := (hz.lookup (σ:=σ) (k:=k) (n:=n) hu hl).depth_val
      rw [lookup_chi hl] at hd
      unfold rim; zprice [hd,mem_disc.mp hy]
    rw [show K.pi/2 = wallAngle from rfl, difZ_congr e, difZ_const, neg_zero, wall_z van hv hr _ hu, smul_zero]
  · rfl

/-- Removal: if a rich field vanishes on the rim,
we can divide it by wall depth and still have a rich field. -/
theorem divide_depth (hf : (row σ k).Rich f) :
    (row σ k).Rich (fun z x => (kZ x)⁻¹ • f z x) := by
  obtain ⟨p,hp⟩ := hf.crop

  let g := fun z x => (kZ x)⁻¹ • f z x
  have e : ∀ {ξ R}, Vol ξ → R ∈ Boll → ∀ {u}, Price 0 u → ∀ {θ χ}, χ ∈ strip → ∀ n,
      rail σ k g ξ R u θ χ n = (K.cos χ)⁻¹ • rail σ k f ξ R u θ χ n := by
    intro ξ R hv hr u hu θ χ hl n
    change (kZ (stitchAt σ k ⟨ξ,R,θ⟩ u n χ))⁻¹ • _ = _
    rw [edge_value ⟨hv,hr⟩ hu hl]; rfl
  refine (lace (f:=g) (p:=-(s 860 : ℝ) + p) ?_ ?_ ?_ ?_ ?_ ?_).rich
  · intro z x hx
    by_cases h : rim x
    · simp only [g,van hx h,smul_zero]; exact .zero
    have : Low (s 860) (kZ x) := by unfold rim at h; zprice [h]
    exact this.inv.smul (hp.price hx)
  · exact fun hv _ hr _ _ hx => Hol.smul (.const _) (hf.sew.hol hv hr hx)
  · intro ξ hv i
    -- Use a capped reciprocal, liftable even at depth zero.
    have h : LiftsOn (fun w => kZ w.2.2) (Boll ×ˢ rect σ k ξ) :=
      depth_crop.rich.sew.lifts hv ()
    have hm := mon_pos (s 861)
    refine ((h.div ((h.mul h).max (.const _))
      (fun _ _ => (hm.trans_le (le_max_right ..)).ne')).smul (hf.sew.lifts hv i)).congr ?_
    intro w hw
    change (_ / _) • Cart.coord (f ⟨ξ,w.1,w.2.1⟩ w.2.2) i = Cart.coord (_⁻¹ • _) i

    by_cases h : rim w.2.2
    · rw [van (z:=⟨ξ,w.1,w.2.1⟩) (x:=w.2.2) ⟨hv,hw.1,hw.2⟩ h]; simp
    unfold rim at h
    have hl : Low (s 860) (kZ w.2.2) := by zprice [h]
    have lt : mon (s 861) ≤ kZ w.2.2 * kZ w.2.2 := by
      zprice +sign [hl,mul_self_nonneg (kZ w.2.2)]
    have hh : kZ w.2.2 / (kZ w.2.2*kZ w.2.2) = (kZ w.2.2)⁻¹ := by field_simp [hl.ne_zero]
    rw [max_eq_left lt,hh,map_smul,Pi.smul_apply]
  · intro R hr ξ hv a ha
    have ok := glyphOK hv ha
    exact (((hf.strand hr).glyph _ hv _ ha).peelCos ok (wall_z van hv hr)).congr ok
      fun _ hu _ _ hl _ => (peel van hv hr hu _).trans (e hv hr hu hl _).symm
  · intro R hr d hd u hu θ χ hl n
    exact (Arc.smul (.const _) ((hf.strand hr).line _ hd _ hu θ _ hl n)).congr
      fun _ ht => (e (hd.vol _ ht) hr hu hl n).symm
  · intro R hr φ ξ ξ' hv hv' ht u hu θ χ hl n
    rw [e hv' hr hu hl,e hv hr hu hl,
      (hf.strand hr).twist _ _ _ hv hv' ht _ hu θ _ hl n]

end

/-! ## Filling in the rim -/

theorem Garden.patch.enter_rim (hx : (leg σ).patch z x) (h : ¬away σ z x) : rim x := by
  have hh : ¬Low (s 861) (kZ x) := fun e => h ⟨hx,e⟩
  unfold rim
  zprice [hh]

theorem Garden.patch.rim_near (hx : (leg σ).patch z x) (hr : rim x) :
    ∀ᶠ y in nhdsZ x, rim y := by
  filter_upwards [disc_mem_nhdsZ (s 862)] with y hy
  have e := (depth_diff hx hy).mono (show (s 860 : ℝ) ≤ _ by price [])
  unfold rim at hr ⊢
  simpa using e.add hr

open Classical in
def fill (σ : Bool) (f : Plant Bobbin A) : Plant Bobbin A :=
  fun z x => if away σ z x then f z x else 0

theorem filled (hx : away σ z x) : fill σ f z x = f z x := ite_eq_left hx

theorem fill_sub (f g : Plant Bobbin A) : fill σ (f - g) = fill σ f - fill σ g := by
  funext z x; simp only [Pi.sub_apply,fill]; split
  · rfl
  · exact (sub_self _).symm

theorem fill_rich (hf : Fraction σ f)
    (van : ∀ {z x}, away σ z x → rim x → f z x = 0) :
    (leg σ).Rich (fill σ f) := by
  obtain ⟨n,h⟩ := hf
  induction n with
  | zero =>
    obtain ⟨g,hg,e⟩ := h
    simp only [pow_zero,one_smul] at e
    refine hg.congr fun {z x} hx => ?_
    unfold fill
    split
    · exact e ‹_›
    · exact total_zero hg (fun hy hr => (e hy).trans (van hy hr)) hx (hx.enter_rim ‹_›)
  | succ n ih =>
    obtain ⟨g,hg,e⟩ := h
    have v : ∀ {z x}, (leg σ).patch z x → rim x → g z x = 0 :=
      fun hx => total_zero hg (fun hy hr => by rw [e hy,van hy hr,smul_zero]) hx
    exact ih ⟨_,divide_depth v hg, fun hx => by
      rw [e hx,pow_succ',mul_smul,inv_smul_smul₀ hx.2.ne_zero]⟩

theorem loud_near {a : X → K} {b} (ha : HolAt a x) (h : b < |a x|) :
    ∀ᶠ y in nhdsZ x, b < |a y| := by
  obtain ⟨p,hp⟩ := exists_exact (sub_pos.mpr h).ne'
  obtain ⟨q,hq⟩ := ha.contAtZ p
  filter_upwards [disc_mem_nhdsZ q] with y hy
  have e := (mem_disc.mp (hq hy)).abs_lt hp.low
  rw [abs_of_pos (sub_pos.mpr h), abs_sub_comm (a y)] at e
  have u := (abs_sub_abs_le_abs_sub (a x) (a y)).trans_lt e
  simpa using u

def mute (σ : Bool) (z : Bobbin) (x : X) : Prop :=
  rim x ∨ 0.44 < |nick σ z x|

def legMute (σ : Bool) : (leg σ).Weed :=
  ⟨mute σ, fun hx h => h.elim (fun hr => (hx.rim_near hr).mono fun _ => .inl)
    (fun he => (loud_near (nick_crop.holAt hx) he).mono fun _ => .inr)⟩

def vergeMute (σ : Bool) : (scope σ true).Weed :=
  ⟨mute σ, fun hx => (legMute σ).near hx.in_leg⟩

abbrev Amid (σ : Bool) (p : ℝ) (f : Plant Bobbin A) := Seed (vergeMute σ) p f

theorem Amid.to_leg (hf : Amid σ p f) : Seed (legMute σ) p (fill σ f) where
  rich := fill_rich hf.rich fun hx hr => hf.off hx (.inl hr)
  price _ := by unfold fill; split; exact hf.price ‹_›; exact .zero
  off _ h := by unfold fill; split; exact hf.off ‹_› h; rfl

theorem from_leg (hf : Seed (legMute σ) p f) : Amid σ p f :=
  ⟨hf.toCrop.scope, fun hx => hf.off hx.in_leg⟩

theorem amid_complete : ((vergeMute σ).grade (A:=A)).Complete := by
  intro u hu
  obtain ⟨f,hf⟩ := row_complete.grade (W:=legMute σ) (u:=fun i => fill σ (u i)) fun p =>
    let ⟨n,hn⟩ := hu p
    ⟨n, fun i hi j hj => by rw [← fill_sub]; exact Amid.to_leg (hn i hi j hj)⟩
  refine ⟨f, fun p => ?_⟩
  exact (hf p).mono fun _ hi => (from_leg hi).congr fun {z x} hx =>
    congrArg (· - f z x) (filled hx)

theorem amid_solve {F : Plant Bobbin A → Plant Bobbin A}
    (h : Gains (vergeMute σ) q F) (pos : 0 < q)
    (hf : Amid σ p f) :
    ∃ g, Amid σ p g ∧ ∀ {z x}, (scope σ true).patch z x → g z x = f z x + F g z x := by
  have h₀ : Amid σ p (F 0) := (h.hits (.zero (p:=p))).mono
    (le_add_of_nonneg_right pos.le)
  obtain ⟨g,hg,e⟩ := (h.pulls f).fix pos amid_complete ((vergeMute σ).grade.add hf h₀)
  exact ⟨g,hg,fun hx => eq_of_seed e hx⟩

/-! ## Primitive -/

theorem Garden.patch.rim_flow (hx : (leg σ).patch z x) (hr : rim x) {y}
    (hy : (leg σ).patch z y) (hc : chi y ∈ Set.uIcc wallAngle (chi x)) :
    rim y := by
  have h : High (s 860) (chi x - wallAngle) := by unfold rim at hr; zprice [hr,hx.depth_val]
  have e : |chi y - wallAngle| ≤ |chi x - wallAngle| := by
    rcases Set.mem_uIcc.mp hc with hy | hy
    · rw [abs_of_nonneg (sub_nonneg.mpr hy.1),abs_of_nonneg (sub_nonneg.mpr (hy.1.trans hy.2))]
      gcongr; exact hy.2
    · rw [abs_of_nonpos (sub_nonpos.mpr hy.2),abs_of_nonpos (sub_nonpos.mpr (hy.1.trans hy.2))]
      gcongr; exact hy.1
  unfold rim
  zprice +sign [h,e,hy.depth_val]

def stream (σ : Bool) (f : Plant Bobbin A) := flow σ (fill σ f)

variable {RepA : Type} [Reps A RepA] [AddCommGroup RepA] [Module ℝ RepA] [RepsCart A RepA]

include RepA in
theorem Amid.stream (hf : Amid σ p f) : Amid σ p (stream σ f) := by
  refine from_leg ⟨hf.to_leg.toCrop.flow, fun hx ho =>
    flow_off hx (fun y hy hn hc => hf.to_leg.off hy ?_)⟩
  rcases ho with hr | h
  · exact .inl (hx.rim_flow hr hy hc)
  · right; rwa [hn]

theorem stream_sub (f g : Plant Bobbin A) :
    stream σ (f-g) = stream σ f - stream σ g := by unfold stream; rw [fill_sub,flow_sub]

theorem stream_congr (eq : ∀ {z x}, (scope σ true).patch z x → f z x = g z x) :
    stream σ f = stream σ g := by
  unfold stream; congr 1; funext z x; unfold fill; split; exact eq ‹_›; rfl

include RepA

theorem stream_euler (hf : Amid σ p f) (hx : (scope σ true).patch z x) :
    rollD σ (stream σ f) z x = f z x :=
  (flow_euler hf.to_leg.toCrop hx.in_leg).trans (filled hx)

theorem of_euler (hf : Amid σ p f) (hg : Amid σ q g)
    (hd : ∀ {z x}, (scope σ true).patch z x → rollD σ f z x = g z x)
    (hx : (scope σ true).patch z x) : f z x = stream σ g z x := by
  refine (filled hx).symm.trans (drive_integrate hf.to_leg.rich
    (fun hy he => hf.to_leg.off hy (.inl (hy.rim_wall he)))
    hg.to_leg.toCrop (fun {z y} hy => ?_) hx.in_leg)
  by_cases h : (scope σ true).patch z y
  · rw [filled h,← hd h]
    exact difZ_congr ((patch_near h).mono fun _ ht => filled ht) _
  · have ho : mute σ z y := .inl (hy.enter_rim h)
    rw [hg.to_leg.off hy ho]
    exact (difZ_congr (show fill σ f z =ᶠ[nhdsZ y] (fun _ => 0) from
      hf.to_leg.off_near hy ho) _).trans (difZ_const ..)

end

/-!
## Inverting exterior waves

The two wave operators on amplitudes admit the splitting into
optical transport and strictly contracting terms. In the boost
frame, this reduces to inverting Euler derivative plus a contraction.
With fields supported off rim it is the wall-based primitive
that inverts this derivative, preserving widths as shown above.
-/

section
open ZoomCalc
open scoped FastAdd

section
variable [Zoom]
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

namespace Garden.Seed

variable {Z : Type} {D : Garden Z} {W : D.Weed} {p q : ℝ} {f g : Plant Z A}

theorem neg (hf : Seed W p f) : Seed W p (fun z x => -f z x) := W.grade.neg hf
theorem add (hf : Seed W p f) (hg : Seed W p g) : Seed W p (fun z x => f z x + g z x) :=
  W.grade.add hf hg

theorem smul (hf : Seed W p f) {s : Plant Z K} (hs : D.Crop q s) :
    Seed W (q+p) (fun z x => s z x • f z x) :=
  ⟨hs.smul hf.toCrop, fun hx ho => by rw [hf.off hx ho,smul_zero]⟩

theorem csmul [Module KC A] [IsScalarTower K KC A] [PriceSMul KC A]
    (hf : Seed W p f) {s : Plant Z KC} (hs : D.Crop q s) :
    Seed W (q+p) (fun z x => s z x • f z x) :=
  ⟨hs.csmul hf.toCrop, fun hx ho => by rw [hf.off hx ho,smul_zero]⟩

end Garden.Seed
end

open ZoomCalc Wave Wave.Pr Screen Filter Garden AxK
open Catalyst (Recipe Boll)
open scoped Matrix
open scoped FastAdd

variable [Request] [Design] [Block] [Loom] [Dress] [Beacon] [Lens] [Shade]

-- Internal development towards RibbonTheory: we use a common workspace
-- (including calculus theories) in a group of lemmas.

set_option linter.unusedSectionVars false

variable [StrandTheory] [ArcTheory]

variable [Spoke] [ElemTheory] [IntegrationTheory] [GenericTheory]
variable [Wire] [WireOK] [DressBasic] [Batten]
variable {σ k : Bool} {z : Bobbin} {x : X}

open Tint (wash)
variable [Cal.ZoomTheory] [Capsule] [Hertz]

open Screen.Pulse
variable [GlyphTheory]

namespace Chips

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable [Module KC A] [IsScalarTower K KC A] [Bins A] [Binned A] [Racked A]
variable [PriceSMul KC A] {p : ℝ}
variable {wave tr : Part A} (c : Chips σ true wave tr) (B : Bearing A)
variable {y y' w : Plant Bobbin A}

private theorem hoist (hy : Amid σ p y) :
    Amid σ (p - s 874) (fun z x => B.hoist σ true z x (y z x)) :=
  ⟨B.hoist_crop hy.toCrop, fun hx ho => by rw [hy.off hx ho,map_zero]⟩

private theorem lower (hy : Amid σ p y) :
    Amid σ (p - s 874) (fun z x => B.lower σ true z x (y z x)) :=
  ⟨B.lower_crop hy.toCrop, fun hx ho => by rw [hy.off hx ho,map_zero]⟩

/-- All terms besides Euler derivative in the boost frame. -/
def rest (y : Plant Bobbin A) : Plant Bobbin A :=
  fun z x => B.slip σ true z x (y z x) +
    B.hoist σ true z x (c.crumb z (fun t => B.lower σ true z t (y z t)) x)

theorem rest_amid (hy : Amid σ p y) : Amid σ (p+1000) (c.rest B y) :=
  Seed.add
    ⟨(B.slip_crop hy.toCrop).mono (add_comm ..).le,
      fun hx ho => by rw [hy.off hx ho,map_zero]⟩
    ((hoist B ((lower B hy).cook c.cost)).mono (by price [Hertz.high]))

theorem rest_sub (hy : Amid σ p y) (hy' : Amid σ p y')
    (hx : (scope σ true).patch z x) :
    c.rest B (y - y') z x = c.rest B y z x - c.rest B y' z x := by
  simp only [rest,Pi.sub_apply,map_sub]
  rw [c.cost.map_sub (tame hx) ((lower B hy).holAt hx) ((lower B hy').holAt hx),map_sub,
    sub_add_sub_comm]

variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

include R in
theorem gains : Gains (vergeMute σ) 1000 (fun y => stream σ (-c.rest B y)) := by
  refine ⟨fun hy => Amid.stream ((c.rest_amid B hy).neg), ?_⟩
  intro p y y' hy hy' z x hx
  have e : stream σ (-c.rest B (y - y')) =
      stream σ (-c.rest B y - -c.rest B y') :=
    stream_congr fun hyx => by
      simp only [Pi.neg_apply,Pi.sub_apply,c.rest_sub B hy hy' hyx, neg_sub_neg, neg_sub]
  rw [e,stream_sub]; rfl

variable (fits : ∀ {z x}, (scope σ true).patch z x → ∀ {f : X → A}, HolAt f x →
  slowBy σ true z x • tr z f x = B.cross σ true z f x)
include fits

theorem boost (hw : Amid σ p w)
    (e : ∀ {z x}, (scope σ true).patch z x → B.hoist σ true z x (w z x) = y z x)
    (hx : (scope σ true).patch z x) :
    B.hoist σ true z x (scaleNote σ true z x • wave z (w z) x) =
      rollD σ y z x + c.rest B y z x := by
  have near := patch_near hx
  have eq : w z =ᶠ[nhdsZ x] (fun t => B.lower σ true z t (y z t)) :=
    near.mono fun _ ht => by dsimp only; rw [← e ht, B.lower_hoist ht]

  have eh : (fun t => B.hoist σ true z t (w z t)) =ᶠ[nhdsZ x] y z :=
    near.mono fun _ ht => e ht
  rw [c.cut hx, fits hx (hw.holAt hx), map_add, B.pass hx (hw.holAt hx),
    difZ_congr eh,e hx,c.cost.congr z eq,add_assoc]
  rfl

include R c

theorem solve {f} (hf : Amid σ p f) :
    ∃ w, Amid σ (p - s 876) w ∧
      ∀ {z x}, (scope σ true).patch z x → wave z (w z) x = f z x := by
  have hb := hoist B (hf.csmul scale_note)
  obtain ⟨y,hy,e⟩ := amid_solve (c.gains B) (by norm_num) hb.stream
  have hw := lower B hy
  refine ⟨_,hw.mono (by price []),fun {z x} hx => ?_⟩
  have hn : Amid σ _ (-c.rest B y) := (c.rest_amid B hy).neg
  have hd := (difZ_congr ((patch_near hx).mono fun _ ht => e ht) (drive σ z x)).trans
    ((hb.stream.holAt hx).difZ_add (hn.stream.holAt hx) _)
  have inj : Function.Injective (B.hoist σ true z x) :=
    Function.LeftInverse.injective (B.lower_hoist hx)
  apply smul_right_injective _ hx.scale_note_ne
  apply inj
  rw [c.boost B fits hw (y:=y) (fun hu => B.hoist_lower hu _) hx]
  rw [← eq_sub_iff_add_eq, sub_eq_add_neg]
  exact hd.trans (congrArg₂ (· + ·) (stream_euler hb hx) (stream_euler hn hx))

theorem null (hw : Amid σ p w)
    (eq : ∀ {z x}, (scope σ true).patch z x → wave z (w z) x = 0)
    (hx : (scope σ true).patch z x) : w z x = 0 := by
  have hy := hoist B hw
  rw [← B.lower_hoist hx (w z x)]
  refine (congrArg _ ((c.gains B).null (by norm_num) hy ?_ hx)).trans (map_zero _)
  intro u t ht
  refine of_euler hy (c.rest_amid B hy).neg (fun hx => ?_) ht
  apply eq_neg_of_add_eq_zero_left
  rw [← c.boost B fits hw (fun _ => rfl) hx,eq hx,smul_zero,map_zero]

end Chips

variable {p : ℝ}

theorem tensor_wave {f : Plant Bobbin Quad} (hf : Amid σ p f) :
    ∃ w, Amid σ (p - s 876) w ∧
      ∀ {z x}, (scope σ true).patch z x → hitM σ z (w z) x = f z x :=
  (chipsM σ).solve bearingM trM_cross hf

theorem vector_wave {w : Plant Bobbin Cord} (hw : Amid σ p w)
    (eq : ∀ {z x}, (scope σ true).patch z x → hitV σ z (w z) x = 0)
    (hx : (scope σ true).patch z x) : w z x = 0 :=
  (chipsV σ).null bearingV trV_cross hw eq hx

/-! ## Slice adjustment -/

abbrev outer (σ : Bool) := scope σ true

theorem fast_holds : (outer σ).stove.Holds J (fun z _ => invFast z) :=
  invFast_crop.scope

def cutVec : Cord := wash dt

theorem cut_keeps : (outer σ).stove.Keeps 0 (fun _ _ => cutVec) :=
  (Crop.const dt_price).wash.keeps

def quickInv (σ : Bool) : Part Cord :=
  fun z v x => Waves.rankInv cutVec (spokeCov σ z x) (↑(slope σ z x 0)⁻¹) (v x)

theorem quick_cooks : Cooks (outer σ).stove 0 (quickInv σ) :=
  (Waves.cooks_rankInv (r:=0) cut_keeps spoke_crop.scope.keeps time_inv_crop.scope.ofK).mono
    (by simp)

def quickRest (σ : Bool) : Part Cord :=
  fun z v x => invFast z • Waves.Axle (net true z) (fun _ => cutVec) v x +
    Waves.rankOne cutVec (tailNote σ z x) (v x)

theorem rest_cooks : Cooks (outer σ).stove 10 (quickRest σ) :=
  (((fetch.axle (cut_keeps.mono (by price []))).smul fast_holds).mono
    (by price [Hertz.high])).add
    ((Waves.cooks_rankOne cut_keeps tail_note.scope.keeps).mono (by price [Hertz.high]))

def lieWave (σ : Bool) (v : Plant Bobbin Cord) : Plant Bobbin Quad :=
  fun z => Waves.nL (net true z) (invFast z) (note σ z) (v z)

private theorem rank_sub (m n n' v : Cord) :
    Waves.rankOne m (n-n') v = Waves.rankOne m n v - Waves.rankOne m n' v := by
  rw [Waves.rankOne,dotProduct_sub,sub_smul,smul_sub,sub_add_sub_comm,smul_sub]
  rfl

theorem adjust {r} (hr : Amid σ p r) :
    ∃ v, Amid σ p v ∧ ∀ {z x}, (outer σ).patch z x →
      Waves.slice cutVec (lieWave σ v z x) = r z x := by
  obtain ⟨y,hy,e⟩ := amid_solve (cook_gain (rest_cooks.comp quick_cooks).neg) (by norm_num) hr
  refine ⟨_,(hy.cook quick_cooks).mono (by simp),fun {z x} hx => ?_⟩
  let v := quickInv σ z (y z)
  have hi : Waves.rankOne cutVec (spokeCov σ z x) (v x) = y z x := by
    apply Waves.rankOne_inv
    have h : cutVec ⬝ᵥ spokeCov σ z x = ↑(dt ⬝ᵥ slope σ z x) := by
      change wash dt ⬝ᵥ wash (slope σ z x) = _
      simp [dotProduct,wash_i,KC.ofK_sum]
    rw [h,dot_dt,← KC.ofK_mul,inv_mul_cancel₀ hx.in_leg.time_price.ne_zero, KC.ofK_one]
  have h : quickRest σ z v x + y z x = r z x := by
    calc
      _ = y z x - -quickRest σ z v x := by rw [sub_neg_eq_add,add_comm]
      _ = _ := sub_eq_iff_eq_add.mpr (e hx)
  rw [quickRest,tailNote,rank_sub,hi,← add_sub_assoc,sub_add_cancel] at h
  exact (Waves.nAxle_eq (net true z) (fun _ => cutVec) (invFast z) (note σ z) v x).trans h

theorem lie_amid {v} (hv : Amid σ p v) : Amid σ p (lieWave σ v) :=
  (hv.cook (((fetch.deform.smul fast_holds).mono (by price [Hertz.high])).add
    ((Waves.cooks_eeSym note_crop.scope.keeps).pref .I))).mono (by simp)

/-! ## Einstein cancellation in the physical chart -/

open EE.Spot

def rawWave (σ : Bool) (l : Plant Bobbin Quad) : Plant Bobbin Quad :=
  fun z => linEinstein (-3) (net true z) (fun y => buzz σ z y • l z y)

def undoWave (σ : Bool) (l : Plant Bobbin Quad) : Plant Bobbin Quad :=
  fun z x => (2 * invFast z * 1) • Waves.rev (net true z x)
    ((buzz σ z x)⁻¹ • rawWave σ l z x)

structure PreWave (σ : Bool) (p : ℝ) (l : Plant Bobbin Quad) : Prop where
  crop : (outer σ).Crop p l
  symmetric {b y} (hy : (outer σ).patch b y) : (l b y).IsSymm
  support {b y} (hy : (outer σ).patch b y) (he : 0.44 < |nick σ b y|) : l b y = 0
  solves {b y} (hy : (outer σ).patch b y) (hr : rim y) : rawWave σ l b y = 0

theorem outer_rate : (outer σ).rate = (s 862 : ℝ) := rfl

variable {l : Plant Bobbin Quad}

theorem PreWave.stripped (h : PreWave σ p l) :
    Amid σ (-9*(2*J) + p) (fun z x => (buzz σ z x)⁻¹ • rawWave σ l z x) := by
  have hr : (outer σ).rate ≤ 2*J := by rw [outer_rate]; price [Hertz.high]
  have fetch' : Waves.Fetch (hot hr) (2*J) (net true) :=
    ⟨by price [Hertz.high], le_rfl,
     net_crop.keepHot.mono (by price [Hertz.high]),
     grid_crop.keepHot.mono (by price [Hertz.high])⟩

  refine ⟨((h.crop.chroma (tune σ)).cook
    (tune_crop.scope.mono (by rw [outer_rate]; price [Hertz.high])) fetch'.linE).crop,
    fun {z x} hx ho => ?_⟩
  suffices hh : rawWave σ l z x = 0 by rw [hh,smul_zero]
  rcases ho with hr | he
  · exact h.solves hx hr
  · apply fetch'.linE.of_eventually_zero
    filter_upwards [patch_near hx,loud_near (nick_crop.holAt hx.in_leg) he] with y hy hh
    rw [h.support hy hh,smul_zero]

theorem PreWave.undo (h : PreWave σ p l) :
    Amid σ (p - 18 * J) (undoWave σ l) :=
  ((h.stripped.cook fetch.rev).csmul
    (((Crop.const (.ofNat 2)).mul invFast_crop.scope).mul (.const .one))).mono
    (by price [Hertz.high])

def deDonder (σ : Bool) (w : Plant Bobbin Quad) : Plant Bobbin Cord :=
  fun z => Waves.nC (net true z) (invFast z) (note σ z)
    (fun x => Waves.sym (w z x))

theorem deDonder_amid {w} (hw : Amid σ p w) :
    Amid σ (p - s 864) (deDonder σ w) :=
  let hd : Cooks (outer σ).stove 0
      (fun z => Waves.nD (net true z) (invFast z) (note σ z)) :=
    ((fetch.div.smul fast_holds).mono (by price [Hertz.high])).add
      (((Waves.cooks_sigDiv (g:=net true) grid_crop.keeps note_crop.scope.keeps).pref .I).mono
        (by simp))
  (hw.cook (hd.comp (fetch.rev.comp Waves.cooks_sym))).mono (by price [])

private theorem combined_symm (σ) (w : Plant Bobbin Quad) (v) (z : Bobbin) (x : X) :
    (Waves.sym (w z x) + lieWave σ v z x).IsSymm := by
  rw [Waves.sym,lieWave,Waves.nL]
  apply Matrix.IsSymm.add
  · apply Matrix.IsSymm.smul
    rw [Matrix.IsSymm,Matrix.transpose_add, Matrix.transpose_transpose,add_comm]
  apply Matrix.IsSymm.add
  · apply Matrix.IsSymm.smul
    exact Matrix.ext fun _ _ => add_comm ..
  · apply Matrix.IsSymm.smul
    apply Matrix.ext; intro _ _; simp [EE.sym,mul_comm,add_comm]

variable [Waves.GaugeTheory]

theorem PreWave.correct (h : PreWave σ p l)
    (vac : ∀ {b y}, (outer σ).patch b y → einstein (-3) (net true b) y = 0) :
    ∃ a : Plant Bobbin Quad, Amid σ (p - 20 * J) a ∧
      ∀ {b y}, (outer σ).patch b y →
        (a b y).IsSymm ∧ Waves.slice cutVec (a b y) = 0 ∧ rawWave σ (l + a) b y = 0 := by
  obtain ⟨w,hw,eq⟩ := tensor_wave h.undo
  have hs := (hw.cook (hr:=le_rfl) Waves.cooks_sym).mono (show p - 20 * J ≤ _ by price [Hertz.high])
  obtain ⟨v,hv,sl⟩ := adjust (((hs.cook (Waves.cooks_slice cut_keeps)).mono
    (zero_add _).ge).neg)

  -- The gauge lemma applies on each outer patch separately.
  let cancel {z x} (hx : (outer σ).patch z x) :=
    Waves.GaugeTheory.cancel (l:=l z) (w:=w z) (u:={y | (outer σ).patch z y})
      (fun _ h => patch_near (D:=outer σ) (z:=z) h) net_sea (fun _ => vac)
      (authentic hx.in_leg (fun _ h => h.1))

      (fun _ => h.crop.holAt) (fun _ => h.symmetric) (fun _ => hw.holAt) (fun _ => eq)

  -- The subsidiary wave is homogeneous, still supported off rim.
  have null : ∀ {b y}, (outer σ).patch b y → deDonder σ w b y = 0 :=
    fun hx => vector_wave (deDonder_amid hw) (fun hy => (cancel hy).1 _ hy) hx

  refine ⟨_,hs.add (lie_amid hv), fun {b y} hy => ⟨combined_symm ..,?_,?_⟩⟩
  · rw [Waves.slice,Matrix.vecMul_add]
    exact add_eq_zero_iff_neg_eq.mpr (sl hy).symm
  · unfold rawWave
    simp only [Pi.add_apply, ← add_assoc]
    exact (cancel hy).2 (fun _ => null) (v:=v b) (fun _ => hv.holAt) _ hy

end

/-!
# Completing the single-wave leg response

Reflecting proof (ADS G-end). Given a near-wall Einstein response
already through the badge and controlled in leg widths, correct it
to solve Einstein through the full leg. Also arrange an algebraic slice
away from the wall. This combines the reflow with the relation of
compact to physical Einstein.
-/

open ZoomCalc Filter
open scoped Matrix
open scoped FastAdd

open Cal EE.Spot
open Tint (re im wash)

section

variable [Zoom] [Cal.ZoomTheory] {x : X}

theorem vac_wash {g : X → Table} (hg : HolAt g x) :
    einstein (-3) (wash g) x = wash (einstein (-3) g x) := by
  have ng := niceM_zoom.mpr hg
  rw [Waves.washM,einstein,einstein, Waves.dm_wash ng, Waves.ddm_wash ng,
    show (wash g) x = wash (g x) from rfl, ← Waves.wash_inv]
  symm
  refine Matrix.ext ?_
  apply (EE.Rel.graph (algebraMap K KC)).einstein (p:=0)
  · show (algebraMap K KC) (-3) = -3
    rw [map_neg,map_ofNat]
  all_goals (repeat' intro); exact (Waves.washK _).symm

variable {z : X → K} {g : X → Table} {h k : X → Quad}

/-- First variation of compact Einstein, on complex variations
of the compact metric. -/
def listen (z : X → K) (g : X → Table) (h : X → Quad) (x : X) :=
  tint (fun v => WAction.dB z g v x) h

omit [Cal.ZoomTheory] in
theorem nice_re (hh : HolAt h x) : niceM (re h) x :=
  fun i j => (nice_zoom.mp (niceM_zoom.mpr hh i j)).linear KC.reₗ

omit [Cal.ZoomTheory] in
theorem nice_im (hh : HolAt h x) : niceM (im h) x :=
  fun i j => (nice_zoom.mp (niceM_zoom.mpr hh i j)).linear KC.imₗ

theorem listen_congr (hh : HolAt h x) (e : h =ᶠ[nhdsZ x] k) :
    listen z g h x = listen z g k x :=
  congrArg₂ Tint.pack
    ((WAction.dB_slot z g x).congr (nice_re hh) (e.mono fun _ hey => congrArg re hey))
    ((WAction.dB_slot z g x).congr (nice_im hh) (e.mono fun _ hey => congrArg im hey))

theorem listen_phys (hz : HolAt z x) (hne : z x ≠ 0) (int : WAction.Interior z g x)
    (hh : HolAt h x) :
    listen z g h x = (z x)^2 • linEinstein (-3) (wash (WAction.phys z g)) (WAction.phys z h) x := by
  have n := WAction.nice_phys hz hne (niceM_zoom.mpr hh)
  rw [Waves.linEinstein_twin int.phys_metric.nice n,listen,tint,
    int.phys_dB (nice_re hh),int.phys_dB (nice_im hh)]
  rw [show re (WAction.phys z h) = WAction.phys z (re h) from funext fun y => Tint.re_smul ((z y ^ 2)⁻¹) (h y),
    show im (WAction.phys z h) = WAction.phys z (im h) from funext fun y => Tint.im_smul ((z y ^ 2)⁻¹) (h y)]
  apply Tint.ext
  · rw [Tint.re_pack,Tint.re_smul,Tint.re_pack]
  · rw [Tint.im_pack,Tint.im_smul,Tint.im_pack]

end

open ZoomCalc Wave Wave.Pr Screen Filter Garden AxK
open Catalyst (Recipe Boll)
open scoped Matrix
open scoped FastAdd

variable [Request] [Design] [Block] [Loom] [Dress] [Beacon] [Lens] [Shade]

-- Internal development towards RibbonTheory: we use a common workspace
-- (including calculus theories) in a group of lemmas.

set_option linter.unusedSectionVars false

variable [StrandTheory] [ArcTheory]

variable [Spoke] [ElemTheory] [IntegrationTheory] [GenericTheory]
variable [Wire] [WireOK] [DressBasic] [Batten]
variable {σ k : Bool} {z : Bobbin} {x : X}

open Tint (wash)
variable [Cal.ZoomTheory] [Capsule] [Hertz]

open Screen.Pulse
variable [GlyphTheory]

variable [WAction.Theory]

theorem Garden.patch.fabric_metric (hx : (leg σ).patch z x) :
    IsMetricAt (fabric z) x :=
  ⟨niceM_zoom.mpr (fabric_crop.holAt hx),
    (patch_near hx).mono fun _ hy => hy.symm,hx.det⟩

theorem Garden.patch.interior (hx : (outer σ).patch z x) :
    WAction.Interior kZ (fabric z) x :=
  WAction.Theory.interior (Fintype.card_fin _) (depth_crop.holAt hx.in_leg)
    hx.in_leg.fabric_metric hx.2.ne_zero

theorem vac_phys (hx : (outer σ).patch z x) :
    einstein (-3) (net true z) x = 0 := by
  have h : WAction.B kZ (fabric z) x = 0 :=
    hx.in_leg.tablet.ein _ hx.in_leg.moat
  rw [hx.interior.phys_B] at h
  have e := (smul_eq_zero.mp h).resolve_left (pow_ne_zero _ hx.2.ne_zero)
  change einstein _ (wash (WAction.phys kZ (fabric z))) x = _
  rw [vac_wash (niceM_zoom.mp hx.interior.phys_metric.nice),e]
  exact map_zero washL

def concert (σ : Bool) (f : Plant Bobbin Quad) : Plant Bobbin Quad :=
  fun z => listen kZ (fabric z) (fun y => buzz σ z y • f z y)

def large (f : Plant Bobbin Quad) : Plant Bobbin Quad :=
  fun z => WAction.phys kZ (f z)

variable {p : ℝ} {f l : Plant Bobbin Quad}

theorem concert_hol (hf : (leg σ).Rich f) (hx : (leg σ).patch z x) :
    HolAt (fun y => buzz σ z y • f z y) x :=
  (wave_hol (tune_crop.holAt hx)).bilinear (hf.holAt hx)
    ((LinearMap.lsmul KC Quad).restrictScalars₁₂ K K)

theorem concert_raw (hf : (leg σ).Rich f)
    (e : ∀ {b y}, (outer σ).patch b y → large f b y = l b y)
    (hx : (outer σ).patch z x) :
    concert σ f z x = 0 ↔ rawWave σ l z x = 0 := by
  have hh := concert_hol hf hx.in_leg
  rw [concert,listen_phys (depth_crop.holAt hx.in_leg) hx.2.ne_zero hx.interior hh,
    smul_eq_zero,or_iff_right (pow_ne_zero _ hx.2.ne_zero)]
  refine iff_of_eq (congrArg (· = 0) ?_)
  apply (fetch (phys:=true) (σ:=σ)).linE.congr z
  exact (patch_near hx).mono fun y hy => by
    dsimp only; rw [← e hy,large,WAction.phys,WAction.phys,smul_comm]

/-- Through the full leg, with equation on the rim. -/
structure Hum (σ : Bool) (p : ℝ) (f : Plant Bobbin Quad) : Prop where
  crop : (leg σ).Crop p f
  symmetric {b y} (hy : (leg σ).patch b y) : (f b y).IsSymm
  support {b y} (hy : (leg σ).patch b y) (he : 0.44 < |nick σ b y|) : f b y = 0
  slice {b y} (hy : (leg σ).patch b y) (he : 0.001 ≤ kZ y) : f b y *ᵥ cutVec = 0
  solves {b y} (hy : (leg σ).patch b y) (hr : rim y) : concert σ f b y = 0

theorem Hum.pre (h : Hum σ p f) : PreWave σ (p - J) (large f) where
  crop := by
    unfold large WAction.phys
    simp_rw [← inv_pow,sq]
    exact ((depth_inv_crop.mul depth_inv_crop).smul h.crop.verge).mono (by price [Hertz.high])
  symmetric hy := (h.symmetric hy.in_leg).smul _
  support hy he := by rw [large,WAction.phys,h.support hy.in_leg he,smul_zero]
  solves hy hr := (concert_raw h.crop.rich (fun _ => rfl) hy).mp (h.solves hy.in_leg hr)

structure Song (σ : Bool) (p : ℝ) (f : Plant Bobbin Quad) : Prop extends Hum σ p f where
  ein {b y} (hy : (leg σ).patch b y) : concert σ f b y = 0

variable [Waves.GaugeTheory]

/-- Play an Einstein wave through the leg. -/
theorem Hum.sing (h : Hum σ p f) :
    ∃ g, Song σ (p - 21 * J) g ∧
      ∀ {b y}, (leg σ).patch b y → rim y → g b y = f b y := by
  obtain ⟨a,ha,eq⟩ := h.pre.correct vac_phys
  let c := fill σ a
  let g b y := f b y + (kZ y * kZ y) • c b y
  have hc := ha.to_leg
  have shape {b y} (hy : (leg σ).patch b y) :
      (c b y).IsSymm ∧ Waves.slice cutVec (c b y) = 0 := by
    by_cases h : (outer σ).patch b y
    · rw [show c b y = _ from filled h]; exact ⟨(eq h).1,(eq h).2.1⟩
    · rw [show c b y = 0 from ite_eq_right h]
      simp [Matrix.IsSymm,Waves.slice]
  have crop : (leg σ).Crop (p - 21 * J) g :=
    (h.crop.addm ((depth_crop.mul depth_crop).smul hc.toCrop)).mono (by price [Hertz.high])
  have same {b y} (hy : (leg σ).patch b y) (ho : mute σ b y) :
      g b y = f b y := by dsimp only [g,c]; rw [hc.off hy ho,smul_zero,add_zero]
  have big {b y} (hy : (outer σ).patch b y) :
      large g b y = (large f + a) b y := by
    simp only [large,WAction.phys,g,c,Pi.add_apply]
    rw [smul_add, ← sq, inv_smul_smul₀ (pow_ne_zero _ hy.2.ne_zero), filled hy]
  have ein {b y} (hy : (leg σ).patch b y) : concert σ g b y = 0 := by
    by_cases ho : (outer σ).patch b y
    · exact (concert_raw crop.rich big ho).mpr (eq ho).2.2
    · have hr := hy.enter_rim ho
      refine Eq.trans ?_ (h.solves hy hr)
      apply listen_congr (concert_hol crop.rich hy)
      filter_upwards [patch_near hy,hy.rim_near hr] with t ht hm
      exact congrArg _ (same ht (.inl hm))

  refine ⟨g,⟨⟨crop,?_,?_,?_,fun hy _ => ein hy⟩,ein⟩,fun hy hr => same hy (.inl hr)⟩
  · exact fun hy => (h.symmetric hy).add ((shape hy).1.smul _)
  · exact fun hy he => (same hy (.inr he)).trans (h.support hy he)
  · intro b y hy he
    obtain ⟨symm,sl⟩ := shape hy
    unfold Waves.slice at sl
    dsimp only [g]
    rw [Matrix.add_mulVec, h.slice hy he, Matrix.smul_mulVec, ← symm.eq,
      Matrix.mulVec_transpose,sl,smul_zero,add_zero]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Unary
