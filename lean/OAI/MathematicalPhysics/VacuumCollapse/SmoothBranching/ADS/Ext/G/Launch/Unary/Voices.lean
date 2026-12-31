module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Unary.Wrap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Unary.Reservoir
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Wave solvers in the paint variables

Reflecting proof (ADS G-end), toward the monophonic response.

* Wall latch, solving two coupled leading transport equations
  with contracting perturbations.
* Single waves on the legs: extending and turning the regular wave
  system, splitting it, solving by the latch.
* Mixed and soft waves against sources: elliptic inversion, and
  short radial Cauchy problem.
* Metric singles: transform, transport the Einstein property, and
  apply the exterior correction.

# Coupling the legs by the wall condition
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Unary

set_option autoImplicit false

@[expose] public section
noncomputable section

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
variable {σ k : Bool} {a : Bobbin} {x : X}

open Screen.Pulse
variable [Cal.ZoomTheory] [GlyphTheory] [Channel.Theory]
open Capsule
variable [Capsule] [Hertz] [OK] [Capsule.Theory] [Pin]

open Drums (FrameTheory)
variable [FrameTheory]

variable [Drums.Theory]
variable [Silk.Ward]
variable {b : Peg} {p q : ℝ}

abbrev PaintF := Plant Peg (Paint KC)
abbrev Brush := Plant Bobbin (Paint KC)
abbrev Twins := Bool → Brush

/-- Bulk right hand side to set equal to the ruling derivative. -/
structure Spring (σ : Bool) where
  rhs : Brush → Brush
  gains : Gains (distant σ) (-(c 175 : ℝ)) rhs
  narrow {p : ℝ} {f : Brush} (hf : Carried σ p f) {a : Bobbin} {x : X}
    (hx : (leg σ).patch a x) : rhs f a x ≠ 0 → High (c 176) (chi x - wallAngle)

/-- Mounted leg amplitude in wall variables, with its phase. -/
def mounted (σ : Bool) (f : Brush) : PaintF :=
  fun b x => KC.wave (phrase σ b x) • fasten σ f b x

namespace Spring

variable (r : ∀ σ, Spring σ)

structure Loaded (f : Twins) : Prop where
  carried (σ : Bool) : Carried σ (-8*J) (f σ)
  bulk (σ : Bool) {a : Bobbin} {x : X} (hx : (leg σ).patch a x) :
    rollD σ (f σ) a x = (r σ).rhs (f σ) a x
  collapse {b : Peg} {x : X} (hx : Spot b x) (he : z x = 0) :
    Cache.traceZ (mounted true (f true) b) x + Cache.traceZ (mounted false (f false) b) x =
      (0, startKey b x)

theorem impetus (r : Spring σ) : Gains (distant σ) 1 (fun f => flow σ (r.rhs f)) where
  hits hf := by
    have hu := r.gains.hits hf
    refine ⟨(flow_band (by zprice []) hu.toCrop (r.narrow hf)).mono (by zprice []),
      fun hx ho => flow_off hx fun _ hy e _ => hu.off hy ?_⟩
    exact show Out _ from e.symm ▸ (show Out _ from ho)
  sub hf hg _ _ hx := by
    rw [← Pi.sub_apply, ← Pi.sub_apply, ← flow_sub]
    exact flow_congr hx fun _ hy => r.gains.sub hf hg hy

def overtone (φ : Plant Peg K) : Plant Peg KC :=
  fun b x => KC.I * (twopi : KC) * dip φ b x

def pin : Plant Peg KC := fun b x => (overtone intervalPhase b x)⁻¹

theorem ii_price : ExactPrice 0 (KC.I * (twopi : KC)) := by
  simpa only [zero_add] using ExactPrice.I.mul twopi_price.ofK

theorem pin_crop : tape.Crop J pin := by
  have h := interval_crop.dip.invert (fun hx => hx.interval_normal)
  refine ((h.ofK.mul (Crop.const ii_price.inv.price)).mono (by simp)).congr fun _ => ?_
  simp only [pin,overtone,mul_inv_rev,KC.ofK_inv]

def brace (σ : Bool) (g : PaintF) : PaintF :=
  fun b x => KSph.sign σ • pin b x • g b x

theorem brace_ground {g : PaintF} (hg : Grounded p g) (σ) :
    Grounded (J+p) (brace σ g) :=
  ((hg.csmul pin_crop).smul (Crop.const (sign_price σ))).mono (by simp)

def pairGrade : Grade Twins where
  fits p f := ∀ σ, Carried σ p (f σ)
  zero _ := Garden.Seed.zero
  sub h k σ := (h σ).sub (k σ)
  mono h le σ := (h σ).mono le

theorem complete : pairGrade.Complete := by
  intro u hu
  have h (σ) : ∃ f, ∀ p, ∀ᶠ n in atTop, Carried σ p (u n σ - f) :=
    row_complete.grade (W:=distant σ) (fun p =>
      let ⟨n,hn⟩ := hu p
      ⟨n,fun i hi j hj => hn i hi j hj σ⟩)
  choose f hf using h
  exact ⟨f,fun p => eventually_all.mpr fun σ => hf σ p⟩

def flex (f : Twins) : PaintF :=
  hammer - (dip (fasten true (f true)) + dip (fasten false (f false)))

def launch (f : Twins) : Twins :=
  fun σ => carry σ (brace σ (flex f)) + flow σ ((r σ).rhs (f σ))

variable {f g : Twins}

theorem brace_flex (hf : pairGrade.fits (-8*J) f) (σ) :
    Grounded (-8*J) (brace σ (flex f)) := by
  have h : Grounded (-8*J-s 860) (flex f) :=
    (hammer_tape.mono (by zprice [])).sub
      ((hf true).fasten.dip.add (hf false).fasten.dip)
  exact (brace_ground h σ).mono (by zprice [Hertz.high])

theorem fits_launch (hf : pairGrade.fits (-8*J) f) :
    pairGrade.fits (-8*J) (launch r f) :=
  fun σ => ((brace_flex hf σ).carry σ).add (((r σ).impetus.hits (hf σ)).mono (by zprice []))

private theorem dip_gap (hf : pairGrade.fits q f) (hg : pairGrade.fits q g)
    (he : pairGrade.fits p (f-g)) (σ) :
    Grounded (p-s 860) (dip (fasten σ (f σ)) - dip (fasten σ (g σ))) :=
  (he σ).fasten.dip.congr fun hx =>
    ((hf σ).fasten.holAt hx).difZ_sub ((hg σ).fasten.holAt hx) _

theorem pulls : Pulls pairGrade (launch r) (-8*J) 1 := by
  intro p _ f g hf hg he σ
  have hh : Grounded (p-s 860) (flex f - flex g) := by
    rw [flex,flex,sub_sub_sub_cancel_left,← neg_sub (_ + _),add_sub_add_comm]
    exact ((dip_gap hf hg he true).add (dip_gap hf hg he false)).neg
  have hw : Grounded (p+1) (brace σ (flex f) - brace σ (flex g)) := by
    refine ((brace_ground hh σ).mono (by zprice [Hertz.high])).congr fun _ => ?_
    simp only [Pi.sub_apply,brace,smul_sub]
  rw [Pi.sub_apply,launch,launch,add_sub_add_comm]
  exact (hw.carry σ).add (((r σ).impetus.hits (he σ)).congr
    fun hx => (r σ).impetus.sub (hf σ) (hg σ) hx)

private theorem bulk_fix (hf : pairGrade.fits (-8*J) f)
    (eq : ∀ {a x}, (leg σ).patch a x → f σ a x = launch r f σ a x)
    (hx : (leg σ).patch a x) : rollD σ (f σ) a x = (r σ).rhs (f σ) a x := by
  have h := (brace_flex hf σ).toCrop
  have k := ((r σ).gains.hits (hf σ)).toCrop
  refine (difZ_congr ((patch_near hx).mono fun _ hy => eq hy) _).trans ?_
  refine (((h.carry σ).holAt hx).difZ_add (k.flow.holAt hx) _).trans ?_
  change rollD σ (carry σ _) _ _ + rollD σ (flow σ _) _ _ = _
  rw [roll_carry h hx,flow_euler k hx,zero_add]

private theorem wall_fix (hf : pairGrade.fits (-8*J) f)
    (eq : ∀ {a x}, (leg σ).patch a x → f σ a x = launch r f σ a x)
    (hx : Spot b x) (he : z x = 0) :
    fasten σ (f σ) b x = brace σ (flex f) b x := by
  rw [fasten, eq (hx.leg σ), launch, Pi.add_apply, Pi.add_apply,
    flow_wall ((r σ).gains.hits (hf σ)).rich (hx.leg σ) (hx.disk_angle he σ),add_zero]
  exact fasten_carry _ hx he σ

theorem wrinkle {φ : Plant Peg K} (hφ : tape.Crop p φ)
    {u : PaintF} (hu : tape.Crop q u) (hx : Spot b x) :
    difZ (fun y => KC.wave (φ b y) • u b y) x (inward x) =
      KC.wave (φ b x) • (overtone φ b x • u b x + dip u b x) := by
  let L := (LinearMap.lsmul KC (Paint KC)).restrictScalars₁₂ K K
  refine ((((wave_hol (hφ.holAt hx)).hasDifZ (inward x)).bilinear
    ((hu.holAt hx).hasDifZ _) L).difZ).trans ?_
  rw [wave_dif (hφ.holAt hx),smul_add,smul_smul]; rfl

private theorem octave (hx : Spot b x) :
    (overtone (phrase true) b x - overtone (phrase false) b x) * pin b x = 1 := by
  have he : dip intervalPhase b x = dip (phrase true) b x - dip (phrase false) b x :=
    ((phrase_crop true).holAt hx).difZ_sub ((phrase_crop false).holAt hx) _
  unfold pin overtone
  rw [← mul_sub,← KC.ofK_sub,← he]
  exact mul_inv_cancel₀ (ii_price.mul hx.interval_normal.ofK).ne_zero

theorem load : ∃ f, Loaded r f := by
  obtain ⟨f,hf,e⟩ := (pulls r).fix zero_lt_one complete (fits_launch r pairGrade.zero)
  have eq σ {a x} (hx : (leg σ).patch a x) : f σ a x = launch r f σ a x :=
    eq_of_seed (fun p => e p σ) hx
  refine ⟨f,hf,fun σ => bulk_fix r hf (eq σ),?_⟩
  intro b x hx he
  have ew σ := wall_fix r hf (eq σ) hx he
  have ep := (hx.phrase_wall he false).trans (hx.phrase_wall he true).symm
  have et := ew true; have ef := ew false
  simp only [brace,KSph.sign,Bool.false_eq_true,↓reduceIte,one_smul,neg_smul] at et ef
  unfold Cache.traceZ mounted
  rw [Prod.mk_add_mk]
  congr 1
  · rw [ep,et,ef]; simp
  · rw [← inward,wrinkle (phrase_crop true) (hf true).fasten.toCrop hx,
      wrinkle (phrase_crop false) (hf false).fasten.toCrop hx,
      ep, ← smul_add, add_add_add_comm, et,ef]
    rw [← hx.hammer_wall he true]
    congr 1
    rw [smul_neg, ← sub_eq_add_neg, ← sub_smul, smul_smul, octave hx, one_smul]
    exact sub_add_cancel _ _

end Spring
end

/-!
# The single legs in the paint variables

Reflecting proof (ADS G-end). In a wide yard we know the regular
wave system in capsule coordinates. We extend its coefficients
through the leg, changing also into core coordinates, so we can apply
the wave machinery. For the principal part we always take the
(true) compact inverse metric in core coordinates.

Then we solve the coupled single wave problems. With oscillations
stripped, we use leading transport as in the exterior; but now
we can mask off lower-order terms away from the wall. Even the
bend term is then small after integration, via the expansion estimate
from the boost. We obtain paint fields of full leg regularity that
solve the wave system on the badge, with the given coupling on the wall.
-/

section

open ZoomCalc Filter
open scoped Matrix
open scoped FastAdd

open Garden
open Cal (D)
open Tint (wash pack)

section
variable [Zoom]

abbrev Slot := Drums.PaintIx

/-- Coefficients of a wave system on the Paint components. -/
structure Yoke where
  head : X → Sq 4 KC
  first : Fin 4 → Slot → Slot → X → KC
  last : Slot → Slot → X → KC

namespace Yoke

variable (L : Yoke)

/-- Wave system on connection variations. -/
def fire (v : X → Color) : X → Color :=
  Waves.YY L.head L.first L.last v

/-- Principal part of one row. -/
def high (f : X → KC) (x : X) :=
  ∑ a, ∑ b, L.head x a b * D a (D b f) x

theorem row (v : X → Color) (x) (i : Slot) :
    bin i (L.fire v x) =
      L.high (fun y => bin i (v y)) x +
      (∑ a, ∑ j, L.first a i j x * D a (fun y => bin j (v y)) x) +
      (∑ j, L.last i j x * bin j (v x)) := by
  let : Fintype (Belt Color) := inferInstanceAs (Fintype Slot)
  rw [fire,Waves.YY,Bins.bin_rebin,Waves.Yrow]; simp [high,finsum_eq_sum_of_fintype]
  rfl

variable (m : X → Sq 4 KC)

/-- First-order correction from a chart matrix m. -/
def curve (d : Fin 4) (x : X) : KC :=
  ∑ a, ∑ b, ∑ c, L.head x a b * m x c a * D c (fun y => m y d b) x

/-- Expression in new chart with matrix m, setting the principal
coefficients exactly; the coefficients entered in L are already
functions of new chart points. -/
def turn (g : X → Sq 4 KC) : Yoke where
  head := g
  first d i j x :=
    (if i = j then L.curve m d x else 0) +
    ∑ b, m x d b * L.first b i j x
  last := L.last

/-- Coordinate change φ from old to new, with Jacobian m. -/
structure TurnAt (φ : X → X) (x : X) : Prop where
  source : HolAt φ x
  hol : HolAt m (φ x)
  jac : ∀ᶠ y in nhdsZ x, m (φ y) = wash (Cal.Jac φ y)

variable {m} {φ : X → X} {x : X}

variable [ArcTheory]

theorem chain (hφ : HolAt φ x) (hm : m (φ x) = wash (Cal.Jac φ x))
    {f : X → KC} (hf : HolAt f (φ x)) (a) :
    D a (fun y => f (φ y)) x = ∑ c, m (φ x) c a * D c f (φ x) := by
  refine (hf.difZ_comp hφ _).trans ((dif_sum hf _).trans ?_)
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hm,wash_ij,← hφ.difZ_apply]
  exact KC.smul_def ..

theorem TurnAt.one (h : TurnAt m φ x)
    {f : X → KC} (hf : HolAt f (φ x)) (a) :
    D a (fun y => f (φ y)) x = ∑ c, m (φ x) c a * D c f (φ x) :=
  chain h.source (by have he := of_eventually_nhdsZ h.jac; exact he) hf a

theorem TurnAt.DD (h : TurnAt m φ x)
    {f : X → KC} (hf : HolAt f (φ x)) (a b) :
    D a (D b (fun y => f (φ y))) x =
      ∑ c, m (φ x) c a * ∑ d, (D c (fun y => m y d b) (φ x) * D d f (φ x) +
        m (φ x) d b * D c (D d f) (φ x)) := by
  let g y := ∑ d, m y d b * D d f y
  have i d : HolAt (fun y => m y d b) (φ x) := h.hol.linear (G.binL (d,b,()))
  have j d : HolAt (D d f) (φ x) := hf.holAt_difZ_const _
  have t : HolAt g (φ x) := .sum fun d _ => (i d).mul (j d)
  have e : D b (fun y => f (φ y)) =ᶠ[nhdsZ x] fun y => g (φ y) := by
    filter_upwards [h.source.eventually,h.jac,
      h.source.contAtZ.tendsto.eventually hf.eventually] using fun _ a m d => chain a m d _
  refine (difZ_congr e _).trans ((h.one t _).trans ?_)
  refine Finset.sum_congr rfl fun c _ => congrArg (_ * ·) ?_
  exact (HolAt.difZ_sum (fun d _ => (i d).mul (j d)) _).trans
    (Finset.sum_congr rfl fun d _ => (i d).difZ_mul (j d) _)

structure Chart (M : Yoke) (g : X → Sq 4 KC) (m : X → Sq 4 KC) (φ : X → X) (x : X) :
    Prop extends TurnAt m φ x where
  head : M.head x = L.head (φ x)
  first (a i j) : M.first a i j x = L.first a i j (φ x)
  last (i j) : M.last i j x = L.last i j (φ x)
  principal : g (φ x) = m (φ x) * L.head (φ x) * (m (φ x))ᵀ

variable {L M : Yoke} {g : X → Sq 4 KC}

omit [ArcTheory] in
private theorem rotate {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → KC) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := by
  rw [Finset.sum_comm (f := fun c a => ∑ b, f a b c)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem Chart.high_turn (h : Chart L M g m φ x)
    {f : X → KC} (hf : HolAt f (φ x)) :
    M.high (fun y => f (φ y)) x =
      (∑ d, L.curve m d (φ x) * D d f (φ x)) + (L.turn m g).high f (φ x) := by
  simp only [high,h.head,h.toTurnAt.DD hf,curve,turn,h.principal]
  rw [mul_assoc (m (φ x))]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, mul_add,
    Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · symm; rw [Finset.sum_comm]; symm
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [rotate]; simp only [mul_assoc]
  · rw [rotate]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [rotate]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    rw [mul_left_comm]
    simp only [mul_assoc]

theorem Chart.fire_turn (h : Chart L M g m φ x)
    {v : X → Color} (hv : HolAt v (φ x)) :
    M.fire (fun y => v (φ y)) x = (L.turn m g).fire v (φ x) := by
  have t (i : Slot) : HolAt (fun y => bin i (v y)) (φ x) := hv.linear (G.binL i)
  refine bin_ext (fun i => ?_)
  rw [row,row,h.high_turn (t i)]
  simp only [h.last,h.first,h.toTurnAt.one (t _), turn, add_mul,
    Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [add_assoc _ (Yoke.high ..), add_left_comm _ (Yoke.high ..)]
  refine congrArg (· + _) (congrArg (_ + ·) (congrArg (_ + ·) ?_))
  rw [rotate]; refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [mul_left_comm,mul_assoc]

end Yoke

variable {Z : Type} [ArcTheory] {L : Z → Yoke} {x : X} {z : Z} {H : Garden Z}
variable {p q : ℝ}

namespace Yoke

variable (M : Yoke)

def push (θ : X → Cord) (v : X → Color) : X → Color :=
  Waves.trY M.head M.first θ v

/-- Normalized rotation by an oscillation. -/
def flame (μ : KC) (θ : X → Cord) (d : X → KC) (v : X → Color) : X → Color :=
  Waves.nY M.head M.first M.last μ 1 θ d v

theorem push_sub {θ θ' : X → Cord} (h : HolAt θ x) (k : HolAt θ' x) (v) :
    M.push (fun y => θ y - θ' y) v x = M.push θ v x - M.push θ' v x := by
  unfold push Waves.trY
  rw [Waves.bendY_sub _ h k,Waves.walkY_sub,Waves.driftY_sub,
    sub_smul,sub_add_sub_comm,sub_add_sub_comm]

structure Safe (H : Garden Z) (L : Z → Yoke) : Prop where
  head : H.Crop 0 (fun z => (L z).head)
  first (a i j) : H.Crop (-H.rate) (fun z => (L z).first a i j)
  last (i j) : H.Crop 0 (fun z => (L z).last i j)
  rate : 0 ≤ H.rate
  symm {z : Z} {x : X} (hx : H.patch z x) : ((L z).head x).IsSymm

namespace Safe
open scoped RealArith

variable (h : Safe H L)
include h

theorem fire : Cooks H.stove (-2*H.rate) (fun z => (L z).fire) :=
  (Waves.cooks_YY h.head.keeps h.first h.last).mono (by
    change _ ≤ min (0-H.rate-H.rate) (min (-H.rate-H.rate) 0)
    simp only [le_min_iff]; refine ⟨?_,?_,?_⟩ <;> rarith [h.rate])

variable {θ : Plant Z Cord}

theorem push (ht : H.Crop p θ) : Cooks H.stove (p-H.rate) (fun z => (L z).push (θ z)) := by
  let b := Waves.holds_bendY h.head.keeps ht.keeps
  exact (((Waves.cooks_walkY h.head.keeps ht.keeps).add
    ((Cooks.input.smul b).mono (by simp))).add
    ((Waves.cooks_driftY h.first ht.keeps).mono
      (show 0+p-H.rate ≤ _ by rw [zero_add,add_comm,sub_eq_add_neg]))).mono
    (by rw [zero_add]; exact le_rfl)

theorem burn [Waves.GaugeTheory]
    {μ : KC} {θ k : X → Cord} {d w : X → KC}
    (mode : Waves.Genuine {y | H.patch z y} (L z).head μ 1 θ d w k)
    {v : Plant Z Color} (hv : H.Crop p v)
    (hx : H.patch z x) :
    μ • (L z).fire (fun y => w y • v z y) x = w x • (L z).flame μ θ d (v z) x := by
  simpa only [mul_one] using! Waves.GaugeTheory.y_rot (fun _ hy => patch_near hy)
    (fun _ hy => h.symm hy) mode (L z).first (L z).last
    (fun i _ hy => (hv.bin i).holAt hy) x hx

end Safe
end Yoke

end

/-! ## Complex paint and skew part -/

section
variable [Zoom]

open Tint

theorem skew_price {p : ℝ} {u : Paint K} (h : Price p u) : Price p (Drum.skewLinear u) := by
  intro a i j
  simp only [Drum.skewLinear_apply,Drum.skew,Drum.sk,Drum.form,
    Matrix.smul_apply,Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.transpose_apply]

  have g (k : Fin 5) : Price 0 (if k.val < 2 then (-1 : K) else 1) := by
    split; exact .neg .one; exact .one
  have r := ((g i).mul (h a j i)).mul (g j)
  rw [zero_add,add_zero] at r
  have e : Price 0 (2 : K)⁻¹ := by simpa [EE.half] using price_half
  exact (e.smul ((h a i j).sub r)).mono (by simp)

theorem sko_price {p : ℝ} {u} (h : Price p u) : Price p (sko u) := by
  rw [price_iff (A:=Paint K),sko_re,sko_im]
  exact (price_iff.mp h).imp skew_price skew_price

variable {Z : Type} {H : Garden Z} {W : H.Weed} {p q : ℝ}

namespace Garden.Seed

variable {E A : Type}
  [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {f : Plant Z E}

theorem linear (h : Seed W p f) (L : E →ₗ[K] A) (hp : ∀ a, Price p a → Price q (L a)) :
    Seed W q (fun z x => L (f z x)) :=
  ⟨h.toCrop.linear L hp,fun hx ho => by rw [h.off hx ho,map_zero]⟩

theorem sko {u : Plant Z Color} (h : Seed W p u) : Seed W p (fun z x => sko (u z x)) :=
  h.linear _ fun _ => sko_price

variable [Tint E A] [Plus E A] [Via K E A] [Priced E A]

theorem re (h : Seed W p f) : Seed W p (fun z x => re (f z x)) :=
  h.linear Reed.realPart fun _ ha => (price_iff.mp ha).1

end Garden.Seed

/-- Wave system for paint variations. -/
def cymbal (L : Drums.Systems) (s : Drums.Kit) : Yoke where
  head x := wash (s.u x)
  first a i j x := L.lin.first s a i j x
  last i j x := L.lin.zero s i j x

variable [ArcTheory] {x : X}

theorem cymbal_fire (L : Drums.Systems) (s : Drums.Kit)
    {v : X → Color} (hv : HolAt v x) :
    (cymbal L s).fire v x =
      Tint.pack (L.linOp s (re v) x) (L.linOp s (im v) x) := by
  refine bin_ext (fun i => ?_)
  rw [Yoke.fire,Waves.YY,Bins.bin_rebin]
  exact Waves.Yrow_KC (g:=s.u) (j:=L.lin.first s) (k:=L.lin.zero s)
    (fun i => hv.linear (G.binL i)) (fun _ _ => wash_ij ..)
    (fun _ _ => rfl) (fun _ => rfl)

variable {L : Drums.Systems} {s : Drums.Kit}

theorem cymbal_variation (h : Drums.Laws L) (hx : s.SoundAt x)
    {v : X → Color} (hv : HolAt v x) :
    var1 (fun A => s.d.wave s.ink A x) s.A (fun y => sko (v y)) =
      sko ((cymbal L s).fire v x) := by
  rw [cymbal_fire _ _ hv,sko_pack,var1,tint,
    show re (fun y => sko (v y)) = (fun y => Drum.skew (re v y)) from funext fun _ => sko_re _,
    show im (fun y => sko (v y)) = (fun y => Drum.skew (im v y)) from funext fun _ => sko_im _]
  exact congrArg₂ _ (h.lin_eq hx (hv.linear Reed.realPart)) (h.lin_eq hx (hv.linear Reed.imagPart))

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
variable {σ k : Bool} {a : Bobbin} {x : X}

open Screen.Pulse
variable [Cal.ZoomTheory] [GlyphTheory] [Channel.Theory]
open Capsule
variable [Capsule] [Hertz] [OK] [Capsule.Theory] [Pin]

open Drums (FrameTheory)
variable [FrameTheory]

variable [Drums.Theory]
variable [Silk.Ward]

variable {b : Peg} {p q : ℝ}

/-! ## Extending from the wide yard to the legs -/

/-- Yard point in the leg overlap near the wall. -/
structure Taut (σ : Bool) (a : Bobbin) (x : X) : Prop where
  yard : x ∈ yard
  leg : (leg σ).patch a (disk σ x)
  rim : High (c 175) (chi (disk σ x) - wallAngle)

theorem Garden.patch.taut (hx : (leg σ).patch a x) (hs : sash x ≠ 0) :
    ∃ y, Taut σ a y ∧ disk σ y = x := by
  obtain ⟨hy,e⟩ := Theory.enter (Theory.on_rim hx.volume hx.mem ((sash_on hs).mono (by zprice [])))
  exact ⟨_, ⟨hy,by rwa [e],by rw [e]; exact (sash_on hs).mono (by zprice [])⟩, e⟩

theorem Spot.taut (hx : Spot b x) (σ) : Taut σ b.zero x :=
  ⟨hx.yard,hx.leg σ,(sash_on (by rw [hx.sash]; exact one_ne_zero)).mono (by zprice [])⟩

namespace Taut

variable (hx : Taut σ a x)
include hx

theorem volume : Vol a.dial := hx.leg.volume
theorem matches_disk : Match σ x := Theory.disk _ hx.yard

theorem mdisk : HolAt (disk σ) x :=
  ⟨_, satin_disc (Theory.disk_satin σ) hx.volume hx.yard⟩

theorem near : ∀ᶠ y in nhdsZ x, Taut σ a y := by
  have hy : ∀ᶠ y in nhdsZ x, y ∈ Capsule.yard := ⟨_,Theory.yard_wide hx.yard⟩
  have h := hx.mdisk.contAtZ.tendsto
  have t := (chi_crop.holAt hx.leg).contAtZ.tendsto.comp h
  have e : ∀ᶠ r in nhdsZ (chi (disk σ x)), High (c 175) (r - wallAngle) :=
    ⟨_,fun _ hr => (mem_disc.mp hr).sub_trans hx.rim⟩
  filter_upwards [hy,h.eventually (patch_near hx.leg), t.eventually e] using fun _ => Taut.mk

theorem left : returnJac σ x * jacobian σ x = 1 := hx.matches_disk.jac
theorem right : jacobian σ x * returnJac σ x = 1 := mul_eq_one_comm.mp hx.left

theorem calm : Capsule.Calm a.dial := OK.calm hx.volume

theorem chart :
    (kit a.dial).g x = (jacobian σ x)ᵀ * fabric a (disk σ x) * jacobian σ x :=
  hx.calm.fabric σ a.angle hx.yard

theorem tensor :
    fabric a (disk σ x) = (returnJac σ x)ᵀ * (kit a.dial).g x * returnJac σ x := by
  rw [hx.chart, ← mul_assoc, ← mul_assoc, ← Matrix.transpose_mul, hx.right,
    Matrix.transpose_one,one_mul,mul_assoc,hx.right,mul_one]

theorem grid_turn :
    grid false a (disk σ x) = wash (jacobian σ x) * wash ((kit a.dial).u x) *
      (wash (jacobian σ x))ᵀ := by
  rw [grid,net,coat_basic]; change (wash (fabric a (disk σ x)))⁻¹ = _
  rw [← Waves.wash_inv,hx.tensor, Matrix.mul_inv_rev,Matrix.mul_inv_rev,
    ← Matrix.transpose_nonsing_inv, Matrix.inv_eq_left_inv hx.right,← mul_assoc,
    wash_multiply,wash_multiply]
  rfl

/-- Wide derivative estimate by agreement, only needs a germ in this chart. -/
theorem fee {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {f g : X → A} (hf : HolAt f (disk σ x))
    (hg : Hol g (disc (c 174) x)) (hp : ∀ y ∈ Capsule.yard, Price 0 (g y))
    (e : ∀ {y}, Taut σ a y → f (disk σ y) = g y)
    (i : Fin 4) :
    Price (-(c 174 : ℝ)) (difZ f (disk σ x) (unitX i)) := by
  have h := hg.price_difZ_disc
    (fun _ hy => hp _ (Theory.yard_wide hx.yard hy)) mem_disc_self
    (((Theory.inv_satin σ).price hx.volume hx.yard).mulVec (unit_price i))
  rw [← difZ_congr (hx.near.mono fun _ hy => e hy),hf.difZ_comp hx.mdisk,
    dif_jac hx.mdisk,Matrix.mulVec_mulVec, ← jacobian, ← returnJac,hx.right,Matrix.one_mulVec] at h
  exact h.mono (by simp)

theorem fabric_fee : Price (-(c 174 : ℝ)) (EE.Spot.dm (fabric a) (disk σ x)) := by
  have hf := fabric_crop.holAt hx.leg
  let t := Theory.inv_satin σ
  let g i j := OK.poly_slow (Drums.Theory.weights.g i j)
  have ht : Hol (returnJac σ) _ := satin_disc t hx.volume hx.yard
  have ht' : Hol (fun y => (returnJac σ y)ᵀ) _ :=
    ht.linear (Matrix.transposeLinearEquiv _ _ K K).toLinearMap
  have hg : Hol (kit a.dial).g (disc (c 174) x) :=
    hol_pi_iff.mpr fun i => hol_pi_iff.mpr fun j => satin_disc (g i j) hx.volume hx.yard
  intro i j k
  have h := hx.fee hf ((ht'.mul hg).mul ht) (fun y hy => by
    have p : Price 0 ((kit a.dial).g y) := fun i j => (g i j).price hx.volume hy
    have u : Price 0 (returnJac σ y) := t.price hx.volume hy
    have u' : Price 0 (returnJac σ y)ᵀ := fun _ _ => u _ _
    exact ((u'.mul p).mul u).mono (by simp)) (fun hy => hy.tensor) i
  exact Eq.mpr (congrArg _ (hf.difZ_linear (Matrix.entryLinearMap K K j k) (unitX i))) (h j k)

end Taut

/-- Extension of a coefficient through the leg. -/
structure Reach {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    (σ : Bool) (f : Dial → X → A) (g : Plant Bobbin A) : Prop where
  crop : (leg σ).Crop 0 g
  taut {a : Bobbin} {x : X} (hx : Taut σ a x) : g a (disk σ x) = f a.dial x

theorem reach {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup B] [Module ℝ B] [Reps A B] [RepsCart A B]
    (σ) {f : Dial → X → A} (h : Satin f) :
    ∃ g, Reach σ f g := by
  obtain ⟨g,hg,e⟩ := Pin.match_rim h σ
  refine ⟨_,from_cell hg (fun ξ hv θ x hx => (e ξ hv θ x hx).1),?_⟩
  intro a x hx
  rw [(e _ hx.volume _ _ hx.leg.mem).2 hx.rim, hx.matches_disk.back]

variable {L : Drums.Systems}

/-- Provisional coefficients for use on a leg, before turning the chart. -/
structure Harp (σ : Bool) (L : Drums.Systems) where
  raw : Bobbin → Yoke
  matrix : Plant Bobbin (Sq 4 KC)
  jac : Reach σ (fun _ x => wash (jacobian σ x)) matrix
  head : Reach σ (fun ξ => (cymbal L (kit ξ)).head) (fun a => (raw a).head)
  first (d i j) : Reach σ (fun ξ => (cymbal L (kit ξ)).first d i j) (fun a => (raw a).first d i j)
  last (i j) : Reach σ (fun ξ => (cymbal L (kit ξ)).last i j) (fun a => (raw a).last i j)

namespace Harp

theorem nonempty (laws : Drums.Laws L) (σ) : Nonempty (Harp σ L) := by
  obtain ⟨m,hm⟩ := reach σ (Theory.jac_satin σ)
  obtain ⟨u,hu⟩ := reach σ OK.u_slow
  choose f hf using fun d i j => reach σ (OK.poly_slow (laws.lin.first d i j))
  choose l hl using fun i j => reach σ (OK.poly_slow (laws.lin.zero i j))
  exact ⟨fun a => ⟨fun x => wash (u a x), fun d i j x => f d i j a x,
      fun i j x => l i j a x⟩, fun a x => wash (m a x),
    ⟨hm.crop.wash,fun hx => congrArg wash (hm.taut hx)⟩,
    ⟨hu.crop.wash,fun hx => congrArg wash (hu.taut hx)⟩,
    fun d i j => ⟨(hf d i j).crop.ofK, fun hx => congrArg _ ((hf ..).taut hx)⟩,
    fun i j => ⟨(hl i j).crop.ofK, fun hx => congrArg _ ((hl ..).taut hx)⟩⟩

variable (h : Harp σ L)

def yoke (a : Bobbin) : Yoke :=
  (h.raw a).turn (h.matrix a) (grid false a)

theorem chart (hx : Taut σ a x) :
    (h.raw a).Chart (cymbal L (kit a.dial)) (grid false a) (h.matrix a) (disk σ) x where
  source := hx.mdisk
  hol := h.jac.crop.holAt hx.leg
  jac := hx.near.mono fun _ hy => h.jac.taut hy
  head := (h.head.taut hx).symm
  first d i j := ((h.first d i j).taut hx).symm
  last i j := ((h.last i j).taut hx).symm
  principal := by
    rw [h.head.taut hx,h.jac.taut hx]; exact hx.grid_turn

theorem safe : Yoke.Safe (leg σ) h.yoke where
  rate := by rw [row_rate]; zprice []
  head := grid_crop (phys:=false)
  last i j := (h.last i j).crop
  symm hx := (Garden.patch.net_symm (phys:=false) hx).inv
  first d i j := by
    let m := h.jac.crop.bin
    apply Crop.add
    · by_cases e : i = j
      · simp only [e,↓reduceIte]
        exact (Crop.total fun b => Crop.total fun c => Crop.total fun k =>
          ((h.head.crop.bin (b,c,())).mul (m (k,b,()))).mul
            ((m (d,c,())).dif (unit_price k))).mono (by simp)
      · simp only [e,↓reduceIte]
        exact Crop.zero
    · exact (Crop.total fun b => (m (d,b,())).mul (h.first b i j).crop).mono
        (by rw [row_rate]; zprice [])

theorem matrix_fee (hx : Taut σ a x) (d b k) :
    Price (-(c 174 : ℝ)) (D k (fun y => h.matrix a y d b) (disk σ x)) := by
  let t := Theory.jac_satin σ
  let u := Matrix.entryLinearMap K KC (m:=Fin 4) (n:=Fin 4) d b
  exact hx.fee ((h.jac.crop.holAt hx.leg).linear u)
    (((satin_disc t hx.volume hx.yard).linear washL).linear u)
    (fun _ hy => Eq.mpr (congrArg _ (wash_ij _ d b)) (t.price hx.volume hy d b).ofK)
    (fun hy => congrArg u (h.jac.taut hy)) k

theorem first_fee (hx : Taut σ a x) (d i j) :
    Price (-(c 174 : ℝ)) ((h.yoke a).first d i j (disk σ x)) := by
  let m := h.jac.crop.price hx.leg
  apply Price.add
  · split
    · exact (Price.sum fun b _ => Price.sum fun c _ => Price.sum fun k _ =>
        ((h.head.crop.price hx.leg b c).mul (m k b)).mul (h.matrix_fee hx ..)).mono (by simp)
    · exact .zero
  · exact (Price.sum fun b _ => (m d b).mul ((h.first b i j).crop.price hx.leg)).mono
      (by zprice [])

/-! ## Solving the single-leg wave problem -/

def noise : Part Color :=
  fun a => (h.yoke a).flame (invFast a) (note σ a) (notch σ false a)

def thrust : Part Color :=
  fun a => (h.yoke a).push (spokeCov σ a)

def chips : Chips σ false h.noise h.thrust :=
  chisel (tilted := fun a => (h.yoke a).push (note σ a))
    (fun _ _ _ => rfl) h.safe.fire (h.safe.push tail_note)
    (fun hx => (h.yoke _).push_sub (note_crop.holAt hx.in_leg) (spoke_crop.holAt hx.in_leg))
    (by rw [row_rate]; zprice []) (by rw [row_rate]; zprice [Hertz.high])

def loose : Part Color :=
  fun a f x => (slowBy σ false a x : KC) •
    (h.thrust a f x - Waves.walkY (grid false a) (spokeCov σ a) f x)

/-- Right side for the spring: first order terms of the leading
transport and small normalized operator terms, restricted by a mask. -/
def pluck : Part Color :=
  fun a f x => -((sash x : KC) • (h.loose a f x + h.chips.crumb a f x))

theorem pluck_cook : Cooks (leg σ).stove (-(s 870 : ℝ)) h.pluck :=
  let s₁ : (leg σ).stove.Holds (-(s 862 : ℝ)) _ := (slowBy_crop (phys:=false)).ofK
  let s₂ : (leg σ).stove.Holds 0 _ := sash_crop.ofK
  let hl : Cooks (leg σ).stove _ h.loose :=
    ((h.safe.push spoke_crop).sub
      ((Waves.cooks_walkY h.safe.head.keeps spoke_crop.keeps).mono
        (by rw [zero_add]; exact le_rfl))).smul s₁
  (((hl.add (h.chips.cost.mono
    (by rw [row_rate]; zprice [Hertz.high]))).smul s₂).neg).mono (by rw [row_rate]; zprice [])

theorem loose_price (hx : (leg σ).patch a x) (hs : sash x ≠ 0)
    {f : X → Color} (hf : Price p (f x)) :
    Price (-(c 174 : ℝ)+p) (h.loose a f x) := by
  let v := slowBy σ false a x
  have he : ∀ t : Color, (v : KC) • t = v • t := fun _ => algebraMap_smul _ _ _
  unfold loose thrust Yoke.push Waves.trY
  rw [add_assoc, show (h.yoke a).head = grid false a from rfl,add_sub_cancel_left,
    he,smul_add,← smul_assoc]
  obtain ⟨y,hy,rfl⟩ := hx.taut hs
  apply Price.add
  · exact (hx.bend_price (by zprice []) hy.fabric_fee).smul hf
  · rw [← zero_add (_ + _)]
    refine hx.slow_price.smul (Racked.price_iff.mpr fun i => ?_)
    rw [Waves.driftY,Bins.bin_rebin]
    let : Fintype (Belt Color) := inferInstanceAs (Fintype Slot)
    refine Price.sum fun b _ => ?_
    rw [finsum_eq_sum_of_fintype]
    exact Price.sum (fun j _ => (((h.first_fee hy b i j).mul (spoke_crop.price hx b)).mul
      (Racked.price_iff.mp hf j)).mono (by simp))

def spring : Spring σ where
  rhs f a := h.pluck a (f a)
  narrow := by
    intro _ _ _ _ _ _ he
    exact sash_on (fun q => he (by rw [pluck,q,KC.ofK_zero,zero_smul,neg_zero]))
  gains := by
    have hc := cook_gain (W:=distant σ) h.pluck_cook
    refine ⟨?_,hc.sub⟩
    intro p f hf
    refine ⟨⟨(hc.hits hf).rich,fun {a x} hx => ?_⟩,(hc.hits hf).off⟩
    rw [pluck]
    by_cases hs : sash x = 0
    · rw [hs,KC.ofK_zero,zero_smul]; exact .neg .zero
    · have hm := (hf.toCrop.cook h.chips.cost).price hx
      exact (((sash_crop.price hx).ofK.smul
        ((h.loose_price hx hs (hf.price hx)).add
          (hm.mono (by zprice [Hertz.high])))).neg).mono (by zprice [])

theorem vanish
    {f : Brush} (hf : (leg σ).Crop p f)
    (hx : (leg σ).patch a x) (hs : sash x = 1)
    (bulk : rollD σ f a x = h.spring.rhs f a x) :
    h.noise a (f a) x = 0 := by
  let hy : (scope σ false).patch a x := hx
  apply (smul_eq_zero_iff_right hy.scale_note_ne).mp
  rw [h.chips.cut hy]
  have hw := hy.walk (hf.holAt hx)
  change _ = rollD σ f a x at hw
  rw [bulk] at hw
  have he : ∀ v : K, ∀ t : Color, (v : KC) • t = v • t := fun _ _ => algebraMap_smul _ _ _
  change _ = h.pluck a (f a) x at hw
  rw [pluck,hs,KC.ofK_one,one_smul,loose,he,smul_sub,sub_add_eq_add_sub,
    neg_sub,eq_sub_iff_add_eq,add_eq_left] at hw
  exact hw

variable [Waves.GaugeTheory]

theorem silence {f : Brush} (hf : (leg σ).Crop p f) (hx : Spot b x)
    (bulk : rollD σ f b.zero (disk σ x) = h.spring.rhs f b.zero (disk σ x)) :
    (cymbal L (kit b.dial)).fire (mounted σ f b) x = 0 := by
  let a := b.zero
  let v y := buzz σ a y • f a y
  have hy := hx.leg σ
  have hv : HolAt v (disk σ x) :=
    (wave_hol (tune_crop.holAt hy)).bilinear (hf.holAt hy)
      ((LinearMap.lsmul KC Color).restrictScalars₁₂ K K)
  refine ((h.chart (hx.taut σ)).fire_turn hv).trans ?_
  apply (smul_eq_zero_iff_right hy.invFast_ne).mp
  refine (h.safe.burn (authentic (phys:=false) hy (fun _ => id)) hf hy).trans ?_
  change _ • h.noise _ _ _ = _
  rw [h.vanish hf hy (hx.sash σ) bulk,smul_zero]

end Harp

variable [Waves.GaugeTheory]

open Cache (traceZ)

theorem trace_linear {A B : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    {f : X → A} (h : HolAt f x) (r : A →ₗ[K] B) :
    traceZ (fun y => r (f y)) x = r.prodMap r (traceZ f x) :=
  Prod.ext rfl (h.difZ_linear r _)

def kitOf (b : Peg) := kit b.dial

def waveTest (b : Peg) (x) (A : X → Paint K) :=
  drum.wave (ink b.dial) A x

/-- Single-leg fields in the paint variables. -/
structure Chime where
  f : Twins

namespace Chime

variable (u : Chime)

def jacket (σ : Bool) : PaintF := fasten σ (u.f σ)
def voice (σ : Bool) : PaintF := mounted σ (u.f σ)

structure Valid : Prop where
  carried (σ : Bool) : Carried σ (-8*J) (u.f σ)
  skew (σ : Bool) (a : Bobbin) (x : X) : sko (u.f σ a x) = u.f σ a x
  silent (σ : Bool) {b : Peg} {x : X} (hx : Spot b x) :
    var1 (waveTest b x) (kitOf b).A (u.voice σ b) = 0
  collapse {b : Peg} {x : X} (hx : Spot b x) (he : z x = 0) :
    traceZ (u.voice true b) x + traceZ (u.voice false b) x = (0,startKey b x)

theorem mounted_hol {f : Brush} (hf : (leg σ).Crop p f) (hx : Spot b x) :
    HolAt (mounted σ f b) x :=
  (wave_hol ((phrase_crop σ).holAt hx)).bilinear (hf.fasten.holAt hx)
    ((LinearMap.lsmul KC Color).restrictScalars₁₂ K K)

theorem make : ∃ u : Chime, u.Valid := by
  obtain ⟨L,l⟩ := Drums.Theory.systems
  let h σ := (Harp.nonempty l σ).some
  obtain ⟨f,hf⟩ := Spring.load (fun σ => (h σ).spring)
  let u : Chime := ⟨fun σ a x => sko (f σ a x)⟩
  have e σ b : u.voice σ b = (fun x => sko (mounted σ (f σ) b x)) :=
    funext fun _ => (sko_c ..).symm
  let t σ := (hf.carried σ).toCrop
  refine ⟨u,fun σ => (hf.carried σ).sko,fun _ _ _ => sko_sko _,?_,?_⟩
  · intro σ b x hx; rw [e]
    refine (cymbal_variation l hx.sound (mounted_hol (t σ) hx)).trans ?_
    rw [(h σ).silence (t σ) hx (hf.bulk σ (hx.leg σ)), map_zero]
  · intro b x hx he
    rw [e,e,trace_linear (mounted_hol (t true) hx),trace_linear (mounted_hol (t false) hx),
      ← map_add,hf.collapse hx he]
    refine Prod.ext (map_zero sko) (show sko (startKey b x) = startKey b x from ?_)
    simp only [startKey,tint,sko_pack,Drum.initial,Drum.skewLinear_apply,Drum.skew_slope]

namespace Valid
variable {u} (hu : u.Valid)
include hu

theorem jacket (σ) : Grounded (-8*J) (u.jacket σ) := (hu.carried σ).fasten

theorem holAt (hx : Spot b x) (σ) : HolAt (u.voice σ b) x :=
  mounted_hol (hu.carried σ).toCrop hx

theorem sko_jacket (σ b x) : sko (u.jacket σ b x) = u.jacket σ b x := hu.skew ..

theorem sko_voice (σ b x) : sko (u.voice σ b x) = u.voice σ b x := by
  change sko (_ • u.jacket σ b x) = _
  rw [sko_c,hu.sko_jacket]; rfl

end Valid
end Chime

end

/-!
# Mixed and soft waves

Reflecting proof (ADS G-end). We solve the mixed wave, which is
elliptic at the phase gap, and the soft wave to cancel its Cauchy
data, using the short wall-normal coordinate. Both on the small badge,
both with the appropriate quadratic source.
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
variable {σ k : Bool} {a : Bobbin} {x : X}

open Screen.Pulse
variable [Cal.ZoomTheory] [GlyphTheory] [Channel.Theory]
open Capsule
variable [Capsule] [Hertz] [OK] [Capsule.Theory] [Pin]

open Drums (FrameTheory)
variable [FrameTheory]

variable [Drums.Theory]
variable [Silk.Ward]
variable {b : Peg} {p q : ℝ}

variable [Waves.GaugeTheory]

open Tint
open Cache (traceZ)

variable {L : Drums.Systems}

abbrev drumLine (L : Drums.Systems) (b : Peg) := cymbal L (kitOf b)

namespace Duet

variable (l : Drums.Laws L)

include l in
theorem first (i j k) : tape.Crop 0 (fun b => (drumLine L b).first i j k) :=
  (satin (OK.poly_slow (l.lin.first i j k))).ofK

include l in
theorem safe : Yoke.Safe tape (drumLine L) where
  rate := by rw [tape_rate]; zprice []
  first i j k := (first l i j k).mono (by rw [tape_rate]; zprice [])
  head := baton_crop.wash
  last i j := (satin (OK.poly_slow (l.lin.zero i j))).ofK
  symm {b x} _ := by
    have h : ((kitOf b).u x).IsSymm := (drum.fabric_symm ..).inv
    change (wash ((kitOf b).u x)).IsSymm
    exact Matrix.ext fun i j => by rw [Matrix.transpose_apply,wash_ij,wash_ij,h.apply]

/-! ## Mixed -/

def echo : Plant Peg KC := fun b x => KC.wave (intervalPhase b x)
def sharp : Plant Peg Cord := fun b => sharpNote (intervalPhase b)
def high : Plant Peg KC := fun b x => ↑(twopi * (twopi * sqGap b x))
def low : Plant Peg KC := fun b x => (high b x)⁻¹

theorem sharp_crop : tape.Crop (-J) sharp :=
  ((Crop.const twopi_price.price).smul gradGap_crop).wash.mono (by simp)

theorem high_exact (hx : Spot b x) : ExactPrice (-2*J) (high b x) := by
  unfold high
  zprice [twopi_price,hx.sq_exact]

theorem low_crop : tape.Crop (2*J) low := by
  have h : tape.Crop (-2*J) (fun b x => twopi * (twopi * sqGap b x)) :=
    ((Crop.const twopi_price.price).mul
      ((Crop.const twopi_price.price).mul sqGap_crop)).mono (by simp)
  refine ((h.invert (q:=-2*J) ?_).ofK.mono (by zprice [])).congr fun _ => KC.ofK_inv _
  intro b x hx
  zprice [twopi_price,hx.sq_exact]

theorem echo_hol (hx : Spot b x) : HolAt (echo b) x :=
  wave_hol (interval_crop.holAt hx)

theorem announce :
    Waves.Genuine {y | tape.patch b y} (drumLine L b).head
      1 1 (sharp b) (high b) (echo b) (sharp b) :=
  ⟨one_ne_zero, one_ne_zero, fun _ _ => (one_smul _ _).symm,
    fun _ => sharp_crop.holAt,
    fun x _ => by
      rw [mul_one,one_mul]
      exact (sharp_pair ..).symm,
    fun _ _ => KC.wave_ne_zero _,
    fun _ => echo_hol, fun _ i hx => note_dif (interval_crop.holAt hx) i⟩

def rest (L : Drums.Systems) (b : Peg) (f : X → Color) (x : X) : Color :=
  (drumLine L b).fire f x + KC.I • (drumLine L b).push (sharp b) f x

include l in
theorem back :
    Gains fallow 1 (fun f b x => low b x • rest L b (f b) x) := by
  let h := safe l
  have hr : Cooks tape.stove (-J-tape.rate) (rest L) :=
    (h.fire.mono (by rw [tape_rate]; zprice [Hertz.high])).add ((h.push sharp_crop).pref .I)
  exact cook_gain ((hr.smul (p:=2*J) low_crop).mono (by rw [tape_rate]; zprice [Hertz.high]))

def ringOut (f : PaintF) : PaintF := fun b x => echo b x • f b x
def stripped (f : PaintF) : PaintF := fun b x => (echo b x)⁻¹ • f b x

theorem ring_hol {f : PaintF} (hf : tape.Crop p f) (hx : Spot b x) :
    HolAt (ringOut f b) x :=
  (echo_hol hx).bilinear (hf.holAt hx) ((LinearMap.lsmul KC Color).restrictScalars₁₂ K K)

include l in
theorem mixed {source : PaintF} (hs : Grounded p (stripped source)) :
    ∃ f, Grounded (2*J+p) f ∧ ∀ {b x}, Spot b x →
      (drumLine L b).fire (ringOut f b) x + source b x = 0 := by
  obtain ⟨f,hf,e⟩ := (back l).solve zero_lt_one tape_complete (hs.csmul low_crop)
  refine ⟨f,hf,fun {b x} hx => ?_⟩
  have h := (safe l).burn announce hf.toCrop hx
  rw [one_smul] at h
  unfold ringOut
  rw [h,Yoke.flame,Waves.nY,mul_one,one_smul,mul_one]
  change _ • (rest L b (f b) x - _) + _ = _
  rw [e hx,← smul_add,low,smul_inv_smul₀ (high_exact hx).ne_zero,
    ← sub_sub,sub_right_comm,sub_self,zero_sub,smul_neg,stripped,
    smul_inv_smul₀ (show echo b x ≠ 0 from KC.wave_ne_zero _),neg_add_cancel]

/-! ## Soft

For the soft problem we use the Hessian price split into two normals
and a remainder (with at least one tangential), fairly directly
from the Tangent estimate. Recall the normal is inward.
-/

open Cal (D)

def finger (i : Fin 4) : Plant Peg KC := fun _ x => ↑(inward x i)

theorem finger_crop (i) : tape.Crop 0 (finger i) := (inward_tape.node i).ofK

theorem dip_finger (hx : Spot b x) (i) : dip (finger i) b x = 0 := by
  rw [← dip_flatten (finger_crop i) hx]
  exact difZ_congr ((patch_near (D:=tape) hx).mono fun y hy =>
    congrArg (fun v : X => (v i : KC)) (hy.spot.draw_i High.zero).symm) _

def step (f : Plant Peg KC) (i : Fin 4) : Plant Peg KC := fun b => D i (f b)

def glide (f : Plant Peg KC) (i : Fin 4) : Plant Peg KC :=
  step f i - finger i * dip f

section
variable {f : Plant Peg KC}

theorem step_crop (hf : tape.Crop p f) (i) : tape.Crop (p-s 860) (step f i) :=
  (hf.dif (unit_price i)).mono (by rw [tape_rate,add_zero])

theorem glide_crop (hf : tape.Crop p f) (i) : tape.Crop (p-s 850) (glide f i) := by
  have h := (step_crop hf i).sub (((finger_crop i).mul hf.dip).mono (by simp))
  refine ⟨h.rich,fun {b x} hx => ?_⟩
  let n := inward x
  have e : n ⬝ᵥ (unitX i - n i • n) = 0 := by
    rw [dotProduct_sub,dot_unit,dotProduct_smul]
    rw [show n ⬝ᵥ n = 1 from inward_unit hx.spot.around,smul_eq_mul,mul_one,sub_self]
  let pn := inward_tape.price hx
  let r := (hf.holAt hx).difZLinear
  have t : Price (p-s 850) (r (unitX i - n i • n)) :=
    (hf.tangent hx e ((unit_price i).sub (((pn i).smul pn).mono (by simp)))).mono (by simp)
  rw [map_sub,map_smul,KC.smul_def] at t
  exact t

theorem glide_dip (hf : tape.Crop p f) (hx : Spot b x) (i) :
    Price (p-s 860-s 850)
      (dip (step f i) b x - finger i b x * dip (dip f) b x) := by
  let n := (finger_crop i).holAt hx
  let g := hf.dip.holAt hx
  have e : dip (glide f i) b x = _ :=
    ((step_crop hf i).holAt hx).difZ_sub (n.mul g) (inward x)
  rw [n.difZ_mul g, show difZ (finger i b) x (inward x) = 0 from dip_finger hx i,zero_mul,zero_add] at e
  have t := (glide_crop hf i).dip.price hx
  rw [e,sub_right_comm p] at t
  exact t

theorem split (hf : tape.Crop p f) (hx : Spot b x) (i j) :
    Price (p-s 860-s 850)
      (D i (D j (f b)) x - finger i b x * (finger j b x * dip (dip f) b x)) := by
  have h₁ := (glide_crop (step_crop hf j) i).price hx
  have h₂ := ((finger_crop i).price hx).mul (glide_dip hf hx j)
  rw [zero_add,mul_sub] at h₂
  exact h₁.sub_trans h₂

end

theorem weight_contract (b : Peg) (x : X) (r : KC) :
    (weightN b x : KC) * r =
      ∑ i, ∑ j, (drumLine L b).head x i j * (finger i b x * (finger j b x * r)) := by
  change _ = ∑ i, ∑ j, wash (baton b x) i j * _
  simp only [weightN,dotProduct,Matrix.mulVec,Finset.mul_sum,KC.ofK_sum,KC.ofK_mul,finger,
    wash_ij,Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  simp only [mul_assoc]; rw [mul_left_comm]

def double (f : PaintF) := windup (windup f)

variable {f : PaintF}

theorem double_seed (hf : Grounded p f) : Grounded (s 860+(s 860+p)) (double f) :=
  hf.windup.windup

theorem dip_bin {g : PaintF} (hg : tape.Crop p g) (hx : Spot b x) (i : Slot) :
    dip (fun b y => bin i (g b y)) b x = bin i (dip g b x) :=
  (hg.holAt hx).difZ_linear (G.binL i) _

theorem deep (hf : Grounded p f) (hx : Spot b x) (i : Slot) :
    dip (dip (fun b y => bin i (double f b y))) b x = bin i (f b x) := by
  rw [← dip_windup hf.toCrop hx, ← dip_bin hf.toCrop.windup hx]
  refine difZ_congr ((patch_near (D:=tape) hx).mono fun y hy => ?_) _
  rw [dip_bin (double_seed hf).toCrop hy,double,dip_windup hf.toCrop.windup hy]

include l in
theorem principal (hf : Grounded p f) (hx : Spot b x) (i : Slot) :
    Price (p+1)
      ((drumLine L b).high (fun y => bin i (double f b y)) x -
        (weightN b x : KC) * bin i (f b x)) := by
  rw [weight_contract (L:=L), Yoke.high, ← Finset.sum_sub_distrib]
  refine Price.sum fun j _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Price.sum fun k _ => ?_
  rw [← mul_sub, ← deep hf hx i]
  exact (((safe l).head.price hx j k).mul
    (split ((double_seed hf).toCrop.bin i) hx j k)).mono (by zprice [])

def run (L : Drums.Systems) (f : PaintF) : PaintF :=
  fun b => (drumLine L b).fire (f b)

include l in
theorem run_gain : Gains fallow (-2*(s 860:ℝ)) (run L) :=
  cook_gain (safe l).fire

def excess (L : Drums.Systems) (f : PaintF) : PaintF :=
  fun b x => run L (double f) b x - weightN b x • f b x

include l in
theorem excess_price (hf : Grounded p f) (hx : Spot b x) :
    Price (p+1) (excess L f b x) := by
  have hg := (double_seed hf).toCrop
  refine Racked.price_iff.mpr fun i => ?_
  rw [excess,bin_sub,bin_smulk,KC.smul_def,run,Yoke.row,add_sub_right_comm,add_sub_right_comm]
  refine ((principal l hf hx i).add (Price.sum fun j _ => Price.sum fun k _ => ?_)).add
    (Price.sum fun j _ => ?_)
  · exact (((first l j i k).price hx).mul ((step_crop (hg.bin k) j).price hx)).mono (by zprice [])
  · exact ((((safe l).last i j).price hx).mul ((hg.bin j).price hx)).mono (by zprice [])

include l in
theorem excess_gain : Gains fallow 1 (excess L) where
  hits {p} {f} hf := by
    have h : Grounded p (excess L f) :=
      (((run_gain l).hits (double_seed hf)).mono (by zprice [])).sub
        ((hf.smul weightN_crop).mono (by simp))
    exact ⟨⟨h.rich,fun hx => excess_price l hf hx⟩,h.off⟩
  sub {p f g} hf hg b x hx := by
    have e : double (f-g) = double f - double g := by rw [double,windup_sub,windup_sub]; rfl
    rw [excess,e,(run_gain l).sub (double_seed hf) (double_seed hg) hx,
      Pi.sub_apply,Pi.sub_apply,smul_sub,sub_sub_sub_comm]; rfl

include l in
theorem neutral {s : PaintF} (hs : Grounded p s) :
    ∃ f, Grounded p f ∧ ∀ {b x}, Spot b x → run L (double f) b x + s b x = 0 := by
  let step (f : PaintF) b x := -((weightN b x)⁻¹ • excess L f b x)
  have g : Gains fallow 1 step := by
    refine ⟨fun hf => ((((excess_gain l).hits hf).smul weight_inv).neg).mono (by simp),
      fun hf hg _ _ hx => ?_⟩
    unfold step
    rw [(excess_gain l).sub hf hg hx,smul_sub,neg_sub']
  obtain ⟨f,hf,e⟩ := g.solve zero_lt_one tape_complete ((hs.smul weight_inv).neg)
  refine ⟨f,hf.mono (by simp),fun {b x} hx => ?_⟩
  have h := e hx
  have k : weightN b x • f b x = -(s b x + excess L f b x) := by
    rw [h]
    unfold step
    rw [← neg_add,← smul_add,smul_neg,smul_inv_smul₀ hx.weight_exact.ne_zero]
  rw [excess, ← add_sub_assoc, neg_sub, eq_sub_iff_add_eq,add_eq_left] at k
  rw [add_comm,k]

theorem double_wall (hf : Grounded p f) (hx : Spot b x) (he : z x = 0) :
    traceZ (double f b) x = 0 :=
  Prod.ext (windup_wall _ _ he) ((dip_windup hf.toCrop.windup hx).trans (windup_wall _ _ he))

include l in
theorem soft {source base : PaintF} (hs : Grounded p source) (hb : Grounded p base) :
    ∃ g, Grounded p g ∧ ∀ {b x}, Spot b x →
      run L g b x + source b x = 0 ∧
      (z x = 0 → traceZ (g b) x = traceZ (base b) x) := by
  obtain ⟨f,hf,e⟩ := neutral l (((run_gain l).hits hb).add (hs.mono (by zprice [])))
  have hd := (double_seed hf).mono (show p ≤ _ by zprice [])
  let g := base + double f
  have hg : Grounded p g := hb.add hd
  refine ⟨g,hg,fun {b x} hx => ⟨?_,fun he => ?_⟩⟩
  · have u := (run_gain l).sub hg hd hx
    rw [show g - double f = base from add_sub_cancel_right ..] at u
    have w := e hx
    rw [← add_assoc,u,add_sub_cancel] at w
    exact w
  · rw [← add_zero (traceZ (base b) x), ← double_wall hf hx he]
    exact Prod.ext rfl ((hb.holAt hx).difZ_add (hd.holAt hx) _)

/-- Match mixed Cauchy trace by a slow wave. -/
theorem slow_trace (hf : Grounded (2*J+p) f) :
    ∃ base, Grounded p base ∧ ∀ {b x}, Spot b x → z x = 0 →
      traceZ (base b) x + (2:K) • traceZ (ringOut f b) x = 0 := by
  let w := Spring.overtone intervalPhase
  have hw : tape.Crop (-J-s 860) w :=
    ((Crop.const Spring.ii_price.price).mul interval_crop.dip.ofK).mono (by simp)
  let r : PaintF := fun b x => w b x • f b x
  have hr : Grounded p r := (hf.csmul hw).mono (by zprice [Hertz.high])
  let g := windup r + f
  have hg : Grounded p g :=
    (hr.windup.mono (by zprice [])).add (hf.mono (by zprice [Hertz.high]))
  refine ⟨-(g+g),(hg.add hg).neg,fun {b x} hx he => ?_⟩
  have n : KC.wave (intervalPhase b x) = 1 := by rw [hx.interval_wall he]; simp
  have t : traceZ (ringOut f b) x = traceZ (g b) x := by
    unfold traceZ ringOut echo
    congr 1
    · rw [n,one_smul]; simp [g,windup_wall _ _ he]
    · rw [← inward,Spring.wrinkle interval_crop hf.toCrop hx,n,one_smul]
      symm
      refine ((hr.windup.holAt hx).difZ_add (hf.holAt hx) _).trans ?_
      exact congrArg (· + _) (dip_windup hr.toCrop hx)
  rw [t,two_smul,← neg_eq_iff_add_eq_zero,neg_eq_iff_eq_neg]
  let i := hg.holAt hx
  exact Prod.ext rfl (((i.add i).difZ_neg _).trans (congrArg Neg.neg (i.difZ_add i _)))

end Duet

/-- Second order fields before converting back to metric waves. -/
structure Pairing where
  cross : PaintF
  soft : Plant Peg (Paint K)

namespace Pairing
open Duet

def mixedField (v : Pairing) := ringOut v.cross

/-- Solving against given skew wave sources (with positive sign). -/
structure Played (v : Pairing) (p : ℝ) (mixedSource softSource : PaintF) : Prop where
  cross : Grounded p v.cross
  soft : Grounded p v.soft
  skew (b : Peg) (x : X) : sko (v.cross b x) = v.cross b x
  skew_soft (b : Peg) (x : X) : Drum.skew (v.soft b x) = v.soft b x
  mixed_eq {b : Peg} {x : X} (hx : Spot b x) :
    var1 (waveTest b x) (kitOf b).A (mixedField v b) + mixedSource b x = 0
  soft_eq {b : Peg} {x : X} (hx : Spot b x) :
    difZ (waveTest b x) (kitOf b).A (v.soft b) + re (softSource b x) = 0
  collapse {b : Peg} {x : X} (hx : Spot b x) (he : z x = 0) :
    traceZ (v.soft b) x + (2:K) • re (traceZ (mixedField v b) x) = 0

private theorem var_eq (l : Drums.Laws L) (hx : Spot b x)
    {v : X → Color} (hv : HolAt v x) {s : Color} (hs : sko s = s)
    (e : (drumLine L b).fire v x + s = 0) :
    var1 (waveTest b x) (kitOf b).A (fun y => sko (v y)) + s = 0 := by
  change var1 (fun A => (kit b.dial).d.wave (kit b.dial).ink A x) (kit b.dial).A _ + s = 0
  rw [cymbal_variation l hx.sound hv, ← hs, ← map_add]
  exact (congrArg sko e).trans (map_zero sko)

theorem play {mixedSource softSource : PaintF}
    (hm : Grounded p (stripped mixedSource))
    (hs : Grounded p softSource)
    (mk : ∀ {b x}, Spot b x → sko (mixedSource b x) = mixedSource b x)
    (sk : ∀ {b x}, Spot b x → sko (softSource b x) = softSource b x) :
    ∃ v : Pairing, Played v p mixedSource softSource := by
  obtain ⟨L,l⟩ := Drums.Theory.systems
  obtain ⟨f,hf,ef⟩ := mixed l hm
  obtain ⟨base,hb,t⟩ := slow_trace hf
  obtain ⟨g,hg,eg⟩ := Duet.soft l hs hb
  let v : Pairing := ⟨fun b x => sko (f b x),fun b x => re (sko (g b x))⟩
  have vv b : mixedField v b = (fun x => sko (ringOut f b x)) :=
    funext fun _ => (sko_c ..).symm
  refine ⟨v,hf.sko.mono (by zprice [Hertz.high]),hg.sko.re,fun _ _ => sko_sko _,?_,?_,?_,?_⟩
  · intro b x
    exact (sko_re _).symm.trans (congrArg re (sko_sko _))
  · intro b x hx
    rw [vv]
    exact var_eq l hx (ring_hol hf.toCrop hx) (mk hx) (ef hx)
  · intro b x hx
    have a := congrArg re (var_eq l hx (hg.holAt hx) (sk hx) (eg hx).1)
    rw [re_add,var1,tint,re_pack,re_zero] at a
    exact a
  · intro b x hx he
    let r := Reed.realPart.comp sko
    rw [vv,trace_linear (ring_hol hf.toCrop hx) sko]
    change traceZ (fun y => r (g b y)) x +
      (2:K) • r.prodMap r (traceZ (ringOut f b) x) = 0
    rw [trace_linear (hg.holAt hx),(eg hx).2 he,← map_smul,← map_add,t hx he,map_zero]

end Pairing
end

/-!
# Producing the Einstein singles

Reflecting proof (ADS G-end). Here we read the single variations
in metric variables from the paint response. Even though we will only
need the agreement on the badge, the readout uses the full leg amplitude,
so the result has full leg regularity. Thus with Einstein on the badge
we can complete the solution via the exterior correction.
-/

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
variable {σ k : Bool} {a : Bobbin} {x : X}

open Screen.Pulse
variable [Cal.ZoomTheory] [GlyphTheory] [Channel.Theory]
open Capsule
variable [Capsule] [Hertz] [OK] [Capsule.Theory] [Pin]

open Drums (FrameTheory)
variable [FrameTheory]

variable [Drums.Theory]
variable [Silk.Ward]
variable {b : Peg} {p q : ℝ}

variable [Waves.GaugeTheory]

open Tint
open Cache (traceZ)

variable [WAction.Theory]

/-! ## Reading in metric variables -/

namespace Prism

abbrev Four := Fin 4 → KV 5

def tweak (u : KV 5) (v : Paint K) : Four := fun i => v i *ᵥ u

theorem coframe (x) (v) :
    drum.coframe x v = drum.coframe x 0 + tweak (Drum.X x) v := by
  funext i
  rw [Drum.coframe,Pi.add_apply,Drum.coframe,Pi.zero_apply,add_zero,
    Matrix.add_mulVec,← add_assoc]; rfl

def sym (c h : Four) : Sheet :=
  Matrix.of fun i j => Drum.pair (h i) (c j) + Drum.pair (h j) (c i)

def socket (u : KV 5) (c : Four) : Paint K →ₗ[K] Sheet where
  toFun v := sym c (tweak u v)
  map_add' _ _ := by
    ext i j
    simp only [sym,tweak,Matrix.of_apply,Matrix.add_apply,Pi.add_apply,
      Matrix.add_mulVec,Drum.pair,add_dotProduct]
    rw [add_add_add_comm]
  map_smul' _ _ := by
    ext i j
    simp only [sym,tweak,Matrix.of_apply,Matrix.smul_apply,Pi.smul_apply,
      Matrix.smul_mulVec,Drum.pair,smul_dotProduct,smul_add]
    rfl

theorem socket_symm (u : KV 5) (c : Four) (v) : (socket u c v).IsSymm :=
  Matrix.ext fun _ _ => add_comm ..

theorem readout (x : X) (f g : X → Paint K) :
    difZ (fun A => drum.fabric A x) f g = socket (Drum.X x) (drum.coframe x (f x)) (g x) := by
  have h (i) : HasDifZ (fun A => A x i) f g (g x i) :=
    HasDifZ.id (x:=f x i) (v:=g x i)
  apply HasDifZ.difZ
  refine hasDifZ_pi_iff.mpr fun i => hasDifZ_pi_iff.mpr fun j => ?_
  let c := drum.coframe x (f x)
  let t := tweak (Drum.X x) (g x)
  have hc (k) : HasDifZ (fun A => drum.coframe x (A x) k) f g (t k) := by
    rw [show (fun A : X → Paint K => drum.coframe x (A x) k) =
      (fun A => drum.coframe x 0 k + tweak (Drum.X x) (A x) k) from funext fun A => by
        rw [coframe]; rfl]
    exact (((HasDifZ.const _).add ((h k).linear ((Matrix.mulVecBilin K K).flip (Drum.X x)))))
      |>.congr_value (zero_add _)
  refine ((((hc i).bilinear ((hc j).linear (Matrix.mulVecLin Drum.form))
    (dotProductBilin K K)).add (.const _))).congr_value ?_
  rw [add_zero]
  exact congrArg _ (Drum.pair_comm (c i) (t j))

/-- Coefficients for reading on legs. -/
structure Glass where
  jac : Sheet
  u : KV 5
  frame : Four
  mask : K

def Glass.pick (g : Glass) : Paint K →ₗ[K] Sheet where
  toFun v := g.mask • (g.jacᵀ * socket g.u g.frame v * g.jac)
  map_add' _ _ := by rw [map_add,mul_add,add_mul,smul_add]
  map_smul' _ _ := by rw [map_smul,Matrix.mul_smul,Matrix.smul_mul,smul_comm]; rfl

theorem Glass.pick_symm (g : Glass) (v) : (g.pick v).IsSymm := by
  apply Matrix.IsSymm.smul
  rw [Matrix.IsSymm, Matrix.transpose_mul,Matrix.transpose_mul,
    socket_symm,Matrix.transpose_transpose,mul_assoc]

theorem yard_around : yard ⊆ Around := fun _ hx => hx.2.mono (by zprice [])

theorem velvet_satin {A B : Type} [Prices A] [Arcs A] [Reps A B] {f : X → A}
    (h : Velvet f) : Satin (fun _ => f) where
  lifts _ := h.lift.mono yard_around
  hol _ _ hp _ hx := (h.hol (yard_around hx)).mono fun _ hy =>
    (mem_disc.mp hy.2).mono (le_trans (by zprice []) hp.lo)
  price _ _ hx := h.price (yard_around hx)
  twist _ _ _ _ _ := rfl
  arc _ _ _ := Arc.const _

abbrev Suite := Plant Bobbin Glass

structure Clear (σ : Bool) (g : Suite) : Prop where
  jac : Reach σ (fun _ => returnJac σ) (fun a x => (g a x).jac)
  u : Reach σ (fun _ => Drum.X) (fun a x => (g a x).u)
  frame : Reach σ (fun ξ x => drum.coframe x (conn ξ x)) (fun a x => (g a x).frame)
  mask (a : Bobbin) (x : X) : (g a x).mask = sash x

theorem clear (σ) : ∃ g, Clear σ g := by
  have v := FrameTheory.framed framed
  obtain ⟨j,hj⟩ := reach σ (Theory.inv_satin σ)
  obtain ⟨u,hu⟩ := reach σ (velvet_satin v.X)
  obtain ⟨f,hf⟩ := reach σ (velvet_satin v.coframe)
  obtain ⟨k,hk⟩ := reach σ OK.conn_slow
  refine ⟨fun a x => ⟨j a x,u a x,f a x + tweak (u a x) (k a x),sash x⟩,
    hj,hu,⟨hf.crop.add (.pi fun i => ((hk.crop.node i).mulVec hu.crop).mono (by simp)),?_⟩,
    fun _ _ => rfl⟩
  intro a x hx
  dsimp only
  rw [hf.taut hx,hu.taut hx,hk.taut hx]
  exact (coframe ..).symm

variable {g : Suite}

theorem Clear.pick (h : Clear σ g) {f : Plant Bobbin (Paint K)}
    (hf : (leg σ).Crop p f) :
    (leg σ).Crop p (fun a x => (g a x).pick (f a x)) := by
  have form : Price 0 (Drum.form (α:=K)) := by
    intro i j
    simp only [Drum.form,Matrix.diagonal_apply]
    split
    · split; exact .neg .one; exact .one
    · exact .zero
  have v (i j) := ((hf.node i).mulVec h.u.crop).dot ((Crop.const form).mulVec (h.frame.crop.node j))
  have s : (leg σ).Crop p (fun a x => socket (g a x).u (g a x).frame (f a x)) :=
    .pi fun i => .pi fun j => ((v i j).add (v j i)).mono (by simp)
  have m := sash_crop (σ:=σ) |>.congr fun {a x} _ => (h.mask a x).symm
  exact (m.smul ((h.jac.crop.transpose.mm s).mm h.jac.crop)).mono (by simp)

theorem Clear.match_pick (h : Clear σ g) (hx : Spot b x) (θ) (r : X → Paint K) :
    (jacobian σ x)ᵀ * (g (b.atAngle θ) (disk σ x)).pick (r x) * jacobian σ x =
      difZ (fun A => drum.fabric A x) (kitOf b).A r := by
  have ht : Taut σ (b.atAngle θ) x := ⟨hx.yard,hx.atAngle σ θ,hx.slim σ⟩
  rw [readout]
  simp only [Glass.pick,LinearMap.coe_mk,AddHom.coe_mk]
  rw [h.mask,hx.sash,one_smul,h.jac.taut ht,h.u.taut ht,h.frame.taut ht,
    ← mul_assoc, ← mul_assoc, ← Matrix.transpose_mul, ht.left,Matrix.transpose_one,
    one_mul,mul_assoc,ht.left,mul_one]
  rfl

end Prism

open Prism

/-- Attach the leg phase to a metric amplitude. -/
def marked (σ : Bool) (m : Plant Bobbin Quad) : Plant Bobbin Quad :=
  fun a x => buzz σ a x • m a x

def inCapsule (σ : Bool) (m : Plant Bobbin Quad) (b : Peg) (θ : Phase) : X → Quad :=
  tint (wrap σ) (marked σ m (b.atAngle θ))

def turnBack (σ : Bool) (x : X) (m : Sheet) :=
  (jacobian σ x)ᵀ * m * jacobian σ x

theorem inCapsule_def (m : Plant Bobbin Quad) (θ) :
    inCapsule σ m b θ x =
      tint (turnBack σ x) (marked σ m (b.atAngle θ) (disk σ x)) := rfl

namespace Chime

variable (u : Chime)

/-- Metric field in capsule. -/
def heard (σ : Bool) : Plant Peg Quad :=
  fun b x => var1 (fun A => drum.fabric A x) (kitOf b).A (u.voice σ b)

/-- Matching the capsule metric field, after phase and pullback. -/
def Compatible (σ : Bool) (m : Plant Bobbin Quad) : Prop :=
  ∀ {b x}, Spot b x → ∀ θ, inCapsule σ m b θ x = u.heard σ b x

def sample (σ : Bool) (g : Suite) : Plant Bobbin Quad :=
  fun a x => tint (g a x).pick (u.f σ a x)

theorem sample_symm (σ g a x) : (u.sample σ g a x).IsSymm :=
  Matrix.ext fun i j => congrArg₂ KC.mk
    (((g a x).pick_symm (re (u.f σ a x))).apply i j)
    (((g a x).pick_symm (im (u.f σ a x))).apply i j)

namespace Valid

variable {u} (hu : u.Valid) {g : Suite} (h : Clear σ g)
include hu h

theorem sample_crop : (leg σ).Crop (-8*J) (u.sample σ g) := by
  let f := (hu.carried σ).toCrop
  have r := h.pick (hu.carried σ).re.toCrop
  have t := h.pick (f.linear Reed.imagPart fun _ ha => (price_iff.mp ha).2)
  refine (r.pair t).linear (axes K Quad).symm.toLinearMap fun p hp => ?_
  change Price _ (Tint.pack p.1 p.2 : Quad)
  exact price_iff.mpr (by rw [re_pack,im_pack]; exact hp)

theorem sample_support (hx : (leg σ).patch a x) (ho : 0.44 < |nick σ a x|) :
    u.sample σ g a x = 0 := by
  rw [sample,(hu.carried σ).off hx (Out.of_gt ho)]
  exact Tint.ext (by simp [tint]) (by simp [tint])

theorem sample_slice (hx : (leg σ).patch a x) (he : 0.001 ≤ kZ x) :
    u.sample σ g a x *ᵥ cutVec = 0 := by
  have v f : (g a x).pick f = 0 := by
    simp [Glass.pick,h.mask,hx.sash_vanish he]
  rw [show u.sample σ g a x = 0 from
    Tint.ext (by simp [sample,tint,v]) (by simp [sample,tint,v]),Matrix.zero_mulVec]

theorem sample_marked (hx : Spot b x) (θ) :
    marked σ (u.sample σ g) (b.atAngle θ) (disk σ x) =
      tint (g (b.atAngle θ) (disk σ x)).pick (u.voice σ b x) := by
  rw [marked,sample,buzz,tune_crop.rich.fastened hx θ,
    (hu.carried σ).rich.fastened hx θ,voice,mounted,phrase]
  unfold tint
  exact Tint.ext
    (by rw [re_cmul,re_pack,im_pack,re_pack,re_cmul,map_sub,map_smul,map_smul])
    (by rw [im_cmul,re_pack,im_pack,im_pack,im_cmul,map_add,map_smul,map_smul])

theorem sample_fit : Compatible u σ (u.sample σ g) := by
  intro b x hx θ
  rw [inCapsule_def,hu.sample_marked h hx]
  unfold heard var1 tint
  rw [re_pack,im_pack]
  exact congrArg₂ Tint.pack (h.match_pick hx θ (re (u.voice σ b))) (h.match_pick hx θ (im (u.voice σ b)))

end Valid
end Chime

/-! ## Einstein transfer -/

open Cal

namespace Spot
variable (hx : Spot b x)
include hx

/-- Cancel a defining-function factor on the badge. -/
theorem cancel_omega {f : X → Sheet} (hf : HolAt f x)
    (h : ∀ᶠ y in nhdsZ x, omega y ≠ 0 → f y = 0) :
    f x = 0 := by
  by_cases he : omega x = 0
  swap
  · exact (of_eventually_nhdsZ h) he
  have hr : HasDifZ srad x (inward x) (-1) := by
    refine (Silk.hasDifZ_srad hx.around _).congr_value ?_
    rw [← inward_unit hx.around, inward, neg_dotProduct]; simp
  have u := hr.cos.smul (hf.hasDifZ _)
  have e := u.uniq ((HasDifZ.const 0).congr (h.mono fun y hy => by
    change 0 = omega y • f y
    by_cases a : omega y = 0
    · rw [a,zero_smul]
    · rw [hy a,smul_zero]))
  rw [← omega,he,zero_smul,add_zero] at e
  exact (smul_eq_zero.mp e).resolve_left
    (mul_ne_zero (neg_ne_zero.mpr hx.sound.loc.sin) (by simp))

theorem pull_disk (h : X → Sheet) (σ) :
    WAction.pull (disk σ) (fun _ => 1) h x = wrap σ h x := by
  simp [WAction.pull,WAction.jac,wrap]

theorem cov_disk (σ θ) (hw : omega x ≠ 0) :
    WAction.Covariant (disk σ) (fun _ => 1) kZ omega (fabric (b.atAngle θ)) x 0 0 1 := by
  let hy := hx.atAngle σ θ
  exact WAction.Theory.covariant (Fintype.card_fin _)
    (niceV_zoom.mpr ((disk_tape σ).holAt hx))
    (isUnit_iff_ne_zero.mp (Matrix.isUnit_det_of_right_inverse ((hx.taut σ).right)))
    (nice_const _) one_ne_zero (depth_crop.holAt hy)
    (by rwa [(hx.match_disk σ).scale])
    ((patch_near (D:=tape) hx).mono fun _ ht => by rw [(ht.spot.match_disk σ).scale,one_mul])
    hy.fabric_metric _ _ _ (by simp)

theorem wrap_hol {f : X → Sheet} (hf : HolAt f (disk σ x)) : HolAt (wrap σ f) x :=
  let j := jacobian_tape σ
  ((j.transpose.holAt hx).mul (hf.comp ((disk_tape σ).holAt hx))).mul (j.holAt hx)

theorem cov_wave {θ : Phase} {f g : X → Sheet}
    (hw : omega x ≠ 0)
    (hf : WAction.SymAt f (disk σ x))
    (matchWave : wrap σ f =ᶠ[nhdsZ x] g) :
    WAction.dB omega (kitOf b).g g x =
      wrap σ (WAction.dB kZ (fabric (b.atAngle θ)) f) x := by
  let line := fabric (b.atAngle θ)
  have e : (kitOf b).g =ᶠ[nhdsZ x] WAction.pull (disk σ) (fun _ => 1) line := by
    filter_upwards [patch_near (D:=tape) hx] with y hy
    rw [hy.spot.pull_disk]
    exact hx.calm.fabric σ θ hy.spot.yard
  let gw := hx.wrap_hol (niceM_zoom.mp hf.nice)
  have m : g =ᶠ[nhdsZ x] WAction.pull (disk σ) (fun _ => 1) f :=
    matchWave.symm.trans ((patch_near (D:=tape) hx).mono fun _ hy => (hy.spot.pull_disk ..).symm)
  rw [(WAction.dB_slot _ _ _).congr (niceM_zoom.mpr (gw.congr matchWave)) m,
    ← hx.pull_disk]
  have k := (hx.cov_disk σ θ hw).dT_pull .ein hf
  rw [WAction.dT_ein,WAction.dT_ein] at k
  refine Eq.trans ?_ k
  have j := (Drums.Theory.fit hx.sound.toFitAt).g
  unfold WAction.dB
  unfold WAction.dT
  exact congrArg (fun t => WAction.Raw.dT _ t _)
    (WAction.data_congr' _ (niceM_zoom.mpr j) e rfl)

theorem pass (θ) {f g : X → Sheet}
    (hf : ∀ {y}, Spot b y → WAction.SymAt f (disk σ y))
    (matchWave : ∀ {y}, Spot b y → wrap σ f y = g y)
    (sol : ∀ {y}, Spot b y → WAction.dB omega (kitOf b).g g y = 0) :
    WAction.dB kZ (fabric (b.atAngle θ)) f (disk σ x) = 0 := by
  let hz := hx.atAngle σ θ
  refine hx.cancel_omega
    ((niceM_zoom.mp (WAction.nice_dB (depth_crop.holAt hz) hz.fabric_metric.nice hz.det
      (hf hx).nice)).comp ((disk_tape σ).holAt hx)) ?_
  filter_upwards [patch_near (D:=tape) hx] with y hy
  intro hw
  have e := sol hy
  rw [hy.spot.cov_wave (θ:=θ) hw (hf hy)
    ((patch_near hy).mono fun _ ht => matchWave ht)] at e
  have t := congrArg (unwrap σ y) e
  unfold wrap unwrap at t
  dsimp only at t
  rw [← mul_assoc, ← mul_assoc, ← Matrix.transpose_mul, ← jacobian, (hy.spot.taut σ).right,
    Matrix.transpose_one, one_mul,mul_assoc,(hy.spot.taut σ).right,mul_one,mul_zero,zero_mul] at t
  exact t

end Spot

theorem Spot.disk_rim (hx : Spot b x) (σ) : rim (disk σ x) := by
  have h : High (s 860) (chi (disk σ x) - wallAngle) := by
    unfold wallAngle; rw [hx.angle]; exact hx.wallThin.neg
  unfold rim
  zprice [h,(hx.leg σ).depth_val]

theorem rim_cases (hx : (leg σ).patch a x) (hr : rim x) :
    ∃ b θ y, Spot b y ∧ a = b.atAngle θ ∧ x = disk σ y := by
  have h : High (s 860) (chi x - wallAngle) := by unfold rim at hr; zprice [hr,hx.depth_val]
  have t := Theory.on_rim hx.volume hx.mem (h.mono (by zprice []))
  exact ⟨⟨a.dial,a.recp⟩,a.angle, enter σ x,
    ⟨hx.volume,hx.boll,Theory.on_badge hx.volume hx.mem h⟩,rfl,(Theory.enter t).2.symm⟩

namespace Chime

/-- Einstein on the badge for both singles. -/
def Spoken (u : Chime) : Prop :=
  ∀ σ, ∀ {b x}, Spot b x → listen omega (kitOf b).g (u.heard σ b) x = 0

variable {u : Chime}

theorem Compatible.transfer {m : Plant Bobbin Quad}
    (comp : Compatible u σ m) (s : Spoken u)
    (h : (leg σ).Crop p m)
    (hs : ∀ {a x}, (leg σ).patch a x → (m a x).IsSymm)
    (hx : (leg σ).patch a x) (hr : rim x) :
    concert σ m a x = 0 := by
  obtain ⟨b,θ,y,hy,rfl,rfl⟩ := rim_cases hx hr
  let f := marked σ m (b.atAngle θ)
  let g := u.heard σ b
  have hf {z} (hz : Spot b z) : HolAt f (disk σ z) :=
    concert_hol h.rich (hz.atAngle σ θ)
  have ht {z} (hz : Spot b z) : ∀ᶠ k in nhdsZ (disk σ z), (f k).IsSymm :=
    (patch_near (hz.atAngle σ θ)).mono fun _ hw => (hs hw).smul _
  have e {z} (hz : Spot b z) :
      Tint.pack (wrap σ (re f) z) (wrap σ (im f) z) = g z := comp hz θ
  have v {z} (hz : Spot b z) :
      (Tint.pack (WAction.dB omega (kitOf b).g (re g) z)
        (WAction.dB omega (kitOf b).g (im g) z) : Quad) = 0 := s σ hz
  unfold concert listen tint
  apply Tint.ext
  · rw [re_pack,re_zero]
    exact hy.pass θ (f:=re f) (g:=re g)
      (fun hz => ⟨nice_re (hf hz), (ht hz).mono fun _ hw =>
        Matrix.ext fun i j => congrArg KC.re (hw.apply i j)⟩)
      (fun hz => (re_pack ..).symm.trans (congrArg re (e hz)))
      (fun hz => by simpa using congrArg re (v hz))
  · rw [im_pack,im_zero]
    exact hy.pass θ (f:=im f) (g:=im g)
      (fun hz => ⟨nice_im (hf hz), (ht hz).mono fun _ hw =>
        Matrix.ext fun i j => congrArg KC.im (hw.apply i j)⟩)
      (fun hz => (im_pack ..).symm.trans (congrArg im (e hz)))
      (fun hz => by simpa using congrArg im (v hz))

theorem Valid.song (hu : u.Valid) (s : Spoken u) (σ) :
    ∃ m, Song σ (-8*J-21*J) m ∧ Compatible u σ m := by
  obtain ⟨g,h⟩ := clear σ
  have t : Compatible u σ (u.sample σ g) := hu.sample_fit h
  have hum : Hum σ (-8*J) (u.sample σ g) :=
    ⟨hu.sample_crop h, fun _ => u.sample_symm .., hu.sample_support h,
      hu.sample_slice h,
      fun hx => t.transfer s (hu.sample_crop h) (fun _ => u.sample_symm ..) hx⟩
  obtain ⟨m,mSong,e⟩ := hum.sing
  refine ⟨m,mSong,fun {b x} hx θ => ?_⟩
  rw [← t hx θ, inCapsule_def,inCapsule_def,marked,marked,
    e (hx.atAngle σ θ) (hx.disk_rim σ)]

end Chime

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Unary
