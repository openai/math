module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ward.PatchLantern
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.RescueCard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.Sync
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.Era
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Soft.Cup
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Field

/-!
# Effective equation on the untapered private disk

Cf. ADS `tprivate`, recovery and rescue.

This is the interface from private geometry and WKB to the effective
solver with layer C alone. It collects criteria for the following.

* A sharp profile class. Preservation on the studio tape.
* A raw local restoration problem (atlas chart), with Ward recovery criterion.
* Blank and programmable studios at the rates of the private year.
* Coverage of the pupil by rescue booths, with divergence splitting.

The construction supplied by `Crisis`: at such an installation we can
correct the metric and set the programs so that, on a slightly smaller
disk, we have paid the effective Einstein equation through the
required private output price.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
namespace Patch

open ZoomCalc
open D D.Studio D.Studio.Rescue
open scoped ComplexConjugate

section

variable [Request] [Design] [Forecast] [Block]

/-! ## Sharp weather and periods -/

abbrev width : ℝ := s 477

structure Site where
  lamp : Lamp
  D : Set (KV 2)
  mz : K

abbrev Mass := Sky → K4 → KMat 4 4

def complex (g : Mass) (a : Sky) (x : K4) : KM := (g a x).map KC.ofK

namespace Site

variable (s : Site)

abbrev Sharp {A R : Type} [AddCommGroup A] [Module K A] [Arcs A] [Reps A R]
    (g : Sky → K4 → A) :=
  s.lamp.Spectrum s.D width (Function.uncurry g)

structure Good : Prop where
  lamp : s.lamp.Ready s.D width
  strobe : Ward.Strobe s.lamp s.mz

structure Regular (g : Mass) : Prop where
  symm (a x) : (g a x).IsSymm
  sharp : s.Sharp g
  period (a) : Ward.Runs s.mz (g a)

structure Fair (t : Ext.D.Track Sky) : Prop where
  cue {f} : f ∈ t.cue → s.Sharp f
  move {E} : E ∈ t.move → ∀ {g}, s.Sharp g → s.Sharp (fun a => E a (g a))

structure Weathered (b : Studio) : Prop extends s.Fair b.air where
  sync (a i) : Ward.Lattice s.mz i → b.Sync a a i

/-- The meridian collar used in private Ward recovery:
boundary of the box [-2,2]² in ring coordinates. -/
def Rim (x : K4) : Prop :=
  ∃ Z t z, (∀ i, |Z i| ≤ 2) ∧ (∃ i, |Z i| = 2) ∧ x = s.lamp.X Z t z

def Icy (b : Studio) : Prop :=
  ∃ Twin, b.Frost Twin ∧ ∀ a a' x, s.Rim x → Twin a a' x

end Site

/-! ## Geometric criteria for rescue -/

def Wide (U : Set K4) : Prop := ∀ x ∈ U, disc width x ⊆ U

namespace Site

variable (s : Site) {ι : Type} (wing : ι → Sky → Wing K)
variable (room : ℝ → Set K4)

structure Cushion (u v : ℝ) (pin : K4 → K) : Prop where
  range (x) : pin x ∈ Set.Icc 0 1
  sharp : s.Sharp (fun _ => pin)
  period (i) : Ward.Lattice s.mz i → ∀ x, pin (i.pos x) = pin x
  one : ∀ x ∈ room u, pin x = 1
  support : ∀ x, pin x ≠ 0 → x ∈ room v
  preserves (i a) :
    let w := wing i a
    ∀ p, 0.95 ≤ w.shine p.1 → 0.39 ≤ w.canvas p → 0.39 ≤ pin (w.chart.pos p) →
      ∀ t, Rotate.Trail w p t →
        pin (w.chart.pos p) ≤ pin (w.chart.pos (p.1,t))

/-- Rooms can be nested inside pinned cushions, with no loss of canvas
in good view. Think of room boundaries at approximately a pitch level. -/
structure Sheltered : Prop where
  wide {t} : t ∈ Set.Icc 0 1 → Wide (room t)
  covers (i a) {t} : t ∈ Set.Icc 0 1 →
    let w := wing i a
    ∀ p, w.chart.pos p ∈ room t → 0.95 ≤ w.shine p.1 → 0.05 ≤ w.canvas p → 0.9 ≤ w.canvas p
  cushion {u v} : 0 ≤ u → u < v → v ≤ 1 → ∃ pin, s.Cushion wing room u v pin

abbrev loss : ℝ := 1e20 * width

variable [Fintype ι] (U : Set K4) (nom : Mass)

structure Parts (q : ℝ) (d : Mass) (e : ι → Mass) : Prop where
  sum (a x) : x ∈ U → ∑ i, e i a x = d a x
  reg (i) : s.Regular (e i)
  price (i) : Price (q - loss) (e i)
  support (i a x) : e i a x ≠ 0 → There (wing i a) x
  compat (i a x) : x ∈ U → ∀ p, Price p (EE.Spot.divDen (nom a) (d a) x) →
    Price (p - loss) (EE.Spot.divDen (nom a) (e i a) x)

/-- Divergence split. -/
def Partition : Prop :=
  ∀ ⦃d q⦄, s.Regular d → Price q d → ∃ e, s.Parts wing U nom q d e

end Site

/-! ## Raw restoration -/

structure Globe extends Site where
  cup : Soft.Cup
  space : Ward.Space
  active : Ward.Tensor
  frame : KMat 2 2
  world : KV 2 → K4 → KMat 4 4

namespace Globe

abbrev radius : ℝ := width - DVal

variable (g : Globe)

def sleeve : Set K4 := Ward.wall g.lamp g.space.region

def ground : Mass := fun a => g.world (Lamp.hue a)

structure Ready : Prop extends g.Good where
  cup : g.cup.Good radius
  disk : g.space.region = {Z | εZ • Z ∈ g.cup.through radius}
  inside : g.space.region ⊆ g.D
  fits : Ward.Fits g.lamp g.space g.frame
  pos : 0 < g.frame.det
  regular : g.Regular g.ground
  shows : Ward.Shows g.space g.frame g.active g.world
  raw : Ward.Ready g.space width g.active

end Globe

/-! ## The installation -/

structure Cabin extends Globe where
  year : Year
  nom : Mass
  /-- Studio with empty slots. -/
  blank : Studio
  /-- Studio with the ability to program. -/
  studio : Studio
  drive : Set studio.Stamp
  owner : studio.Slot → Sky → Wing K
  ι : Type
  [finite : Fintype ι]
  booth : ι → Booth studio
  room : ℝ → Set K4

namespace Cabin

attribute [instance] finite

variable (c : Cabin)

abbrev wing (i : c.ι) : Sky → Wing K := (c.booth i).wing

abbrev p : ℝ := c.year.p 3

structure Clean (a : Sky) (f : c.studio.Program) : Prop where
  off (m) : (∀ i, m ∉ (c.booth i).slots) → f m = 0
  pale (m) : c.studio.stamp m ∈ c.drive →
    let w := c.owner m a
    ∀ p, 0.5 ≤ w.shine p.1 → 0.45 ≤ w.canvas p →
      difZ (fun p' => f m (w.chart.pos p')) p (0,1) = 0

structure Blank : Prop where
  silent : c.blank.Silent
  mint : c.blank.Mint c.year 3 ∅
  venue : c.blank.venue = complex c.nom
  high : Price c.year.cap c.blank.Λ
  weather : c.Weathered c.blank
  icy : c.Icy c.blank
  window (a) : Wide c.sleeve → c.blank.Window c.year 3 a 0 c.sleeve (70 * c.p)

structure Lit : Prop where
  mint : c.studio.Mint c.year 3 c.drive
  venue : c.studio.venue = complex c.nom
  weather : c.Weathered c.studio
  window {a f U} : U ⊆ c.sleeve → Wide U → c.Clean a f →
    c.studio.Window c.year 3 a f U (70 * c.p)

structure Covered : Prop where
  housed {t} : t ∈ Set.Icc 0 1 → c.room t ⊆ c.sleeve
  sheltered : c.Sheltered c.wing c.room
  split : c.Partition c.wing (c.room 1) c.nom
  owner (i m) : m ∈ (c.booth i).slots → c.owner m = c.wing i
  positions (i a) : ∃ w, UniformZ w (c.wing i a).chart.pos
  sync (i a j) : Ward.Lattice c.mz j → (c.booth i).sync a a j
  card (i) : Card c.drive c.year 3 (c.booth i)

structure Fit : Prop extends c.Ready where
  year : (s 569 : ℝ) ≤ c.year.x
  near : Price (hot c.year) (c.ground - c.nom)
  blank : c.Blank
  lit : c.Lit
  link (a g) : (c.studio.single a g 0).F = (c.blank.single a g 0).F
  covered : c.Covered

/-! ## Solution -/

abbrev Program := Sky → c.studio.Program

abbrev fee : ℝ := 0.997 * c.year.cheap 3

abbrev take (g : Mass) (f : c.Program) (a : Sky) :=
  c.studio.single a (complex g a) (f a)

structure Cool (g : Mass) : Prop extends c.Regular g where
  close : Price c.fee (g - c.ground)
  exterior (a x) : x ∉ Ell.Mer.tube → g a x = c.ground a x

structure Warm (g : Mass) (f : c.Program) : Prop where
  cool : c.Cool g
  paired (a) : c.studio.PairedProgram (f a) (f a)
  sharp (m) : c.Sharp (fun a => f a m)
  period (a m i) : Ward.Lattice c.mz i → ∀ x, f a m (i.pos x) = f a m x
  clean (a) : c.Clean a (f a)
  bid (a) : c.studio.Bid c.year 3 c.drive a (complex g a) (f a)

structure Solution (g : Mass) (f : c.Program) : Prop extends c.Warm g f where
  price (a) : Raw.PriceOn (c.room 0) (56.5 * c.p) (c.take g f a).F

end Cabin

class Crisis : Prop where
  solve (c : Cabin) : c.Fit → ∃ g f, c.Solution g f

/-! ## Optical regularity

A consequence of having the sharp class on tape (for H-fields with
angular inputs regular) will be regularity of the effective
Hamiltonian used for ray comparison. Here we spell out the regularity,
and convert it into atlas coordinates. Only nonzero momenta of exact
price zero are addressed here; e.g. one can think of a sphere.
-/

section Glass
omit [Forecast]

open Ward
open scoped Matrix

namespace Site

variable (s : Site)

structure Lucid (H : Sky → OH) : Prop where
  sharp (p : K4) : ExactPrice 0 p → s.Sharp (fun a x => H a (x,p))
  hol (a x) (p : K4) : ExactPrice 0 p → Hol (fun v => H a (x,v)) (disc 0 p)

structure Glint (H : Sky → OH) : Prop extends s.Lucid H where
  period (a i) : Lattice s.mz i → ∀ x p, ExactPrice 0 p →
    H a (x,p) = H a (i.pos x, i.m *ᵥ p)
  lifts : LiftsOn (Function.uncurry H) {y | ExactPrice 0 y.2.2}

variable (A : KMat 2 2)

/-- Atlas representation, momentum in the Atlas frame. -/
def shell (H : Sky → OH) (p : K4) : Ward.Sheet KC :=
  fun Z ψ => H (Lamp.addSeat 0 ψ) (s.lamp.X Z 0 0, (pane s.lamp A Z 0)⁻¹ᵀ *ᵥ p)

end Site

section
variable {n : ℕ} {J : KMat n n} {x : KV n} {p : ℝ}

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ward.Frame.mv_exact (h : Ward.Frame J) (hx : ExactPrice p x) :
    ExactPrice p (J *ᵥ x) :=
  ⟨h.mv hx.price, fun he => hx.low ((h.left x) ▸ h.inv.mv_high he)⟩

end

namespace Site

variable {s : Site} {A : KMat 2 2} {H : Sky → OH} {p : K4} {Z : KV 2}

variable [Atlas.Geometry]
variable (hs : s.Good) (ha : Ward.Frame A)
include hs ha

theorem Lucid.hol_shell (h : s.Lucid H) (hz : Z ∈ s.D) (hp : ExactPrice 0 p) (ψ) :
    Hol (fun v => s.shell A H v Z ψ) (disc 0 p) := by
  have j := (ha.pane_frame (hs.lamp.mer hz) 0).inv.transpose
  refine (h.hol _ _ _ (j.mv_exact hp)).comp (Hol.id.linear (Matrix.mulVecLin _)) (fun _ hx => ?_)
  show High _ (_ *ᵥ _ - _)
  rw [← Matrix.mulVec_sub]; exact j.mv_high hx

def dial (s : Site) (A : KMat 2 2) (H : Sky → OH) (p : K4) (Z : KV 2) (z : K) (ψ : KV 2) : KC :=
  H (Lamp.addSeat 0 (ψ - s.lamp.phase 0 z)) (s.lamp.X Z 0 z, (pane s.lamp A Z z)⁻¹ᵀ *ᵥ p)

variable [ArcTheory] [ElemTheory] [FourierTheory]

theorem Glint.lit (h : s.Glint H) (hp : ExactPrice 0 p) :
    Lamp.LitUp s.lamp.wind s.D width (s.dial A H p) := by
  let f (q : K4) (y : Sky × K4) := H y.1 (y.2,q)
  let g (q : K4) := f q ∘ Lamp.raise 0
  refine Lamp.LitUp.param (f:=fun q Z => s.lamp.profile (g q) Z 0)
    (p:=fun Z z => (pane s.lamp A Z z)⁻¹ᵀ *ᵥ p) (V:={q | ExactPrice 0 q})
    ?_ (fun _ hz _ => ((ha.pane_frame (hs.lamp.mer hz) _).inv.transpose.mv_exact hp))
    (fun _ hq => ExactPrice.price hq) ?_ ?_
    (fun _ hq _ _ _ _ => h.hol _ _ _ hq)
    (fun _ hz => hs.lamp.wide hz)
  · have j := (ha.lit_pane_inv hs.lamp).linear
      (Matrix.transposeLinearEquiv _ _ K K).toLinearMap
    exact j.bilinear (.const p) (Matrix.mulVecBilin K K)
  · intro q hq
    have hu := Lamp.uniform_raise (h.sharp q hq).wide 0
    exact hs.lamp.litUp ((h.sharp q hq).shines 0) hu.lifts (fun _ _ _ _ => hu.hol _)
  · let state (x : K4 × KV 2 × K × KV 2) :=
      Lamp.raise 0 (s.lamp.state x.2.1 0 x.2.2.1 x.2.2.2)
    have hl : LiftsOn state ({q | ExactPrice 0 q} ×ˢ s.D ×ˢ Set.univ) :=
      (Lamp.raise_lifts _).comp (Lamp.lifts_state LiftsOn.id.snd.fst
        (fun _ hx => hs.lamp.mer hx.2.1) (.const _) LiftsOn.id.snd.snd.fst LiftsOn.id.snd.snd.snd)
        (fun _ _ => trivial)
    exact h.lifts.comp (hl.fst.pair (hl.snd.pair LiftsOn.id.fst)) (fun _ hx => hx.1)

omit hs ha [Atlas.Geometry] [ArcTheory] [ElemTheory] [FourierTheory] in
theorem dial_zero (ψ) : s.dial A H p Z 0 ψ = s.shell A H p Z ψ := by
  simp [dial, shell, Lamp.phase]

omit ha in
theorem Glint.page_shell {c : Space} (h : s.Glint H) (k : Fits s.lamp c A)
    (hr : c.region ⊆ s.D) (hp : ExactPrice 0 p) :
    Ward.Page c width (s.shell A H p) := by
  rw [show s.shell A H p = (fun Z => s.dial A H p Z 0) by
    exact funext (fun _ => funext (fun _ => (dial_zero _).symm))]
  exact k.page_lit ((h.lit hs k.frame hp).mono hr) _

variable [IntegrationTheory] [AxK.Theory]

omit hs [ArcTheory] [ElemTheory] [FourierTheory] [IntegrationTheory] in
private theorem turn (l : Lamp) (Z : KV 2) (z u : K) (q : K4) :
    (pane l A Z (z+u))⁻¹ᵀ *ᵥ q = AxK.rotM u *ᵥ (pane l A Z z)⁻¹ᵀ *ᵥ q := by
  have inv : (AxK.rotM u)⁻¹ = AxK.rotM (-u) := by
    apply Matrix.inv_eq_right_inv
    rw [← AxK.rotM_add, add_neg_cancel, AxK.rotM_zero]
  rw [ha.pane_rot, Matrix.mul_inv_rev, Matrix.transpose_mul, inv, AxK.transpose_rotM,
    neg_neg, ← Matrix.mulVec_mulVec]

theorem Glint.dial_eq (h : s.Glint H) (hz : Z ∈ s.D) (hp : ExactPrice 0 p) (z ψ) :
    s.dial A H p Z z ψ = s.shell A H p Z ψ := by
  rw [← dial_zero]
  refine hs.strobe.fixed (h.lit hs ha hp) hz (fun b φ => ?_) z ψ
  simp only [dial, add_sub_cancel_right, Lamp.X_yaw, turn ha]
  symm
  rw [h.period _ _ ((wraps_twist hs.strobe.ne).lattice) _ _
    ((ha.pane_frame (hs.lamp.mer hz) _).inv.transpose.mv_exact hp), az_pos, AxK.shiftT_zero, az_m]

theorem Glint.at_X (h : s.Glint H) (hz : Z ∈ s.D) (hp : ExactPrice 0 p) (t z a) :
    s.shell A H p Z (Lamp.hue a + s.lamp.phase t z) =
      H a (s.lamp.X Z t z, (pane s.lamp A Z z)⁻¹ᵀ *ᵥ p) := by
  rw [← h.dial_eq hs ha hz hp z]
  have k := h.sharp _ ((ha.pane_frame (hs.lamp.mer hz) z).inv.transpose.mv_exact hp)
  refine ((k.shines 0).still hz t z _).symm.trans ?_
  simp only [Lamp.profile, Lamp.state, Lamp.raise, add_sub_cancel_right]
  exact k.tie (Lamp.hue_addSeat ..) _

omit ha in
theorem Glint.view_shell {c : Space} (h : s.Glint H) (k : Fits s.lamp c A)
    {x} (hz : c.ring x ∈ s.D) (hp : ExactPrice 0 p) (a) :
    c.view (s.shell A H p) (Lamp.hue a) x =
      H a (cart A x, (Ward.jac A x)⁻¹ᵀ *ᵥ p) := by
  rw [← k.focus_ring x, k.view_focus, k.frame.cart_focus, k.frame.jac_focus]
  exact h.at_X hs k.frame hz hp ..

/-- Off the ring one even has continuous pitch-shift symmetry for
arbitrary time and angle, including changes of spectator. -/
theorem Glint.soft (h : s.Glint H) (hz : Z ∈ s.D) (ho : ¬ Luma.Ring Z)
    (a b t z r u) (hp : ExactPrice 0 p) :
    H a (s.lamp.X Z t z, p) = H b (s.lamp.X Z (t+r) (z+u), AxK.rotM u *ᵥ p) := by
  let J := pane s.lamp A Z z
  have j : Ward.Frame J := ha.pane_frame (hs.lamp.mer hz) _
  let q := Jᵀ *ᵥ p
  have hq : ExactPrice 0 q := j.transpose.mv_exact hp
  have sat (ψ ψ') : s.shell A H q Z ψ = s.shell A H q Z ψ' := by
    rw [← dial_zero, ← dial_zero]
    have e := ((h.lit hs ha hq).reg 0).soft hz ho
    exact (e ψ).trans (e ψ').symm
  have cancel : (pane s.lamp A Z z)⁻¹ᵀ *ᵥ q = p := by
    rw [Matrix.transpose_nonsing_inv]
    exact j.transpose.left p
  have h₁ := h.at_X hs ha hz hq t z a
  have h₂ := h.at_X hs ha hz hq (t+r) (z+u) b
  rw [cancel] at h₁
  rw [turn ha, cancel] at h₂
  rw [← h₁, ← h₂]
  exact sat ..

end Site

end Glass

/-! ## Playback

Common tools for running a studio (blank or active) with private
weather.
-/

theorem allowance {y : Year} (h : (s 569 : ℝ) ≤ y.x) :
    width ≤ y.x * c 75 := by
  eprice [h]

theorem Cabin.Fit.allow {b : Cabin} (h : b.Fit) :
    width ≤ b.year.x * c 75 := allowance h.year

namespace Site

local notation "Row" => Fin 3

abbrev tape (s : Site) (σ : Type) : Tape σ Unit Row :=
  fun _ f => ∀ b, s.lamp.Spectrum s.D width (f b)

variable {s : Site}

section
omit [Forecast]
variable [HullTheory] [ArcTheory] [ElemTheory] [IntegrationTheory] [FourierTheory] [AxK.Theory]

theorem Fair.sound (hs : s.Good) {t : Ext.D.Track Sky} (h : s.Fair t)
    {σ : Type} {D : Set (MI σ)} (hD : MI.Down D) :
    t.Sound Prod.snd D (s.tape σ) where
  down := hD
  stable _ := Lamp.stable_spectrum hs.lamp
  one _ := .const _
  mul _ hf hg _ := (hf _).cmul (hg _)
  signal hf _ := h.cue hf
  echo {_ _ f} hE _ hf b := h.move hE (g:=fun a x => f b (a,x)) (hf b)
  translate := ⟨width + 1, fun _ hf _ hx _ =>
    (hf _).shift hs.lamp ⟨_,lt_add_one _,hx⟩⟩

theorem Weathered.deck (hs : s.Good) {b : Studio} (h : s.Weathered b) :
    b.Deck Prod.snd (s.tape (b.Tag Unit)) where
  mild := mild_sky
  sound := h.sound hs b.down_domain
  wave _ _ := .const _

end

/-! ### Complexified mass fields -/

abbrev CMass := Sky → MF

def real (f : CMass) : Mass := fun a x => (f a x).map KC.re

structure Solid (s : Site) (f : CMass) : Prop where
  symm (a x) : (f a x).IsSymm
  reality (a x i j) : conj (f a x i j) = f a x i j
  sharp : s.Sharp f
  period (a i) : Ward.Lattice s.mz i → f a = i.pull (f a)

section
omit [Forecast]
open scoped Matrix

variable {f : CMass} {g : Mass}

theorem Solid.to_real (h : s.Solid f) : complex (real f) = f := by
  funext a x
  refine Matrix.ext fun i j => KC.ext (KC.ofK_re _) ?_
  refine (KC.ofK_im _).trans ?_
  have e := congrArg KC.im (h.reality a x i j)
  rw [KC.conj_im] at e
  linarith only [e]

@[simp] theorem real_complex (g : Mass) : real (complex g) = g :=
  funext fun _ => funext fun _ => Matrix.ext fun _ _ => KC.ofK_re _

theorem pull_iff (i : Rotate.Iso) (h : MF) :
    h = i.pull h ↔ ∀ x, h (i.pos x) = i.mat (h x) := by
  unfold Rotate.Iso.pull
  rw [funext_iff]
  exact forall_congr' fun _ => ⟨fun e => e.symm ▸ (i.mat_unmat _).symm, fun e => by
    rw [e, i.unmat_mat]⟩

private theorem ofK_rot (i : Rotate.Iso) (M : KMat 4 4) :
    (i.m * M * i.mᵀ).map KC.ofK = i.mat (M.map KC.ofK) := by
  let f := algebraMap K KC
  conv_lhs => change (i.m * M * i.mᵀ).map f
  rw [Matrix.map_mul, Matrix.map_mul]
  rfl

theorem Regular.solid (h : s.Regular g) : s.Solid (complex g) where
  symm a x := (h.symm a x).map _
  reality _ _ _ _ := KC.conj_ofK _
  sharp := Lamp.Spectrum.matrix fun i j => (h.sharp.entry i j).ofK
  period a i hi := by
    refine (pull_iff ..).mpr fun x => ?_
    rw [complex, complex, h.period a i hi, ofK_rot]

theorem Solid.regular (h : s.Solid f) : s.Regular (real f) where
  symm a x := (h.symm a x).map _
  sharp := Lamp.Spectrum.matrix fun i j => (h.sharp.entry i j).re
  period a i hi x := by
    apply Matrix.map_injective KC.ofK_injective
    dsimp only
    rw [ofK_rot]
    show complex (real f) _ _ = i.mat (complex (real f) _ _)
    rw [h.to_real]
    exact (pull_iff ..).mp (h.period a i hi) x

theorem Solid.of_complex (h : s.Solid (complex g)) : s.Regular g :=
  real_complex g ▸ h.regular

theorem Regular.zero : s.Regular 0 where
  symm _ _ := Matrix.isSymm_zero
  sharp := Lamp.Spectrum.zero
  period a i _ x := by simp

theorem Regular.add {h : Mass} (hg : s.Regular g) (hh : s.Regular h) :
    s.Regular (g + h) where
  symm a x := (hg.symm a x).add (hh.symm a x)
  sharp := hg.sharp.add hh.sharp
  period a := (hg.period a).add (hh.period a)

/-- Multiplication by a scalar on sky × spacetime. -/
theorem Regular.smul [ArcTheory] [FourierTheory] {v : Sky → K4 → K} (hv : s.Sharp v)
    (per : ∀ a i, Ward.Lattice s.mz i → ∀ x, v a (i.pos x) = v a x)
    (hg : s.Regular g) :
    s.Regular (fun a x => v a x • g a x) where
  symm a x := (hg.symm a x).smul _
  sharp := hv.smul hg.sharp
  period a i hi x := by
    dsimp only
    rw [per _ i hi, hg.period a i hi, Matrix.mul_smul, Matrix.smul_mul]

theorem Solid.neg (h : s.Solid f) : s.Solid (-f) where
  symm a x := (h.symm a x).neg
  reality a x i j := by show conj (-_) = -_; rw [map_neg, h.reality]
  sharp := h.sharp.neg
  period a i hi := by
    refine (pull_iff ..).mpr fun x => ?_
    simp only [Pi.neg_apply, Rotate.Iso.mat, mul_neg, neg_mul]
    exact congrArg Neg.neg ((pull_iff ..).mp (h.period a i hi) x)

end

end Site

section
omit [Forecast]

@[simp] theorem complex_zero : complex 0 = 0 :=
  funext fun _ => funext fun _ => Matrix.ext fun _ _ => KC.ofK_zero

theorem complex_add (g h : Mass) : complex (g + h) = complex g + complex h :=
  funext fun _ => funext fun _ => Matrix.ext fun _ _ => KC.ofK_add ..

theorem complex_sub (g h : Mass) : complex (g - h) = complex g - complex h :=
  funext fun _ => funext fun _ => Matrix.ext fun _ _ => KC.ofK_sub ..

theorem price_complex_at {g : Mass} {q : ℝ} {a x} :
    Price q (complex g a x) ↔ Price q (g a x) := by
  simp only [price_matrix_iff, complex, Matrix.map_apply, price_ofK_iff]

@[simp] theorem price_complex {g : Mass} {q : ℝ} : Price q (complex g) ↔ Price q g := by
  simp only [price_pi_iff, price_complex_at]

theorem complex_injective : Function.Injective complex :=
  Function.LeftInverse.injective Site.real_complex

end

namespace Site

/-! ### The weathered scene -/

abbrev take (b : Studio) (g : Mass) (f : Sky → b.Program) (a : Sky) :=
  b.single a (complex g a) (f a)

def scene (b : Studio) (g : Mass) (f : Sky → b.Program) : b.Scene Unit Unit (Fin 3) :=
  ⟨fun i => take b g f i.2⟩

structure Plays (s : Site) (b : Studio) (y : Year) (drive : Set b.Stamp)
    (g : Mass) (f : Sky → b.Program) : Prop where
  good : s.Good
  mint : b.Mint y 3 drive
  room : width ≤ b.room
  weather : s.Weathered b
  regular : s.Regular g
  fields (m) : s.Sharp (fun a => f a m)
  paired (a) : b.PairedProgram (f a) (f a)
  repeats (a m i) : Ward.Lattice s.mz i → ∀ x, f a m (i.pos x) = f a m x
  bid (a) : b.Bid y 3 drive a (complex g a) (f a)

namespace Plays

variable {s : Site} {b : Studio} {y : Year} {drive : Set b.Stamp}
    {g : Mass} {f : Sky → b.Program} (h : s.Plays b y drive g f)

include h

theorem venue : s.Sharp b.venue :=
  Lamp.Spectrum.matrix fun i j => h.weather.cue (h.mint.venue_cue i j)

theorem symm (a) : b.Symm (take b g f a).g :=
  h.mint.symm_single (h.regular.solid.symm _)

theorem pair (a) : (take b g f a).Pair (take b g f a) :=
  h.mint.pair_single (h.regular.solid.reality a) (h.paired a)

theorem warm (a) : (take b g f a).Warm y := (h.bid a).warm

theorem sharp (d) : s.Sharp (fun a => (take b g f a).g d) := by
  by_cases hd : d = 0
  · simp only [hd, take, single_head]; exact h.venue
  by_cases he : d = MI.basis (.inl ())
  · simp only [he, take, single_entry]; exact h.regular.solid.sharp.sub h.venue
  simp only [take, single_other _ _ _ _ hd he]
  exact Lamp.Spectrum.zero

variable [RawTheory]

theorem script : (scene b g f).Script Prod.snd (s.tape _) where
  fine := {
    head := fun _ => b.single_head ..
    g_uniform := fun {d} _ _ => (h.sharp d).wide.mono h.room
    f_uniform := fun i _ => (h.fields i).wide.mono h.room
    g_bounded := by
      intro d hd
      by_cases hz : d = 0
      · subst d
        refine ⟨-b.w, fun i => ?_⟩
        show Price _ ((b.single _ _ _).g _)
        rw [single_head]; exact h.mint.venue_price _
      exact ⟨_,fun i => (h.warm i.2).g hd hz⟩
    f_bounded := fun i => ⟨_,fun j => (h.bid j.2).f i⟩
  }
  sky _ := rfl
  g {d} _ i j _ := (h.sharp d).entry i j
  f i _ := h.fields i

theorem fine (a) : (take b g f a).Fine :=
  h.mint.fine_bid (h.bid a)
    ((h.regular.solid.sharp.wide.mono h.room).freeze a)
    (fun i => ((h.fields i).wide.mono h.room).freeze a)

theorem covOut (a i) (hi : Ward.Lattice s.mz i) :
    (take b g f a).CovOut (take b g f a) i :=
  (h.weather.sync a i hi).single (h.fine _) (h.fine _) (h.regular.solid.period a i hi)
    (fun m x => (h.repeats a m i hi x).symm)

theorem symmOut (a) : (take b g f a).SymmOut :=
  h.mint.symm (h.fine _) (h.symm a)

theorem pairOut (a) : (take b g f a).PairOut (take b g f a) :=
  h.mint.pair (h.fine _) (h.fine _) (h.pair a)

variable [HullTheory] [ArcTheory] [ElemTheory] [IntegrationTheory] [FourierTheory] [AxK.Theory]

omit [RawTheory] in
theorem deck : b.Deck Prod.snd (s.tape (b.Tag Unit)) :=
  h.weather.deck h.good

theorem corr_solid (sil : b.Silent) :
    s.Solid (fun a => (take b g f a).corr.eval b.cap) where
  symm a := (h.symmOut a).corr.eval
  reality a := (h.pairOut a).corr.eval h.mint.toSpecs
  sharp := by
    unfold Sharp Function.uncurry
    simp only [Series.eval, Finset.sum_apply]
    refine Lamp.Spectrum.sum fun d hd => ?_
    have k := h.mint.toRecordable.corr h.deck h.script h.mint.toSpecs
      (show d ∈ b.thin Unit by rw [sil.thin]; exact MI.mem_cap.mp hd)
    exact Lamp.Spectrum.matrix fun i j => k i j ()
  period a i hi := by
    refine (pull_iff ..).mpr fun x => ?_
    simp only [Series.eval, Finset.sum_apply, Rotate.Iso.mat, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun d hd =>
      (pull_iff ..).mp ((h.covOut a i hi).corr (MI.mem_cap.mp hd)) x

variable [Logic.Theory]

theorem F1_solid : s.Solid (fun a => (take b g f a).F1) where
  symm a := ((h.symmOut a).bare.add (h.symmOut a).bill).eval
  reality a := ((h.pairOut a).bare.add ((h.pairOut a).bill h.mint.toSpecs)).eval h.mint.toSpecs
  period a i hi := (h.covOut a i hi).F1
  sharp := by
    classical
    unfold Sharp Function.uncurry
    have eq (a) := h.mint.single_F1 (h.fine a)
    unfold take
    simp only [eq, Finset.sum_apply]
    refine Lamp.Spectrum.sum fun d hd => ?_
    by_cases hk : b.Keep d
    · simp only [ite_eq_left hk]
      have k := h.mint.toRecordable.eff h.deck h.script (d:=d) ⟨MI.mem_cap.mp hd,hk⟩
      exact Lamp.Spectrum.matrix fun i j => k i j ()
    simp only [ite_eq_right hk]
    exact Lamp.Spectrum.zero

end Plays
end Site

namespace Cabin

variable {c : Cabin} (hc : c.Fit)

omit [Block] in
private theorem rate (y : Year) : hot y ≤ 0.997 * y.cheap 3 := by
  linarith only [hot_pos y, hot_cheap y 3]

variable {g : Mass} {f : c.Program}

include hc

private theorem roomy (b : Studio) {d} (h : b.Mint c.year 3 d) :
    width ≤ b.room := by
  rw [h.room]
  exact hc.allow.trans (by eprice [c.year.pos])

theorem Warm.plays (h : c.Warm g f) :
    c.Plays c.studio c.year c.drive g f :=
  ⟨hc.toGood, hc.lit.mint, roomy hc _ hc.lit.mint, hc.lit.weather,
    h.cool.toRegular, h.sharp, h.paired, h.period, h.bid⟩

theorem Fit.ground : c.Cool c.ground :=
  ⟨hc.regular, by rw [sub_self]; exact Price.zero, fun _ _ _ => rfl⟩

theorem Cool.near (h : c.Cool g) : Price (hot c.year) (g - c.nom) := by
  rw [← sub_add_sub_cancel _ c.ground]
  exact (h.close.mono (rate _)).add hc.near

theorem Cool.hot (h : c.Cool g) (a) :
    Price (hot c.year) (complex g a - complex c.nom a) := by
  have h' := price_complex.mpr (h.near hc)
  rw [complex_sub] at h'
  exact h'.apply a

theorem Cool.blank (h : c.Cool g) :
    c.Plays c.blank c.year ∅ g 0 where
  good := hc.toGood
  mint := hc.blank.mint
  room := roomy hc _ hc.blank.mint
  weather := hc.blank.weather
  regular := h.toRegular
  fields _ := Lamp.Spectrum.zero
  paired _ _ _ := map_zero _
  repeats _ _ _ _ _ := rfl
  bid a := {g := by rw [hc.blank.venue]; exact h.hot hc a
            f := fun _ => Price.zero}

theorem Cool.warm (h : c.Cool g) : c.Warm g 0 where
  cool := h
  paired _ _ _ := map_zero _
  sharp _ := Lamp.Spectrum.zero
  period _ _ _ _ _ := rfl
  clean _ := {
    off := fun _ _ => rfl
    pale := fun _ _ _ _ _ => difZ_const .. }
  bid a := {
    g := by rw [hc.lit.venue]; exact h.hot hc a
    f := fun _ => Price.zero }

end Cabin

/-! ## Sleeve geometry -/

section
omit [Forecast]

namespace Globe

theorem eps_pos : 0 < εVal := by eprice []

theorem radius_eq : radius = εVal + (width - rVal) := by unfold radius rVal; ring

variable {g : Globe} (h : g.Ready)
include h

namespace Ready

theorem region_wide {Z} (hz : Z ∈ g.space.region) :
    disc (width - rVal) Z ⊆ g.space.region := by
  intro y hy
  rw [h.disk] at hz ⊢
  show εZ • y ∈ kThick radius g.cup.inside
  rw [← kThick_idem]
  refine ⟨εZ • Z,hz,?_⟩
  show High radius (εZ • y - εZ • Z)
  rw [radius_eq, ← smul_sub]
  exact (price_mon_iff.mpr le_rfl).smul_high hy

theorem small : g.lamp.Ready g.space.region width :=
  { h.lamp with mer := fun hz => h.lamp.mer (h.inside hz), wide := h.region_wide }

theorem wide [AxK.Theory] [ArcTheory] [ElemTheory] : Wide g.sleeve :=
  fun _ => Ward.wall_wide h.small

theorem dom {p} (hp : g.space.ring p ∈ g.space.region) : p ∈ Atlas.domain :=
  h.fits.dom (fun _ => h.small.mer) hp

theorem tube [Atlas.Geometry] : g.sleeve ⊆ Ell.Mer.tube := by
  intro x hx
  obtain ⟨p,hp,rfl⟩ := h.fits.wall_surj hx
  exact Ward.cart_maps _ (h.dom hp)

variable [Soft.CupTheory]

theorem price_region {Z} (hz : Price 0 Z) : Z ∈ g.space.region := by
  rw [h.disk]
  refine subset_kThick (h.cup.facts.inside_of_high ?_)
  have k := (show Price εVal εZ from price_mon_iff.mpr le_rfl).smul hz
  rw [add_zero] at k
  exact ⟨_,eps_pos,k⟩

theorem center : Shadows g.lamp.center 0 := by
  simpa only [Lamp.mer, smul_zero, add_zero] using h.small.mer (h.price_region Price.zero)

end Ready
end Globe

end

namespace Cabin

variable [RawTheory] [Logic.Theory]
variable {c : Cabin} {g : Mass} {f : c.Program} (hc : c.Fit)

omit [RawTheory] [Logic.Theory] in
theorem terminal (c : Cabin) : 56.5 * c.p ≤ 60 * c.p := by
  linarith only [hot_pos c.year, hot_cheap c.year 3, cheap_p c.year 3]

include hc

theorem Warm.price_iff (h : c.Warm g f) {U} {q : ℝ} (hq : q ≤ 60 * c.p) (a) :
    Raw.PriceOn U q (c.take g f a).F ↔ Raw.PriceOn U q (c.take g f a).F1 := by
  have d := (hc.lit.mint.price_drop hc.lit.mint.fancy ((h.plays hc).fine a) (h.bid a)).mono hq
  constructor
  · intro he x hx
    simpa only [Pi.sub_apply, sub_sub_cancel] using (he x hx).sub (d.apply x)
  · intro he x hx
    simpa only [Pi.sub_apply, sub_add_cancel] using (d.apply x).add (he x hx)

theorem Solution.price1 (h : c.Solution g f) (a) :
    Raw.PriceOn (c.room 0) (56.5 * c.p) (c.take g f a).F1 :=
  (h.price_iff hc c.terminal a).mp (h.price a)

end Cabin

end

/-! ## Divergence estimates -/

section
open EE.Spot
variable [Zoom] [Cal.ZoomTheory] [RawTheory]
variable {w p q : ℝ} {g g' F : MF} {x : K4}

theorem gamma_bound (h : Raw.Patch w g x) :
    Price (-w - 10000*w) (christ g x) := by
  have c : Raw.Patch w (fun _ => g x) x :=
    ⟨h.nonneg, .const _, fun _ _ => h.price x mem_disc_self,
      fun _ _ => h.symm x mem_disc_self, h.pos, h.low⟩
  have b := Raw.gamma_sub h c (h.price.sub c.price)
  unfold Raw.gamma at b
  have z : christ (fun _ => g x) x = 0 := by rw [christ, dm_const, (EE.christ_linear _).map_zero]
  rwa [z, sub_zero] at b

omit [Cal.ZoomTheory] in
theorem div_move (h : Raw.Patch w g x) (h' : Raw.Patch w g' x)
    (d : Raw.PriceOn (disc w x) p (g - g')) (e : Price q (F x)) :
    Price (p - 10000*w + q) (Raw.div g F x - Raw.div g' F x) := by
  intro i
  simp only [Raw.div, divDen, EE.divDen, Pi.sub_apply, add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib, ← sub_mul]
  exact Price.sum fun a _ => Price.sum fun b _ =>
    ((Raw.gamma_sub h h' d) i a b).mul (e.entry a b)

theorem div_bound [ArcTheory] (h : Raw.Patch w g x)
    (k : Hol F (disc w x)) (e : Raw.PriceOn (disc w x) p F) :
    Price (p - 10001*w) (Raw.div g F x) := by
  intro i
  refine Price.add (Price.sum fun a _ => ?_) (Price.sum fun a _ => Price.sum fun b _ =>
    (((gamma_bound h) i a b).mul ((e x mem_disc_self).entry a b)).mono (by linarith only))
  have care : Cal.niceM F x := Cal.niceM_zoom.mpr ⟨_, k⟩
  rw [show dm F x a a i = _ from (care.difZ_D a a i).symm]
  have one : Price 0 (Pi.single a 1 : K4) := by
    intro j
    simp only [Pi.single_apply]
    split
    · exact Price.one
    · exact Price.zero
  exact ((k.price_difZ_disc e mem_disc_self one).entry a i).mono (by linarith only [h.nonneg])

theorem div_error [ArcTheory] {F' : MF} (h : Raw.Patch w g x)
    (k : Hol F (disc w x)) (k' : Hol F' (disc w x))
    (e : Raw.PriceOn (disc w x) p (F - F')) :
    Price (p - 10001*w) (Raw.div g F x - Raw.div g F' x) := by
  unfold Raw.div
  rw [← (divDen_linear _).sub (Cal.niceM_zoom.mpr ⟨_, k⟩) (Cal.niceM_zoom.mpr ⟨_, k'⟩)]
  exact div_bound h (k.sub k') e

end

end Patch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T
