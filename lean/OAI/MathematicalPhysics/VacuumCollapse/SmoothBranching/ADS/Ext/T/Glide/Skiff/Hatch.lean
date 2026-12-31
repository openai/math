module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Skiff.Skiff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Wing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Slope.Slope

/-!
# Successive accuracy over a standard baseline

In a zoom, we build functions starting from a standard smooth
model and going through some stages. Each step has a high price
on the difference. Later stages can involve narrower widths,
compensated by better prices. We may want:

* to know through some number of derivatives that the results
  still agree up to shadow with the standard model;
* price estimates on individual steps;
* to do this for derived quantities, e.g. a Wronskian.

The calculus of `Shine` addresses this. A `Dial` t specifies the
number of steps, widths, and prices. Then
`Shine t d U f f₀` says that functions `f i` on U, starting
from the model `f₀`, have corresponding `Adapted` regularity
and accuracy including a budget for d derivatives. In particular,
values on U are limited and agree up to ordinary shadow with
`f₀`. We can add and multiply at the same budget. By Schwarz
estimates we can differentiate, spending one unit.

# Roll calculations over a standard model

Use `Shine` with a standard model (from `Skiff.baseline`). The
main use is `Ghost`, a condition on a `Roll K`.

* The roll still agrees up to ordinary shadow with the Newton
  baseline, through four derivatives. This is enough to see many
  of the required inequalities, with room.
* `ghost_ideal` to start. `Ghost.extend` to step: high-price
  changes in roll fields relative to the new width are fine, and
  there's also control on how much some particular quantities
  (a pitch Wronskian `signal` and the `bend`) change.
* Use `Ghost` to get a `Ray` e.g. for the orbit function itself
  (as a function of pitch and angle). Then `Ray.last`
  for derivatives, and access width, shadowing, and smoothness.
* `center_normal` to read the normal derivative at the baseline.

Also here a `Badge`, allowing other orders and parameters
(knobs). And a calculation for the pitch Wronskian.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Skiff

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open ZoomCalc Ultra ZoomCalc.Cart Sailor
open scoped ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise Swift

open Set Filter Topology

/-- Widths and prices for a finite string of approximations. Index
`0` is the baseline and `n` the last function. -/
structure Dial where
  n : ℕ
  w : ℕ → ℝ
  /-- Price for a step from i to i+1, *after* differentiating. -/
  p : ℕ → ℝ
  nonneg : 0 ≤ w 0
  increase : Monotone w
  positive (i) : 0 < p i

namespace Dial

variable (t : Dial)

/-- Price for the step when d further derivatives are allowed. -/
def cost (d i : ℕ) : ℝ := t.p i + d * t.w (i+1)

theorem width (i) : 0 ≤ t.w i :=
  t.nonneg.trans (t.increase (Nat.zero_le i))

theorem cost_mono {d e : ℕ} (h : d ≤ e) (i) : t.cost d i ≤ t.cost e i :=
  add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (t.width _)) _

theorem cost_pos (d i) : 0 < t.cost d i :=
  add_pos_of_pos_of_nonneg (t.positive i) (mul_nonneg (Nat.cast_nonneg _) (t.width _))

end Dial

/-! ## Exact model on inputs with ordinary shadow -/

variable [Zoom]

/-- `f` reads exactly from a smooth standard function. We impose this
only where the argument has a shadow. Here and in `Shine` both
spaces are Cartesian with representations, the setting in which we
develop these tools throughout. -/
structure Glint {A R : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [NormedAddCommGroup R] [NormedSpace ℝ R] [RepsCart A R]
    {B S : Type}
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Reps B S] [NormedAddCommGroup S] [NormedSpace ℝ S] [RepsCart B S]
    (U : Set A) (f : A → B) (f₀ : R → S) : Prop where
  smooth {x x₀} : x ∈ U → Shadows x x₀ → ContDiffAt ℝ ∞ f₀ x₀
  read {x} : x ∈ U → Limited x → ∀ {y : Hy R}, Reads x y → Reads (f x) (f₀ y)

variable {A R : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [NormedAddCommGroup R] [NormedSpace ℝ R] [RepsCart A R]
variable {B S : Type}
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Reps B S] [NormedAddCommGroup S] [NormedSpace ℝ S] [RepsCart B S]
variable {C T : Type}
    [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
    [Reps C T] [NormedAddCommGroup T] [NormedSpace ℝ T] [RepsCart C T]
variable {U : Set A} {f : A → B} {f₀ : R → S}
variable {ι : Type} [Fintype ι]

namespace Glint

theorem shadow (h : Glint U f f₀) {x x₀} (hx : x ∈ U) (s : Shadows x x₀) :
    Shadows (f x) (f₀ x₀) := by
  have : ShadowReps B S := RepsCart.shadowReps
  exact (h.read hx s.limited (.rep _)).shadows
    ((h.smooth hx s).continuousAt.tendsto.comp s.rep_tendsto)

theorem limited (h : Glint U f f₀) {x} (hx : x ∈ U) (s : Limited x) :
    Limited (f x) :=
  let ⟨_, s⟩ := s
  (h.shadow hx s).limited

theorem mono {V} (h : Glint U f f₀) (hv : V ⊆ U) : Glint V f f₀ where
  smooth hx := h.smooth (hv hx)
  read hx := h.read (hv hx)

theorem congr {g : A → B} (h : Glint U f f₀) (e : EqOn f g U) :
    Glint U g f₀ where
  smooth := h.smooth
  read hx := e hx ▸ h.read hx

theorem congr₀ {g₀ : R → S} (h : Glint U f f₀)
    (e : ∀ x ∈ U, ∀ x₀, Shadows x x₀ → f₀ =ᶠ[𝓝 x₀] g₀) :
    Glint U f g₀ where
  smooth hx s := (h.smooth hx s).congr_of_eventuallyEq (e _ hx _ s).symm
  read hx sx y hy := by
    obtain ⟨_, s⟩ := sx
    exact (h.read hx s.limited hy).congr ((s hy).eventually (e _ hx _ s))

theorem comp {V : Set B} {g : B → C} {g₀ : S → T}
    (k : Glint V g g₀) (h : Glint U f f₀) (hu : MapsTo f U V) :
    Glint U (fun x => g (f x)) (fun y => g₀ (f₀ y)) where
  smooth hx s := (k.smooth (hu hx) (h.shadow hx s)).comp _ (h.smooth hx s)
  read hx sx _ hy := k.read (hu hx) (h.limited hx sx) (h.read hx sx hy)

theorem id : Glint U (fun x => x) (fun y => y) where
  smooth _ _ := contDiffAt_id
  read _ _ _ hy := hy

theorem const {b : B} {b₀ : S} (h : Reads b b₀) :
    Glint U (fun _ => b) (fun _ => b₀) where
  smooth _ _ := contDiffAt_const
  read _ _ _ _ := h

theorem pair {g : A → C} {g₀ : R → T} (h : Glint U f f₀) (k : Glint U g g₀) :
    Glint U (fun x => (f x, g x)) (fun y => (f₀ y, g₀ y)) where
  smooth hx s := (h.smooth hx s).prodMk (k.smooth hx s)
  read hx sx _ hy := (h.read hx sx hy).pair (k.read hx sx hy)

theorem fst {g : A → B × C} {g₀ : R → S × T} (h : Glint U g g₀) :
    Glint U (fun x => (g x).1) (fun y => (g₀ y).1) where
  smooth hx s := (h.smooth hx s).fst
  read hx sx _ hy := (h.read hx sx hy).fst

theorem snd {g : A → B × C} {g₀ : R → S × T} (h : Glint U g g₀) :
    Glint U (fun x => (g x).2) (fun y => (g₀ y).2) where
  smooth hx s := (h.smooth hx s).snd
  read hx sx _ hy := (h.read hx sx hy).snd

theorem pi {f : A → ι → B} {f₀ : R → ι → S}
    (h : ∀ i, Glint U (fun x => f x i) (fun y => f₀ y i)) :
    Glint U f f₀ where
  smooth hx s := contDiffAt_pi.mpr fun i => (h i).smooth hx s
  read hx sx _ hy := fun i => (h i).read hx sx hy

theorem app {f : A → ι → B} {f₀ : R → ι → S} (h : Glint U f f₀) (i : ι) :
    Glint U (fun x => f x i) (fun y => f₀ y i) where
  smooth hx s := contDiffAt_pi.mp (h.smooth hx s) i
  read hx sx _ hy := h.read hx sx hy i

theorem add [RepsGroup B S] {g : A → B} {g₀ : R → S} (h : Glint U f f₀) (k : Glint U g g₀) :
    Glint U (fun x => f x + g x) (fun y => f₀ y + g₀ y) where
  smooth hx s := (h.smooth hx s).add (k.smooth hx s)
  read hx sx _ hy := (h.read hx sx hy).add (k.read hx sx hy)

theorem sub [RepsGroup B S] {g : A → B} {g₀ : R → S} (h : Glint U f f₀) (k : Glint U g g₀) :
    Glint U (fun x => f x - g x) (fun y => f₀ y - g₀ y) where
  smooth hx s := (h.smooth hx s).sub (k.smooth hx s)
  read hx sx _ hy := (h.read hx sx hy).sub (k.read hx sx hy)

theorem mul {f g : A → K} {f₀ g₀ : R → ℝ} (h : Glint U f f₀) (k : Glint U g g₀) :
    Glint U (fun x => f x * g x) (fun y => f₀ y * g₀ y) where
  smooth hx s := (h.smooth hx s).mul (k.smooth hx s)
  read hx sx _ hy := (h.read hx sx hy).mul (k.read hx sx hy)

/-! Properties via transfer -/

variable [TransferTheory]

theorem lift (h : ∀ x ∈ U, ∀ x₀, Shadows x x₀ → ContDiffAt ℝ ∞ f₀ x₀) :
    Glint U (shadowZ A B f₀) f₀ where
  smooth hx s := h _ hx _ s
  read hx sx _ hy :=
    let ⟨_, s⟩ := sx
    s.reads_shadowZ (h _ hx _ s) hy

theorem eq_shadowZ (h : Glint U f f₀) {x} (hx : x ∈ U) (sx : Limited x) :
    f x = shadowZ A B f₀ x :=
  (h.read hx sx (.rep x)).eq
    ((lift (B := B) (fun _ hy _ => h.smooth hy)).read hx sx (.rep x))
    (Filter.Eventually.of_forall fun _ => rfl)

/-- Glint carries discs of nonnegative width into discs of the same
width. Even on a narrow domain, since we can extend to larger discs
using the standard model. -/
theorem disc [ArcTheory] {w : ℝ} (h : Glint U f f₀) (hw : 0 ≤ w)
    {x y} (hx : x ∈ U) (sx : Limited x) (hy : y ∈ U) (hd : y ∈ disc w x) :
    f y ∈ disc w (f x) := by
  obtain ⟨x₀, sx⟩ := sx
  have hy₀ := disc_anti hw hd
  rw [h.eq_shadowZ hx sx.limited, h.eq_shadowZ hy (sx.on_disc hy₀).limited]
  have sm := h.smooth hx sx
  have e := (sx.hol_shadowZ_disc (B := B) sm).high_sub_disc
    (fun _ hz => (sx.on_disc hz).price_shadowZ sm) hy₀ mem_disc_self
    (show High w (y-x) from hd)
  rw [zero_add, sub_zero] at e
  exact e

theorem cut {w : ℝ} (h : Glint U f f₀) (hw : 0 ≤ w)
    (b : Bank w U) (l : ∀ x ∈ U, Limited x) : Cut w U f f₀ := by
  have model : ModelsOn f f₀ U := fun _ hx _ => h.read hx (l _ hx)
  let s := {x₀ | ContDiffAt ℝ ∞ f₀ x₀}
  have tame : TameZ f₀ U := by
    refine (rateZ_standard (A := A) (s := s) (f := f₀) (fun _ hx => hx)).tame.mono ?_
    intro x hx
    obtain ⟨_, s⟩ := l x hx
    exact ⟨_, h.smooth hx s, s⟩
  refine ⟨fun _ hx => model.drawsAt tame (b.wide.near hx), fun x hx => ?_⟩
  obtain ⟨_, sx⟩ := l x hx
  refine ((sx.hol_shadowZ_disc (h.smooth hx sx)).mono (disc_anti hw)).congr ?_
  intro y hy
  exact (h.eq_shadowZ (b _ hx hy) (l _ (b _ hx hy))).symm

end Glint

/-! ## Strings of approximations -/

/-- A domain of width `w` consisting of points with
ordinary shadows. -/
structure Berth {X Y : Type}
    [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
    [Reps X Y] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [RepsCart X Y]
    (w : ℝ) (U : Set X) : Prop where
  bank : Bank w U
  limited : ∀ x ∈ U, Limited x

theorem Berth.prod {w} {V : Set B} (h : Berth w U) (k : Berth w V) :
    Berth w (U ×ˢ V) where
  bank := h.bank.prod k.bank
  limited _ hx :=
    let ⟨_, s⟩ := h.limited _ hx.1
    let ⟨_, s'⟩ := k.limited _ hx.2
    (s.pair s').limited

/-- Staged approximation, with a budget of `d` further derivatives. -/
structure Shine (t : Dial) (d : ℕ) (U : Set A) (f : ℕ → A → B) (f₀ : R → S) : Prop where
  berth : Berth (t.w 0) U
  start : Glint U (f 0) f₀
  ad (i : ℕ) (hi : i ≤ t.n) : Adapted (t.w i) U (f i)
  link (i : ℕ) (hi : i < t.n) (x) (hx : x ∈ U) :
    Price (t.cost d i) (f (i+1) x - f i x)

variable {t : Dial} {d : ℕ}

theorem Berth.step (h : Berth (t.w 0) U) (i) : Bank (t.w i) U :=
  h.bank.mono (t.increase (Nat.zero_le i))

theorem Glint.shine [TransferTheory] (h : Glint U f f₀)
    (b : Berth (t.w 0) U) : Shine t d U (fun _ => f) f₀ where
  berth := b
  start := h
  ad i _ := (h.cut (t.width _) (b.step i) b.limited).adapted
  link _ _ _ _ := by rw [sub_self]; exact .zero

namespace Shine

variable {f : ℕ → A → B}

theorem lower {e} (h : Shine t d U f f₀) (he : e ≤ d) :
    Shine t e U f f₀ :=
  ⟨h.berth, h.start, h.ad, fun i hi x hx =>
    (h.link i hi x hx).mono (t.cost_mono he i)⟩

theorem shadow (h : Shine t d U f f₀) (i : ℕ) (hi : i ≤ t.n)
    {x x₀} (hx : x ∈ U) (s : Shadows x x₀) : Shadows (f i x) (f₀ x₀) := by
  induction i with
  | zero => exact h.start.shadow hx s
  | succ i ih =>
    have hi' : i < t.n := hi
    exact (ih hi'.le).on_disc ((h.link i hi' x hx).high (t.cost_pos _ _))

theorem limited (h : Shine t d U f f₀) (i) (hi : i ≤ t.n)
    {x} (hx : x ∈ U) : Limited (f i x) :=
  let ⟨_, s⟩ := h.berth.limited x hx
  (h.shadow i hi hx s).limited

theorem price (h : Shine t d U f f₀) (i) (hi : i ≤ t.n)
    {x} (hx : x ∈ U) : Price 0 (f i x) :=
  haveI : ShadowPrice B S := RepsCart.shadowPrice
  (h.limited i hi hx).price

theorem congr {g} (h : Shine t d U f f₀) (e : ∀ i, i ≤ t.n → EqOn (f i) (g i) U) :
    Shine t d U g f₀ where
  berth := h.berth
  start := h.start.congr (e 0 (Nat.zero_le _))
  ad i hi :=
    (h.ad i hi).congr fun _ hx => (e i hi).mono (h.berth.step i _ hx)
  link i hi x hx := by
    rw [← e _ hi hx, ← e _ hi.le hx]
    exact h.link i hi x hx

theorem congr₀ {g₀ : R → S} (h : Shine t d U f f₀)
    (e : ∀ x ∈ U, ∀ x₀, Shadows x x₀ → f₀ =ᶠ[𝓝 x₀] g₀) :
    Shine t d U f g₀ :=
  ⟨h.berth, h.start.congr₀ e, h.ad, h.link⟩

theorem add [RepsGroup B S] {g g₀}
    (h : Shine t d U f f₀) (k : Shine t d U g g₀) :
    Shine t d U (fun i x => f i x + g i x) (fun y => f₀ y + g₀ y) where
  berth := h.berth
  start := h.start.add k.start
  ad i hi := (h.ad i hi).add (k.ad i hi)
  link i hi x hx := by
    rw [add_sub_add_comm]
    exact (h.link i hi x hx).add (k.link i hi x hx)

theorem sub [RepsGroup B S] {g g₀}
    (h : Shine t d U f f₀) (k : Shine t d U g g₀) :
    Shine t d U (fun i x => f i x - g i x) (fun y => f₀ y - g₀ y) where
  berth := h.berth
  start := h.start.sub k.start
  ad i hi := (h.ad i hi).sub (k.ad i hi)
  link i hi x hx := by
    rw [sub_sub_sub_comm]
    exact (h.link i hi x hx).sub (k.link i hi x hx)

theorem mul {f g : ℕ → A → K} {f₀ g₀ : R → ℝ}
    (h : Shine t d U f f₀) (k : Shine t d U g g₀) :
    Shine t d U (fun i x => f i x * g i x) (fun y => f₀ y * g₀ y) where
  berth := h.berth
  start := h.start.mul k.start
  ad i hi := (h.ad i hi).mul (k.ad i hi)
  link i hi x hx := by
    rw [show f (i+1) x * g (i+1) x - f i x * g i x =
      (f (i+1) x - f i x) * g (i+1) x + f i x * (g (i+1) x - g i x) by ring]
    have p := (h.link i hi x hx).mul (k.price _ hi hx)
    have q := (h.price i hi.le hx).mul (k.link i hi x hx)
    rw [add_zero] at p
    rw [zero_add] at q
    exact p.add q

theorem pi [Nonempty ι] {f : ℕ → A → ι → B} {f₀ : R → ι → S}
    (h : ∀ j, Shine t d U (fun i x => f i x j) (fun y => f₀ y j)) :
    Shine t d U f f₀ where
  berth := (h (Classical.arbitrary ι)).berth
  start := .pi fun j => (h j).start
  ad i hi := .pi fun j => (h j).ad i hi
  link i hi x hx j := (h j).link i hi x hx

theorem app {f : ℕ → A → ι → B} {f₀ : R → ι → S} (h : Shine t d U f f₀) (j : ι) :
    Shine t d U (fun i x => f i x j) (fun y => f₀ y j) where
  berth := h.berth
  start := h.start.app j
  ad i hi := (h.ad i hi).apply j
  link i hi x hx := h.link i hi x hx j

theorem comp [TransferTheory] [ArcTheory]
    {V : Set C} {g g₀} (h : Shine t d U f f₀)
    (v : Berth (t.w 0) V) (k : Glint V g g₀) (m : MapsTo g V U) :
    Shine t d V (fun i x => f i (g x)) (fun y => f₀ (g₀ y)) where
  berth := v
  start := h.start.comp k m
  ad i hi := (h.ad i hi).comp_of_disc
    (k.cut (t.width i) (v.step i) v.limited).adapted m (fun x hx _ hd =>
      k.disc (t.width i) hx (v.limited x hx) (v.step i x hx hd) hd)
  link i hi _ hx := h.link i hi _ (m hx)

/-! ### Derivatives -/

variable [TransferTheory] [ArcTheory] [FilterTheory]

theorem dir {v : A} {v₀ : R}
    (h : Shine t (d+1) U f f₀) (hv : Reads v v₀) :
    Shine t d U (fun i x => difZ (f i) x v) (fun y => fderiv ℝ f₀ y v₀) where
  berth := h.berth
  start := {
    smooth := fun hx s =>
      ((h.start.smooth hx s).fderiv_right (by simp)).clm_apply contDiffAt_const
    read := fun hx _ _ hy =>
      ((h.start.cut t.nonneg h.berth.bank h.berth.limited).draw _ hx).reads_difZ hy hv
  }
  ad i hi := (h.ad i hi).difZ_along (.const v) h.berth.bank.wide
  link i hi x hx := by
    have hvp : Price 0 v := by
      have : ShadowReps A R := RepsCart.shadowReps
      have : ShadowPrice A R := RepsCart.shadowPrice
      exact (hv.shadows tendsto_const_nhds).price
    have f₁ := h.ad (i+1) hi
    have f₂ := (h.ad i hi.le).mono (t.increase (Nat.le_succ _))
    rw [← (((f₁.atZ hx).hasDifZ v).sub ((f₂.atZ hx).hasDifZ v)).difZ]
    have p := ((f₁.hol _ hx).sub (f₂.hol _ hx)).price_difZ_disc
      (fun _ hy => h.link i hi _ (h.berth.step _ _ hx hy)) mem_disc_self hvp
    rw [add_zero, show t.cost (d+1) i - t.w (i+1) = t.cost d i by
      unfold Dial.cost; push_cast; ring] at p
    exact p

theorem last {U : Set (A × K)} {g : ℕ → A × K → B} {g₀ : R × ℝ → S}
    (h : Shine t (d+1) U g g₀) :
    Shine t d U (fun i x => difZ (fun s => g i (x.1, s)) x.2 1)
      (fun y => deriv (fun s => g₀ (y.1, s)) y.2) := by
  have hz : Reads (0 : A) 0 := by
    rw [RepsCart.reads_iff]
    simp only [map_zero]
    exact fun _ => .zero
  refine ((h.dir (hz.pair (Reads.one : Reads (1 : K) 1))).congr ?_).congr₀ ?_
  · intro i hi x hx
    rcases x with ⟨x,s⟩
    symm
    apply HasDifZ.difZ
    have := ((h.ad i hi).atZ hx).hasDifZ (0,1)
    simpa only [HasDifZ, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero] using this
  · intro x hx y s
    have m : ContDiffAt ℝ 1 g₀ y := (h.start.smooth hx s).of_le (by simp)
    refine (m.eventually (by simp)).mono ?_
    intro z hz
    have r : HasDerivAt (fun s => (z.1, s)) (0,1) z.2 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
    exact ((hz.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z.2 r).deriv.symm

theorem lasts {U : Set (A × K)} {g : ℕ → A × K → B} {g₀ : R × ℝ → S}
    (m : ℕ) (h : Shine t (d+m) U g g₀) :
    Shine t d U (fun i x => iterZ m (fun s => g i (x.1, s)) x.2 (fun _ => 1))
      (fun y => iteratedDeriv m (fun s => g₀ (y.1, s)) y.2) := by
  induction m generalizing d with
  | zero =>
    simp only [iterZ_zero, iteratedDeriv_zero]
    exact h
  | succ m ih =>
    rw [show d + m.succ = d+1 + m by omega] at h
    simp only [iterZ_succ, iteratedDeriv_succ]
    exact (ih h).last

/-- Read along a curve parameterized by one variable, then
evaluate at a point. -/
theorem slide {V : Set C} (m : ℕ) (h : Shine t (d+m) U f f₀)
    (v : Berth (t.w 0) V)
    {a : C × K → A} {a₀ : T × ℝ → R} (ha : Glint univ a a₀)
    {s : C → K} {s₀ : T → ℝ} (hs : Glint V s s₀)
    (hm : MapsTo (fun x => a (x, s x)) V U) :
    Shine t d V (fun i x => iterZ m (fun q => f i (a (x,q))) (s x) (fun _ => 1))
      (fun y => iteratedDeriv m (fun q => f₀ (a₀ (y,q))) (s₀ y)) := by
  let D : Set (C × K) := {p | Limited p ∧ a p ∈ U}
  have b : Berth (t.w 0) D := by
    refine ⟨?_, fun _ hp => hp.1⟩
    intro p hp q hd
    refine ⟨?_, h.berth.bank _ hp.2 (ha.disc t.nonneg trivial hp.1 trivial hd)⟩
    obtain ⟨_, sh⟩ := hp.1
    exact (sh.on_disc (disc_anti t.nonneg hd)).limited
  have big := h.comp b (ha.mono (subset_univ _)) (fun _ hp => hp.2)
  apply (big.lasts m).comp v (.pair .id hs)
  intro x hx
  obtain ⟨_, sx⟩ := v.limited x hx
  exact ⟨(sx.pair (hs.shadow hx sx)).limited, hm hx⟩

theorem slide_one {V : Set C} (h : Shine t (d+1) U f f₀)
    (v : Berth (t.w 0) V)
    {a : C × K → A} {a₀ : T × ℝ → R} (ha : Glint univ a a₀)
    {s : C → K} {s₀ : T → ℝ} (hs : Glint V s s₀)
    (hm : MapsTo (fun x => a (x, s x)) V U) :
    Shine t d V (fun i x => difZ (fun q => f i (a (x,q))) (s x) 1)
      (fun y => deriv (fun q => f₀ (a₀ (y,q))) (s₀ y)) := by
  simpa only [iterZ_succ, iterZ_zero, iteratedDeriv_one] using
    h.slide 1 v ha hs hm

end Shine

/-! ## Growing the string -/

section
omit [Zoom]

namespace Dial

/-- Baseline alone. -/
def origin (w : ℝ) (hw : 0 ≤ w) : Dial :=
  ⟨0, fun _ => w, fun _ => 1, hw, monotone_const, fun _ => zero_lt_one⟩

def extend (t : Dial) {w p : ℝ} (hw : t.w t.n ≤ w) (hp : 0 < p) : Dial where
  n := t.n + 1
  w i := if i ≤ t.n then t.w i else w
  p i := if i < t.n then t.p i else p
  nonneg := by rw [ite_eq_left (Nat.zero_le _)]; exact t.nonneg
  positive i := by split; exact t.positive i; exact hp
  increase := by
    intro i j hij
    dsimp only
    by_cases hj : j ≤ t.n
    · rw [ite_eq_left hj, ite_eq_left (hij.trans hj)]
      exact t.increase hij
    · rw [ite_eq_right hj]
      split
      · exact (t.increase ‹_›).trans hw
      · exact le_rfl

variable {w p : ℝ} (hw : t.w t.n ≤ w) (hp : 0 < p)

theorem extend_w {i} (hi : i ≤ t.n) : (t.extend hw hp).w i = t.w i :=
  ite_eq_left hi

theorem last_w : (t.extend hw hp).w (t.n+1) = w :=
  ite_eq_right (Nat.not_succ_le_self _)

theorem extend_cost {i} (hi : i < t.n) :
    (t.extend hw hp).cost d i = t.cost d i := by
  have e : (t.extend hw hp).p i = t.p i := ite_eq_left hi
  unfold cost
  rw [e, extend_w hw hp hi]

theorem last_cost :
    (t.extend hw hp).cost d t.n = p + d*w := by
  have e : (t.extend hw hp).p t.n = p := ite_eq_right (lt_irrefl _)
  unfold cost
  rw [e, last_w]

end Dial
end

theorem Shine.extend {w p : ℝ} {f g : ℕ → A → B} (h : Shine t d U f f₀)
    (hw : t.w t.n ≤ w) (hp : 0 < p)
    (e : ∀ i, i ≤ t.n → g i = f i)
    (ad : Adapted w U (g (t.n+1)))
    (link : ∀ x ∈ U, Price (p + d*w) (g (t.n+1) x - f t.n x)) :
    Shine (t.extend hw hp) d U g f₀ where
  berth := by rw [Dial.extend_w _ _ (Nat.zero_le _)]; exact h.berth
  start := by rw [e _ (Nat.zero_le _)]; exact h.start
  ad i hi := by
    change i ≤ t.n + 1 at hi
    rcases hi.eq_or_lt with rfl | hi
    · rw [Dial.last_w]
      exact ad
    · have hi' : i ≤ t.n := Nat.le_of_lt_succ hi
      rw [Dial.extend_w _ _ hi', e _ hi']
      exact h.ad _ hi'
  link i hi x hx := by
    rcases (show i ≤ t.n from Nat.le_of_lt_succ hi).eq_or_lt with rfl | hi
    · rw [Dial.last_cost, e _ le_rfl]
      exact link x hx
    · rw [Dial.extend_cost _ _ hi, e _ hi.le, e _ hi]
      exact h.link i hi x hx

end

open ZoomCalc Ultra ZoomCalc.Cart Sailor
open scoped ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise Swift

open Set Filter Topology

abbrev Knob [Zoom] := KV 2
abbrev KnobR := V 2

variable [Zoom]

/-! ## The deck for comparisons -/

variable {c : Cruiser} {h : Harbor}

theorem Tight.limited {x} (s : Tight c x) : Limited x :=
  let ⟨_,_,p⟩ := s
  .of_bound p

theorem tight_iff {x y} (s : Shadows x y) :
    Tight c x ↔ |y| < c.r := by
  constructor
  · rintro ⟨_,hr,hx⟩
    exact (s.abs.le (.real _) hx).trans_lt hr
  · intro hy
    obtain ⟨r,hyr,hr⟩ := exists_between hy
    exact ⟨r,hr,(s.abs.lt (.real _) hyr).le⟩

def panel (c : Cruiser) (h : Harbor) : Set (KV 3) :=
  {x | x ∈ deck c h ∧ Limited x}

def pitches (c : Cruiser) (h : Harbor) : Set K :=
  {p | OnDeck c h p 0}

variable {w : ℝ}

theorem panel_berth (hw : 0 ≤ w) : Berth w (panel c h) where
  bank _ hx _ hd :=
    let ⟨_, s⟩ := hx.2
    let d := disc_anti hw hd
    ⟨deck_bank _ hx.1 d, (s.on_disc d).limited⟩
  limited _ hx := hx.2

theorem OnDeck.pitch {p n} (d : OnDeck c h p n) : p ∈ pitches c h :=
  d.zero

theorem pitch_limited {p} (hp : p ∈ pitches c h) : Limited p := by
  simpa only [sub_add_cancel] using hp.1.limited.add (.real h.p)

theorem pitch_berth (hw : 0 ≤ w) : Berth w (pitches c h) where
  bank p hp q hd := by
    refine ⟨hp.1.on_disc ?_, hp.2⟩
    rw [sub_sub_sub_cancel_right]
    exact disc_anti hw hd
  limited _ := pitch_limited

theorem OnDeck.panel {p n s} (d : OnDeck c h p n) (hs : Limited s) :
    vec3 p n s ∈ panel c h :=
  ⟨d, limited_pi_iff.mpr (by
    intro i
    fin_cases i
    exact pitch_limited d.pitch
    exact d.2.limited
    exact hs)⟩

theorem panel_limited {x} (hx : x ∈ panel c h) (i) : Limited (x i) :=
  limited_pi_iff.mp hx.2 i

theorem shadow_vec3 {p n s : K} {p₀ n₀ s₀}
    (hp : Shadows p p₀) (hn : Shadows n n₀) (hs : Shadows s s₀) :
    Shadows (vec3 p n s) (vec3 p₀ n₀ s₀) := .pi (by
  intro i
  fin_cases i
  exact hp
  exact hn
  exact hs)

def window (c : Cruiser) (h : Harbor) : Set (V 3) :=
  {y | |y 0 - h.p| < c.r ∧ |y 1| < c.r}

theorem deck_iff {x y} (s : Shadows x y) :
    x ∈ deck c h ↔ y ∈ window c h :=
  and_congr (tight_iff ((s.apply 0).sub (.real _))) (tight_iff (s.apply 1))

theorem window_reads {y} (hy : y ∈ window c h) :
    ∃ x ∈ panel c h, Reads x y := by
  let x : KV 3 := fun i => K.real (y i)
  have hc : Reads x y := fun _ => .real _
  have s := hc.shadow_const
  exact ⟨x, ⟨(deck_iff s).mpr hy,s.limited⟩, hc⟩

section
variable [GenericTheory] [TransferTheory]

theorem baseline_glint (s : Sound c h) (f) :
    Glint (yacht c h) (log c h.model f) (c.log h.model f) where
  read hx _ _ hy := (baseline_cut s f).models hx hy
  smooth {x y} hx sh := by
    rcases y with ⟨a,z⟩
    have : a = 0 := sh.fst.uniq (Shadows.zero.on_disc hx.1)
    subst a
    obtain ⟨p,hp,r⟩ := window_reads ((deck_iff sh.snd).mp hx.2)
    have hy : (0,p) ∈ yacht c h := ⟨mem_disc_self,hp.1⟩
    rw [contDiffAt_infty]
    intro n
    obtain ⟨_,k⟩ := Filter.Eventually.exists ((baseline_cut s f).tame hy (.pair .zero r) n).1
    exact k

end

/-! ## Comparing roll fields -/

theorem Glint.vec {A R : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [NormedAddCommGroup R] [NormedSpace ℝ R] [RepsCart A R]
    {U : Set A} {x y z : A → K} {x₀ y₀ z₀ : R → ℝ}
    (hx : Glint U x x₀) (hy : Glint U y y₀) (hz : Glint U z z₀) :
    Glint U (fun a => vec3 (x a) (y a) (z a)) (fun b => vec3 (x₀ b) (y₀ b) (z₀ b)) := by
  apply Glint.pi
  intro i
  fin_cases i
  exact hx
  exact hy
  exact hz

/-- Range of knobs. -/
def knobs (t : Dial) : Set Knob := disc (t.w 0) 0

variable {t : Dial} {d : ℕ}

theorem knob_shadow {θ} (hx : θ ∈ knobs t) : Shadows θ (0 : KnobR) :=
  Shadows.zero.on_disc (disc_anti t.nonneg hx)

theorem knob_berth : Berth (t.w 0) (knobs t) where
  bank _ hx := disc_subset hx
  limited _ hx := (knob_shadow hx).limited

/-- Roll over knobs being compared with a standard roll. -/
def Badge (c : Cruiser) (h : Harbor) (t : Dial) (d : ℕ)
    (r : ℕ → Knob → Roll K) (r₀ : KnobR → Roll ℝ) : Prop :=
  ∀ f, Shine t d (knobs t ×ˢ panel c h)
    (fun i x => (r i x.1).val f x.2) (fun y => (r₀ y.1).val f y.2)

def star (c : Cruiser) (h : Harbor) (θ : KnobR) : Roll ℝ :=
  c.run (h.sheet θ)

namespace Badge

variable {r : ℕ → Knob → Roll K} {r₀ : KnobR → Roll ℝ}

theorem z (b : Badge c h t d r r₀) :
    Shine t d (knobs t ×ˢ panel c h)
      (fun i x => bot2 (fun j => (r i x.1).val (.pos j) x.2))
      (fun y => bot2 (fun j => (r₀ y.1).val (.pos j) y.2)) := by
  apply Shine.pi
  intro j
  fin_cases j
  exact b (.pos 2)
  exact b (.pos 3)

end Badge

/-! ## At zero normal coordinate -/

def zp (r : Roll ℝ) (p s : ℝ) := deriv (r.z · 0 s) p
def zs (r : Roll ℝ) (p s : ℝ) := deriv (r.z p 0) s
def detPairR (v w : V 2) := v 0 * w 1 - v 1 * w 0
def pose (r : Roll ℝ) (p s : ℝ) := detPairR (zp r p s) (zs r p s)
def bend (r : Roll ℝ) (p s : ℝ) := detPairR (deriv (zs r p) s) (zs r p s)

def spanK (c : Cruiser) (h : Harbor) (t : Dial) := knobs t ×ˢ pitches c h

def rim (c : Cruiser) (h : Harbor) (t : Dial) :=
  spanK c h t ×ˢ {s : K | Limited s}

theorem span_berth : Berth (t.w 0) (spanK c h t) :=
  knob_berth.prod (pitch_berth t.nonneg)

theorem rim_berth : Berth (t.w 0) (rim c h t) := by
  refine span_berth.prod ⟨fun _ hx _ hd => ?_, fun _ hx => hx⟩
  obtain ⟨_, s⟩ := hx
  exact (s.on_disc (disc_anti t.nonneg hd)).limited

theorem rim_rearrange : MapsTo
    (fun x => (x.1.1, vec3 x.1.2 0 x.2)) (rim c h t) (knobs t ×ˢ panel c h) :=
  fun _ hx => ⟨hx.1.1, OnDeck.panel hx.1.2 hx.2⟩

theorem glint_rearrange :
    Glint (rim c h t)
      (fun x => (x.1.1, vec3 x.1.2 0 x.2)) (fun y => (y.1.1, vec3 y.1.2 0 y.2)) :=
  .pair Glint.id.fst.fst (.vec Glint.id.fst.snd (.const .zero) Glint.id.snd)

namespace Badge

variable {r : ℕ → Knob → Roll K} {r₀ : KnobR → Roll ℝ}
  [TransferTheory] [ArcTheory]

theorem axis (b : Badge c h t d r r₀) :
    Shine t d (rim c h t)
      (fun i x => (r i x.1.1).z x.1.2 0 x.2)
      (fun y => (r₀ y.1.1).z y.1.2 0 y.2) :=
  b.z.comp rim_berth glint_rearrange rim_rearrange

/-- For pitch-only quantities (`Φ`, `mean`, `Ω`, ...). -/
theorem span (b : Badge c h t d r r₀) (f) :
    Shine t d (spanK c h t)
      (fun i x => (r i x.1).val f (vec3 x.2 0 0))
      (fun y => (r₀ y.1).val f (vec3 y.2 0 0)) :=
  (b f).comp span_berth
    (.pair Glint.id.fst (.vec Glint.id.snd (.const .zero) (.const .zero)))
    fun _ hx => ⟨hx.1, OnDeck.panel hx.2 .zero⟩

variable [FilterTheory]

theorem paxis (b : Badge c h t (d+1) r r₀) :
    Shine t d (rim c h t)
      (fun i x => (r i x.1.1).zp x.1.2 x.2)
      (fun y => zp (r₀ y.1.1) y.1.2 y.2) :=
  b.axis.slide_one rim_berth
    (.pair (.pair Glint.id.fst.fst.fst Glint.id.snd) Glint.id.fst.snd)
    Glint.id.fst.snd (fun _ hx => hx)

theorem saxis (b : Badge c h t (d+1) r r₀) :
    Shine t d (rim c h t)
      (fun i x => (r i x.1.1).zs x.1.2 x.2)
      (fun y => zs (r₀ y.1.1) y.1.2 y.2) :=
  b.axis.last

theorem pose_shine (b : Badge c h t (d+1) r r₀) :
    Shine t d (rim c h t)
      (fun i x => (r i x.1.1).poseDet x.1.2 x.2)
      (fun y => pose (r₀ y.1.1) y.1.2 y.2) :=
  ((b.paxis.app 0).mul (b.saxis.app 1)).sub
    ((b.paxis.app 1).mul (b.saxis.app 0))

theorem bend_shine (b : Badge c h t (d+2) r r₀) :
    Shine t d (rim c h t)
      (fun i x => (r i x.1.1).bend x.1.2 x.2)
      (fun y => bend (r₀ y.1.1) y.1.2 y.2) :=
  let a : Shine t (d+1) (rim c h t) _ _ := b.saxis
  let a' := a.last
  let a₁ := a.lower (Nat.le_succ d)
  ((a'.app 0).mul (a₁.app 1)).sub ((a'.app 1).mul (a₁.app 0))

end Badge

/-! ## Pitch Wronskian -/

open scoped Matrix

def matR (f g h : ℝ → ℝ) (x : ℝ) : Mat 3 3 :=
  Matrix.of fun i =>
    ![iteratedDeriv (i.val+1) f x, iteratedDeriv (i.val+1) g x, iteratedDeriv (i.val+1) h x]

def wrR (f g h : ℝ → ℝ) (x : ℝ) :=
  (matR f g h x).det * deriv f x

section
variable {A R : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [NormedAddCommGroup R] [NormedSpace ℝ R] [RepsCart A R]

theorem Shine.det_three {U : Set A} {f : ℕ → A → KMat 3 3} {f₀ : R → Mat 3 3}
    (h : ∀ j k, Shine t d U (fun i x => f i x j k) (fun y => f₀ y j k)) :
    Shine t d U (fun i x => (f i x).det) (fun y => (f₀ y).det) := by
  simp only [Matrix.det_fin_three]
  repeat' first | apply Shine.sub | apply Shine.add | apply Shine.mul | apply h

theorem wr_shine [TransferTheory] [ArcTheory] [FilterTheory]
    {U : Set (A × K)} {f g h : ℕ → A → K → K} {f₀ g₀ h₀ : R → ℝ → ℝ}
    (hf : Shine t (d+3) U (fun i x => f i x.1 x.2) (fun y => f₀ y.1 y.2))
    (hg : Shine t (d+3) U (fun i x => g i x.1 x.2) (fun y => g₀ y.1 y.2))
    (hh : Shine t (d+3) U (fun i x => h i x.1 x.2) (fun y => h₀ y.1 y.2)) :
    Shine t d U
      (fun i x => Slope.wr (f i x.1) (g i x.1) (h i x.1) x.2)
      (fun y => wrR (f₀ y.1) (g₀ y.1) (h₀ y.1) y.2) := by
  unfold Slope.wr wrR
  apply Shine.mul
  · apply Shine.det_three
    intro j k
    have hj : d + (j.val+1) ≤ d + 3 := Nat.add_le_add_left j.isLt _
    fin_cases k
    · exact (hf.lower hj).lasts _
    · exact (hg.lower hj).lasts _
    · exact (hh.lower hj).lasts _
  · exact (hf.lower (by omega : d+1 ≤ d+3)).last

end

/-- Wr without the boost factor multiplying the mean. -/
def signal (r : Roll K) : K → K :=
  Slope.wr r.Φ (fun p => r.mean p 0) r.Ω

def echoR (r : Roll ℝ) : ℝ → ℝ :=
  wrR r.Φ (fun p => r.mean p 0) r.Ω

theorem Badge.signal_shine [TransferTheory] [ArcTheory] [FilterTheory]
    {r : ℕ → Knob → Roll K} {r₀ : KnobR → Roll ℝ}
    (b : Badge c h t (d+3) r r₀) :
    Shine t d (spanK c h t) (fun i x => signal (r i x.1) x.2)
      (fun y => echoR (r₀ y.1) y.2) := by
  unfold signal echoR
  refine wr_shine
    (f := fun i θ => (r i θ).Φ)
    (g := fun i θ p => (r i θ).mean p 0)
    (h := fun i θ => (r i θ).Ω)
    (f₀ := fun θ => (r₀ θ).Φ)
    (g₀ := fun θ p => (r₀ θ).mean p 0)
    (h₀ := fun θ => (r₀ θ).Ω)
    ?_ ?_ ?_
  · exact b.span .Φ
  · exact b.span (.mean 0)
  · exact b.span .Ω

/-! ## Successive approximations for single rolls -/

def center (c : Cruiser) (h : Harbor) : Roll ℝ := star c h 0

def GhostPath (c : Cruiser) (h : Harbor) (t : Dial) (r : ℕ → Roll K) : Prop :=
  ∀ f, Shine t 4 (panel c h) (fun i => (r i).val f) ((center c h).val f)

/-- The roll comes by successive approximations from the standard
center, so we can still see the standard model through four derivatives.
`w` is an upper bound on the final width exponent. -/
def Ghost (c : Cruiser) (h : Harbor) (w : ℝ) (r : Roll K) : Prop :=
  ∃ (t : Dial) (q : ℕ → Roll K), t.w t.n ≤ w ∧ q t.n = r ∧ GhostPath c h t q

theorem ghost_ideal [GenericTheory] [TransferTheory] (s : Sound c h) :
    Ghost c h 0 (ideal c h 0) := by
  refine ⟨.origin 0 le_rfl, fun _ => ideal c h 0, le_rfl, rfl, fun f => ?_⟩
  have g := (baseline_glint s f).comp (U := panel c h)
    (.pair (.const .zero) .id) (fun _ hx => ⟨mem_disc_self,hx.1⟩)
  exact g.shine (panel_berth le_rfl)

variable {r : Roll K}

theorem Ghost.mono {w'} (g : Ghost c h w r) (hw : w ≤ w') :
    Ghost c h w' r :=
  let ⟨t,q,k,e,v⟩ := g
  ⟨t,q,k.trans hw,e,v⟩

section
variable [TransferTheory] [ArcTheory]

theorem GhostPath.badge {q} (g : GhostPath c h t q) :
    Badge c h t 4 (fun i _ => q i) (fun _ => center c h) :=
  fun f => (g f).comp (knob_berth.prod (g f).berth) Glint.id.snd fun _ hx => hx.2

variable [FilterTheory]

namespace Ghost

/-- The property persists after a small change, with control on how
much our Wronskian signal and bending measurement change. -/
theorem extend (g : Ghost c h w r) {r' : Roll K} {w' p : ℝ}
    (hw : w ≤ w') (hp : 0 < p)
    (ad : ∀ f, Adapted w' (panel c h) (r'.val f))
    (link : ∀ f x, x ∈ panel c h → Price (p+4*w') (r'.val f x - r.val f x)) :
    Ghost c h w' r' ∧
      (∀ x ∈ pitches c h, Price p (signal r' x - signal r x)) ∧
      (∀ x ∈ pitches c h, ∀ s, Limited s → Price p (r'.bend x s - r.bend x s)) := by
  obtain ⟨t,q,k,rfl,v⟩ := g
  let t' := t.extend (k.trans hw) hp
  let q' i := if i ≤ t.n then q i else r'
  have e i (hi : i ≤ t.n) : q' i = q i := ite_eq_left hi
  have en : q' (t.n+1) = r' := ite_eq_right (Nat.not_succ_le_self _)
  have v' : GhostPath c h t' q' := by
    intro f
    refine (v f).extend (k.trans hw) hp (fun i hi => by rw [e i hi]) ?_ ?_
    · rw [en]
      exact ad f
    · rw [en]
      norm_num
      exact link f
  have step : t.n < t'.n := Nat.lt_succ_self _
  have cost : t'.cost 0 t.n = p := by
    rw [Dial.last_cost]; simp
  refine ⟨⟨t', q', (Dial.last_w _ _).le, en, v'⟩, ?_, ?_⟩
  · intro x hx
    have hsig := v'.badge.signal_shine (d := 1)
    have a := (hsig.lower (Nat.zero_le _)).link t.n step (0,x) ⟨mem_disc_self,hx⟩
    rw [cost, en, e _ le_rfl] at a
    exact a
  · intro x hx s hs
    have hb := v'.badge.bend_shine (d := 2)
    have a := (hb.lower (Nat.zero_le _)).link t.n step ((0,x),s) ⟨⟨mem_disc_self,hx⟩,hs⟩
    rw [cost, en, e _ le_rfl] at a
    exact a

end Ghost

end

/-! ## Access to final-stage approximations -/

section

variable {A R : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [NormedAddCommGroup R] [NormedSpace ℝ R] [RepsCart A R]
variable {B S : Type}
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Reps B S] [NormedAddCommGroup S] [NormedSpace ℝ S] [RepsCart B S]

/-- Like `Shine`, retaining only the final approximation. -/
def Ray (w : ℝ) (d : ℕ) (U : Set A) (f : A → B) (f₀ : R → S) : Prop :=
  ∃ (t : Dial) (g : ℕ → A → B), t.w t.n ≤ w ∧ g t.n = f ∧ Shine t d U g f₀

variable {U : Set A} {f₀ : R → S}

theorem Shine.ray {f : ℕ → A → B} (h : Shine t d U f f₀) (hw : t.w t.n ≤ w) :
    Ray w d U (f t.n) f₀ := ⟨t,f,hw,rfl,h⟩

namespace Ray
variable {f : A → B}

theorem ad (h : Ray w d U f f₀) : Adapted w U f := by
  obtain ⟨_,_,k,rfl,s⟩ := h
  exact (s.ad _ le_rfl).mono k

theorem shadow (h : Ray w d U f f₀) {x x₀} (hx : x ∈ U) (sx : Shadows x x₀) :
    Shadows (f x) (f₀ x₀) := by
  obtain ⟨_,_,_,rfl,s⟩ := h
  exact s.shadow _ le_rfl hx sx

theorem limited (h : Ray w d U f f₀) {x} (hx : x ∈ U) : Limited (f x) := by
  obtain ⟨_,_,_,rfl,s⟩ := h
  exact s.limited _ le_rfl hx

theorem smooth (h : Ray w d U f f₀) {x x₀} (hx : x ∈ U) (sx : Shadows x x₀) :
    ContDiffAt ℝ ∞ f₀ x₀ :=
  let ⟨_,_,_,_,s⟩ := h
  s.start.smooth hx sx

theorem app {ι : Type} [Fintype ι] {g : A → ι → B} {g₀ : R → ι → S}
    (h : Ray w d U g g₀) (i) : Ray w d U (fun x => g x i) (fun y => g₀ y i) := by
  obtain ⟨_,_,k,rfl,s⟩ := h
  exact (s.app i).ray k

variable [TransferTheory] [ArcTheory] [FilterTheory]

theorem slide (h : Ray w (d+1) U f f₀)
    {a : A × K → A} {a₀ : R × ℝ → R} (ha : Glint univ a a₀)
    {p : A → K} {p₀ : R → ℝ} (hp : Glint U p p₀)
    (hm : MapsTo (fun x => a (x, p x)) U U) :
    Ray w d U (fun x => difZ (fun q => f (a (x,q))) (p x) 1)
      (fun y => deriv (fun q => f₀ (a₀ (y,q))) (p₀ y)) := by
  obtain ⟨_,_,k,rfl,s⟩ := h
  exact (s.slide_one s.berth ha hp hm).ray k

theorem deriv_ray {U : Set K} {f : K → B} {f₀ : ℝ → S} (h : Ray w (d+1) U f f₀) :
    Ray w d U (fun x => difZ f x 1) (deriv f₀) :=
  h.slide Glint.id.snd Glint.id (fun _ hx => hx)

theorem last {U : Set (A × K)} {g : A × K → B} {g₀ : R × ℝ → S}
    (h : Ray w (d+1) U g g₀) :
    Ray w d U (fun x => difZ (fun s => g (x.1, s)) x.2 1)
      (fun y => deriv (fun s => g₀ (y.1, s)) y.2) := by
  obtain ⟨_,_,k,rfl,s⟩ := h
  exact s.last.ray k

end Ray

end

def circleDom (c : Cruiser) (h : Harbor) :=
  pitches c h ×ˢ {s : K | Limited s}

def rect (c : Cruiser) (h : Harbor) :=
  {x : K × K | OnDeck c h x.1 x.2} ×ˢ {s : K | Limited s}

theorem finite_berth (hw : 0 ≤ w) : Berth w {s : K | Limited s} where
  bank _ hx _ hd :=
    let ⟨_, s⟩ := hx
    (s.on_disc (disc_anti hw hd)).limited
  limited _ hx := hx

theorem circle_berth (hw : 0 ≤ w) : Berth w (circleDom c h) :=
  (pitch_berth hw).prod (finite_berth hw)

theorem rect_berth (hw : 0 ≤ w) : Berth w (rect c h) := by
  refine Berth.prod ⟨?_,?_⟩ (finite_berth hw)
  · intro x hx y hd
    rw [disc_prod] at hd
    have p := (pitch_berth hw).bank x.1 (OnDeck.pitch hx) hd.1
    exact ⟨p.1,hx.2.on_disc (disc_anti hw hd.2)⟩
  · exact fun _ hx => limited_prod_iff.mpr
      ⟨pitch_limited (OnDeck.pitch hx), hx.2.limited⟩

namespace Ghost

variable [TransferTheory] [ArcTheory]

theorem values (g : Ghost c h w r) (f) :
    Ray w 4 (rect c h)
      (fun x => r.val f (vec3 x.1.1 x.1.2 x.2))
      (fun y => (center c h).val f (vec3 y.1.1 y.1.2 y.2)) := by
  obtain ⟨t,q,k,rfl,v⟩ := g
  exact ((v f).comp (rect_berth t.nonneg)
    (.vec Glint.id.fst.fst Glint.id.fst.snd Glint.id.snd)
    (fun _ hx => OnDeck.panel hx.1 hx.2)).ray k

theorem z (g : Ghost c h w r) :
    Ray w 4 (rect c h)
      (fun x => r.z x.1.1 x.1.2 x.2)
      (fun y => (center c h).z y.1.1 y.1.2 y.2) := by
  obtain ⟨t,q,k,rfl,v⟩ := g
  exact (v.badge.z.comp (rect_berth t.nonneg)
    (.pair (.const .zero) (.vec Glint.id.fst.fst Glint.id.fst.snd Glint.id.snd))
    (fun _ hx => ⟨mem_disc_self, OnDeck.panel hx.1 hx.2⟩)).ray k

theorem axis (g : Ghost c h w r) :
    Ray w 4 (circleDom c h)
      (fun x => r.z x.1 0 x.2)
      (fun y => (center c h).z y.1 0 y.2) := by
  obtain ⟨t,q,k,rfl,v⟩ := g
  exact (v.badge.axis.comp (circle_berth t.nonneg)
    (.pair (.pair (.const .zero) Glint.id.fst) Glint.id.snd)
    (fun _ hx => ⟨⟨mem_disc_self,hx.1⟩,hx.2⟩)).ray k

variable [FilterTheory]

theorem pitch (g : Ghost c h w r) :
    Ray w 3 (rect c h)
      (fun x => difZ (r.z · x.1.2 x.2) x.1.1 1)
      (fun y => deriv ((center c h).z · y.1.2 y.2) y.1.1) :=
  g.z.slide (.pair (.pair Glint.id.snd Glint.id.fst.fst.snd) Glint.id.fst.snd)
    Glint.id.fst.fst (fun _ hx => hx)

theorem normal (g : Ghost c h w r) :
    Ray w 3 (rect c h)
      (fun x => difZ (r.z x.1.1 · x.2) x.1.2 1)
      (fun y => deriv ((center c h).z y.1.1 · y.2) y.1.2) :=
  g.z.slide (.pair (.pair Glint.id.fst.fst.fst Glint.id.snd) Glint.id.fst.snd)
    Glint.id.fst.snd (fun _ hx => hx)

theorem bend_ray (g : Ghost c h w r) :
    Ray w 2 (circleDom c h)
      (fun x => r.bend x.1 x.2)
      (fun y => bend (center c h) y.1 y.2) := by
  obtain ⟨t,q,k,rfl,v⟩ := g
  have m := v.badge.bend_shine (d := 2)
  exact (m.comp (circle_berth t.nonneg)
    (.pair (.pair (.const .zero) Glint.id.fst) Glint.id.snd)
    (fun _ hx => ⟨⟨mem_disc_self,hx.1⟩,hx.2⟩)).ray k

theorem signal_ray (g : Ghost c h w r) :
    Ray w 1 (pitches c h) (signal r) (echoR (center c h)) := by
  obtain ⟨t,q,k,rfl,v⟩ := g
  have m := v.badge.signal_shine (d := 1)
  exact (m.comp (pitch_berth t.nonneg) (.pair (.const .zero) .id)
    (fun _ hx => ⟨mem_disc_self,hx⟩)).ray k

end Ghost

variable [TransferTheory] [ArcTheory]

private theorem dif_normal (g : Ghost c h w r) {p n s : K}
    (xd : ((p,n),s) ∈ rect c h)
    (hne : difZ (r.pos p · s) n 1 = r.N p n s) :
    difZ (r.z p · s) n 1 = bot2 (r.N p n s) := by
  let d (i : Fin 4) := difZ (fun q => r.pos p q s i) n 1
  have hd : HasDifZ (r.pos p · s) n 1 d := by
    apply hasDifZ_pi_iff.mpr
    intro i
    have j := (g.values (.pos i)).ad.atZ xd
    exact (j.comp (f := fun q => ((p,q),s))
      (.pair (.pair (.const p) .id) (.const s))).hasDifZ 1
  rw [← hne, hd.difZ]
  apply HasDifZ.difZ
  apply hasDifZ_pi_iff.mpr
  intro i
  fin_cases i
  exact hd.apply 2
  exact hd.apply 3

private theorem via_normal [FilterTheory] (g : Ghost c h w r)
    {p n s : K} {p₀ n₀ s₀}
    (d : OnDeck c h p n)
    (hne : difZ (r.pos p · s) n 1 = r.N p n s)
    (hp : Shadows p p₀) (hn : Shadows n n₀) (hs : Shadows s s₀) :
    deriv ((center c h).z p₀ · s₀) n₀ =
      bot2 ((center c h).N p₀ n₀ s₀) := by
  have hx : ((p,n),s) ∈ rect c h := ⟨d,hs.limited⟩
  have a := (hp.pair hn).pair hs
  apply (g.normal.shadow hx a).uniq
  rw [dif_normal g hx hne]
  refine .pi ?_
  intro i
  fin_cases i
  exact (g.values (.N 2)).shadow hx a
  exact (g.values (.N 3)).shadow hx a

/-- Reading the derivative in the normal coordinate in the standard model. -/
theorem center_normal [FilterTheory] [GenericTheory]
    (sound : Sound c h) {p n s : K} {p₀ n₀ s₀}
    (d : OnDeck c h p n) (hp : Shadows p p₀) (hn : Shadows n n₀) (hs : Shadows s s₀) :
    deriv ((center c h).z p₀ · s₀) n₀ =
      bot2 ((center c h).N p₀ n₀ s₀) := by
  have m := ideal_payload sound (a := 0) mem_disc_self .zero
  exact via_normal (ghost_ideal sound) d ((m.works d).2.2.1.path s) hp hn hs

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Skiff
