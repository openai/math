module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawClock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Spot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom

/-!
# Oscillator elimination: rules

Vocabulary and algebra for the WKB vacuum solver. We follow ADS bchirp (especially
"Equations at successive frequency scales") and breact. This file sets up hypotheses
for solving oscillator equations, their uniqueness and recovery. See first
`Core` for the organization of clocks and layers.

The raw layer interface lets us re-calculate and compare effective equations at different
inputs, scales, and precisions, without fussing with what formal series or tags were used.
Most importantly, we have to peel away clocks to get equations closer to physical ones.
Fixing the shift of a peeled clock to zero preserves all exact identities for the layer of
equations beneath it: this is built into the definition of extending a layer.

Main hypotheses:

* linear inversion operators on one frequency scale, satisfying appropriate bounds
  (`Raw.Ops.IsLinear`, `Raw.Ops.Contracts`); we also give a way to lift these to families of
  profiles with extra clocks;
* properties of layers:
  * `Raw.Layer.Lip`: Lip estimate on the effective correction,
  * `Raw.Layer.Rec`: divergence estimate for recovery,
  * `Raw.Layer.Light`: Lip estimate on the optical correction;
* properties of a single step of extending layers — to ensure the properties of layers
  propagate.

`Raw.Step` treats the vacuum condition as abstract. Typically it uses normalized
(fixed point) equations; see `Raw.Ops.Claim` and in particular how this gives a linear
inversion hypothesis `Raw.Step.Inverts` (for the Lip estimate).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

variable {X B Θ : Type}

/-! ## Local prices -/

namespace Raw

/-- Price at every point in a set. -/
def PriceOn [Prices B] (U : Set X) (p : ℝ) (f : X → B) : Prop :=
  ∀ x ∈ U, Price p (f x)

/-- Price above a set (all shifts). -/
abbrev Above [Prices B] (U : Set X) (p : ℝ) (f : Θ × X → B) : Prop :=
  PriceOn (Prod.snd ⁻¹' U) p f

variable [Prices B] {U V : Set X} {f g : X → B} {p q : ℝ}

theorem priceOn_univ : PriceOn Set.univ p f ↔ Price p f :=
  ⟨fun h x => h x trivial, fun h x _ => h x⟩

theorem PriceOn.mono (hf : PriceOn U p f) (h : q ≤ p) : PriceOn U q f :=
  fun _ hx => (hf _ hx).mono h

theorem PriceOn.subset (hf : PriceOn U p f) (h : V ⊆ U) : PriceOn V p f :=
  fun _ hx => hf _ (h hx)

theorem priceOn_of_price (hf : Price p f) : PriceOn U p f :=
  fun x _ => hf x

theorem PriceOn.congr (hf : PriceOn U p f) (h : Set.EqOn f g U) : PriceOn U p g :=
  fun _ hx => h hx ▸ hf _ hx

theorem PriceOn.close (h : ∀ q < p, PriceOn U q f) : PriceOn U p f :=
  fun _ hx => Price.close fun _ hq => h _ hq _ hx

theorem above_iff {k : Θ × X → B} :
    Above U p k ↔ ∀ t, PriceOn U p (freeze k t) :=
  ⟨fun h t x hx => h (t, x) hx, fun h z hz => h z.1 z.2 hz⟩

theorem PriceOn.freeze {k : Θ × X → B} (hk : Above U p k) (t : Θ) :
    PriceOn U p (freeze k t) :=
  above_iff.mp hk t

theorem PriceOn.inert (hf : PriceOn U p f) : Above U p (inert (θ := Θ) f) :=
  fun _ hz => hf _ hz

variable [AddCommGroup B] [PriceGroup B]

@[simp] theorem PriceOn.zero : PriceOn U p (0 : X → B) :=
  fun _ _ => Price.zero

theorem PriceOn.add (hf : PriceOn U p f) (hg : PriceOn U p g) : PriceOn U p (f + g) :=
  fun _ hx => (hf _ hx).add (hg _ hx)

theorem PriceOn.sub (hf : PriceOn U p f) (hg : PriceOn U p g) : PriceOn U p (f - g) :=
  fun _ hx => (hf _ hx).sub (hg _ hx)

theorem PriceOn.neg (hf : PriceOn U p f) : PriceOn U p (-f) :=
  fun _ hx => (hf _ hx).neg

theorem PriceOn.sub_trans {k : X → B} (h : PriceOn U p (f - g)) (h' : PriceOn U p (g - k)) :
    PriceOn U p (f - k) := by
  rw [← sub_add_sub_cancel f g k]
  exact h.add h'

theorem PriceOn.sub_symm (h : PriceOn U p (f - g)) : PriceOn U p (g - f) := by
  rw [← neg_sub]
  exact h.neg

end Raw

/-! ## Differential operators -/

variable [Zoom]

/-- Spacetime derivative, with shifts frozen. -/
def dx [Sub B] [SMul K B] [Prices B] (j : Fin 4) (f : Θ × K4 → B) : Θ × K4 → B :=
  fun z => difZ (freeze f z.1) z.2 (Pi.single j 1)

namespace Raw

/-- Volume factor in spacetime coordinates. We will use this with
`0 < Re(-det g)`. -/
def vol (g : MF) (x : K4) : KC := KC.sqrt (-(g x).det)

/-- Einstein density. -/
def E (Λ : KC) (g : MF) : MF := EE.Spot.density Λ (vol g) g

/-- Linearized Einstein density. -/
def L (Λ : KC) (g h : MF) : MF := EE.Spot.linDensity Λ (vol g) g h

def gamma (g : MF) : K4 → Fin 4 → Fin 4 → Fin 4 → KC := EE.Spot.christ g

def div (g F : MF) : K4 → Fin 4 → KC := EE.Spot.divDen g F

def lin (Λ : KC) (g : MF) (Y : Profile Θ) : Profile Θ :=
  fun z => L Λ g (freeze Y z.1) z.2

def divergence (g : MF) (B : Profile Θ) (z : Θ × K4) : Fin 4 → KC :=
  div g (freeze B z.1) z.2

/-! ## Axis rules -/

namespace Ops

/-- Linearity on admissible profiles (only additive group laws needed here).
The `sane` predicates describe domains for `C` and `T`; e.g., one may require
some rate control for amplitudes with their carrier factors stripped. -/
structure IsLinear (u : Ops Θ) (z : Zone Θ) : Prop where
  zeroY : z.saneY 0
  zeroF : z.saneF 0
  subY {X Y} : z.saneY X → z.saneY Y → z.saneY (X - Y)
  subF {A B} : z.saneF A → z.saneF B → z.saneF (A - B)
  C_sub {X Y} : z.saneY X → z.saneY Y → u.C (X - Y) = u.C X - u.C Y
  T_sub {A B} : z.saneF A → z.saneF B → u.T (A - B) = u.T A - u.T B

/-- Contraction in a weighted price.

* `P`: the actual price, possibly only over a region.
* `w`: a finer price. E.g., for an oscillator with transport resonance, we
  can use different weights for different blocks.
* `cost`: fee for switching from price to the finer price, and for applying
  `T` while switching to the finer price.
* `gain`: improvement upon applying the correction-step operator
  `C - T ∘ lin Λ g` to a field (with `g` an admissible background). -/
structure ContractsAt (u : Ops Θ) (z : Zone Θ) (Λ : KC)
    (cost gain : ℝ) (P w : ℝ → Profile Θ → Prop) : Prop where
  linear : IsLinear u z
  cost_nonneg : 0 ≤ cost
  gain_pos : 0 < gain
  mono {p q Y} : w p Y → q ≤ p → w q Y
  add {p X Y} : w p X → w p Y → w p (X + Y)
  sub {p X Y} : w p X → w p Y → w p (X - Y)
  of_pay {p Y} : P (p + cost) Y → w p Y
  pay {p Y} : w p Y → P p Y
  sane {g Y} : z.gw g → z.saneY Y → z.saneF (lin Λ g Y)
  T {F p} : z.saneF F → P (p + cost) F → w p (u.T F)
  contract {g Y p} :
    z.gw g → z.saneY Y → w p Y → w (p + gain) (u.C Y - u.T (lin Λ g Y))

abbrev Contracts (u : Ops Θ) (z : Zone Θ) (Λ : KC)
    (cost gain : ℝ) (w : ℝ → Profile Θ → Prop) : Prop :=
  ContractsAt u z Λ cost gain Price w

abbrev ContractsOn (u : Ops Θ) (z : Zone Θ) (Λ : KC) (U : Set K4)
    (cost gain : ℝ) (w : ℝ → Profile Θ → Prop) : Prop :=
  ContractsAt u z Λ cost gain (Above U) w

/-- The normalized equation in a vacuum step, including admissibility
for using the correction-step estimates. Typically part of `Step.vac`.
`seed` can incorporate prescriptions, reset terms, etc. -/
structure Claim (u : Ops Θ) (z : Zone Θ) (e : ℝ) (seed : Profile Θ)
    (g : MF) (Y F : Profile Θ) : Prop where
  gw : z.gw g
  saneY : z.saneY Y
  saneF : z.saneF F
  price : Price e (Y - (seed + u.C Y - u.T F))

end Ops

/-! ## Estimates to propagate through layers -/

namespace Layer

/-- Lip gain for the effective correction: accounts also for the
possible errors allowed within each layer. Thus if `g` costs `p` to change,
changing the correction costs `p+gain` (up to threshold `e`). -/
def Lip (r r' : Layer) (Λ : KC) (U : Set K4) (e gain : ℝ) : Prop :=
  ∀ ⦃g F H g' F' H' p⦄, r g F H → r' g' F' H' → PriceOn U p (g - g') →
    PriceOn U (min e (p + gain)) ((F - E Λ g) - (F' - E Λ g'))

/-- Recovery estimate on the effective density. Its divergence beats
its own price by `gain` (up to threshold `e`). -/
def Rec (r : Layer) (U : Set K4) (e gain : ℝ) : Prop :=
  ∀ ⦃g F H p⦄, r g F H → PriceOn U p F →
    PriceOn U (min e (p + gain)) (div g F)

/-- Lip gain for the optical correction, measured against the bare
Hamiltonian assignment `Q` and on comparison region `Ω`. -/
def Light (r r' : Layer) (U : Set K4) (Ω : Set (K4 × K4)) (Q : MF → OH)
    (e gain : ℝ) : Prop :=
  ∀ ⦃g F H g' F' H' p⦄, r g F H → r' g' F' H' → PriceOn U p (g - g') →
    PriceOn Ω (min e (p + gain)) ((H - Q g) - (H' - Q g'))

end Layer

namespace Step

variable {i : Type}

/-- One-step hypothesis for vacuum uniqueness/stability.
`Y` is the oscillatory metric correction; `B` the oscillatory density.
If the difference of the densities matches the linearized expression well,
then the metric corrections themselves agree well. We can assume a preliminary
crude bound for the latter. See `Ops.inverts_of_claim`. -/
def Inverts (s s' : Step i) (Λ : KC) (U : Set K4) (e cost : ℝ) : Prop :=
  ∀ ⦃g Y B g' Y' B' t⦄, s.vac g Y B → s'.vac g' Y' B' → t ≤ e →
    (∃ b, Above U b (Y - Y')) →
    Above U t ((B - B') - lin Λ g (Y - Y')) →
    Above U (t - cost) (Y - Y')

/-- One-step hypothesis for recovery: in a vacuum step the
oscillatory density can be estimated from its divergence. E.g.,
the tested components are determined in solving the oscillator equations,
and the principal symbol of divergence is injective on the remaining ones.
This can be used on a region where actual recovery is wanted, skipping
waste/reset regions. -/
def RecInv (s : Step i) (U : Set K4) (e cost : ℝ) : Prop :=
  ∀ ⦃g Y B t⦄, s.vac g Y B → t ≤ e →
    Above U t (divergence g B) →
    Above U (t - cost) B

/-- Hypotheses for propagating `Layer.Lip`.

Besides inversion, we use that both metric corrections have some initial
price and a Taylor estimate. The latter will hold because the corrections
are small enough and differentiated prices can be estimated at costs
small enough, even at current frequencies.

It's important that the required strength of the gain (vs. Taylor
estimates) doesn't depend on the number of axes we will go through. -/
structure Lip (s s' : Step i) (Λ : KC) (U : Set K4) (e gain cost : ℝ) : Prop where
  lt : cost < gain
  inverts : s.Inverts s' Λ U e cost
  bound : ∀ ⦃g Y B g' Y' B'⦄, s.vac g Y B → s'.vac g' Y' B' →
    ∃ b, Above U b (Y - Y')
  taylor : ∀ ⦃g Y B g' Y' B' p⦄, s.vac g Y B → s'.vac g' Y' B' →
    PriceOn U p (g - g') → Above U p (Y - Y') →
    ∀ t, PriceOn U (min e (p + gain))
      (((E Λ (g + freeze Y t) - E Λ g) - (E Λ (g' + freeze Y' t) - E Λ g')) -
       L Λ g (freeze (Y - Y') t))

/-- Hypotheses for propagating `Layer.Rec`. -/
structure Rec (s : Step i) (U : Set K4) (e gain cost : ℝ) : Prop where
  lt : cost < gain
  recInv : s.RecInv U e cost
  bound : ∀ ⦃g Y B⦄, s.vac g Y B → ∃ b, Above U b B
  small : ∀ ⦃g Y B⦄, s.vac g Y B →
    ∀ t, PriceOn U gain (gamma (g + freeze Y t) - gamma g)

/-- Optical hypothesis for propagating `Layer.Light`. This is
in addition to the vacuum stability hypotheses. -/
def Light (s s' : Step i) (U : Set K4) (Ω : Set (K4 × K4)) (Q : MF → OH)
    (e gain : ℝ) : Prop :=
  ∀ ⦃g Y B J H g' Y' B' J' H' p⦄,
    s.vac g Y B → s.opt g Y J H → s'.vac g' Y' B' → s'.opt g' Y' J' H' →
    p + gain ≤ e → PriceOn U p (g - g') → Above U p (Y - Y') →
    (∀ t, PriceOn Ω (p + gain)
      ((freeze J t - Q (g + freeze Y t)) - (freeze J' t - Q (g' + freeze Y' t)))) →
    PriceOn Ω (p + gain) ((H - Q g) - (H' - Q g'))

end Step

/-! ## Working with linearity and contraction -/

namespace Ops

variable {u : Ops Θ} {z : Zone Θ}
variable {Y Y' F F' : Profile Θ}

namespace IsLinear
variable (h : IsLinear u z)
include h

theorem negY (hY : z.saneY Y) : z.saneY (-Y) := by
  simpa only [zero_sub] using h.subY h.zeroY hY

theorem negF (hF : z.saneF F) : z.saneF (-F) := by
  simpa only [zero_sub] using h.subF h.zeroF hF

theorem addY (hY : z.saneY Y) (hY' : z.saneY Y') : z.saneY (Y + Y') := by
  simpa only [sub_neg_eq_add] using h.subY hY (h.negY hY')

theorem addF (hF : z.saneF F) (hF' : z.saneF F') : z.saneF (F + F') := by
  simpa only [sub_neg_eq_add] using h.subF hF (h.negF hF')

theorem C_zero : u.C 0 = 0 := by
  simpa only [sub_self] using h.C_sub h.zeroY h.zeroY

theorem T_zero : u.T 0 = 0 := by
  simpa only [sub_self] using h.T_sub h.zeroF h.zeroF

theorem C_neg (hY : z.saneY Y) : u.C (-Y) = -u.C Y := by
  simpa only [zero_sub, h.C_zero] using h.C_sub h.zeroY hY

theorem T_neg (hF : z.saneF F) : u.T (-F) = -u.T F := by
  simpa only [zero_sub, h.T_zero] using h.T_sub h.zeroF hF

theorem C_add (hY : z.saneY Y) (hY' : z.saneY Y') : u.C (Y + Y') = u.C Y + u.C Y' := by
  simpa only [sub_neg_eq_add, h.C_neg hY'] using h.C_sub hY (h.negY hY')

theorem T_add (hF : z.saneF F) (hF' : z.saneF F') : u.T (F + F') = u.T F + u.T F' := by
  simpa only [sub_neg_eq_add, h.T_neg hF'] using h.T_sub hF (h.negF hF')

variable {I : Type*} {s : Finset I} {k : I → Profile Θ}

theorem sumY (hk : ∀ j ∈ s, z.saneY (k j)) : z.saneY (∑ j ∈ s, k j) :=
  Finset.sum_induction k _ (fun _ _ => h.addY) h.zeroY hk

theorem sumF (hk : ∀ j ∈ s, z.saneF (k j)) : z.saneF (∑ j ∈ s, k j) :=
  Finset.sum_induction k _ (fun _ _ => h.addF) h.zeroF hk

theorem C_sum (hk : ∀ j ∈ s, z.saneY (k j)) :
    u.C (∑ j ∈ s, k j) = ∑ j ∈ s, u.C (k j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, h.C_zero]
  | @insert j s hj ih =>
    have hs := fun i hi => hk i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hj, Finset.sum_insert hj, h.C_add, ih hs]
    · exact hk j (Finset.mem_insert_self ..)
    · exact h.sumY hs

theorem T_sum (hk : ∀ j ∈ s, z.saneF (k j)) :
    u.T (∑ j ∈ s, k j) = ∑ j ∈ s, u.T (k j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, h.T_zero]
  | @insert j s hj ih =>
    have hs := fun i hi => hk i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hj, Finset.sum_insert hj, h.T_add, ih hs]
    · exact hk j (Finset.mem_insert_self ..)
    · exact h.sumF hs

end IsLinear

variable {Λ : KC} {c c' d d' : ℝ} {U : Set K4}
variable {P w : ℝ → Profile Θ → Prop}

theorem contractsOn_univ_iff :
    u.ContractsOn z Λ Set.univ c d w ↔ u.Contracts z Λ c d w := by
  have e : Above Set.univ = (Price : ℝ → Profile Θ → Prop) := by
    funext p Y
    exact propext priceOn_univ
  rw [ContractsOn, e]

theorem ContractsAt.weaken (h : u.ContractsAt z Λ c d P w)
    (hP : ∀ ⦃p q F⦄, P p F → q ≤ p → P q F)
    (hc : c ≤ c') (hd : d' ≤ d) (hpos : 0 < d') :
    u.ContractsAt z Λ c' d' P w where
  linear := h.linear
  cost_nonneg := h.cost_nonneg.trans hc
  gain_pos := hpos
  mono := h.mono
  add := h.add
  sub := h.sub
  of_pay hf := h.of_pay (hP hf (by gcongr))
  pay := h.pay
  sane := h.sane
  T hs hf := h.T hs (hP hf (by gcongr))
  contract hg hs hf := h.mono (h.contract hg hs hf) (by gcongr)

theorem Contracts.weaken (h : u.Contracts z Λ c d w)
    (hc : c ≤ c') (hd : d' ≤ d) (hpos : 0 < d') :
    u.Contracts z Λ c' d' w :=
  ContractsAt.weaken h (fun _ _ _ h hp => Price.mono h hp) hc hd hpos

theorem ContractsOn.weaken (h : u.ContractsOn z Λ U c d w)
    (hc : c ≤ c') (hd : d' ≤ d) (hpos : 0 < d') :
    u.ContractsOn z Λ U c' d' w :=
  ContractsAt.weaken h (fun _ _ _ h hp => PriceOn.mono h hp) hc hd hpos

end Ops

/-! ## Multiple clocks

Lift the single-axis rules to profiles with all clocks, still acting on a single axis
(as needed in simultaneous solution). -/

section

open Clocks (focus)

variable {α : Type} {ι : α → Type} [DecidableEq α]
variable {a : α}
variable {u : Clocks ι → Ops (Clock (ι a))}
variable {z : Clocks ι → Zone (Clock (ι a))}
variable {w : Clocks ι → ℝ → MP (ι a) → Prop}
variable {Λ : KC} {c d : ℝ} {U : Set K4}

def allFocus (a : α) (w : Clocks ι → ℝ → MP (ι a) → Prop) (p : ℝ) (Y : GM ι) : Prop :=
  ∀ θ, w θ p (focus a Y θ)

theorem allFocus_above (a : α) (U : Set K4) :
    allFocus (ι := ι) a (fun _ => Above U) = Above U := by
  funext p Y
  apply propext
  constructor
  · rintro h ⟨θ, x⟩ hx
    rw [← Clocks.focus_self a Y]
    exact h θ _ hx
  · exact fun h _ _ hx => h _ hx

theorem focus_lin (a : α) (Λ : KC) (g : MF) (Y : GM ι) (θ : Clocks ι) :
    focus a (lin Λ g Y) θ = lin Λ g (focus a Y θ) := rfl

namespace Ops

theorem isLinear_act (h : ∀ θ, (u θ).IsLinear (z θ)) :
    (act a u).IsLinear (Zone.act a z) where
  zeroY θ := (h θ).zeroY
  zeroF θ := (h θ).zeroF
  subY hf hg θ := (h θ).subY (hf θ) (hg θ)
  subF hf hg θ := (h θ).subF (hf θ) (hg θ)
  C_sub hf hg := funext fun v => congrFun ((h v.1).C_sub (hf _) (hg _)) (v.1 a, v.2)
  T_sub hf hg := funext fun v => congrFun ((h v.1).T_sub (hf _) (hg _)) (v.1 a, v.2)

variable (hu : ∀ θ t, u (Function.update θ a t) = u θ)
include hu

theorem focus_act_C (Y : GM ι) (θ : Clocks ι) :
    focus a ((act a u).C Y) θ = (u θ).C (focus a Y θ) :=
  Clocks.focus_act (op := fun v => (u v).C)
    (fun v t => congrArg _ (hu v t)) _ _

theorem focus_act_T (F : GM ι) (θ : Clocks ι) :
    focus a ((act a u).T F) θ = (u θ).T (focus a F θ) :=
  Clocks.focus_act (op := fun v => (u v).T)
    (fun v t => congrArg _ (hu v t)) _ _

theorem contractsAt_act {P : Clocks ι → ℝ → MP (ι a) → Prop}
    (h : ∀ θ, (u θ).ContractsAt (z θ) Λ c d (P θ) (w θ)) :
    (act a u).ContractsAt (Zone.act a z) Λ c d (allFocus a P) (allFocus a w) where
  linear := isLinear_act (fun θ => (h θ).linear)
  cost_nonneg := (h 0).cost_nonneg
  gain_pos := (h 0).gain_pos
  mono hf hp θ := (h θ).mono (hf θ) hp
  add hf hg θ := (h θ).add (hf θ) (hg θ)
  sub hf hg θ := (h θ).sub (hf θ) (hg θ)
  of_pay hf θ := (h θ).of_pay (hf θ)
  pay hf θ := (h θ).pay (hf θ)
  sane hg hf θ := by
    rw [focus_lin]
    exact (h θ).sane (hg θ) (hf θ)
  T hs hf θ := by
    rw [focus_act_T hu]
    exact (h θ).T (hs θ) (hf θ)
  contract hg hs hf θ := by
    rw [Clocks.focus_sub, focus_act_C hu, focus_act_T hu, focus_lin]
    exact (h θ).contract (hg θ) (hs θ) (hf θ)

theorem contractsOn_act
    (h : ∀ θ, (u θ).ContractsOn (z θ) Λ U c d (w θ)) :
    (act a u).ContractsOn (Zone.act a z) Λ U c d (allFocus a w) := by
  rw [ContractsOn, ← allFocus_above a]
  exact contractsAt_act hu h

theorem contracts_act
    (h : ∀ θ, (u θ).Contracts (z θ) Λ c d (w θ)) :
    (act a u).Contracts (Zone.act a z) Λ c d (allFocus a w) :=
  contractsOn_univ_iff.mp (contractsOn_act hu (fun θ => contractsOn_univ_iff.mpr (h θ)))

theorem claim_focus {e : ℝ} {seed Y F : GM ι} {g : MF} {θ : Clocks ι}
    (hg : (z θ).gw g)
    (hY : (Zone.act a z).saneY Y)
    (hF : (Zone.act a z).saneF F)
    (h : Price e (Y - (seed + (act a u).C Y - (act a u).T F))) :
    (u θ).Claim (z θ) e (focus a seed θ) g (focus a Y θ) (focus a F θ) where
  gw := hg
  saneY := hY θ
  saneF := hF θ
  price := by
    rw [← focus_act_C hu, ← focus_act_T hu]
    exact fun _ => h _

end Ops
end

/-! ## Absorption -/

omit [Zoom] in
/-- Bootstrap with a uniform additive gain, capped. -/
theorem bootstrap (P : ℝ → Prop) {p d : ℝ} (hd : 0 < d) (h : ∃ b, P b)
    (step : ∀ b, P b → P (min p (b + d))) :
    P p := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨n, hn⟩ := exists_nat_gt ((p - b) / d)
  rw [div_lt_iff₀ hd] at hn
  induction n generalizing b with
  | zero =>
    have he : p ≤ b + d := by
      rw [Nat.cast_zero, zero_mul] at hn
      linarith
    simpa only [min_eq_left he] using step b hb
  | succ n ih =>
    rcases le_total p (b + d) with h | h
    · simpa only [min_eq_left h] using step b hb
    · apply ih _ (step b hb)
      rw [min_eq_right h]
      rw [Nat.cast_succ, add_mul] at hn
      linarith

namespace Ops
variable {u : Ops Θ} {z : Zone Θ} {Λ : KC} {c d p e : ℝ}
variable {P w : ℝ → Profile Θ → Prop} {U : Set K4}
variable {g g' : MF} {Y Y' F F' seed seed' : Profile Θ}

/-- A field small in the equation `Y = C Y - T (lin Y)` is small. -/
theorem ContractsAt.absorb (h : u.ContractsAt z Λ c d P w)
    (hg : z.gw g) (hY : z.saneY Y) (hw : ∃ b, w b Y)
    (hp : w p (Y - (u.C Y - u.T (lin Λ g Y)))) :
    w p Y := by
  refine bootstrap (fun t => w t Y) h.gain_pos hw fun b hb => ?_
  have ht := h.contract hg hY hb
  have hv := h.add (h.mono hp (min_le_left _ _)) (h.mono ht (min_le_right _ _))
  rwa [sub_add_cancel] at hv

/-- Replacing the linearized density with an unknown density `F` and allowing
a forcing term leads to this estimate. -/
theorem ContractsAt.estimate (h : u.ContractsAt z Λ c d P w)
    (hg : z.gw g) (hY : z.saneY Y) (hF : z.saneF F)
    (hw : ∃ b, P b Y) (herr : P p (Y - (u.C Y - u.T F)))
    (hp : P p (F - lin Λ g Y)) :
    P (p - c) Y := by
  apply h.pay
  apply h.absorb hg hY
  · obtain ⟨b, hb⟩ := hw
    refine ⟨b - c, h.of_pay ?_⟩
    rwa [sub_add_cancel]
  · have h₁ : w (p - c) (Y - (u.C Y - u.T F)) :=
      h.of_pay (by rwa [sub_add_cancel])
    have hs := h.sane hg hY
    have h₂ : w (p - c) (u.T (F - lin Λ g Y)) :=
      h.T (h.linear.subF hF hs) (by rwa [sub_add_cancel])
    rw [h.linear.T_sub hF hs] at h₂
    have hv := h.sub h₁ h₂
    rwa [sub_sub, sub_add_sub_cancel] at hv

/-- Claim comparison from the contraction bounds, on a region.
Subtract claims; the density difference need only match the linearized
expression locally and to some price. -/
theorem ContractsOn.compare (h : u.ContractsOn z Λ U c d w)
    (h₁ : u.Claim z e seed g Y F)
    (h₂ : u.Claim z e seed' g' Y' F')
    (he : p ≤ e) (hs : Above U p (seed - seed'))
    (hw : ∃ b, Above U b (Y - Y'))
    (hp : Above U p (F - F' - lin Λ g (Y - Y'))) :
    Above U (p - c) (Y - Y') := by
  apply h.estimate h₁.gw (h.linear.subY h₁.saneY h₂.saneY)
    (h.linear.subF h₁.saneF h₂.saneF) hw _ hp
  rw [h.linear.C_sub h₁.saneY h₂.saneY, h.linear.T_sub h₁.saneF h₂.saneF]
  have hd : Above U p
      ((Y - (seed + u.C Y - u.T F)) - (Y' - (seed' + u.C Y' - u.T F'))) :=
    priceOn_of_price ((h₁.price.sub h₂.price).mono he)
  have eq : ((Y - (seed + u.C Y - u.T F)) - (Y' - (seed' + u.C Y' - u.T F'))) +
      (seed - seed') = (Y - Y') - ((u.C Y - u.C Y') - (u.T F - u.T F')) := by abel
  rw [← eq]
  exact hd.add hs

/-- Obtaining `Step.Inverts` for steps using `Claim`. -/
theorem inverts_of_claim
    {i : Type} {u : Ops (Clock i)} {z : Zone (Clock i)} {w : ℝ → MP i → Prop}
    {s s' : Step i} {seed seed' : MP i}
    (h : u.ContractsOn z Λ U c d w)
    (hs : Above U e (seed - seed'))
    (h₁ : ∀ ⦃g Y F⦄, s.vac g Y F → u.Claim z e seed g Y F)
    (h₂ : ∀ ⦃g Y F⦄, s'.vac g Y F → u.Claim z e seed' g Y F) :
    s.Inverts s' Λ U e c :=
  fun _ _ _ _ _ _ _ v v' he =>
    h.compare (h₁ v) (h₂ v') he (hs.mono he)

end Ops

/-! ## Varying thresholds and rules -/

section

variable {r r' t t' : Layer} {Λ : KC} {U : Set K4}
variable {Ω : Set (K4 × K4)} {Q : MF → OH}
variable {e e' d d' : ℝ}

theorem Layer.Lip.weaken (h : Lip r r' Λ U e d) (he : e' ≤ e) (hd : d' ≤ d) :
    Lip r r' Λ U e' d' :=
  fun _ _ _ _ _ _ _ h₁ h₂ hg => (h h₁ h₂ hg).mono (by gcongr)

theorem Layer.Rec.weaken (h : Rec r U e d) (he : e' ≤ e) (hd : d' ≤ d) :
    Rec r U e' d' :=
  fun _ _ _ _ hr hF => (h hr hF).mono (by gcongr)

theorem Layer.Light.weaken (h : Light r r' U Ω Q e d) (he : e' ≤ e) (hd : d' ≤ d) :
    Light r r' U Ω Q e' d' :=
  fun _ _ _ _ _ _ _ h₁ h₂ hg => (h h₁ h₂ hg).mono (by gcongr)

theorem Layer.Lip.smaller (h : Lip r r' Λ U e d) (ht : t ≤ r) (ht' : t' ≤ r') :
    Lip t t' Λ U e d :=
  fun _ _ _ _ _ _ _ h₁ h₂ hg => h (ht _ _ _ h₁) (ht' _ _ _ h₂) hg

theorem Layer.Rec.smaller (h : Rec r U e d) (ht : t ≤ r) :
    Rec t U e d :=
  fun _ _ _ _ ht₁ hF => h (ht _ _ _ ht₁) hF

theorem Layer.Light.smaller (h : Light r r' U Ω Q e d) (ht : t ≤ r) (ht' : t' ≤ r') :
    Light t t' U Ω Q e d :=
  fun _ _ _ _ _ _ _ h₁ h₂ hg => h (ht _ _ _ h₁) (ht' _ _ _ h₂) hg

/-- Uniqueness for the effective density. -/
theorem Layer.Lip.uniq (h : Lip r r' Λ U e d) {g F F' : MF} {H H' : OH}
    (h₁ : r g F H) (h₂ : r' g F' H') :
    PriceOn U e (F - F') := by
  have hg : PriceOn U (e - d) (g - g) := by rw [sub_self]; exact .zero
  simpa only [sub_add_cancel, min_self, sub_sub_sub_cancel_right] using h h₁ h₂ hg

theorem Layer.Light.uniq (h : Light r r' U Ω Q e d) {g F F' : MF} {H H' : OH}
    (h₁ : r g F H) (h₂ : r' g F' H') :
    PriceOn Ω e (H - H') := by
  have hg : PriceOn U (e - d) (g - g) := by rw [sub_self]; exact .zero
  simpa only [sub_add_cancel, min_self, sub_sub_sub_cancel_right] using h h₁ h₂ hg

variable {i : Type} {s s' : Step i} {c : ℝ}

theorem Step.Lip.weaken (h : Lip s s' Λ U e d c)
    (he : e' ≤ e) (hd : d' ≤ d) (hc : c < d') :
    Lip s s' Λ U e' d' c where
  lt := hc
  inverts _ _ _ _ _ _ _ hs hs' ht := h.inverts hs hs' (ht.trans he)
  bound := h.bound
  taylor _ _ _ _ _ _ _ hs hs' hg hy t := (h.taylor hs hs' hg hy t).mono (by gcongr)

theorem Step.Rec.weaken (h : Rec s U e d c)
    (he : e' ≤ e) (hd : d' ≤ d) (hc : c < d') :
    Rec s U e' d' c where
  lt := hc
  recInv _ _ _ _ hs ht := h.recInv hs (ht.trans he)
  bound := h.bound
  small _ _ _ hs t := (h.small hs t).mono hd

theorem Step.Light.weaken (h : Light s s' U Ω Q e d) (he : e' ≤ e) (hd : d' ≤ d) :
    Light s s' U Ω Q e' d' := by
  intro g Y B J H g' Y' B' J' H' p v o v' o' hp hg hy hJ
  have hp' : p + d' - d ≤ p := by linarith only [hd]
  have he' : (p + d' - d) + d ≤ e := (sub_add_cancel ..).trans_le (hp.trans he)
  have ht := h v o v' o' he' (hg.mono hp') (hy.mono hp')
  rw [sub_add_cancel] at ht
  exact ht hJ

variable [Finite i] {prev prev' : Clock i → Layer}

/-- The pointwise order on layers is inclusion of certificates.
It's often used to relax tolerances in order to re-use an answer. -/
theorem more_mono (hv : s.vac ≤ s'.vac) (ho : s.opt ≤ s'.opt) (hp : prev ≤ prev') :
    more s prev ≤ more s' prev' :=
  fun _ _ _ ⟨Y, A, J, h⟩ => ⟨Y, A, J, { h with
    vac := hv _ _ _ h.vac
    opt := ho _ _ _ _ h.opt
    peel := fun t => hp t _ _ _ (h.peel t)
  }⟩

end

/-! ## Starting the tower -/

/-- The initial layer, with allowances for local errors in both operators.
Typically constructed from Bianchi, a bound on `F - E Λ g` and a
differentiation width. The divergence estimate is placed here directly,
so we do not have to carry those hypotheses through further steps. -/
def bare (Λ : KC) (U : Set K4) (Ω : Set (K4 × K4)) (Q : MF → OH) (e : ℝ) : Layer :=
  fun g F H =>
    PriceOn U e (F - E Λ g) ∧ PriceOn U e (div g F) ∧ PriceOn Ω e (H - Q g)

variable {Λ : KC} {U U' : Set K4} {Ω Ω' : Set (K4 × K4)} {Q : MF → OH}
variable {e e' d : ℝ}

theorem lip_bare :
    Layer.Lip (bare Λ U Ω Q e) (bare Λ U Ω Q e) Λ U e d :=
  fun _ _ _ _ _ _ _ h₁ h₂ _ => (h₁.1.sub h₂.1).mono (min_le_left ..)

theorem rec_bare :
    Layer.Rec (bare Λ U Ω Q e) U e d :=
  fun _ _ _ _ h _ => h.2.1.mono (min_le_left ..)

theorem light_bare :
    Layer.Light (bare Λ U Ω Q e) (bare Λ U Ω Q e) U Ω Q e d :=
  fun _ _ _ _ _ _ _ h₁ h₂ _ => (h₁.2.2.sub h₂.2.2).mono (min_le_left ..)

theorem bare_le (hu : U' ⊆ U) (hΩ : Ω' ⊆ Ω) (he : e' ≤ e) :
    bare Λ U Ω Q e ≤ bare Λ U' Ω' Q e' :=
  fun _ _ _ ⟨hf, hd, ho⟩ =>
    ⟨(hf.subset hu).mono he, (hd.subset hu).mono he, (ho.subset hΩ).mono he⟩

/-! ## Working with all the layers simultaneously -/

open Clocks
open Set

variable {α : Type} {ι : α → Type} [LinearOrder α] [Finite α]
  [∀ a, Finite (ι a)]

/-- Conditions on joint profiles certifying the whole tower:
`g` is the metric with all clocks present, before any means;
`A` is the corresponding density;
`H` are the Hamiltonians at all cuts.
-/
structure Joint (base : Clocks ι → Layer) (steps : (a : α) → Clocks ι → Step (ι a))
    (g A : GM ι) (H : Set α → GO ι) : Prop where
  start (θ) : base θ (freeze g θ) (freeze A θ) (freeze (H ∅) θ)
  regularY (a θ) : ∃ w, UniformZ w (focus a (proj a g) θ)
  regularA (a θ) : ∃ w, UniformZ w (focus a (before (Iio a) A) θ)
  vac (a θ) : (steps a θ).vac
    (freeze (before (Iic a) g) θ)
    (focus a (proj a g) θ)
    (focus a (proj a A) θ)
  opt (a θ) : (steps a θ).opt
    (freeze (before (Iic a) g) θ)
    (focus a (proj a g) θ)
    (focus a (H (Iio a)) θ)
    (freeze (H (Iic a)) θ)

variable {base base' : Clocks ι → Layer} {steps steps' : (a : α) → Clocks ι → Step (ι a)}
variable {g A : GM ι} {H : Set α → GO ι} {s : Set α}

private theorem pass_aux (h : Joint base steps g A H) (a : α) (θ : Clocks ι)
    (ih : ∀ v, tower base steps (Iio a) v (freeze (before (Iio a) g) v)
      (freeze (before (Iio a) A) v) (freeze (H (Iio a)) v)) :
    Pass (steps a θ) (fun t => tower base steps (Iio a) (Function.update θ a t))
      (freeze (before (Iic a) g) θ)
      (freeze (before (Iic a) A) θ)
      (freeze (H (Iic a)) θ)
      (focus a (proj a g) θ)
      (focus a (before (Iio a) A) θ)
      (focus a (H (Iio a)) θ) where
  regularY := h.regularY a θ
  regularA := h.regularA a θ
  mean_zero := (only_proj a g).mean_focus θ
  mean := by rw [mean_focus, before_Iic]
  vac := by
    rw [← focus_proj]
    exact h.vac a θ
  opt := h.opt a θ
  peel t := by
    rw [freeze_focus, ← (free_before (Iic a) g a le_rfl).freeze θ t,
      ← freeze_add, before_add_proj]
    exact ih _

theorem Joint.tower_at (h : Joint base steps g A H) (hs : IsLowerSet s) (θ : Clocks ι) :
    tower base steps s θ (freeze (before s g) θ)
      (freeze (before s A) θ) (freeze (H s) θ) := by
  induction s, hs using cutInduction generalizing θ with
  | empty =>
    rw [tower_empty, before_empty, before_empty]
    exact h.start θ
  | step a ih =>
    rw [tower_Iic]
    exact ⟨_, _, _, pass_aux h a θ ih⟩

theorem Joint.pass (h : Joint base steps g A H) (a : α) (θ : Clocks ι) :
    Pass (steps a θ) (fun t => tower base steps (Iio a) (Function.update θ a t))
      (freeze (before (Iic a) g) θ)
      (freeze (before (Iic a) A) θ)
      (freeze (H (Iic a)) θ)
      (focus a (proj a g) θ)
      (focus a (before (Iio a) A) θ)
      (focus a (H (Iio a)) θ) :=
  pass_aux h a θ (h.tower_at (isLowerSet_Iio a))

theorem tower_mono (hs : IsLowerSet s) (hb : base ≤ base')
    (hv : ∀ a ∈ s, ∀ θ, (steps a θ).vac ≤ (steps' a θ).vac)
    (ho : ∀ a ∈ s, ∀ θ, (steps a θ).opt ≤ (steps' a θ).opt) :
    tower base steps s ≤ tower base' steps' s := by
  induction s, hs using cutInduction with
  | empty => simpa only [tower_empty]
  | step a ih =>
    intro θ
    rw [tower_Iic, tower_Iic]
    exact more_mono (hv a le_rfl θ) (ho a le_rfl θ) fun _ =>
      ih (fun _ h => hv _ (le_of_lt h)) (fun _ h => ho _ (le_of_lt h)) _

end Raw

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
