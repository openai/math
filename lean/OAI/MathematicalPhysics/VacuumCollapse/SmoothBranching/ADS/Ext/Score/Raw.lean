module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Score.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawSkip
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Avg.OAverageRaw

/-!
# What to keep from elimination

Raw receipts and bills. A receipt describes a single elimination step;
a bill describes the whole elimination through a cut. The steps are
organized as a tree since slower clocks can affect faster prescriptions.

Each bill in a specified world describes a `Raw.Layer`, thus a relation
between the input metric and the effective density and Hamiltonian.
The world specifies the pricing parameters, aperture and Λ. Worlds can
change subject to weakening — the contents of a receipt or bill are
independent of the world.

We can compare answers given by like bills, through the precision of
the world. In particular, we can use the very same bills for different
calculations — even if they look very different as formal series.
And we can get agreement, to high cost, with just a portion of a bill,
if the remaining receipts are expensive enough.

This is used to peel clocks, recompute and pass between stages in
the construction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Score

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Set ZoomCalc Raw

variable [Zoom] {t : Tune}

/-! ## Worlds -/

/-- A regime for reading bills. -/
structure World where
  Λ : KC
  Ω : Avg.Port
  w : ℝ
  r : ℝ
  e : ℝ
  gain : ℝ

namespace World

variable (W : World)

structure OK : Prop where
  pos : 0 < W.w
  lt : W.w < W.gain
  reserve : W.gain + 10000 * W.w ≤ W.r
  wide : Avg.Wide W.w W.Ω
  lambda : Price (-W.w) W.Λ
  momentum (z) : z ∈ W.Ω → Price (-W.w) z.2

/-- `W` is more demanding than `V`. -/
structure Refines (V : World) : Prop where
  lambda : W.Λ = V.Λ
  sub : V.Ω ⊆ W.Ω
  w : W.w ≤ V.w
  r : V.r ≤ W.r
  e : V.e ≤ W.e

abbrev Views (U : Set K4) := MapsTo Prod.fst W.Ω U
abbrev Wide (U : Set K4) := Avg.Wide W.w U

def changeE (s : ℝ) : World := { W with e := s }

theorem Refines.refl : W.Refines W :=
  ⟨rfl, Subset.rfl, le_rfl, le_rfl, le_rfl⟩

theorem refines_changeE {s} (hs : s ≤ W.e) : W.Refines (W.changeE s) :=
  ⟨rfl, Subset.rfl, le_rfl, le_rfl, hs⟩

variable {W}

theorem OK.changeE (h : W.OK) (s) : (W.changeE s).OK :=
  ⟨h.pos, h.lt, h.reserve, h.wide, h.lambda, h.momentum⟩

theorem OK.gain_pos (h : W.OK) : 0 < W.gain := h.pos.trans h.lt

theorem Refines.trans {V X} (h : W.Refines V) (k : V.Refines X) : W.Refines X :=
  ⟨h.lambda.trans k.lambda, k.sub.trans h.sub, h.w.trans k.w, k.r.trans h.r, k.e.trans h.e⟩

end World

/-! ## Receipts and bills -/

/-- One step. Allows variation in the seed, through the cost of error.
`allow` is for checking actual recovery, including waste terms. -/
structure Receipt (i : Type) where
  pilot : Pilot i
  seed : MP i
  allow : MP i → Prop

/-- A bill is a tree of receipts, the last step at the root.
This is arranged so one can use the same bills in different tunes. -/
inductive Bill
  | base
  | push (keys : ℕ) (receipt : Receipt (Fin keys)) (inner : Clock (Fin keys) → Bill)

abbrev Receipts (t : Tune) :=
  (a : t.Note) → Clocks t.key → Receipt (t.key a)

namespace Receipts
variable (r : Receipts t)

def bill (u : Set t.Note) (θ : Clocks t.key) : Bill :=
  Clocks.fold
    (fun a f θ => .push _ (r a θ) fun z => f (Function.update θ a z))
    u (fun _ => Bill.base) θ

theorem bill_empty (θ) : r.bill ∅ θ = .base := by rw [bill, Clocks.fold_empty]

theorem bill_Iic (a θ) :
    r.bill (Iic a) θ =
    .push _ (r a θ) (fun z => r.bill (Iio a) (Function.update θ a z)) := by
  simp only [bill, Clocks.fold_Iic]

end Receipts

namespace Bill

abbrev Test := ⦃n : ℕ⦄ → Receipt (Fin n) → Prop

variable {P P' : Test}

/-- A condition on all receipts in a bill. -/
def All (P : Test) : Bill → Prop
  | .base => True
  | .push _ r b => P r ∧ ∀ z, (b z).All P

theorem all_base : base.All P := by rw [All]; trivial

theorem all_push {n r b} :
    (push n r b).All P ↔ P r ∧ ∀ z, (b z).All P := by rw [All]

theorem All.mono {b : Bill} (h : b.All P)
    (k : ∀ ⦃n : ℕ⦄ ⦃r : Receipt (Fin n)⦄, P r → P' r) :
    b.All P' := by
  induction b with
  | base => exact all_base
  | push n r b ih =>
    rw [all_push] at *
    exact ⟨k h.1, fun z => ih z (h.2 z)⟩

end Bill

theorem Receipts.all {P : Bill.Test} (r : Receipts t)
    {u} (hu : IsLowerSet u) (h : ∀ a ∈ u, ∀ θ, P (r a θ)) (θ) :
    (r.bill u θ).All P := by
  induction u, hu using Clocks.cutInduction generalizing θ with
  | empty => rw [bill_empty]; exact Bill.all_base
  | step a ih =>
    rw [bill_Iic, Bill.all_push]
    exact ⟨h a self_mem_Iic θ, fun _ => ih (fun x hx => h x (Iio_subset_Iic_self hx)) _⟩

/-! ## Vacuum answers at a receipt -/

namespace Receipt

variable {i : Type} (r : Receipt i) (W : World)

/-- Acceptable seeds. -/
structure Accepts (s : MP i) : Prop where
  allow : r.allow s
  price : Price W.e (s - r.seed)

/-- The vacuum conditions in an elimination step, with metric `g`,
oscillatory correction `Y` and oscillatory density `B`. -/
structure Vac [Finite i] (g : MF) (Y B : MP i) : Prop where
  gw : r.pilot.zone.gw g
  saneY : r.pilot.zone.saneY Y
  saneF : r.pilot.zone.saneF B
  strict : r.pilot.strict B
  fp : ∃ s, r.Accepts W s ∧ Y = s + r.pilot.ops.C Y - r.pilot.ops.T B
  patch (x) : Patch W.w g x
  uniform : UniformZ W.w g
  uniform_Y : UniformZ W.w Y
  uniform_B : UniformZ W.w B
  symm_Y (z) : (Y z).IsSymm
  symm_B (z) : (B z).IsSymm
  mean_Y : Clock.mean Y = 0
  mean_B : Clock.mean B = 0
  price : Price W.r Y
  bound : ∃ p, Price p B

variable {r W} {V : World} {s : MP i}

theorem Accepts.weaken (h : r.Accepts W s) (k : W.Refines V) : r.Accepts V s :=
  ⟨h.allow, h.price.mono k.e⟩

variable [Finite i] {g : MF} {Y B : MP i}

theorem Vac.weaken [RawTheory] (h : r.Vac W g Y B) (k : W.Refines V) :
    r.Vac V g Y B :=
  { h with
    fp := by obtain ⟨s, hs, e⟩ := h.fp; exact ⟨s, hs.weaken k, e⟩
    patch := fun x => (h.patch x).mono k.w
    uniform := h.uniform.mono k.w
    uniform_Y := h.uniform_Y.mono k.w
    uniform_B := h.uniform_B.mono k.w
    price := h.price.mono k.r }

theorem Vac.claim (h : r.Vac W g Y B) :
    r.pilot.ops.Claim r.pilot.zone W.e r.seed g Y B where
  gw := h.gw
  saneY := h.saneY
  saneF := h.saneF
  price := by
    obtain ⟨s, hs, e⟩ := h.fp
    nth_rw 1 [e]
    rw [sub_sub_sub_cancel_right, add_sub_add_right_eq_sub]
    exact hs.price

end Receipt

/-! ## Optical answers at a receipt -/

section
variable {i : Type} [Finite i]

namespace Receipt

variable (r : Receipt i) (W : World)

/-- Certifying the optical step, from `J` to `H`. -/
abbrev Claim (P : Avg.Passage i) (J : OP i) (H : OH) :=
  P.Claim W.Ω W.w W.r W.e r.pilot.device (r.pilot.guard W.Ω) J H

/-- The optical conditions. -/
structure Opt (g : MF) (J : OP i) (H : OH) : Prop where
  claim : ∃ P, r.Claim W P J H
  price_mean : PriceOn W.Ω W.r (Clock.mean J - Q g)
  price : PriceOn W.Ω W.r (H - Q g)
  shrinks : r.pilot.Shrinks

variable {r W} {V : World} {P : Avg.Passage i} {g : MF} {J : OP i} {H : OH}

theorem Claim.weaken (h : r.Claim W P J H) (shrinks : r.pilot.Shrinks) (k : W.Refines V) :
    r.Claim V P J H :=
  (h.restrict k.sub k.w k.r k.e).switch (fun _ _ => rfl) (fun _ _ _ _ => rfl)
    fun ℓ => shrinks k.sub (h.admitG ℓ)

theorem Opt.weaken (h : r.Opt W g J H) (k : W.Refines V) :
    r.Opt V g J H where
  claim := by obtain ⟨P, hP⟩ := h.claim; exact ⟨P, hP.weaken h.shrinks k⟩
  price_mean := (h.price_mean.subset k.sub).mono k.r
  price := (h.price.subset k.sub).mono k.r
  shrinks := h.shrinks

end Receipt

/-- Security property for optical comparisons at a pilot.
Does not necessarily pass to a less demanding world: the guard estimates
may depend on aperture size. -/
def Pilot.Lit (p : Pilot i) (W : World) : Prop :=
  ∀ g, p.zone.gw g → UniformZ W.w g → (∀ x, Patch W.w g x) →
    ∃ ε, 0 < ε ∧ (p.guard W.Ω).Secures W.Ω W.w ε p.device (Q g)

end

/-! ## Answers and weakening -/

abbrev Receipt.step {i : Type} [Finite i] (r : Receipt i) (W : World) : Step i where
  vac := r.Vac W
  opt g _ := r.Opt W g

variable {W V : World} {U : Set K4}

namespace Bill

/-- The effective layer described by a bill. -/
def layer (W : World) : Bill → Layer
  | .base => bare W.Λ univ W.Ω Q W.e
  | .push _ r b => more (r.step W) fun z => layer W (b z)

theorem layer_base (W) :
    base.layer W = bare W.Λ univ W.Ω Q W.e := by rw [layer]

theorem layer_push (n r b W) :
    (push n r b).layer W = more (r.step W) fun z => (b z).layer W := by rw [layer]

/-- Abbreviation to help type inference with the pass in a bill. -/
abbrev Pass {n} (r : Receipt (Fin n)) (b : Clock (Fin n) → Bill) (W : World) :=
  Raw.Pass (r.step W) fun z => (b z).layer W

variable {b : Bill} {g F : MF} {H : OH}

theorem weaken [RawTheory] (b : Bill) (k : W.Refines V) : b.layer W ≤ b.layer V := by
  induction b with
  | base =>
    rw [layer_base, layer_base, k.lambda]
    exact bare_le Subset.rfl k.sub k.e
  | push n r b ih =>
    rw [layer_push, layer_push]
    exact more_mono (fun _ _ _ h => Receipt.Vac.weaken h k)
      (fun _ _ _ _ h => Receipt.Opt.weaken h k) ih

theorem bareQ (h : b.layer W g F H) :
    PriceOn W.Ω (min W.e W.r) (H - Q g) := by
  cases b with
  | base =>
    rw [layer_base] at h
    exact h.2.2.mono (min_le_left ..)
  | push n r b =>
    rw [layer_push] at h
    obtain ⟨_, _, _, p⟩ := h
    exact (Receipt.Opt.price p.opt).mono (min_le_right ..)

namespace Pass

variable {n} {r : Receipt (Fin n)} {f : Clock (Fin n) → Bill} {Y A : MP (Fin n)} {J : OP (Fin n)}

theorem layer (p : Pass r f W g F H Y A J) :
    (push n r f).layer W g F H := by
  rw [layer_push]
  exact ⟨Y, A, J, p⟩

theorem vacuum (p : Pass r f W g F H Y A J) : r.Vac W g Y (Clock.osc A) := p.vac

theorem optical (p : Pass r f W g F H Y A J) : r.Opt W g J H := p.opt

theorem weaken [RawTheory] (p : Pass r f W g F H Y A J) (k : W.Refines V) :
    Pass r f V g F H Y A J :=
  { p with
    vac := p.vacuum.weaken k
    opt := p.optical.weaken k
    peel := fun z => (f z).weaken k _ _ _ (p.peel z) }

end Pass

end Bill

/-! ## Vacuum comparisons -/

namespace Pilot

variable {i : Type}

/-- Contraction property localized to a part of spacetime. -/
def Firm (p : Pilot i) (W : World) (U : Set K4) : Prop :=
  ∃ gain wt, p.ops.ContractsOn p.zone W.Λ U W.w gain wt

variable {p : Pilot i}

theorem Firm.weaken (h : p.Firm W U) (k : W.Refines V) : p.Firm V U := by
  obtain ⟨d, wt, h⟩ := h
  refine ⟨d, wt, ?_⟩
  rw [← k.lambda]
  exact h.weaken k.w le_rfl h.gain_pos

theorem OK.firm [Finite i] {c d} (h : p.OK W.Λ c d) (hc : c ≤ W.w) : p.Firm W univ :=
  ⟨_, _, Ops.contractsOn_univ_iff.mpr (h.contracts.weaken hc le_rfl h.contracts.gain_pos)⟩

end Pilot

namespace Receipt

variable {i : Type} [Finite i]

/-- The receipt recovers from divergence on this region.
Appropriate away from waste. -/
abbrev Clean (r : Receipt i) (W : World) (U : Set K4) :=
  (r.step W).RecInv U W.e W.w

/-- A pair of receipts is suitable for vacuum comparison.
Doesn't have to be symmetric (the left receipt is the one used for inversion). -/
abbrev VacMatch (r r' : Receipt i) (W : World) (U : Set K4) :=
  (r.step W).Lip (r'.step W) W.Λ U W.e W.gain W.w

/-- A pair of receipts is suitable for optical comparison. -/
abbrev OptMatch (r r' : Receipt i) (W : World) (U : Set K4) :=
  (r.step W).Light (r'.step W) U W.Ω Q W.e W.gain

structure Match (r r' : Receipt i) (W : World) (U : Set K4) : Prop where
  vac : r.VacMatch r' W U
  opt : r.OptMatch r' W U

variable {r r' : Receipt i}

/-- The vacuum equation, for comparison on a region. -/
structure Pays (r : Receipt i) (W : World) (U : Set K4) (Y B : MP i) : Prop where
  saneY : r.pilot.zone.saneY Y
  saneF : r.pilot.zone.saneF B
  price : Above U W.e (Y - (r.seed + r.pilot.ops.C Y - r.pilot.ops.T B))

theorem Vac.pays {g Y B} (h : r.Vac W g Y B) : r.Pays W U Y B :=
  ⟨h.saneY, h.saneF, priceOn_of_price h.claim.price⟩

variable [RawTheory]

theorem small (r : Receipt i) (hw : W.OK) (U) :
    (r.step W).Small U (fun _ => W.w) W.gain := by
  intro g Y B h x _
  change r.Vac W g Y B at h
  refine ⟨h.patch x, fun z => ⟨(h.uniform_Y.freeze z).hol x, fun y _ => h.symm_Y _, ?_⟩⟩
  exact fun y _ => (h.price.apply _).mono hw.reserve

theorem Clean.recovers (h : r.Clean W U) (hw : W.OK) :
    (r.step W).Rec U W.e W.gain W.w := by
  refine Step.rec_of_small hw.gain_pos hw.lt (r.small hw U) ?_ h
  intro g Y B hv
  obtain ⟨p, hp⟩ := Vac.bound hv
  exact ⟨p, priceOn_of_price hp⟩

theorem vacMatch_of_inverts (hw : W.OK) (hu : W.Wide U)
    (hi : (r.step W).Inverts (r'.step W) W.Λ U W.e W.w) :
    r.VacMatch r' W U :=
  Step.lip_of_small hw.gain_pos hw.lt (fun _ hx => ⟨hu _ hx, hw.lambda⟩)
    (r.small hw _) (r'.small hw _) hi

theorem vacMatch_of_pays (hw : W.OK) (hu : W.Wide U)
    (hf : r.pilot.Firm W U) (hp : ∀ ⦃g Y B⦄, r'.Vac W g Y B → r.Pays W U Y B) :
    r.VacMatch r' W U := by
  obtain ⟨_, _, hc⟩ := hf
  apply vacMatch_of_inverts hw hu
  intro g Y B g' Y' B' p hv hv' he hb hB
  have h : r.Pays W U Y B := Vac.pays hv
  have h' := hp hv'
  apply hc.estimate (Vac.gw hv) (hc.linear.subY h.saneY h'.saneY)
    (hc.linear.subF h.saneF h'.saneF) hb _ hB
  rw [hc.linear.C_sub h.saneY h'.saneY, hc.linear.T_sub h.saneF h'.saneF]
  have hdiff := h.price.sub h'.price
  rw [sub_sub_sub_comm, sub_sub_sub_comm (r.seed + _), add_sub_add_left_eq_sub] at hdiff
  exact hdiff.mono he

theorem vacMatch_of_pilot (hw : W.OK) (hu : W.Wide U)
    (hf : r.pilot.Firm W U) (h : r.pilot = r'.pilot)
    (hs : Above U W.e (r.seed - r'.seed)) :
    r.VacMatch r' W U := by
  obtain ⟨_, _, hc⟩ := hf
  apply vacMatch_of_inverts hw hu
  apply Ops.inverts_of_claim hc hs (fun _ _ _ => Vac.claim)
  rw [h]
  exact fun _ _ _ => Vac.claim

theorem VacMatch.refl (hw : W.OK) (hu : W.Wide U) (hf : r.pilot.Firm W U) :
    r.VacMatch r W U :=
  vacMatch_of_pays hw hu hf fun _ _ _ => Vac.pays

end Receipt

/-! ## Optical comparisons -/

theorem metricForm : Avg.MetricForm Q := fun _ _ => rfl

namespace World.OK

theorem room (h : W.OK) : Avg.Passage.Room W.Ω W.w W.r :=
  ⟨h.pos, h.wide, by linarith only [h.reserve, h.pos, h.lt]⟩

theorem gain_le (h : W.OK) : W.gain ≤ W.r - 100*W.w := by
  linarith only [h.reserve, h.pos]

end World.OK

namespace Receipt

variable {i : Type} [Finite i] {r r' : Receipt i}

theorem Vac.fit {g Y B} (h : r.Vac W g Y B) (U) :
    Avg.Passage.Fit U W.w W.r g Y :=
  ⟨fun x _ => h.patch x, h.mean_Y, h.uniform_Y.lifts, priceOn_of_price h.price⟩

theorem OptMatch.symm (h : r.OptMatch r' W U) : r'.OptMatch r W U :=
  fun _ _ _ _ _ _ _ _ _ _ _ hv' ho' hv ho he hg hy hi =>
    (h hv ho hv' ho' he hg.sub_symm hy.sub_symm fun z => (hi z).sub_symm).sub_symm

variable [Avg.PassageTheory]

/-- Optical comparison if right answers can be witnessed on the left. -/
theorem optMatch_of_claim (hw : W.OK) (hv : W.Views U)
    (hl : r.pilot.Lit W)
    (h : ∀ ⦃g J H⦄, r'.Opt W g J H → ∃ P, r.Claim W P J H) :
    r.OptMatch r' W U := by
  intro g Y B J H g' Y' B' J' H' p vx ox vx' ox' he hd hy hJ
  change r.Vac W _ _ _ at vx
  change r.Opt W _ _ _ at ox
  obtain ⟨P, hc⟩ := ox.claim
  obtain ⟨P', hc'⟩ := h ox'
  obtain ⟨ε, hε, hs⟩ := hl g vx.gw vx.uniform vx.patch
  exact hc.light hc' hw.room hv hw.momentum metricForm (vx.fit _) (Vac.fit vx' _)
    ox.price_mean hs hε hw.gain_pos.le hw.gain_le he hd hy hJ

theorem optMatch_of_switch (hw : W.OK) (hv : W.Views U)
    (hl : r.pilot.Lit W)
    (hχ : EqOn r'.pilot.device.χ r.pilot.device.χ W.Ω)
    (hm : ∀ j k, EqOn (r'.pilot.device.M j k) (r.pilot.device.M j k) W.Ω)
    (ha : ∀ ⦃f⦄, (r'.pilot.guard W.Ω).Admit W.Ω f → (r.pilot.guard W.Ω).Admit W.Ω f) :
    r.OptMatch r' W U := by
  apply optMatch_of_claim hw hv hl
  intro g J H ox
  obtain ⟨P, hc⟩ := ox.claim
  exact ⟨P, hc.switch hχ hm fun ℓ => ha (hc.admitG ℓ)⟩

theorem optMatch_of_pilot (hw : W.OK) (hv : W.Views U)
    (hl : r.pilot.Lit W) (h : r.pilot = r'.pilot) :
    r.OptMatch r' W U := by
  apply optMatch_of_claim hw hv hl
  intro g J H ox
  simpa only [Claim, h] using ox.claim

theorem OptMatch.refl (hw : W.OK) (hv : W.Views U) (hl : r.pilot.Lit W) :
    r.OptMatch r W U :=
  optMatch_of_pilot hw hv hl rfl

variable [RawTheory]

theorem match_of_pilot (hw : W.OK) (hu : W.Wide U) (hv : W.Views U)
    (hf : r.pilot.Firm W U) (hl : r.pilot.Lit W)
    (h : r.pilot = r'.pilot) (hs : Above U W.e (r.seed - r'.seed)) :
    r.Match r' W U :=
  ⟨vacMatch_of_pilot hw hu hf h hs, optMatch_of_pilot hw hv hl h⟩

theorem Match.refl (hw : W.OK) (hu : W.Wide U) (hv : W.Views U)
    (hf : r.pilot.Firm W U) (hl : r.pilot.Lit W) :
    r.Match r W U :=
  ⟨VacMatch.refl hw hu hf, OptMatch.refl hw hv hl⟩

end Receipt

/-! ## Comparing bills -/

namespace Bill

abbrev Clean (b : Bill) (W : World) (U : Set K4) :=
  b.All fun _ r => r.Clean W U

abbrev Firm (b : Bill) (W : World) (U : Set K4) :=
  b.All fun _ r => r.pilot.Firm W U

abbrev Lit (b : Bill) (W : World) :=
  b.All fun _ r => r.pilot.Lit W

abbrev VacMatch (b b' : Bill) (W : World) (U : Set K4) :=
  Layer.Lip (b.layer W) (b'.layer W) W.Λ U W.e W.gain

structure Match (b b' : Bill) (W : World) (U : Set K4) : Prop where
  lip : b.VacMatch b' W U
  light : Layer.Light (b.layer W) (b'.layer W) U W.Ω Q W.e W.gain

variable {b b' : Bill}

theorem Clean.recovers [RawTheory] (h : b.Clean W U) (hw : W.OK) :
    Layer.Rec (b.layer W) U W.e W.gain := by
  induction b with
  | base =>
    rw [layer_base]
    exact rec_bare.smaller (bare_le (subset_univ _) Subset.rfl le_rfl)
  | push n r b ih =>
    rw [layer_push]
    obtain ⟨hr, hi⟩ := all_push.mp h
    exact rec_more (Receipt.Clean.recovers hr hw) fun z => ih z (hi z)

theorem Firm.weaken (h : b.Firm W U) (k : W.Refines V) : b.Firm V U :=
  All.mono h fun _ _ h => Pilot.Firm.weaken h k

theorem VacMatch.symm (h : b.VacMatch b' W U) : b'.VacMatch b W U :=
  fun _ _ _ _ _ _ _ h₁ h₂ hd => (h h₂ h₁ hd.sub_symm).sub_symm

theorem Match.symm (h : b.Match b' W U) : b'.Match b W U :=
  ⟨h.lip.symm, fun _ _ _ _ _ _ _ h₁ h₂ hd => (h.light h₂ h₁ hd.sub_symm).sub_symm⟩

theorem Match.base : base.Match base W U := by
  constructor
  · rw [VacMatch, layer_base]
    exact lip_bare.smaller (bare_le (subset_univ _) Subset.rfl le_rfl)
      (bare_le (subset_univ _) Subset.rfl le_rfl)
  · rw [layer_base]
    exact light_bare.smaller (bare_le (subset_univ _) Subset.rfl le_rfl)
      (bare_le (subset_univ _) Subset.rfl le_rfl)

theorem VacMatch.base : base.VacMatch base W U := Match.base.lip

variable [RawTheory] {n} {r r' : Receipt (Fin n)} {f f' : Clock (Fin n) → Bill}

theorem VacMatch.push (hr : r.VacMatch r' W U) (h : ∀ z, (f z).VacMatch (f' z) W U) :
    (push n r f).VacMatch (push n r' f') W U := by
  rw [VacMatch, layer_push, layer_push]
  exact lip_more hr h

theorem Match.push (hr : r.Match r' W U) (h : ∀ z, (f z).Match (f' z) W U) :
    (push n r f).Match (push n r' f') W U := by
  refine ⟨VacMatch.push hr.vac (fun z => (h z).lip), ?_⟩
  rw [layer_push, layer_push]
  exact light_more hr.opt (fun z => (h z).light) hr.vac fun z => (h z).lip

theorem VacMatch.refl (hw : W.OK) (hu : W.Wide U) (h : b.Firm W U) :
    b.VacMatch b W U := by
  induction b with
  | base => exact VacMatch.base
  | push n r b ih =>
    obtain ⟨hr, hi⟩ := all_push.mp h
    exact VacMatch.push (Receipt.VacMatch.refl hw hu hr) fun z => ih z (hi z)

theorem Match.refl [Avg.PassageTheory] (hw : W.OK) (hu : W.Wide U) (hv : W.Views U)
    (hf : b.Firm W U) (hl : b.Lit W) :
    b.Match b W U := by
  induction b with
  | base => exact Match.base
  | push n r b ih =>
    obtain ⟨hr, hi⟩ := all_push.mp hf
    obtain ⟨hs, hj⟩ := all_push.mp hl
    exact Match.push (Receipt.Match.refl hw hu hv hr hs) fun z => ih z (hi z) (hj z)

end Bill

/-! ## Skipping -/

namespace Receipt

variable {i : Type} [Finite i]

/-- Condition for skipping a receipt. -/
abbrev Skippable (r : Receipt i) (W : World) (U : Set K4) :=
  (r.step W).LipSkip W.Λ U W.e W.gain W.w

variable {r : Receipt i}

theorem skippable [RawTheory] (hw : W.OK) (hu : W.Wide U)
    (hf : r.pilot.Firm W U) (hs : Above U W.e r.seed) :
    r.Skippable W U := by
  obtain ⟨_, _, hc⟩ := hf
  exact Step.lipSkip_of_small hw.gain_pos hw.lt (fun _ hx => ⟨hu _ hx, hw.lambda⟩)
    (r.small hw _) (Ops.invertsSkip_of_claim hc hs (fun _ _ _ => Vac.claim))

/-- Optical skipping; in particular, no lighting is needed. -/
theorem lightSkip [Avg.PassageTheory] (r : Receipt i) (hw : W.OK) (hv : W.Views U) :
    (r.step W).LightSkip U W.Ω Q W.e W.gain := by
  intro g Y B J H p vx ox
  obtain ⟨P, hc⟩ := Opt.claim ox
  intro he hy Z
  exact hc.light_skip hw.room hv hw.momentum metricForm (Vac.fit vx _)
    hw.gain_pos.le hw.gain_le he hy

end Receipt

namespace Bill

variable [SkipTheory] {n} {r : Receipt (Fin n)} {f : Clock (Fin n) → Bill} {b : Bill}

theorem VacMatch.skip (hr : r.Skippable W U) (h : ∀ z, (f z).VacMatch b W U) :
    (Bill.push n r f).VacMatch b W U := by
  rw [VacMatch, layer_push]
  exact lip_more_skip hr h

theorem Match.skip [Avg.PassageTheory] (hw : W.OK) (hv : W.Views U)
    (hr : r.Skippable W U) (h : ∀ z, (f z).Match b W U) :
    (Bill.push n r f).Match b W U := by
  refine ⟨VacMatch.skip hr (fun z => (h z).lip), ?_⟩
  rw [layer_push]
  exact light_more_skip (r.lightSkip hw hv) (fun z => (h z).light) hr fun z => (h z).lip

end Bill

/-! ## Price estimates for Q -/

section

variable {w s t' : ℝ} {m m' : KM} {p : K4}

theorem form_price (hm : Price s m) (hp : Price t' p) :
    Price (s + t' + t') (form m p) :=
  Price.sum fun i _ => Price.sum fun j _ => ((hm i j).mul (hp i).ofK).mul (hp j).ofK

theorem form_sub (m m' : KM) (p : K4) :
    form (m - m') p = form m p - form m' p := by
  simp only [form, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

private theorem price_det (hm : Price s m) : Price (4 * s) m.det := by
  rw [Matrix.det_apply]
  refine Price.sum fun σ _ => ?_
  have h : Price (4 * s) (∏ i, m (σ i) i) := by
    rw [show 4 * s = ∑ _ : Fin 4, s by simp]
    exact Price.prod fun i _ => hm (σ i) i
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ
  · rwa [hσ, one_smul]
  · rw [hσ, Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul]
    exact h.neg

private theorem low_det (hm : Logic.Background w m) : Low w m.det :=
  fun ⟨q, hq, hd⟩ => hm.lower ⟨q, hq, hd.re⟩

private theorem unit (hm : Logic.Background w m) : IsUnit m :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (low_det hm).ne_zero)

theorem price_inv (hw : 0 ≤ w) (hm : Logic.Background w m) : Price (-(5 * w)) m⁻¹ := by
  intro i j
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, Matrix.adjugate_apply, smul_eq_mul]
  rw [show -(5 * w) = -w + 4 * -w by ring]
  refine (low_det hm).inv.mul (price_det ?_)
  intro k l
  rw [Matrix.updateRow_apply]
  split
  · rw [Pi.single_apply]
    split
    · exact Price.one.mono (neg_nonpos.mpr hw)
    · exact Price.zero
  · exact hm.price _ _

theorem price_inv_sub (hw : 0 ≤ w) (hm : Logic.Background w m)
    (hm' : Logic.Background w m') (h : Price s (m - m')) :
    Price (s - 10 * w) (m⁻¹ - m'⁻¹) := by
  rw [Matrix.inv_sub_inv (iff_of_true (unit hm) (unit hm')),
      show s - 10 * w = -(5 * w) + s + -(5 * w) by ring]
  exact ((price_inv hw hm).mul h.sub_symm).mul (price_inv hw hm')

theorem Q_price_sub {g g' : MF} {z} (hw : 0 ≤ w)
    (hg : Logic.Background w (g z.1)) (hg' : Logic.Background w (g' z.1))
    (hp : Price (-w) z.2)
    (h : Price s (g z.1 - g' z.1)) :
    Price (s - 12 * w) (Q g z - Q g' z) := by
  rw [Q, Q, ← form_sub, show s - 12 * w = s - 10 * w + -w + -w by ring]
  exact form_price (price_inv_sub hw hg hg' h) hp

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Score
