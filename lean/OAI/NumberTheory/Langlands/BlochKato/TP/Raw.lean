module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Desire
public import OAI.NumberTheory.Langlands.BlochKato.TP.Prior
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Raw
public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Context

/-!
# Raw wire realizations on the two decks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP


open ArithmeticIntersections FundamentalCurve Filter Script

variable {B : Base} {T : Tower B}

namespace Desire

variable (d : Desire T)

/-- Priors generating the geometric wires. -/
def reserve (p : BigPole T.K) : Pole T.K := d.M - d.trunc p

@[simp] lemma reserve_large (p) : d.reserve (Pole.large p) = d.M - p := by simp [reserve]

@[simp] lemma width_reserve (p : BigPole T.K) :
    Pole.width (d.reserve p) = Pole.width d.M - Poles.width p := by simp [reserve]

lemma Takes.valid {d : Desire T} {p} (h : d.Takes p) : Pole.Valid d.q (d.reserve p) :=
  d.fits.diff h.fits h.le

lemma reserve_sub (p r : BigPole T.K) :
    d.reserve (p - r) = d.reserve p + d.trunc r := by
  rw [reserve, reserve, map_sub]
  abel

lemma reserve_pay (p : BigPole T.K) (r : Pole T.K) :
    d.reserve (p - Pole.large r) = d.reserve p + r := by simp [reserve_sub]

/-- Raw Y model. -/
def raw (y : Deck d.q) : Raw B.R.G (BigPole T.K) where
  Y := y.space
  w p := y.prior (d.reserve p)

variable [B.Valid] [T.Valid] [B.R.NeutralTensor] [SecondCountableTopology T.K] [PriorAPI]

lemma raw_rk {y : Deck d.q} (hy : y.w = Pole.width d.M) {p} (hp : d.Takes p) :
    rk ((d.raw y).w p) = max (Poles.width p) 0 := by
  change rk (y.prior _) = _
  rw [y.prior_rk (hy.symm ▸ d.width_pos.le) hp.valid, hy, width_reserve, sub_sub_cancel]

namespace Rises

variable {I : Type} {d : I → Desire T}

omit [B.Valid] [T.Valid] [B.R.NeutralTensor] [SecondCountableTopology T.K] [PriorAPI] in
lemma reserve_inf {l : Filter I} (h : Rises l d) (p r : BigPole T.K) :
    ∀ᶠ i in l, (d i).reserve (p ⊓ r) = (d i).reserve p ⊔ (d i).reserve r := by
  filter_upwards [h.trunc_inf p r] with i hi
  simp only [reserve, hi, sub_inf]

lemma sound {U : UFrame I} (h : Rises U.f d) {y : ∀ i, Deck (d i).q}
    (hy : ∀ i, (y i).w = Pole.width (d i).M) :
    Raw.Sound U (fun p ↦ max (Poles.width p) 0) (fun i ↦ (d i).raw (y i)) where
  inf p r := by
    filter_upwards [h.takes p, h.takes r, h.reserve_inf p r] with i hp hr he
    simp only [raw, he]
    exact (y i).prior_sup ((hy i).symm ▸ (d i).width_pos.le) hp.valid hr.valid
  vol p := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h.takes p] with i hi
    exact ((d i).raw_rk (hy i) hi).symm

end Rises
end Desire

section shutters

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]

/-- Cuts opposite to nonnegative anchors through Artin quotients. -/
def shutters : Sublattice (Anchor K) where
  carrier := {a | a ≤ 0 ∧ ∀ᶠ F in atTop, OnLevel (LieQuotient.artin K F) a}
  supClosed' _ hp _ hr := ⟨sup_le hp.1 hr.1, (hp.2.and hr.2).mono fun _ h ↦
    h.1.map₂ h.2 max⟩
  infClosed' _ hp _ hr := ⟨inf_le_of_left_le hp.1, (hp.2.and hr.2).mono fun _ h ↦
    h.1.map₂ h.2 min⟩

instance : OrderTop (shutters K) where
  top := ⟨0,le_rfl, Eventually.of_forall fun _ _ _ _ ↦ rfl⟩
  le_top a := a.2.1

/-- Anchor cuts used on marker wires. -/
def Shutters : Twist.Anch where
  carrier := shutters K
  width a := Anchor.width a.1
  mono _ _ h := Anchor.width_mono h
  width_top := map_zero _

namespace Shutters

variable {K}

/-- Depth (reading a shutter as a requested prior). -/
def depth (a : Shutters K) : Anchor K := -a.1

lemma nonneg (a : Shutters K) : 0 ≤ depth a := neg_nonneg.mpr a.2.1

@[simp] lemma width (a : Shutters K) : Anchor.width (depth a) = -(Shutters K).width a :=
  map_neg _ _

lemma levels (a : Shutters K) : ∀ᶠ F in atTop, OnLevel (LieQuotient.artin K F) (depth a) :=
  a.2.2.mono fun _ h ↦ h.map (- ·)

@[simp] lemma depth_top : depth (⊤ : Shutters K) = 0 := neg_zero

@[simp] lemma depth_inf (a b : Shutters K) : depth (a ⊓ b) = depth a ⊔ depth b :=
  neg_inf a.1 b.1

@[simp] lemma depth_le_depth (a b : Shutters K) : depth a ≤ depth b ↔ b ≤ a :=
  neg_le_neg_iff (a := a.1) (b := b.1)

def make {F : GField} {a : Anchor K} (ha : 0 ≤ a) (hl : OnLevel (LieQuotient.artin K F) a) :
    Shutters K :=
  ⟨-a, neg_nonpos.mpr ha, (eventually_ge_atTop F).mono fun _ h ↦
    ((hl.mono (LieQuotient.artin_mono K h)).map (- ·))⟩

@[simp] lemma depth_make {F : GField} {a : Anchor K} (ha : 0 ≤ a)
    (hl : OnLevel (LieQuotient.artin K F) a) : depth (make ha hl) = a :=
  neg_neg _

end Shutters
end shutters

namespace Desire

variable (d : Desire T)

/-- Marker level. -/
abbrev markerLevel := LieQuotient.artin T.K d.F

/-- Marker priors. -/
def preload (p : Twist.WPin (Shutters T.K)) : Pole T.K :=
  (d.pin - p.1, Shutters.depth p.2)

/-- Raw marker model. -/
def rawMarker (x : Deck d.markerLevel) : Raw B.R.G (Twist.WPin (Shutters T.K)) where
  Y := x.space
  w p := x.prior (d.preload p)


@[simp] lemma preload_top (p : Pin) :
    d.preload (p,⊤) = Pole.pin T.K (d.pin - p) := Prod.ext rfl Shutters.depth_top

lemma preload_add (p : Pin) (a : Shutters T.K) :
    d.preload (p,a) = d.preload (p,⊤) + Pole.anchor (Shutters.depth a) := by
  rw [preload_top]; exact Prod.ext (add_zero _).symm (zero_add _).symm

lemma width_preload (p : Twist.WPin (Shutters T.K)) :
    Pole.width (d.preload p) = Pin.width d.pin - Twist.wWidth p := by
  change Pin.width (d.pin - p.1) + Anchor.width (Shutters.depth p.2) = _
  rw [Shutters.width, Twist.wWidth, map_sub]
  abel

namespace Rises

variable {I : Type} {l : Filter I} {d : I → Desire T} (h : Rises l d)
include h

lemma preload (p : Twist.WPin (Shutters T.K)) :
    ∀ᶠ i in l, Pole.Valid (d i).markerLevel ((d i).preload p) := by
  filter_upwards [h.above_pin p.1, h.F.eventually p.1.eventually_galois,
    h.F.eventually (Shutters.levels p.2)] with i h₁ h₂ h₃
  exact ⟨⟨⟨_, le_rfl, (d i).through.sub h₂⟩, h₃⟩,
    sub_nonneg.mpr h₁, Shutters.nonneg _⟩


lemma marker_vol [B.Valid] [T.Valid] [B.R.NeutralTensor] [SecondCountableTopology T.K]
    [PriorAPI] {x : ∀ i, Deck (d i).markerLevel}
    (hx : ∀ i, (x i).w = Pin.width (d i).pin)
    (p : Twist.WPin (Shutters T.K)) :
    ∀ᶠ i in l, rk (((d i).rawMarker (x i)).w p) = max (Twist.wWidth p) 0 := by
  filter_upwards [h.preload p] with i hi
  change rk ((x i).prior _) = _
  rw [(x i).prior_rk ((hx i).symm ▸ (d i).pin_width_pos.le) hi, hx,
    width_preload, sub_sub_cancel]

end Rises
end Desire
end OAI.NumberTheory.Langlands.BlochKato.TP
