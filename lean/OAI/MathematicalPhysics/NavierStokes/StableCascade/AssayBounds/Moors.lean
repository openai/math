module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PortObservation.Reads
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AssayBounds.Ticket
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Tests.Insertion
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RegularStages.Game
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.WakeConstruction.Receipt
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-!
## Velocity prices in free space

`water` specifies where sharp velocity charges are to be tested on the Main
intrinsic velocity history, in **fixed** chamber coordinates, before time
one. Later this is chosen to include requested clear regions.
-/

namespace StableCascade.AssayBounds
open Analysis.AsymptoticField Set PortObservation PressureFeedback
open scoped FastCol

variable [Scale]

class Sea where
  water : Hyper ℝ → Set AsymptoticVector3

export Sea (water)

variable [pr : Params]

/-- Separated price, testing in the specified region `water`. -/
def Sep [Sea] (b : Tape) (C : ℝ) : Prop :=
  ∀ t ∈ Ico (0 : Hyper ℝ) 1, ∀ x ∈ water t, ‖SolX.evalLift (b t) x‖ ≤ C

/-!
## Fares for Main emissions

For GI.h. Ordinary, clean, short-tail, actuator, and
through-test-window prices. These are on **velocity contributions**
(tapes) before the geometric and direct port terms of the column.

`posted`: basis prices required for assay on pure
probes. `collected`: prices after assembly/linear combinations.
`Take` alone is unweighted; `Debt` is for cancellation with direct transfer.
-/

/-- Costs at four kinds of observations; see `Take`. -/
structure Fare where
  outer : ℝ
  inner : ℝ
  tag : ℝ
  sea : ℝ

/-- Through Air probes and deep-input Fire. -/
abbrev cooled := Real.exp (-0.8 * HarmonicTransfer.Ex.N)

abbrev Fare.air (r : Fare) : Fare := {r with inner := cooled}
abbrev Fare.short (r : Fare) : Fare := {r with outer := cooled}

abbrev posted : Fare :=
  ⟨PressureLaw.cost 556, (PressureLaw.cost 584)⁻¹, PressureLaw.peak 0.613, PressureLaw.cost 898.1⟩

abbrev collected : Fare :=
  ⟨Ball.price, (PressureLaw.cost 582)⁻¹, PressureLaw.peak 0.62, PressureLaw.cost 898.3⟩

open Classical in
/-- A larger allowance on tags. -/
def toll (cost tag : ℝ) (t : Hyper ℝ) :=
  if PressureLaw.Tag t.col (PressureLaw.peak (-0.97)) then max cost tag else cost

/-- Claims for tape `Y`. On actuator columns we price the
`inside` contribution only modulo a signal `award`. -/
structure Take [Sea] (r : Fare) (Y : Tape) (award : Hyper ℝ → PortJet := 0) : Prop where
  outer : ∀ t ∈ Age.life, ‖outside Y t‖ ≤ toll r.outer r.tag t
  inner : ∀ t ∈ cavity, ‖inside Y t - award t‖ ≤ toll r.inner r.tag t
  sep : Sep Y r.sea

/-- Weighted outer (no tag allowance), or strengthened unweighted
with 1 as the weight. -/
def Glow (g : Hyper ℝ → ℝ) (Y : Tape) (C : ℝ) : Prop :=
  ∀ t ∈ Tests.I, g t * ‖outside Y t‖ ≤ C

/-- Cancellation on cavity, in parent time. -/
def Debt (Y : Tape) (h : Ribbon) (z : ℝ) : Prop :=
  MCad.IILe 1 Age.last (inside Y + down h) z

/-!
## Response prices
-/

section
open FrameRegistration RegularStages Tests

/-- Early part of probe: narrow field and pre-cut viscosity. Can
be paired with a cargo perturbation (`Moored.ash`). -/
structure Ash (a : Fields) (ρ : 𝓡) : Prop where
  off : EqOn a 0 (Ico 0.13 (0.1465 : Tm))ᶜ
  norm : ‖a‖ ≤ PressureLaw.cost 693
  visc : ‖ρ‖ ≤ PressureLaw.cost 693

abbrev small := Real.exp (-0.004 * Expo.visc)
abbrev shadow := Real.exp (-0.005 * Expo.visc)

/-- Probe for dilation (x column), accounting for missing fields, viscosity,
and exterior evaluation geometry. -/
structure Moon (a : Fields) (ρ : 𝓡) (c : Trail) (m : 𝓡) : Prop where
  off : EqOn a 0 (Ico fall Age.last)ᶜ
  norm : ‖a‖ ≤ small
  visc : ‖ρ‖ ≤ shadow
  clip : EqOn c 0 cavityᶜ
  center : ‖c‖ ≤ small
  len : ‖m‖ ≤ small

/-- Early cancelling remainder in the k column. See also `Spray` (late). -/
abbrev Foam [Cuts] (g : Tm → ℝ) (a : Fields) : Prop :=
  Witness foamStart foamEnd g a

/-- Tracing the smooth proxy (clamped to duration). -/
def model (b : Proxy) : Fields :=
  MCad.ofCurve 0 Age.C.last b

section Late
variable [Cuts] [Weight]

/-- Agree when in use. -/
def Depth (D : 𝓡 → ℝ) : Prop :=
  ∀ t ∈ Icc ti right, D t.col = R13 t

/-- Amplified portion before v. -/
def curb (a : Fields) : Fields :=
  cpowN (pr.B 890) • MCad.segment ti tv a

/-- Amplified portion from v within I. -/
def sleeve (a : Fields) : Fields :=
  cpowN (pr.B 885) • MCad.segment tv right a

/-- Tapered narrow offset probe (x column). The pointwise zero at the graph switch
matters (and can make sense even on rough inputs). -/
structure Sun (a : Fields) : Prop where
  off : EqOn a 0 Iᶜ
  bound (t : Tm) : G t * ‖a t‖ ≤ 1
  pin : a tg = 0
  curb (D) : Depth D → ∃ b, Sewn D ti tv (curb a) b
  sleeve (D) : Depth D → ∃ b, Sewn D tv right (sleeve a) b

/-- Priced via an amplified ticket (k column, weighted).
No price condition on continuation. -/
structure Washed (a : Fields) : Prop where
  off : EqOn a 0 (Ico tv Age.last)ᶜ
  sleeve (D) : Depth D → ∃ b, Wash D tv (sleeve a) b

end Late

/-- Price in ToMain and packet units. -/
abbrev cargo (n : ℝ) := Real.exp (Expo.visc + n * Expo.memOrd)

variable [Width]

abbrev Current := CascadeTransport.Direct .pass ×ₚ Feed ×ₚ ControllerOperation.Z Width.panel
abbrev Response := Current.X →L[𝓡] Tape

/-- Pure climate response. -/
def drift (T : Response) (f : Feed.X) : Tape :=
  T (0, f, 0)

/-- Clock receipt with cavity derivative tape `b'`. -/
def Clocked [Score] (T : Response) (b' : Tape) : Prop :=
  ∀ f d, Clock f d →
    EqOn (drift T f) 0 cavityᶜ ∧
      ∀ t ∈ cavity, drift T f t = shift d t • b' t

/-- Pure actuator response at measured gain. -/
def drive (T : Response) (g : (ControllerOperation.Meter Width.panel).X) (u : U) : Tape :=
  T (0, 0, cmat g u)

variable [Instrument]

def award (u : U) (t : Tm) : FieldsAt := beta u (Age.up t)

variable [Sea] [Cuts] [Weight] [Anchor]

/-- Receipts on pure probes of the linearized response. -/
structure Moored (T : Response) (g : (ControllerOperation.Meter Width.panel).X) : Prop where
  quiet {f} (hf : Quiet f) (e) :
    ∀ t ∈ Ico 0 left, T (0, f, e) t = 0
  ash {v a ρ} : ‖v‖ ≤ cargo 5.3 → Ash a ρ →
    Take posted (T (v, narrow a ρ, 0)) ∧ Glow 1 (T (v, narrow a ρ, 0)) posted.outer
  foam {a} : Foam 1 a → Take posted (drift T (wide a))
  foam_glow {a} : Foam G a → Glow G (drift T (wide a)) posted.outer

  air {a b} : Air a b →
    Take posted.air (drift T (wide a)) ∧
      Debt (drift T (wide a)) (model b) posted.inner
  fire {a b} : Fire a b 1 → Take posted (drift T (singular a))
  short {a b} : Fire a b cheapFire → Take posted.short (drift T (singular a))
  spray {a b} : Spray tb a b → Take posted (drift T (wide a))
  wash {a} : Washed a → Glow G (drift T (wide a)) posted.outer
  sun {a} : Sun a →
    Take posted (drift T (narrow a)) ∧ Glow G (drift T (narrow a)) posted.outer
  moon {a ρ c m} : Moon a ρ c m →
    Take posted (drift T (moon a ρ c m)) ∧ Glow G (drift T (moon a ρ c m)) posted.outer
  lion {u} : ‖u‖ ≤ 1 →
    Take posted (drive T g u) (award u) ∧ Glow G (drive T g u) posted.outer

end

/-!
## Specifying the response by tangent witnesses
-/

section
open RegularStages CapsuleExposure

variable [Width] [Activation.Screens]
    [AmbientField.StageMaps] [Gates] [WakeConstruction.Palette] [Activation.Engine]

abbrev spinOut (f : Film) : Fax.X :=
  f.enter2.val + f.flash2.val + f.brush.l.val

/-- Witness condition on the response. Between the atmosphere
and activation stages use Brush.Spin for the writing stages. -/
def OnReed (m : Mode) (f : Film) (T : Response) : Prop :=
  ∀ c : Current.X, ∃ ds dw dp dk db,
    AmbientField.StageMaps.main.At ⦗(f.feed.val, c.2.1), 0⦘ ⦗(f.sky.val, ds), (f.air.r.val, dw)⦘ ∧
    WakeConstruction.Spin m.main f.z.val (f.sky.val, ds) (f.land2.val, c.1)
      c.2.2 (spinOut f, dp) (f.brush.r.val, dk) ∧
    Activation.Engine.run.At ⦗(f.brush.r.val, dk), (f.air.r.val, dw)⦘ (f.burn.val, db) ∧
    T c = SmTime.trace (dp + db)

end

/-! ## Fare algebra -/

section
variable {A B X Y : ℝ} {t : Hyper ℝ}

lemma toll_mono (h : A ≤ B) (k : X ≤ Y) : toll A X t ≤ toll B Y t := by
  unfold toll
  split
  · exact max_le_max h k
  · exact h

lemma pay_toll {d : ℝ} (hd : 0 ≤ d) (h : d * A ≤ B) (k : d * X ≤ Y) :
    d * toll A X t ≤ toll B Y t := by
  unfold toll
  split
  · rw [mul_max_of_nonneg _ _ hd]
    exact max_le_max h k
  · exact h

end

variable {Y Z : Tape}

section Weighted
variable {g : Hyper ℝ → ℝ} {C D : ℝ}

lemma Glow.mono (h : Glow g Y C) (e : C ≤ D) : Glow g Y D :=
  fun t ht => (h t ht).trans e

lemma Glow.add (h : Glow g Y C) (k : Glow g Z C) (hn : ∀ t, 0 ≤ g t) :
    Glow g (Y + Z) C := by
  intro t ht
  rw [map_add, MCad.add_apply]
  trop [hn t, h t ht, k t ht]

lemma Glow.smul (h : Glow g Y C) (c : 𝓡) : Glow g (c • Y) (‖c‖ * C) := by
  intro t ht
  rw [map_smul, MCad.smul_apply, norm_smul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h t ht) (norm_nonneg _)

end Weighted

variable [Sea] {r s : Fare} {a : Hyper ℝ → PortJet}

lemma Sep.add {C} (h : Sep Y C) (k : Sep Z C) : Sep (Y + Z) C := by
  intro t ht x hx
  rw [MCad.add_apply, SolX.evalLift_add (by decide)]
  exact um_add (h t ht x hx) (k t ht x hx)

lemma Sep.smul {C D} (h : Sep Y C) (c : 𝓡) (e : ‖c‖ * C ≤ D) :
    Sep (c • Y) D := by
  intro t ht x hx
  rw [MCad.smul_apply, SolX.evalLift_smul (by decide), norm_smul]
  exact (mul_le_mul_of_nonneg_left (h t ht x hx) (norm_nonneg _)).trans e

namespace Take

lemma mono (h : Take r Y a) (ho : r.outer ≤ s.outer) (hi : r.inner ≤ s.inner)
    (ht : r.tag ≤ s.tag) (hs : r.sea ≤ s.sea) :
    Take s Y a where
  outer t hh := (h.outer t hh).trans (toll_mono ho ht)
  inner t hh := (h.inner t hh).trans (toll_mono hi ht)
  sep t hh x hx := (h.sep t hh x hx).trans hs

lemma inside_le (h : Take r Y) (t) (ht : t ∈ cavity) :
    ‖inside Y t‖ ≤ toll r.inner r.tag t := by
  simpa only [Pi.zero_apply, sub_zero] using h.inner t ht

lemma add (h : Take r Y) (k : Take r Z) : Take r (Y + Z) where
  outer t ht := by
    rw [map_add, MCad.add_apply]
    exact um_add (h.outer t ht) (k.outer t ht)
  inner t ht := by
    rw [Pi.zero_apply, sub_zero, map_add, MCad.add_apply]
    exact um_add (h.inside_le t ht) (k.inside_le t ht)
  sep := h.sep.add k.sep

lemma smul (h : Take r Y) (c : 𝓡)
    (ho : ‖c‖ * r.outer ≤ s.outer) (hi : ‖c‖ * r.inner ≤ s.inner)
    (ht : ‖c‖ * r.tag ≤ s.tag) (hs : ‖c‖ * r.sea ≤ s.sea) :
    Take s (c • Y) where
  outer t hh := by
    rw [map_smul, MCad.smul_apply, norm_smul]
    exact (mul_le_mul_of_nonneg_left (h.outer t hh) (norm_nonneg _)).trans
      (pay_toll (norm_nonneg _) ho ht)
  inner t hh := by
    rw [Pi.zero_apply, sub_zero, map_smul, MCad.smul_apply, norm_smul]
    exact (mul_le_mul_of_nonneg_left (h.inside_le t hh) (norm_nonneg _)).trans
      (pay_toll (norm_nonneg _) hi ht)
  sep := h.sep.smul c hs

variable [HarmonicTransfer.FarApart]

lemma collect (h : Take posted Y a) : Take collected Y a := by
  apply h.mono <;> trop []

lemma collect_smul (h : Take posted Y) :
    Take collected (cpowN (pr.B 548) • Y) := by
  apply h.smul <;> trop []

end Take
end StableCascade.AssayBounds

end

end OAI.MathematicalPhysics.NavierStokes
