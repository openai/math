module

public import OAI.NumberTheory.BSD.RADCOM.C07.E.Trials.Cell
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.BoxBasic
public import OAI.NumberTheory.BSD.RADCOM.Cat.ProjectorDefs

/-!
# Trial decoding specification

The concrete outputs (`Cell.mask`, `Cell.proj`, `Cell.law`) are deterministic
functions of the cell, defined using epsilon choice for a joint measure and phase
satisfying moment identities. The `Decoder` service asserts properties of these
functions for good cells.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Quaternion RealInnerProductSpace symmDiff

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Sheet OAI.NumberTheory.HeckeWeil.AR

abbrev Zraw := ℝ × ℍ
abbrev Sample := Zraw × ℝ

/-- Forget phase. -/
def base (s : Sample) : ℝ × ℝ := (s.1.1, s.2)

section Model

/-! Internal constructions. -/

abbrev Ω := Bit → Bool
def event (e : Expr) : Set Ω :=
  {ω | e.interpret fun i => ω i = true}

def successInd (t : Trial) (i : Fin 4) (s : Bool) : Ω → ℝ :=
  (event (success t i s)).indicator (fun _ => 1)

def Cell.V {C : Sheet} (c : Cell C) (t : Trial) (ω : Ω) : ℍ :=
  ∑ i, (c.w t.n).signal (fun s => successInd t i s ω) • axis i

structure Stage where
  μ : Measure Ω
  coord : Ω → ℝ × ℝ

structure Model extends Stage where
  g : Ω → ℍ

instance : Inhabited Model := ⟨⟨⟨0, 0⟩, 0⟩⟩

def Model.label (m : Model) (ω : Ω) : Sample :=
  (((m.coord ω).1, m.g ω), (m.coord ω).2)

namespace Cell
variable {C : Sheet} [C.Length] (c : Cell C)

structure StageLaws (m : Stage) : Prop where
  finite : IsFiniteMeasure m.μ
  realize (e : Expr) : m.μ.real (event e) = c.mass (c.kern e)
  coord_law : MeasurePreserving m.coord m.μ (volume.restrict (rect c.box))
  coord_mem (ω : Ω) :
    m.coord ω ∈ Icc c.box.lo c.box.hi ×ˢ Icc 0 c.box.h
  coord_ae {A} (ha : A ≤ c.box) : (m.coord ⁻¹' rect A) =ᵐ[m.μ] event (clock A)

structure Laws (m : Model) : Prop extends c.StageLaws m.toStage where
  measurable_g : Measurable m.g
  bounded_g : Bornology.IsBounded (range m.g)
  second {r : ℝ × ℝ → ℝ} (hr : Continuous r) :
    ∫ ω, r (m.coord ω) * ‖m.g ω‖^2 ∂m.μ = ∫ ω, r (m.coord ω) ∂m.μ
  mixed {t} (ht : c.Legal t) {r : ℝ × ℝ → ℝ} (hr : Continuous r) :
    ∫ ω, r (m.coord ω) * ⟪m.g ω, c.V t ω⟫ ∂m.μ =
      ∫ ω, r (m.coord ω) * d t.e t.l (m.coord ω) ∂m.μ

def model : Model := Classical.epsilon c.Laws

def μ : Measure Ω := c.model.μ

def Represents (E : Set Ω) (X : C.Cut) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ e, c.μ.real (event e ∆ E) < ε ∧ dist (c.kern e) X < ε

def cut (E : Set Ω) : C.Cut := Classical.epsilon (c.Represents E)

def maskEvent (M : Set Zraw) : Set Ω :=
  (fun ω => (c.model.label ω).1) ⁻¹' M

end Cell
end Model

/-! Outputs. -/

namespace Cell

variable {C : Sheet} [C.Length] (c : Cell C)

/-- Kernel (primal cut) of the phase mask. -/
def mask (M : Set Zraw) : C.Cut := c.cut (c.maskEvent M)

def projAux (M : Set Zraw) : {p : C.Arr // p :ₒ c.host ⟶ c.host} :=
  let : Nonempty {p : C.Arr // p :ₒ c.host ⟶ c.host} :=
    ⟨⟨c.host.id, ⟨rfl, rfl⟩⟩⟩
  Classical.epsilon fun p =>
    p.1.ProjOn c.host (c.mask Mᶜ) ∧ p.1.ker = c.mask M

/-- Phase projector. -/
def proj (M : Set Zraw) : C.Arr := (c.projAux M).1

lemma proj_on (M : Set Zraw) : c.proj M :ₒ c.host ⟶ c.host := (c.projAux M).2

/-- Phase law (joint measure in log-frequency, quaternion and age). -/
def law : Measure Sample := c.μ.map c.model.label

/-- Signed moment of masked success cuts. -/
def response (t : Trial) (M : Set Zraw) : ℍ :=
  ∑ i, (c.w t.n).signal (fun s => c.mass (c.mask M ⊔ c.win t i s)) • axis i

/-- Positivity hypothesis for calibration at a trial. -/
def PSD (t : Trial) : Prop :=
  ∀ ⦃M : Set Zraw⦄, MeasurableSet M → ∀ (r : ℝ) (q : ℍ),
    0 ≤ (∫ s in Prod.fst ⁻¹' M, Real.exp s.1.1 * D t.e t.l (base s) ∂c.law) * r^2
      - 2 * r * ⟪q, c.response t M⟫
      + (∫ s in Prod.fst ⁻¹' M, D t.e t.l (base s) ∂c.law) * ‖q‖^2

structure Decoded : Prop where
  proj_spec {M} (h : MeasurableSet M) : (c.proj M).ProjOn c.host (c.mask Mᶜ)
  ker_proj {M} (h : MeasurableSet M) : (c.proj M).ker = c.mask M
  proj_univ : c.proj univ = c.host.id
  proj_compl {M} (h : MeasurableSet M) : c.proj Mᶜ = c.host.id - c.proj M
  proj_inter {M N} (h : MeasurableSet M) (h' : MeasurableSet N) :
    c.proj (M ∩ N) = c.proj M ⊚ c.proj N
  map_kern {M} (h : MeasurableSet M) (e : Expr) :
    (c.proj M).map (c.kern e) ≤ c.kern e
  finite : IsFiniteMeasure c.law
  bounded : ∃ K : Set Sample, IsCompact K ∧ ∀ᵐ s ∂c.law, s ∈ K
  base_law : MeasurePreserving base c.law (volume.restrict (rect c.box))
  len_proj {M} (h : MeasurableSet M) :
    len (c.proj M) = c.ρ * c.law.real (Prod.fst ⁻¹' M)
  mass_clock {M} (h : MeasurableSet M) {A : Box} (ha : A ≤ c.box) :
    c.mass (c.mask M ⊔ c.clk A) = c.law.real ((Prod.fst ⁻¹' M) ∩ base ⁻¹' rect A)
  mask_limit {M} (h : MeasurableSet M) : c.mask M ∈ closure (range c.kern)
  calibration {t} (ht : c.Legal t) (hp : c.PSD t) {M} (h : MeasurableSet M) :
    c.response t M =
      ∫ s in Prod.fst ⁻¹' M, d t.e t.l (base s) • s.1.2 ∂c.law
  unit {t} (ht : c.Legal t) (hp : c.PSD t) (he : t.l * c.box.h < t.e) :
    ∀ᵐ s ∂c.law, ‖s.1.2‖ = 1

end Cell

namespace Cell

variable {C D : Sheet}

/-- Relation on expressions containing matched trials, for simultaneous recovery.
`l` is the common slope, `u` a fixed shift of threshold in going to the second cell. -/
structure Match (c : Cell C) (c' : Cell D) (R : Expr → Expr → Prop) (l u : ℝ) : Prop where
  band : c'.box.band ≤ c.box.band
  top : R .top .top
  bot : R .bot .bot
  inf {a b a' b'} : R a a' → R b b' → R (.inf a b) (.inf a' b')
  sup {a b a' b'} : R a a' → R b b' → R (.sup a b) (.sup a' b')
  subband {I : Band} (hi : I ≤ c.box.band) (h : ¬ I.Disj c'.box.band) :
    R (clock (c.box.withBand I))
      (clock (c'.box.withBand (I.inter c'.box.band h)))
  disj {I : Band} (hi : I ≤ c.box.band) (h : I.Disj c'.box.band) :
    R (clock (c.box.withBand I)) .bot
  slope : c.box.nuHi ≤ l
  successes (w : Width) (k : ℕ) :
    ∃ a ≥ k, ∃ b ≥ k, c.w a = w ∧ c'.w b = w ∧
      ∀ (e : ℝ), c.Legal ⟨a, e, l⟩ → c'.Legal ⟨b, e+u, l⟩ →
        ∀ i s, R (success ⟨a, e, l⟩ i s) (success ⟨b, e+u, l⟩ i s)

end Cell

/-- Decoding theorem. -/
class Decoder : Prop where
  decoded {C : Sheet} [C.Length] [C.Complete] {c : Cell C} (hc : c.Good) : c.Decoded
  simultaneous {C D : Sheet} [C.Length] [C.Complete] [D.Length] [D.Complete]
      {c : Cell C} {c' : Cell D} (hc : c.Good) (hc' : c'.Good)
      {R l u} (hm : c.Match c' R l u) {M} (h : MeasurableSet M) :
    (c.mask M, c'.mask M) ∈
      closure ((fun p : Expr × Expr => (c.kern p.1, c'.kern p.2)) '' {p | R p.1 p.2})

end OAI.NumberTheory.BSD.RADCOM.Trials
