module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Mean
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.HBand
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Norms
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Placement


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
open Filter
open scoped Topology NNReal

variable {F : Type} [Field F] [NumberField F] [Places F]

/-! ### Gauges -/

/-- A lower unitriangular operation on a family of rows with costs `g` and entries indexed by
`J`. Expressed existentially per row. `L` controls local denominators in terms of cost gaps. -/
def TriStep {I J : Type} (L : ℝ) (g : I → ℝ) (x y : I → J → F) : Prop :=
  ∀ i : I, ∃ (s : Finset I) (c : I → F),
    (∀ k ∈ s, g k < g i ∧ ∀ w : FPlace F, w.abs (c k) ≤ Real.exp (L * (g i - g k))) ∧
    ∀ j, y i j = x i j + ∑ k ∈ s, c k * x k j

/-! ### Sensors -/

namespace Sensor

variable {I A : Type} [Fintype I]

structure Cert (z : I → A → F) (band : I → Band) where
  u : I → IPlace F → ℝ
  v : I → IPlace F → ℝ
  nonneg : ∀ i σ, 0 ≤ v i σ
  gauge :
    ∃ (q : I → I → F) (B : I → F),
      (∀ i j, q i j ≠ 0 → (band j).a < (band i).a) ∧
      ∀ i x (σ : IPlace F),
        let y := z i x - ∑ j, q i j * z j x
        let r := Real.exp (u i σ) + ∑ j, σ.abs (q i j) * Real.exp (u j σ)
        (σ.abs y + r) * (σ.abs (y - B i) + r) ≤ Real.exp (2 * (u i σ + v i σ))

def vanilla {z : I → A → F} (band : I → Band)
    (w : I → IPlace F → ℝ) (hw : ∀ i x (σ : IPlace F), σ.abs (z i x) ≤ Real.exp (w i σ))
    (δ : I → ℝ) : Cert z band where
  u i σ := w i σ + δ i
  v i _ := Real.exp (-δ i)
  nonneg _ _ := (Real.exp_pos _).le
  gauge := by
    refine ⟨fun _ _ => 0, fun _ => 0, fun _ _ h => (h rfl).elim, ?_⟩
    intro i x σ
    simp only [zero_mul, Finset.sum_const_zero, sub_zero, map_zero, add_zero]
    rw [two_mul, Real.exp_add (w i σ + δ i + Real.exp (-δ i))]
    have h : σ.abs (z i x) + Real.exp (w i σ + δ i) ≤
        Real.exp (w i σ + δ i + Real.exp (-δ i)) := by
      rw [Real.exp_add (w i σ + δ i)]
      calc
        _ ≤ Real.exp (w i σ) + Real.exp (w i σ + δ i) := add_le_add_left (hw _ _ _) _
        _ = Real.exp (w i σ + δ i) * (Real.exp (-δ i) + 1) := by
          rw [mul_add, ← Real.exp_add, add_neg_cancel_right, mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
    exact mul_self_le_mul_self (add_nonneg (σ.abs.nonneg _) (Real.exp_pos _).le) h

end Sensor

/-- A block of interval observations on one axis, all attached to a built-in ordinary record
of the alphabet. For each label symbol `x : A`, the stack observes `z i x` on the indicated bands,
all with the same size parameter.

We specify the archimedean certificates as a function of band parameters. Only the value at
`band` affects the charge; for endpoint variations we can use vanilla certificates.
-/
structure Sensor (F : Type) [Field F] [NumberField F] [Places F] (A : Type) where
  I : Type
  [finite : Fintype I]
  z : I → A → F
  integral : ∀ i x (w : FPlace F), w.abs (z i x) ≤ 1
  axis : Axis
  certs : ∀ band, Sensor.Cert z band
  band : I → Band

attribute [instance] Sensor.finite

namespace Sensor

variable {A : Type} (d : Sensor F A)

abbrev cert := d.certs d.band

/-- Symmetric perturbation of the ith band. -/
def grow (i : d.I) (x : ℝ) : Sensor F A := by
  classical
  exact {d with band := Function.update d.band i ((d.band i).grow x)}

@[simp] lemma grow_zero (i : d.I) : d.grow i 0 = d := by simp [grow]

/-- Bare record as the empty stack. -/
def bare : Sensor F A where
  I := Empty
  z := Empty.elim
  integral i := i.elim
  axis := ⟨EuclideanSpace.single 0 1, by simp⟩
  certs θ := vanilla θ Empty.elim (fun i => i.elim) Empty.elim
  band := Empty.elim

end Sensor

/-! ### Matrix observations -/

namespace Table

/-- Data of a matrix observation at one temperature. Columns, indexed by pairs
(symbol, column index), must be independent, integral, and admit an integral left inverse. -/
structure Device (F : Type) [Field F] [NumberField F] [Places F] (A : Type) where
  Col : Type
  Row : Type
  [cols : Fintype Col]
  [rows : Fintype Row]
  [nonempty : Nonempty Col]
  value : A → Col → Row → F
  integral : ∀ a i j (w : FPlace F), w.abs (value a i j) ≤ 1
  split : ∀ a i, ∃ f : Row → F, (∀ j (w : FPlace F), w.abs (f j) ≤ 1) ∧
    (∑ j, f j * value a i j) = 1 ∧
    ∀ b k, ¬ (b = a ∧ k = i) → (∑ j, f j * value b k j) = 0
  p : Col → ℝ
  m : Row → ℝ

attribute [instance] Device.cols Device.rows Device.nonempty

namespace Device

variable {A : Type} (d : Device F A)

/-- Column partition function (including length prefactor and log). -/
def partition (_d : Device F A) (H : ℝ) (q : _d.Col → ℝ) : ℝ :=
  H * Real.log (∑ i, Real.exp (q i / H))

def vectors (i : d.Col) (x : A × d.Row) := d.value x.1 i x.2

/-- Certificate for a charge budget `B`, using perturbed column scores within `ε`.
We exhibit integral-cost unitriangular gauges with denominator constant `K`.
After gauging, log column norms divided by t are bounded by L (entrywise).
To fund the resulting archimedean cost we declare a charge using the column log-MGF
and row score spread. `H` is distance at unit size. -/
def Test (H K t ε B : ℝ) : Prop :=
  ∃ (q : d.Col → ℝ) (x : d.Col → A × d.Row → F)
    (L : d.Col → IPlace F → ℝ) (Δ τ : ℝ),
  (∀ i, |q i - d.p i| ≤ ε) ∧
  Relation.ReflTransGen (TriStep (K * t) (fun i => -q i)) d.vectors x ∧
  (∀ i r (σ : IPlace F), σ.abs (x i r) ≤ Real.exp (t * L i σ)) ∧
  (∀ r r', d.m r - d.m r' ≤ Δ) ∧
  0 < τ ∧
  Δ + d.partition H (fun i => q i + τ * arch (L i)) - d.partition H q ≤ τ * B

def size := Real.log (Fintype.card d.Col) + Real.log (Fintype.card d.Row)

end Device
end Table

/-- A temperature-dependent matrix observation, with charge certificate.
Row at center, column displaced by `s • side`; scores are multiplied by s. -/
structure Table (F : Type) [Field F] [NumberField F] [Places F] (A : Type) where
  side : Base
  pos : 0 < ‖side‖
  data : Temp → Table.Device F A
  bounded : ∃ K, ∀ᶠ t in (uTemp : Filter Temp),
    ∀ j, |(data t).m j| ≤ K
  small : Tendsto (fun t => (data t).size / (t : ℝ)) uTemp (𝓝 0)
  charge : ℝ
  certified : ∀ ε, 0 < ε → ∃ K : ℝ, ∀ᶠ t in (uTemp : Filter Temp),
    (data t).Test ‖side‖ K t ε (charge + ε)

/-! ### Spatial observations -/

inductive Scheme (F : Type) [Field F] [NumberField F] [Places F] (A : Type)
  | ink (s : Sensor F A)
  | tab (d : Table F A)

/-- The fixed data of an observation (everything but placement and size). -/
structure Look (F : Type) [Field F] [NumberField F] [Places F] (Λ : Type) where
  A : Type
  sym : Λ → A
  kind : Scheme F A

/-- Pose of an observation. -/
@[ext]
structure Pose where
  center : Point
  size : ℝ≥0

variable {Λ Λ' Λ'' A : Type}

abbrev Obs (F : Type) [Field F] [NumberField F] [Places F] (Λ : Type) :=
  Look F Λ × Pose

/-- Static pressure configuration on labels Λ. For the main results Λ is finite nonempty.
We impose no condition of separating the labels.
-/
abbrev Config (F : Type) [Field F] [NumberField F] [Places F] (Λ : Type) :=
  Multiset (Obs F Λ)

namespace Look

def record (f : Λ → A) : Look F Λ := ⟨A, f, .ink .bare⟩

def recorded (k : Look F Λ) : Prop := match k.kind with
  | .ink _ => True
  | .tab _ => False

def pull (p : Λ' → Λ) (k : Look F Λ) : Look F Λ' :=
  ⟨k.A, k.sym ∘ p, k.kind⟩

@[simp] lemma pull_record (p : Λ' → Λ) (f : Λ → A) :
    pull p (record f) = (record (f ∘ p) : Look F Λ') := rfl

@[simp] lemma pull_id (k : Look F Λ) : pull id k = k := rfl

@[simp] lemma pull_pull (p : Λ' → Λ) (q : Λ'' → Λ') (k : Look F Λ) :
    pull q (pull p k) = pull (p ∘ q) k := rfl

end Look

def Obs.record (x : Point) (f : Λ → A) : Obs F Λ :=
  (.record f, ⟨x, 0⟩)

def Config.pull (p : Λ' → Λ) (W : Config F Λ) : Config F Λ' :=
  W.map (Prod.map (Look.pull p) id)

/-- A symbol is determined by ordinary records (including ink anchor records). -/
def Config.Holds (W : Config F Λ) (x : Point) (f : Λ → A) : Prop :=
  ∀ l l', (∀ o ∈ W, o.1.recorded → o.2.center = x → o.1.sym l = o.1.sym l') →
    f l = f l'


/-! ### Activation and charge -/

namespace Sensor

variable (s : Sensor F A) (d : Scheme F A → ℝ)

/-- Response of the tariff to symmetric band variation. -/
def resp (i : s.I) (x : ℝ) := d (.ink (s.grow i x))

def Admissible : Prop :=
  ∀ i, ConvexOn ℝ (s.band i).interval (s.resp d i) ∧
    ∀ x ∈ (s.band i).interval, ∀ y ∈ (s.band i).interval, x ≤ y →
      s.resp d i y - s.resp d i x ∈ Set.Icc 0 ((y - x) * ((s.band i).grow y).mass)

def actPlus (i : s.I) : ℝ := derivWithin (s.resp d i) (Set.Ioi 0) 0

def actMinus (i : s.I) : ℝ := derivWithin (s.resp d i) (Set.Iio 0) 0

/-- Archimedean average log radius. -/
def fee (i : s.I) : ℝ := arch (s.cert.u i)

/-- The tap-only contribution to the charge. -/
def slack (i : s.I) : ℝ := arch (s.cert.v i) / (s.band i).a

def charge : ℝ :=
  ∑ i, (s.fee i * (if 0 ≤ s.fee i then s.actPlus d i else s.actMinus d i) + s.slack i)

def ceiling : ℝ := ∑ i, (|s.fee i| * (s.band i).mass + s.slack i)

end Sensor

/-- An admissible tariff for substituting the scheme of a chosen observation.
Typically
`d k := (price(substituting k) − price(original)) / size`. -/
def IsTariff (d : Scheme F A → ℝ) : Prop := ∀ s : Sensor F A, s.Admissible d

namespace Scheme

variable (k : Scheme F A) (d : Scheme F A → ℝ)

/-- Charge at a tariff. -/
def charge : ℝ := match k with
  | .ink s => s.charge d
  | .tab t => t.charge

def ceiling : ℝ := match k with
  | .ink s => s.ceiling
  | .tab t => |t.charge|

@[simp] lemma charge_bare : charge (.ink .bare) d = 0 := by
  change Sensor.bare.charge d = 0
  unfold Sensor.charge
  have : IsEmpty (Sensor.bare : Sensor F A).I := inferInstanceAs (IsEmpty Empty)
  simp

end Scheme
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
