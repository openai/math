module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Ledger

/-!
# Fourier and row tools for soft solvers

* Circular harmonics: width equivalence, inversion, Parseval.
* `Tall`: high frequency preservation tests.
* `ReedRows`: reducing parameter liftability obligations to
  good inputs with uniform price.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix ComplexConjugate ZoomCalc.Tablet FastAdd

section
variable [Zoom]

/-! ## Circular harmonics -/

/-- A coefficient strip (analogous to `Pad`). -/
structure Bars (w : ℝ) (v : Zed → KC) : Prop where
  lifts : Lifts v
  freq (k : Zed) : v k ≠ 0 → Price (-w) k.val

def solo (m : K) (k : Zed) (u : K) : KC :=
  harmonic k u • KC.phase (m*u)

structure SoloRules (m : K) (k : Zed) : Prop where
  round : Round m (solo m k)
  uniform {w} : 0 ≤ w → Price (-w) m → Price (-w) k.val →
    UniformZ w (solo m k)
  price : Price 0 (solo m k)
  coeff (j) : coeff m (solo m k) j = if k = j then 1 else 0

structure CoeffRules (m : K) (f : K → KC) : Prop where
  lifts : Lifts (coeff m f)
  price {p} : Price p f → Price p (coeff m f)
  bars {w} : 0 ≤ w → Price (-w) m → UniformZ w f → Bars w (coeff m f)
  tall_iff {w} : 0 ≤ w → Price (-w) m →
    (Tall m w f ↔ ∀ k : Zed, Price (-w) k.val → coeff m f k = 0)
  play : play m (coeff m f) = f
  synthesis {z : Zed} : (∀ k ∉ z.set, coeff m f k = 0) →
    ∀ u, f u =
      ∫ᶻ k : z.set, coeff m f k * solo m k u ∂(tabZ _)
  parseval {g} : Round (-m) g → ∀ z : Zed,
    (∀ k ∉ z.set, coeff m f k * coeff (-m) g k = 0) →
    mean (fun u => f u * g u) =
      ∫ᶻ k : z.set, coeff m f k * coeff (-m) g k ∂(tabZ _)

structure PlayRules (m : K) (w : ℝ) (v : Zed → KC) : Prop where
  round : Round m (play m v)
  coeff : coeff m (play m v) = v
  uniform : 0 ≤ w → Price (-w) m → UniformZ w (play m v)
  price {p} : 0 ≤ w → Price p v → Price (p - w) (play m v)

structure FamilyRules : Prop where
  solo : Lifts (fun p : K × Zed × K => solo p.1 p.2.1 p.2.2)
  coeff {D R : Type} [Reps D R] {U : Set D} {m : D → K} {f : D → K → KC} :
    LiftsOn m U → Rows f U → Rows (fun d => coeff (m d) (f d)) U
  play {D R : Type} [Reps D R] {U : Set D} {m : D → K} {v : D → Zed → KC} {w} :
    LiftsOn m U → Rows v U → (∀ d ∈ U, Bars w (v d)) →
    Rows (fun d => play (m d) (v d)) U

structure TallRules (m : K) (w : ℝ) : Prop where
  zero : Tall m w 0
  add {f g} : Tall m w f → Tall m w g → Tall m w (f+g)
  smul {f} (c : KC) : Tall m w f → Tall m w (c • f)
  mul {f g} : Tall m w f → Periodic g → UniformZ w g → Tall m w (g * f)
  limit {f} : Lifts f →
    (∀ p, ∃ g, Lifts g ∧ Tall m w g ∧ Price p (g-f)) →
    Tall m w f
  dif {f} : Round m f → Tall m w f → Tall m w (fun u => difZ f u 1)
  dif_family {f : K × K → KC} {x r} :
    Lifts f → (∀ u, Hol (fun t => f (t,u)) (disc r x)) →
    (∀ t ∈ disc r x, Tall m w (fun u => f (t,u))) →
    Tall m w (fun u => difZ (fun t => f (t,u)) x 1)
  integral {A R : Type} [Reps A R] (μ : MeasureZ A) [MeasureZ.Finite μ]
      {f : A → K → KC} :
    Rows f μ.set → (∀ a ∈ μ.set, Tall m w (f a)) →
    Tall m w (fun u => ∫ᶻ a, f a u ∂μ)

end

class RoundKit : Prop where
  solo [Zoom] (m k) : SoloRules m k
  coeff [Zoom] {m f} : Round m f → CoeffRules m f
  play [Zoom] {w v} (m) : Bars w v → PlayRules m w v
  family [Zoom] : FamilyRules
  tall [Zoom] (m w) : TallRules m w

/-! ## Priced covers for liftability -/

section
variable [Zoom]

/-- If a solver is given on the good inputs, returning zero also
for zero bad input, its parameter lifting obligation can be
reduced to good families with a uniform price. `inBox` encodes
where to look when testing price of the inputs: we want this
detectable by inspection only on a fixed compact set. -/
def Upgrade {A B R S : Type} [Reps A R] [Reps B S] [Zero B] [Prices B]
    (inBox : (A → B) → Prop) : Prop :=
  ∀ (ok : Beat → (A → B) → Prop), (∀ i f, ok i f → inBox f) →
    ∀ op : Beat → (A → B) → MF,
    (∀ i, op i 0 = 0) →
    ∀ {loss : ℝ}, (∀ i f p, ok i f → Price p f → Price (p - loss) (op i f)) →
    ∀ {D T : Type} [Reps D T] {U : Set D}
      {i : D → Beat} {f : D → A → B},
    LiftsOn i U → Rows f U →
    (∀ d ∈ U, ok (i d) (f d) ∨ f d = 0) →
    (∀ V ⊆ U, (∀ d ∈ V, ok (i d) (f d)) →
      ∀ p, (∀ d ∈ V, Price p (f d)) →
      Rows (fun d => op (i d) (f d)) V) →
    Rows (fun d => op (i d) (f d)) U

def Home (r : ℝ) (f : MF) : Prop :=
  (∃ l, Flo l f) ∧ ∀ X, f X ≠ 0 → Price r (X 2)

end

class ReedRows : Prop where
  ribbon [Zoom] (w : ℝ) : Upgrade (Pad w)
  mf [Zoom] (r : ℝ) : Upgrade (Home r)

  some [Zoom] [Request] [Design] [Forecast] {s : Stage} {xe} {h : Chord} {f : Seal} :
    s.Valid → SettleIn s xe h f → ∃ p, Price p h ∧ Price p f

  blocks [Zoom] [Request] [Design] [Forecast] {s : Stage} {xe}
    {D T : Type} [Reps D T] {U : Set D}
      {h : D → Chord} {f : D → Seal} {k : D → Chord} :
    s.Valid → Blocks h U → Blocks f U →
    (∀ a ∈ U, SettleIn s xe (h a) (f a)) →
    (∀ V ⊆ U, ∀ p, (∀ a ∈ V, Price p (h a) ∧ Price p (f a)) →
      Blocks k V) →
    Blocks k U

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft
