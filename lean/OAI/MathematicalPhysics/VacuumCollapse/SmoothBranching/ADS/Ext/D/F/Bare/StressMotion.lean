module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BTreeCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.SW.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Bare.StressBare

/-!
# Vertex identities and estimates for plane interaction

Supplemental algebra used in D returns (Geons F4 and ADS emission).
Includes plane rules for the bare vertices, transport identities, and
some generic algebra for insertions and phase twists.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Bare

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open scoped Matrix

section
variable [Zoom]

/-- Raw jet of a plane wave, amplitude `a` (including phase),
momentum `p`. -/
def ray (p : Tree.V KC) (a : KM) : Jet :=
  (a, fun i => (KC.I * p i) • a, fun i j => (-(p i * p j)) • a)

def constant (a : KM) : Jet := (a, 0, 0)

/-- Cross term in the plane jet as a quadratic in momentum. -/
def fringe (p q : Tree.V KC) (a : KM) : Jet :=
  (0, 0, fun i j => (-(p i * q j + q i * p j)) • a)

/-- Flat vertex (volume one). -/
def flat (g : KM) {n : ℕ} : (Fin n → Jet) → KM := vertex 0 1 (constant g)

/-- Screen inner product. -/
def energy (g a b : KM) : KC := EE.pair (EE.raise g⁻¹ a) b

def dEnergy (g dg a da b db : KM) : KC :=
  EE.pair (EE.linRaise g⁻¹ dg a da) b + EE.pair (EE.raise g⁻¹ a) db

def spill (g : KM) (dg : Fin 4 → KM) (p : Tree.V KC) (dp : Fin 4 → Tree.V KC) : KC :=
  ∑ i, ∑ j, g⁻¹ i j * EE.nablaCov (EE.christ g⁻¹ dg) p dp i j

variable {σ E T : Type}

/-- Divided power used in an exponential. -/
def divided (n : ℕ) (x : KC) : KC := x ^ n / (n.factorial : KC)

/-- Multiply by the formal exponential of the variable `p` times `x`. -/
def shift [AddCommGroup E] [Module KC E]
    (p : σ) (x : KC) (f : MI σ → E) (d : MI σ) : E :=
  ∑ j ∈ Finset.range (d p + 1), divided j x • f (d - j • MI.basis p)

end

/-- Arity convolution; ignores input constant terms. -/
def forge {σ E T : Type} [Finite σ] [AddCommMonoid T]
    {n : ℕ} (v : (Fin n → E) → T) (f : Fin n → MI σ → E) (d : MI σ) : T :=
  ∑ u ∈ splits d n, v (fun i => f i (u i))

class MotionTheory : Prop where
  /-- Principal approximation. Keeps an error gain exactly, including at
  high valence. -/
  principal [Zoom]
      {Λ vol0 : KC} {g : Jet} {p q : ℝ} (hg : Ground 0 p Λ vol0 g)
      (hΛ : Price (q - 2 * p) Λ) (hd : Count p q (g - constant g.1))
      {n : ℕ} {a b : Fin n → Jet} {r : Fin n → ℝ}
      (ha : ∀ i, Count p (r i) (a i)) (hb : ∀ i, Count p (r i) (b i))
      (he : ∀ i, Count p (r i + q) (a i - b i)) :
    Price ((∑ i, r i) + q - 2 * p) (vertex Λ vol0 g a - vol0 • flat g.1 b)

  pull_flat [Zoom] {g J : KM} (hg : EE.IsMetric g) (hJ : J.det ≠ 0) {c : KC} (hc : c ≠ 0)
      {n : ℕ} (p : Fin n → Tree.V KC) {a : Fin n → KM} (ha : ∀ i, (a i).IsSymm) :
    J * flat (Jᵀ * g * J)
        (fun i => ray (c • (Jᵀ *ᵥ p i)) (Jᵀ * a i * J)) * Jᵀ =
      (c ^ 2) • flat g (fun i => ray (p i) (a i))

  flat_one [Zoom] {g : KM} (hg : EE.IsMetric g) (p : Tree.V KC)
      {a : KM} (ha : a.IsSymm) :
    flat g (fun _ : Fin 1 => ray p a) = EE.symbol g g⁻¹ p a

  /-- Identify the principal interaction on a set of legs with
  a momentum-tree current. Allows leg variables embedded into a larger
  set `σ` (e.g. all the other cost tags). -/
  flat_tree [Zoom] {σ τ : Type} [Finite σ] [Finite τ]
      (e : τ ↪ σ) {L : Finset τ} (hL : L.Nonempty)
      (p : τ → Tree.V KC) {Y} (hY : Tree.FieldOK Y L) {x : MI σ → Jet}
      (hx : ∀ I, I ⊂ L → I.Nonempty →
        x (MI.mark (I.map e)) = ray (Tree.mom p I) (Y I)) :
    Tree.current p Y L =
      EE.symbol (Y ∅) (Y ∅)⁻¹ (Tree.mom p L) (Y L) +
        ∑ n ∈ Finset.Icc 2 L.card,
          forge (flat (Y ∅)) (fun _ : Fin n => x) (MI.mark (L.map e))

  flat_opposite [Zoom] {g : KM} (hg : EE.IsMetric g)
      {p : Tree.V KC} {a b : KM}
      (ha : Tree.Polar g p a) (hb : Tree.Polar g p b) :
    (2 : KC) • flat g ![ray p a, ray (-p) b] =
      (-energy g a b) • Matrix.vecMulVec (g⁻¹ *ᵥ p) (g⁻¹ *ᵥ p)

  flat_soft [Zoom] {g : KM} (hg : EE.IsMetric g)
      {p : Tree.V KC} {a b s : KM}
      (ha : Tree.Polar g p a) (hb : Tree.Polar g p b) (hs : s.IsSymm) :
    EE.pair a ((2 : KC) • flat g ![ray p b, constant s]) =
      -energy g a b * ((g⁻¹ *ᵥ p) ⬝ᵥ (s *ᵥ (g⁻¹ *ᵥ p)))

  tt_fringe [Zoom] (Λ vol0 : KC)
      {g : Jet} (hg : EE.IsMetric g.1)
      {p : Tree.V KC} {a b : KM}
      (ha : Tree.Polar g.1 p a) (hb : Tree.Polar g.1 p b)
      (q : Tree.V KC) :
    EE.pair a (linear Λ vol0 g (fringe p q b)) = 2 * vol0 * Tree.dot g.1 p q * energy g.1 a b

  /-- The two transverse transport equations imply conservation of the
  mutual energy flux. Written algebraically for pairing the equations
  with exact TT jets; `spill` is the ray divergence. -/
  tt_flux [Zoom]
      {g : KM} {p v : Tree.V KC} (h : SW.Setup g g⁻¹ p v) (hn : SW.sq g⁻¹ p = 0)
      {a b : KM} {dg da db : Fin 4 → KM} {dp : Fin 4 → Tree.V KC}
      (hdg : ∀ i, (dg i).IsSymm)
      (ha : SW.TT g⁻¹ p v a) (hb : SW.TT g⁻¹ p v b)
      (hda : ∀ i, (da i).IsSymm) (hdb : ∀ i, (db i).IsSymm)
      (hsa : SW.stays g⁻¹ dg p dp a da)
      (hsb : SW.stays g⁻¹ dg p dp b db) :
    EE.pair a (SW.mid g g⁻¹ dg p dp b db) + EE.pair b (SW.mid g g⁻¹ dg p dp a da) =
      -2 * (spill g dg p dp * energy g a b +
        ∑ i, (g⁻¹ *ᵥ p) i * dEnergy g (dg i) a (da i) b (db i))

  shift_add [Zoom] {σ E : Type} [Finite σ] [AddCommGroup E] [Module KC E]
      (p : σ) (x y : KC) (f : MI σ → E) (d) :
    shift p (x + y) f d = shift p x (shift p y f) d

  forge_shift [Zoom] {σ E T : Type} [Finite σ]
      [AddCommGroup E] [Module KC E] [AddCommGroup T] [Module KC T]
      (p : σ) {n : ℕ} (v : MultilinearMap KC (fun _ : Fin n => E) T)
      {f : Fin n → MI σ → E} (hf : ∀ i, f i 0 = 0)
      (x : Fin n → KC) (d) :
    forge v (fun i => shift p (x i) (f i)) d = shift p (∑ i, x i) (forge v f) d
export MotionTheory
  (principal pull_flat flat_one flat_tree flat_opposite flat_soft tt_fringe tt_flux
    shift_add forge_shift)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Bare
