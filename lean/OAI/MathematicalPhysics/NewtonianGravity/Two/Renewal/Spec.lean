module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Output
public import OAI.MathematicalPhysics.NewtonianGravity.Complex
import Mathlib.Analysis.Calculus.ContDiff.Basic

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal
open Set Filter Symp
open scoped Topology

variable {d : ℕ} {m : Machine d}
local notation "Aut" d:arg => PC d ≃ PC d

/-- Regular with constant ratio `a`, near the patch `K`. -/
structure Conformal (f : Aut d) (K : Set (PC d)) (a : ℝ) : Prop where
  analytic (x) : x ∈ K → AnalyticAt ℝ f x
  preserves (x) : x ∈ K → ∀ᶠ y in 𝓝 x, Preserves (a • std d) (std d) (fderiv ℝ f y)

/-- Strict contraction bound. (To allow for later complexification, we can
request this with a margin.) -/
def Contracts (f : Aut d) (K : Set (PC d)) (θ : ℝ) : Prop :=
  ∀ x ∈ K, ‖fderiv ℝ f x‖ < θ

/-- Table regularity required in both directions. -/
def Table.Regular (T : Table m) : Prop :=
  ∀ e b, Conformal (orient b (T e)) e.K 1

def Table.Close (T U : Table m) (k : ℕ) (δ : ℝ) : Prop :=
  ∀ e b x, x ∈ e.K → CBound k (⇑(orient b (T e)) - ⇑(orient b (U e))) x δ

structure Root (T : Table m) (k : ℕ) (η : ℝ) : Prop where
  regular : T.Regular
  small : T.Close nominal k η

structure RootFamily {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (T : P → Table m) (p : P) (k : ℕ) (η : ℝ) : Prop where
  regular : ∀ᶠ z in 𝓝 p, (T z).Regular
  small : (T p).Close nominal k η
  analytic (e : m.Edge) (b : Bool) (x : PC d) :
    x ∈ e.K → AnalyticAt ℝ (fun z : P × PC d => orient b (T z.1 e) z.2) (p, x)

namespace Scheme
variable (s : Scheme m)

/-- Common ratio for phase embeddings and links. -/
def ratio (M : ℝ) (T : Table m) : ℝ := M⁻¹ ^ 2 * s.factor T ^ 2

/-- Geometric margins when executing a script: arguments of table lookups
lie in the interior of the corresponding edge input patches, and dependence
on initial data is strictly contracting. -/
def Clear (T : Table m) (l : List (Move m)) (K : Set (PC d)) (θ : ℝ) : Prop :=
  ∀ u r b, u ++ [.read r b] <+: l →
    let f := (run (s.move T) u).trans r.before
    MapsTo f K (interior r.edge.K) ∧
      (∀ x ∈ K, AnalyticAt ℝ f x) ∧ Contracts f K θ

structure Safe (q : Request d) (M θ : ℝ) (T : Table m)
    (band := fun _ : Bool => q.band M) : Prop where
  regular : T.Regular
  actual_in (e : m.Edge) : MapsTo (T.act e) e.K (interior m.disk)
  factor : 1 / 2 < s.factor T ∧ s.factor T < 2
  emb (p : m.Phase) : Conformal (s.emb T p) m.disk (s.ratio M T)
  emb_in (p : m.Phase) : MapsTo (s.emb T p) m.disk (interior m.disk)
  emb_contracts (p : m.Phase) : Contracts (s.emb T p) m.disk θ
  separated (p p' : m.Phase) : p ≠ p' →
    Disjoint (s.emb T p '' m.disk) (s.emb T p' '' m.disk)
  link (b : Bool) : Conformal (s.link T b) (band b) (s.ratio M T)
  link_in (b : Bool) : MapsTo (s.link T b) (band b) (interior m.disk)
  through (e : m.Edge) (u) (a : m.Edge) : u ++ [a] <+: s.sub e →
    MapsTo (s.place T e u) e.K (interior a.K) ∧
      Conformal (s.place T e u) e.K (s.ratio M T) ∧
      Contracts (s.place T e u) e.K θ
  link_read (b : Bool) (u) (a : m.Edge) : u ++ [a] <+: s.linkPath b →
    MapsTo (s.linkPlace T b u) (band b) (interior a.K) ∧
      MapsTo ((s.linkPlace T b u).trans (T a)) (band b) (interior a.K) ∧
      Conformal (s.linkPlace T b u) (band b) (s.ratio M T)
  correct (p : m.Phase) : s.Clear T (s.correct p) m.disk θ
  script (e : m.Edge) (b : Bool) : s.Clear T (s.script e b) e.K θ

/-- Gathering estimates, to keep track of which observations are tested on
which patches. -/
structure Bounds (q : Request d) (M : ℝ)
    (B : (Table m → Aut d) → PC d → Prop)
    (band := fun _ : Bool => q.band M) : Prop where
  table (e : m.Edge) (b : Bool) : ∀ x ∈ e.K, B (fun T => orient b (T e)) x
  emb (p : m.Phase) : ∀ x ∈ m.disk, B (fun T => s.emb T p) x
  link (b : Bool) : ∀ x ∈ band b, B (fun T => s.link T b) x
  place (e : m.Edge) (u) (a : m.Edge) : u ++ [a] <+: s.sub e →
    ∀ x ∈ e.K, B (fun T => s.place T e u) x
  linkPlace (b : Bool) (u) (a : m.Edge) : u ++ [a] <+: s.linkPath b →
    ∀ x ∈ band b, B (fun T => s.linkPlace T b u) x

/-- Compare two realizations. -/
structure Compared (q : Request d) (M : ℝ) (T U : Table m) (k : ℕ) (δ : ℝ)
    (band := fun _ : Bool => q.band M) : Prop
    extends s.Bounds q M (fun f x => CBound k (⇑(f T) - ⇑(f U)) x δ) band where
  factor : |s.factor T - s.factor U| ≤ δ

/-- Uniform analytic error estimates, against the nominal. -/
structure AErrors (q : Request d) (M : ℝ)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (T : P → Table m) (p : P) (r δ : ℝ)
    (band := fun _ : Bool => q.band M) : Prop extends
    s.Bounds q M (fun f x =>
      ABound r (fun z => f (T z.1) z.2 - f nominal z.2) (p, x) δ) band where
  factor : ABound r (fun z => s.factor (T z) - 1) p δ

structure Ready (q : Request d) (M θ : ℝ) (k D : ℕ) (η C : ℝ)
    (patch : Set (PC d) → Prop := Convex ℝ)
    (holes := q.hole) (model : Bool → Aut d := fun _ => linkModel M)
    (band := fun _ : Bool => q.band M) : Prop
    extends s.Planned q M patch holes model where
  tolerance : 0 < η
  cost : 0 < C
  safe {T : Table m} : Root T k η → ∀ i, s.Safe q M θ (s.level T i) band
  bounded {T : Table m} : Root T k η → ∀ i,
    s.Bounds q M (fun f x => CBound (k-1) (f (s.level T i)) x C) band
  compare {T U : Table m} {δ : ℝ} :
    Root T k η → Root U k η → T.Close U (k-1) δ → 0 < δ → ∀ i,
      s.Compared q M (s.level T i) (s.level U i) (k-1) (C * δ * (M⁻¹ ^ i)^D) band
  uniform {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
      {T : P → Table m} {p : P} :
    RootFamily T p k η →
    ∃ r > 0, ∃ B > 0, ∀ i,
      s.AErrors q M (fun z => s.level (T z) i) p r (B * (M⁻¹ ^ i)^D) band ∧
      s.Bounds q M (fun f x =>
        ABound r (fun z => f (s.level (T z.1) i) z.2) (p, x) B) band

end Scheme

/-- Reproduction theorem, analytic case.

Some absolute integer choice for the resolution-to-radix conversion works.
Then any finite collection of requests can all be satisfied at a common radix:
each request works for all sufficiently large indices `n` in that sequence.
`D` is the required decay power. `h` allows requesting high derivative order. -/
def Spec : Prop :=
  ∃ c : ℕ, 0 < c ∧
    ∀ (d : ℕ), 2 ≤ d → ∀ (q : Request d), q.Valid →
    ∀ (θ : ℝ), 0 < θ → ∀ (h D : ℕ),
    ∀ᶠ n in atTop,
      ∃ (m : Machine d) (s : Scheme m) (k : ℕ) (η C : ℝ),
        h < k ∧ s.Ready q (radix c n) θ k D η C

/-! ### Comparison with the nominal realization -/

variable {T U : Table m} {k j : ℕ} {η δ : ℝ}

theorem Table.Close.refl (h : 0 ≤ η) : T.Close T k η := by
  intro e b x _
  rw [sub_self]
  exact ⟨contDiffAt_const, fun _ _ => by rwa [iteratedFDeriv_zero, Pi.zero_apply, norm_zero]⟩

theorem Table.Close.mono (h : T.Close U k η) (hk : j ≤ k) (he : η ≤ δ) :
    T.Close U j δ := by
  intro e b x hx
  have h := h e b x hx
  exact ⟨h.contDiffAt.of_le (by exact_mod_cast hk), fun _ hj => (h.bound _ (hj.trans hk)).trans he⟩

theorem Root.mono (h : Root T k η) (he : η ≤ δ) : Root T k δ :=
  ⟨h.regular, h.small.mono le_rfl he⟩

@[simp]
lemma orient_nominal (b : Bool) (e : m.Edge) :
    orient b (nominal e) = Equiv.refl _ := by cases b <;> rfl

theorem root_nominal (h : 0 ≤ η) : Root (m := m) nominal k η := by
  refine ⟨fun e b => ?_, .refl h⟩
  rw [orient_nominal]
  refine ⟨fun _ _ => analyticAt_id, fun _ _ => Eventually.of_forall fun y => ?_⟩
  rw [one_smul, Equiv.coe_refl, fderiv_id]
  exact fun _ _ => rfl

variable {q : Request d} {M θ C : ℝ} {D : ℕ} {s : Scheme m}
  {patch : Set (PC d) → Prop} {holes : Set (PC d)} {model : Bool → Aut d}
  {band : Bool → Set (PC d)}

theorem Scheme.Ready.safe_nominal (h : s.Ready q M θ k D η C patch holes model band) :
    s.Safe q M θ nominal band :=
  h.safe (root_nominal h.tolerance.le) 0

theorem Scheme.Ready.error (h : s.Ready q M θ k D η C patch holes model band)
    (ht : Root T k δ)
    (hδ : 0 < δ) (he : δ ≤ η) (i : ℕ) :
    s.Compared q M (s.level T i) nominal (k-1) (C * δ * (M⁻¹ ^ i)^D) band := by
  rw [← h.level_nominal i]
  exact h.compare (ht.mono he) (root_nominal h.tolerance.le)
    (ht.small.mono (Nat.sub_le ..) le_rfl) hδ i

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal
