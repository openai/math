module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Span
public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Cards
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Boosts.Boost

/-!
# Assay dyadic readings and raw coherence
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait

open Filter Scale Studio CX REC
open scoped Classical

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {I : Batch} {R : Type} [Ring R] {J : Type} [Fintype J]
  {F : Fabric R (HD I K)}

def voiceUp {a b} (h : a ≤ b) : Voice F J a →ₗ[R] Voice F J b :=
  LinearMap.pi fun j => (F.up ∅ h).H 1 ∘ₗ LinearMap.proj j

namespace Desk
variable (d : Desk K)

abbrev Rollup (F : Fabric R (HD I K)) (J : Type) (x : ℕ) :=
  Leaf d.S F J (offset I d.v) x

/-- Reading at any output price. -/
def atPrice (x : ℕ) (a : HD I K) :
    d.Rollup F J x →ₗ[R] Voice F J a :=
  if h : ∃ n, nest d.S (offset I d.v) x n ≤ a then
    voiceUp h.choose_spec ∘ₗ LinearMap.proj h.choose ∘ₗ (port ..).subtype
  else 0

def peek (x : ℕ) (k : ℕ → ℕ) : d.Rollup F J x →ₗ[R] d.Mark F J x k :=
  d.atPrice x _

def lower (x : ℕ) (k m : ℕ → ℕ) :
    d.Mark F J x k →ₗ[R] d.Mark F J x m :=
  if h : d.bill I x k ≤ d.bill I x m then voiceUp h else 0

def Series {x} (v : ∀ k, d.Mark F J x k) : Prop :=
  ∀ k m, swift k → swift m → m ≤ᶠ[uf.f] k → d.lower x k m (v k) = v m

variable (M : Roll F J)

/-- On a fixed label. -/
def On (x y : ℕ) (l : Label K) (u : d.Rollup F J x) (v : d.Rollup F J y) : Prop :=
  Ride d.S M (offset I d.v) x y l.e u.val v.val

def Lines (A : Set ℕ) (η : ℝ) (u : ∀ x, d.Rollup F J x) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → Related η M (u x) (u y)

structure Assay : Prop where
  /-- Spans are tested even at smaller speeds (with guard ratio). -/
  downgrade {x y} (ne : x ≠ y) {l k m} (km : m ≤ᶠ[uf.f] k)
    (dk : Drive l k) (dm : Drive l m) {u v} : d.Match M x y l k u v →
      d.Match M x y l m (d.lower _ _ _ u) (d.lower _ _ _ v)
  match_of_on {x y} (ne : x ≠ y) {l k} (dr : Drive (fun _ => l) k)
      {a b} : d.On M x y l a b →
      d.Match M x y (fun _ => l) k (d.peek x _ a) (d.peek y _ b)
  /-- Conversely, cofinally many spans detect full match. -/
  on_of_matches {x y} (ne : x ≠ y) {l : Label K} (v : l.Valid)
      {a b} :
      (∀ k₀, swift k₀ → ∃ k, k₀ ≤ᶠ[uf.f] k ∧ Drive (fun _ => l) k ∧
        d.Match M x y (fun _ => l) k (d.peek x _ a) (d.peek y _ b)) →
      d.On M x y l a b
  /-- A leaf seam mass strictly greater than the leaf width predicts the root mark
  from the leaf mark (on a fixed label). -/
  predict_mass {x y} (ne : x ≠ y) {l k} (dr : Drive (fun _ => l) k)
      (mass : d.width y < (turn l.e).mass) {a a' b} :
      d.Match M x y (fun _ => l) k a b → d.Match M x y (fun _ => l) k a' b → a = a'
  determine_mass {x y} (ne : x ≠ y) {l : Label K} (v : l.Valid)
      (mass : d.width y < (turn l.e).mass) {a a' b} :
      d.On M x y l a b → d.On M x y l a' b → a = a'
  /-- Relation of two ports: criterion on labels (independent of tolerances). -/
  read {x y} (ne : x ≠ y) {η η' : ℝ} (h : 0 < η) (h' : 0 < η')
      (a : d.Rollup F J x) (b : d.Rollup F J y) :
      Related η M a b ↔ ∀ l : Label K, l.Allowed η' → d.On M x y l a b
  /-- Reconstruction, no dot required. -/
  extend {A : Set ℕ} {η : ℝ} (h : 0 < η) (ha : A.Nontrivial)
      (u : ∀ x, d.Rollup F J x) : d.Lines M A η u →
      ∃ v : ∀ x, d.Rollup F J x, d.Lines M Set.univ η v ∧ ∀ x ∈ A, v x = u x

variable {d M}

/-- A booster predicts the root vertex exactly. -/
lemma Assay.predict (self : d.Assay M) {x y} (ne : x ≠ y) {l k} (dr : Drive (fun _ => l) k)
    (boost : d.Boosts y l) {a a' b} :
    d.Match M x y (fun _ => l) k a b → d.Match M x y (fun _ => l) k a' b → a = a' :=
  self.predict_mass ne dr ((lt_add_one _).trans_le boost.heavy.leaf)

lemma Assay.determine (self : d.Assay M) {x y} (ne : x ≠ y) {l}
    (boost : d.Boosts y l) {a a' b} :
    d.On M x y l a b → d.On M x y l a' b → a = a' :=
  self.determine_mass ne boost.valid ((lt_add_one _).trans_le boost.heavy.leaf)

end Desk

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait
