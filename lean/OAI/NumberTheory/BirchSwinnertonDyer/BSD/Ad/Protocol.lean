module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.CCore
public import OAI.NumberTheory.BirchSwinnertonDyer.Tx
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cloud
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Remit

/-!
# Kernel protocol on the native Cloud lattice

Two outputs:
* `j`: a cost of finite hole data;
* `Flows`: a predicate on interpolants. A flow is guaranteed for amplified
  data, allowing a single fresh slot (usable uniformly).
(The fields need perform only on compact connected surfaces with good metric
and nonempty finite hole configurations.)

`Kernel` provides estimates, functoriality and interpolation axioms,
including:

* C12 cost bound for meromorphic transport,
* tangent control for nearby pairs of round holes,
* a disk comparison estimate allowing internal holomorphic gates.

Used to build W spaces on stabilized clouds (Neb). The *construction* of the
kernel is separate, heavy.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
open RS H.Row H2 CAT Set _root_.Filter Filter
open scoped Real Topology

/-- Shape of a string of scalar modes. -/
abbrev mode (L : ℕ → ℕ) : Slot :=
  Shape.of fun i => Fin (L i)

@[simp] lemma card_mode (L i) : (mode L).card i = L i :=
  Fintype.card_fin _

lemma live_mode (L) : Live (mode L) ↔ ∀ i, 0 < L i := by
  simp [live_iff]

/-- Matrix family on points of an internal disk. -/
def OpDisk {A B : Slot} (g : (ℕ → W.disk) → Op B A) : Prop :=
  ∀ i b a, ∃ f : ℂ → ℂ, ContinuousOn f W.disk ∧ HolOn f W.inner ∧
    ∀ z : ℕ → W.disk, g z i b a = f (z i)

structure KernelRecipe where
  j {X : Type} [MetricSpace X] [Surface X] {ι : Type} {e : Env} {A : Slot} [Live A] :
    Config X ι → (ι → Cloud e A) → ℝ
  Flows {X : Type} [MetricSpace X] [Surface X] {ι : Type} {e : Env} {A : Slot} [Live A] :
    Config X ι → (ι → Cloud e A) → (X → Cloud e A) → Prop

section

variable {X : Type} [MetricSpace X] [Surface X] {ι : Type}

/-- Scalable regularity estimates at a fixed configuration. -/
structure KernelRecipe.Regular (k : KernelRecipe) (H : Config X ι) (C δ : ℝ) : Prop where
  c_pos : 0 < C
  pos : 0 < δ
  room : H.Room (Real.exp δ)
  lip_flow {e : Env} {A : Slot} [Live A] {x} {u} :
    k.Flows H x u → ∀ (o : Cloud e A) (D : ℝ), (∀ i, dist (x i) o ≤ D) →
      ∀ s t, dist (u s) (u t) ≤ C * D * dist s t
  lip {e : Env} {A : Slot} [Live A] (x y : ι → Cloud e A) (o : Cloud e A) (D d : ℝ) :
    (∀ i, dist (x i) o ≤ D) → (∀ i, dist (y i) o ≤ D) →
    (∀ i, dist (x i) (y i) ≤ d) →
    |k.j H y - k.j H x| ≤ C * D * d
  cost {e : Env} {A : Slot} [Live A] (x y : ι → Cloud e A) (o : Cloud e A) (D d : ℝ) {u} :
    k.Flows H x u →
    (∀ i, dist (x i) o ≤ D) → (∀ i, dist (y i) o ≤ D) → (∀ i, dist (x i) (y i) ≤ d) →
    ∀ t ∈ Ioo 0 δ, k.j H y - k.j H x ≤
      (∑ᶠ i, W.frozen H x y u t i) + C * (d * D * t + d^2 / t)

/-- Laws at a configuration. -/
structure KernelRecipe.Works (k : KernelRecipe) (H : Config X ι) : Prop where
  regular : ∃ C δ, k.Regular H C δ
  nonneg {e : Env} {A : Slot} [Live A] (x : ι → Cloud e A) : 0 ≤ k.j H x
  j_const {e : Env} {A : Slot} [Live A] (x : Cloud e A) : k.j H (fun _ => x) = 0
  convex {e : Env} {A : Slot} [Live A] (x y : ι → Cloud e A) :
    ∀ t ∈ Icc (0:ℝ) 1,
      k.j H (fun i => mix t (x i) (y i)) ≤ (1 - t) * k.j H x + t * k.j H y
  j_ten {e : Env} {A B : Slot} [Live A] [Live B] (x : ι → Cloud e A) (y : Cloud e B) :
      k.j H (fun i => (x i).ten y) = k.j H x
  j_act {e : Env} {A B : Slot} [Live A] [Live B] {g : BasisChange B A} :
    e.Ready g → ∀ (x : ι → Cloud e A), k.j H (Cloud.act g ∘ x) = k.j H x
  insertion {e : Env} {A : Slot} [Live A] {κ : Type} [Finite κ] [Nonempty κ]
    (i : κ ↪ ι) (x : ι → Cloud e A) :
    k.j (H.reindex i) (x ∘ i) ≤ k.j H x
  const {e : Env} {A : Slot} [Live A] (x : Cloud e A) :
    k.Flows H (fun _ => x) (fun _ => x)
  disk {e : Env} {A : Slot} [Live A] {x : ι → Cloud e A} {u} :
    k.Flows H x u → ∀ i, ∀ z ∈ (H.hole i).disk, u z = x i
  bound {e : Env} {A : Slot} [Live A] {x y : ι → Cloud e A} {u v} :
    k.Flows H x u → k.Flows H y v → ∀ d : ℝ, (∀ i, dist (x i) (y i) ≤ d) →
      ∀ z, dist (u z) (v z) ≤ d
  centered {e : Env} {A : Slot} [Live A] {x : ι → Cloud e A} {u} :
    k.Flows H x u → (∀ i, vol (x i) = 0) → ∀ z, vol (u z) = 0
  act {e : Env} {A B : Slot} [Live A] [Live B] {g : BasisChange B A} {x : ι → Cloud e A} {u} :
    k.Flows H x u → e.Ready g → k.Flows H (Cloud.act g ∘ x) (Cloud.act g ∘ u)
  ten {e : Env} {A B : Slot} [Live A] [Live B] {x : ι → Cloud e A} {y : ι → Cloud e B} {u v} :
    k.Flows H x u → k.Flows H y v →
      k.Flows H (fun i => (x i).ten (y i)) (fun z => (u z).ten (v z))
  comparison {Y : Type} [MetricSpace Y] [Surface Y] [GoodMetric Y] [CompactSpace Y] [ConnectedSpace Y]
    {κ : Type} [Finite κ] [Nonempty κ] (G : Config Y κ)
    {e : Env} {A : Slot} [Live A] {x : ι → Cloud e A} {u y v} :
    k.Flows H x u → k.Flows G y v → ∀ (p : ℂ → X) (q : ℂ → Y) (z : ℂ),
      HolAt p z → p z ∈ H.free → HolAt q z → q z ∈ G.free →
      SubAt (fun ζ => dist (u (p ζ)) (v (q ζ))) z
  jensen {Y : Type} [MetricSpace Y] [Surface Y] [GoodMetric Y] [CompactSpace Y] [ConnectedSpace Y]
    {κ : Type} [Finite κ] [Nonempty κ] (G : Config Y κ)
    {e : Env} {A : Slot} [Live A] (x : ι → κ → Cloud e A) (u : ι → Y → Cloud e A) :
    (∀ i, k.Flows G (x i) (u i)) → SubOn (fun z => k.j H (fun i => u i z)) G.free
  /-- Maximum principle for internal uncentered action, in a zero-volume case. -/
  maximum {e : Env} {A B : Slot} [Live A] [Live B] {x : ι → Cloud e A} {y : ι → Cloud e B} {u v}
    (g : (ℕ → W.disk) → BasisChange B A) (p : ℂ → X) (h : ℂ → ℝ) :
    k.Flows H x u → k.Flows H y v →
    HolOn p W.disk → MapsTo p W.disk H.free →
    OpDisk (fun z => (g z).mat) → (∀ z, e.Ready (g z)) →
    ContinuousOn h W.disk → HarmOn h W.inner →
    let st (z : ℕ → W.disk) := limUnder (e.u : Filter ℕ) (fun i => (z i : ℂ))
    let a z := Cloud.act (g z) (u (p (st z)))
    let b z := v (p (st z))
    (∀ z, vol (a z) = 0) → (∀ z, vol (b z) = 0) →
    (∀ z, (∀ i, (z i : ℂ) ∈ W.edge) → dist (a z) (b z) ≤ h (st z)) →
      ∀ z, dist (a z) (b z) ≤ h (st z)

end

/-- Native hole interpolation and energy package. -/
structure Kernel extends KernelRecipe where
  works {X : Type} [MetricSpace X] [Surface X] [GoodMetric X] [CompactSpace X] [ConnectedSpace X]
    {ι : Type} [Finite ι] [Nonempty ι] (H : Config X ι) : toKernelRecipe.Works H
  /-- A single fresh slot suffices. -/
  fresh (e : Env) : ∃ Q : Slot, ∃ _ : Live Q,
    ∀ {X : Type} [MetricSpace X] [Surface X] [GoodMetric X] [CompactSpace X] [ConnectedSpace X]
    {ι : Type} [Finite ι] [Nonempty ι] (H : Config X ι) {A : Slot} [Live A] (x : ι → Cloud e A),
      ∃ u, Flows H (fun i => (x i).amp Q) u
  /-- Tangent control by the twin-hole cost. -/
  twins : ∃ R : ℝ, 4 ≤ R ∧ ∃ C : ℝ, 0 < C ∧
    ∀ {X : Type} [MetricSpace X] [Surface X] [GoodMetric X] [CompactSpace X] [ConnectedSpace X]
    {S : Type} [Finite S] [Nonempty S]
      (H : Config X (S ⊕ S)) (r : ℝ), Twins R r H →
    ∀ {e : Env} {A : Slot} [Live A] (x : S ⊕ S → Cloud e A) (o : Cloud e A),
      (∑ᶠ i, (tx o (x (.inl i)) (x (.inr i)))^2) ≤
        C * (1 - Real.log r) * j H x
  /-- C12 transport cost bound. The graph leakage in local frames,
  normalized per **target** dimension; `m` accounts for target mode count. -/
  transport {X : Type} [MetricSpace X] [Surface X] [GoodMetric X] [CompactSpace X] [ConnectedSpace X]
    {S : Type} [Finite S] [Nonempty S] (H : Config X (S ⊕ S))
    {e : Env} {A : Slot} [Live A]
    {L M : ℕ → ℕ} [Live (mode L)] [Live (mode M)] {l m : ℝ}
    (T : Op (mode M * A) (mode L * A)) (f : S ⊕ S → Reindex A A)
    (d : X → ℕ) (δ : ℕ → S ⊕ S → ℂ)
    (x y : Cloud e A) :
    (Function.support d).Finite → Tendsto δ (e.u : Filter ℕ) (𝓝 0) →
    (∀ᶠ n in e.u, Remits (L := L n) (M := M n) H d (δ n) (fun i => f i n) (T n)) →
    e.Tame T →
    0 < l → Tendsto (fun n => e.lam n * L n) (e.u : Filter ℕ) (𝓝 l) →
    0 < m → Tendsto (fun n => e.lam n * M n) (e.u : Filter ℕ) (𝓝 m) →
    2 * π * Nat.card S * m * Cloud.leak (Cloud.ten 0 x) T (Cloud.ten 0 y) ≤
      j H (fun i => Cloud.perm (f i) (Sum.elim (fun _ => x) (fun _ => y) i))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
