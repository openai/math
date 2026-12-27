module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.HeatDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Roll
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Stitch

/-!
# Hodge grid interface

* Arrows on complex wires are measured contravariantly by real label
  arrows in `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro`.
* Index `(i, j)` has weight `i+j`. Edges go in the direction `(1, -1)`
  (not necessarily reversible).
* The input path is the antidiagonal of weight 1.
* `resolution` is how much digit data suffices for retaining the
  outer interval of the grid.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro

open World.Pad Stitch _root_.Filter Filter Topology

variable {ι : Type} {e : Macro ι} {I : Span}

namespace Roll

section

open _root_.Matrix Matrix

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

def turn (x : e.Roll I (α × Fin 2)) (g : ι → Matrix α α ℂ) := x.act (fun i => labels (g i))

@[simp] lemma p_turn (x : e.Roll I (α × Fin 2)) (g : ι → Matrix α α ℂ) (i : ι) :
    (x.turn g).p i = (x.p i).turn (g i) := rfl

/-- Complex wire arrow. -/
def Leads (x : e.Roll I (α × Fin 2)) (f : ι → Matrix β α ℂ) (y : e.Roll I (β × Fin 2)) : Prop :=
  y.Arrow (fun i => rMat (f i)ᵀ) x

/-- Single-wire complex arrow. -/
def Lead (x : e.Roll I (Fin 2)) (z : ι → ℂ) (y : e.Roll I (Fin 2)) : Prop :=
  y.Arrow (fun i => rMul (z i)) x

/-- Loss of length when joining with a dilated (colder, for nonnegative t) object. -/
def deficiency (x : e.Roll I α) (t : ι → ℝ) (y : e.Roll I α) :=
  y.full.len - (x.full ⊔ (y.dilate t).full).len

end

/-- Roll-wise complex Maxwell. -/
def Node (x : e.Roll I (Fin 2)) : Prop := ∀ i, (x.p i).Node

/-- Conjugate. -/
def bar (x : e.Roll I (Fin 2)) := x.act (fun _ => rConj)

@[simp] lemma p_bar (x : e.Roll I (Fin 2)) (i : ι) : x.bar.p i = (x.p i).bar := rfl

/-- Bounded pairwise shear costs (on the exponential scale). -/
def Tame (x y : e.Roll I (Fin 2)) (C : ℝ) : Prop :=
  ∀ᶠ i in e.filter, (x.p i).PairSPD (y.p i) (Real.exp (C * (e.s i).k))

/-- Tiny order bound (label dilation by e^{Ck} of source lies below target). -/
def Tiny (x y : e.Roll I (Fin 2)) (C : ℝ) : Prop :=
  (x.dilate (fun i => C * (e.s i).k)).full ≤ y.full

/-- Directed low-energy edge. -/
structure Edge (x y : e.Roll I (Fin 2)) : Prop where
  left : x.Node
  right : y.Node
  tame : ∃ C > (0:ℝ), x.Tame y C
  low : Tendsto (fun i => H (x.p i, y.p i) * (e.s i).k / (e.s i).r) e.filter (𝓝 0)

end Roll

/-! ## Grid -/

/-- Test width, in steps of `floor(log₂ k)`. -/
def resolution (N : ℤ) : ℕ := 100 * N.toNat + 100

def testBand (e : Macro ι) (n : ℕ) (i : ι) :=
  Band.symm (n * Nat.log 2 (e.s i).k)

def test (e : Macro ι) (n : ℕ) : Strip ι (Fin 2) :=
  fun i _ => e.testBand n i

/-- A path with resolved square properties. Indices `[-N, N+1]`. -/
structure PathShape (N : ℤ) (C : ℝ) (P : ℤ → e.Roll I (Fin 2)) : Prop where
  range : 1 ≤ N
  bound : 0 < C
  width : 0 < I.width
  nodes : ∀ i ∈ Set.Icc (-N) (N+1), (P i).Node
  edge : ∀ i ∈ Set.Icc (-N) N, (P i).Edge (P (i+1))
  tame : ∀ i ∈ Set.Icc (-N) (N+1), ∀ j ∈ Set.Icc (-N) (N+1), (P i).Tame (P j) C
  tiny : ∀ i ∈ Set.Icc (-N) (N+1), ∀ j ∈ Set.Icc (-N) (N+1), (P i).Tiny (P j) C
  square : ∀ i ∈ Set.Icc (-N) N,
    Obj.Facet I.width (·.digits (e.test 2).outer)
      ((P i).full ⊓ (P (i+1)).full) (P i).full (P (i+1)).full
      ((P i).full ⊔ (P (i+1)).full)

/-- A grid over the indicated square of indices `[-N, N]²`.

The `tiles` field includes squares with bottom vertex at the positive edge,
so also mentions the `N+1` slots; no claims on Node or length there.
-/
structure Grid (N : ℤ) (C : ℝ) (W : ℤ → ℤ → e.Roll I (Fin 2)) : Prop where
  range : 1 ≤ N
  bound : 0 < C
  width : 0 < I.width
  nodes : ∀ ⦃i j⦄, i ∈ Set.Icc (-N) N → j ∈ Set.Icc (-N) N → (W i j).Node
  tame : ∀ ⦃i j k l⦄, i ∈ Set.Icc (-N) N → j ∈ Set.Icc (-N) N →
    k ∈ Set.Icc (-N) N → l ∈ Set.Icc (-N) N → (W i j).Tame (W k l) C
  tiny : ∀ ⦃i j k l⦄, i ∈ Set.Icc (-N) N → j ∈ Set.Icc (-N) N →
    k ∈ Set.Icc (-N) N → l ∈ Set.Icc (-N) N → (W i j).Tiny (W k l) C
  edge : ∀ ⦃i j⦄, i ∈ Set.Ico (-N) N → j ∈ Set.Ico (-N) N →
    (W i (j+1)).Edge (W (i+1) j)
  tiles : Tiles N (fun i j => (W i j).full)
  len : ∀ ⦃i j⦄, i ∈ Set.Icc (-N) N → j ∈ Set.Icc (-N) N →
    (W i j).full.len = (W 0 0).full.len + ↑(I.width * (i+j : ℝ))
  retain : Obj.Sharp (·.digits (e.test (resolution N)).outer)
    (W (-N) (-N)).full (W N N).full

namespace Grid

variable {N : ℤ} {C : ℝ} {W : ℤ → ℤ → e.Roll I (Fin 2)} {i j k l : ℤ}
variable (h : Grid N C W)

include h

lemma zero : (0:ℤ) ∈ Set.Icc (-N) N := by
  constructor <;> linarith [h.range]

lemma one : (1:ℤ) ∈ Set.Icc (-N) N := by
  constructor <;> linarith [h.range]

lemma neg_one : (-1:ℤ) ∈ Set.Icc (-N) N := by
  constructor <;> linarith [h.range]

lemma bottom : -N ∈ Set.Icc (-N) N := ⟨le_rfl, h.zero.1.trans h.zero.2⟩

lemma top : N ∈ Set.Icc (-N) N := ⟨h.bottom.2, le_rfl⟩

lemma mono (lo_i : -N ≤ i) (lo_j : -N ≤ j) (hi_k : k ≤ N) (hi_l : l ≤ N)
    (hik : i ≤ k) (hjl : j ≤ l) : (W i j).full ≤ (W k l).full :=
  h.tiles.mono lo_i hik hi_k lo_j hjl hi_l

lemma mem (hi : i ∈ Set.Icc (-N) N) (hj : j ∈ Set.Icc (-N) N) :
    (W i j).full ∈ Set.Icc (W (-N) (-N)).full (W N N).full :=
  ⟨h.mono le_rfl le_rfl hi.2 hj.2 hi.1 hj.1, h.mono hi.1 hj.1 le_rfl le_rfl hi.2 hj.2⟩

lemma inf (hi : i ∈ Set.Icc (-N) N) (hj : j ∈ Set.Icc (-N) N)
    (hk : k ∈ Set.Icc (-N) N) (hl : l ∈ Set.Icc (-N) N) :
    (W i j).full ⊓ (W k l).full = (W (min i k) (min j l)).full :=
  (h.tiles.lattice hi.1 hi.2 hj.1 hj.2 hk.1 hk.2 hl.1 hl.2).inf

lemma sup (hi : i ∈ Set.Icc (-N) N) (hj : j ∈ Set.Icc (-N) N)
    (hk : k ∈ Set.Icc (-N) N) (hl : l ∈ Set.Icc (-N) N) :
    (W i j).full ⊔ (W k l).full = (W (max i k) (max j l)).full :=
  (h.tiles.lattice hi.1 hi.2 hj.1 hj.2 hk.1 hk.2 hl.1 hl.2).sup

lemma center : Diamond (W 0 0).full (W 0 1).full (W 1 0).full (W 1 1).full :=
  h.tiles.tile 0 0 h.zero.1 h.zero.2 h.zero.1 h.zero.2

end Grid

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro
