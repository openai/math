module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PairDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.SharedCat Filter Topology
attribute [local instance 2000] Preorder.smallCategory

namespace BSD.P2.Along

universe v u

/-- Sequence of tubes. -/
structure TubeSeq where
  z : ℕ → ℝ
  edge : ℕ → Seam
  z_pos (n) : 0 < z n
  z_tendsto : Tendsto z atTop (𝓝 0)
  edge_nonneg (n) : 0 ≤ edge n
  edge_compact (n) : (edge n).Compact

namespace TubeSeq

variable (T : TubeSeq)

/-- One collection of paired evaluations.
For a prescribed master pole `m`, we choose the widths to divide
`m.width` exactly. -/
structure SampleSet (n : ℕ) (m : Pole) where
  a : ℕ
  b : ℕ
  t : ℝ
  s : ℝ
  X : ℕ → Tick
  Y : ℕ → Tick
  a_pos : 0 < a
  b_pos : 0 < b
  t_pos : 0 < t
  s_pos : 0 < s
  s_lt : s < t
  mul_t : (a : ℝ) * t = m.width
  mul_s : (b : ℝ) * s = m.width
  upper : t ≤ T.z n
  master : T.z n • Pole.H ≤ m
  widthX (i) : (X i).pole.width = t
  widthY (i) : (Y i).pole.width = s
  disjX : Pairwise fun i j => (X i).pole ⊓ (X j).pole = 0
  disjY : Pairwise fun i j => (Y i).pole ⊓ (Y j).pole = 0
  freshX (i) : (X i).pole ⊓ m = 0
  freshY (i) : (Y i).pole ⊓ m = 0
  qual (i) : (T.edge n).Qual (X i) (Y i)

/-- Paired evaluations with first widths `t` asymptotic to
`(1-η)^2 * T.z n`. -/
def Samples : Prop :=
  ∀ (m : Pole), Pole.H ≤ m → ∀ (η : ℝ), 0 < η → η < 1/4 →
    ∃ pair : ∀ n, T.SampleSet n m,
      Tendsto (fun n => (pair n).t / T.z n) atTop (𝓝 ((1-η)^2))

/-- The representative with widths bumped up by `z`. -/
def pad (n : ℕ) (p q : Pole) : Pole × Pole :=
  (p + T.z n • Pole.H, q + T.z n • Pole.H)

variable {C : Type u} [Category.{v} C] [Abelian C] [Length C] [Length.Complete C]
variable (W : PairSheet C)

/-- Length of the quotient. -/
def klen (n : ℕ) (D : Pole × Pole) : ℝ :=
  len (W.obj D) - size (W.vanish D (T.edge n))

/-- Directed gap, measured modulo the seam kernel in a common rectangle. -/
def gap (n : ℕ) {A B D : Pole × Pole} (ha : A ≤ D) (hb : B ≤ D) : ℝ :=
  dirDist (W.cut ha ⊔ W.vanish D (T.edge n)) (W.cut hb ⊔ W.vanish D (T.edge n))

structure Glued (r : ℝ) : Prop where
  small {n : ℕ} {D : Pole × Pole} (h : D.1.width ≤ T.z n ∨ D.2.width ≤ T.z n) :
    W.vanish D (T.edge n) = ⊥
  length {p q : Pole} (hp : 0 ≤ p.width) (hq : 0 ≤ q.width) :
    Tendsto (fun n => T.klen W n (T.pad n p q) / T.z n) atTop (𝓝 (r * (p + q).width))
  compare {p q p' q' : Pole} (hp : 0 ≤ p.width) (hq : 0 ≤ q.width)
    (hp' : 0 ≤ p'.width) (hq' : 0 ≤ q'.width)
    (hle : p + q ≤ p' + q')
    {D : ℕ → Pole × Pole} (ha : ∀ n, T.pad n p q ≤ D n)
    (hb : ∀ n, T.pad n p' q' ≤ D n) :
    Tendsto (fun n => T.gap W n (ha n) (hb n) / T.z n) atTop (𝓝 0)

end TubeSeq

end BSD.P2.Along

end OAI.NumberTheory.BirchSwinnertonDyer
