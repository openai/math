module
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.TensorWalls
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Kinds
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Mark
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Standard
public import OAI.NumberTheory.BSD.RADCOM.HMat.Det

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet

namespace TensorWalls

variable {C : Sheet} (Y : TensorWalls C) (pool : Set ℕ)

/-- Standard tensor wall system on a pool of axes. Rational (`false`)
or real (`true`). -/
structure IsStd [C.Tensor] [C.Length] (rw : Bool) : Prop where
  coherent : Y.Coherent pool (WallDom.axes · rw)
  std {s : Finset ℕ} : ↑s ⊆ pool → (Y.wall s).IsStd s rw 1

/-- Triangle on each axis pair. -/
def Triangle : Prop :=
  ∀ ⦃i j⦄, i ∈ pool → j ∈ pool → i ≠ j → (Y.wall {i,j}).TriangleAt i j (WallRep.triWidth {i,j} i j)

end TensorWalls

namespace C05

/-- Padded system raw data. Also used for tensor walls with marker. -/
@[ext]
structure Padded (T : Tower) (C : Sheet) extends TensorWalls C where
  mark : Finset ℕ → MarkMap T C

namespace Padded

variable {T : Tower} {C C' : Sheet} (W : Padded T C)

/-- Apply a (strict monoidal) functor. -/
def map (F : C.Map C') : Padded T C' where
  toTensorWalls := W.toTensorWalls.map F
  mark s H A u := F.arr (W.mark s H A u)

variable [C.Tensor]
variable (pool : Set ℕ) (D E : Finset ℕ → WallDom) (P : Finset ℕ → HMat ℕ → Prop)
variable (Y : TensorWalls C)

/-- Marker compatibility (additional clause to right action). -/
def MarkCompat : Prop :=
  ∀ ⦃s t : Finset ℕ⦄ ⦃A B H u⦄,
    ↑s ⊆ pool → ↑t ⊆ pool → Disjoint s t → (D s).Valid A → (E t).Valid B →
    P s H → u ∈ T.H H →
    W.mul s t (A + H) B ⊚ W.mark s H A u * (Y.X t B).id =
      W.mark (s ∪ t) H (A + B) u ⊚ W.mul s t A B

variable [C.Linear KB]

/-- Laws and compatibility, independent of cover or lex. -/
structure Laws : Prop where
  action : W.toTensorWalls.RightAction pool D E Y
  compat : W.MarkCompat pool D E P Y
  laws {s : Finset ℕ} : ↑s ⊆ pool → (W.wall s).Laws (D s)
  markLaws {s : Finset ℕ} : ↑s ⊆ pool → (W.wall s).MarkLaws (D s) (P s) (W.mark s)
  linear {s : Finset ℕ} : ↑s ⊆ pool → (W.wall s).MarkLinear (D s) (W.mark s)

/-- Laws and covers. -/
structure CoverLaws : Prop extends W.Laws pool D E P Y where
  cover {s : Finset ℕ} : ↑s ⊆ pool → (W.wall s).Cover (D s)
  markCover {s : Finset ℕ} : ↑s ⊆ pool → (W.wall s).MarkCover (D s) (P s) (W.mark s)

/-- Laws and left exactness. -/
structure LexLaws : Prop extends W.Laws pool D E P Y where
  lex {s : Finset ℕ} : ↑s ⊆ pool → (W.wall s).Lex (D s)
  markLex {s : Finset ℕ} : ↑s ⊆ pool → (W.mark s).Lex (D s) (P s)

variable [C.Length]

structure IsExtension (z p : Finset ℕ) (Y : TensorWalls C) : Prop
    extends W.CoverLaws p (fun s => WallDom.rat (z ∪ s)) WallDom.rat
      (fun _ => (WallDom.rat z).Valid) Y where
  rk {s : Finset ℕ} {A} :
    s ⊆ p → (WallDom.rat (z ∪ s)).Valid A →
    (W.X s A).rk = (A.restr (z ∪ s)).detP

/-- Tensor walls of two kinds, with marker on true-kind.
Triangle imposed separately, as is the requirement that
true-kind axes in pool have a single color. -/
structure IsTwo (k : Kinds) (pool : Set ℕ) (rw : Bool) : Prop
    extends W.CoverLaws pool (k.dom · rw) (k.dom · rw) k.Allows W.toTensorWalls where
  coherent : W.toTensorWalls.Coherent pool (k.dom · rw)

  rk {s : Finset ℕ} {A} :
    ↑s ⊆ pool → k.Valid s rw A → (W.X s A).rk = (A.restr s).detP

end Padded

/-- Triangle on each single-kind pair. -/
def TensorTriangles {C : Sheet} (Y : TensorWalls C) (k : Kinds) (pool : Set ℕ) : Prop :=
  ∀ c, Y.Triangle {i ∈ pool | k i = c}

namespace Padded

open Filter Topology

variable {T : Tower} {C : Sheet} [C.Tensor] [C.Linear KB]

/-- Coupled laws on the pairs, with markers on the true-kind axes. -/
abbrev CoupledLaws (W : Padded T C) (k : Kinds) (p : Pairs) (b : ℕ)
    (Y : TensorWalls C) : Prop :=
  W.LexLaws p.pad (fun s => k.dom (p.axes b ∪ s) false) (k.dom · false)
    (fun s => k.Allows (p.axes b ∪ s)) Y

variable [C.Length]

/-- A limit with coupled length formula, after rescaling. -/
structure CoupledLimit (W : ℕ → Padded T C) (k : Kinds) (p : Pairs) (b : ℕ)
    (Y : TensorWalls C) (U : Ultrafilter ℕ) (r : ℕ → ℝ) (c : ℝ) : Prop where
  laws (n : ℕ) : (W n).CoupledLaws k p b Y
  pos : 0 < c
  scale (n) : 0 < r n
  tendsto {s : Finset ℕ} {A} :
    s ⊆ p.pad → k.Valid (p.axes b ∪ s) false A →
    Tendsto (fun n => r n * ((W n).X s A).rk) U
      (𝓝 (((A + c • p.form b).restr (p.axes b ∪ s)).detP))

end Padded
end C05
end OAI.NumberTheory.BSD.RADCOM
