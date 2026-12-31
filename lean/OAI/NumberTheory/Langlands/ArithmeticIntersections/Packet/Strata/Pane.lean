module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Strata.Layer
public import OAI.NumberTheory.Langlands.RankPP.Ranked
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cell

/-!
# Measured window pane on all bins

P1 stabilization:windows, here over right-shift horizon bins (inverse shifts).
Multiply lengths by bin weight. Use open Jordan bins (covers all Jordan bins
up to null sets).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Strata

open scoped NNReal
open Set TimeGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

/-- Open Jordan bin of inverse shifts. -/
@[ext]
structure Bin (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G] where
  set : Set (TimeGroup G)
  isOpen : IsOpen set
  jordanSet : JordanSet (kappa G) set

namespace Bin

instance : PartialOrder (Bin G) :=
  PartialOrder.lift set fun _ _ => Bin.ext

theorem le_def {a b : Bin G} : a ≤ b ↔ a.set ⊆ b.set := Iff.rfl

def ofCell (c : Cell G) : Bin G := ⟨c.set, c.isOpen, c.jordanSet⟩

@[simp] theorem set_ofCell (c : Cell G) : (ofCell c).set = c.set := rfl

def area (b : Bin G) : ℝ := (kappa G).real b.set

@[simp] theorem area_ofCell (c : Cell G) : (ofCell c).area = c.area := rfl

def Early (b : Bin G) (early late : Strip G) (depth : ℝ) : Prop :=
  (∀ z ∈ closure b.set, MapsTo (· * z⁻¹) (closure early.cell.set) late.cell.set) ∧
  ∀ x ∈ closure late.cell.set, depth < scale x * (late.age - early.age)

def Late (b : Bin G) (late early : Strip G) (depth : ℝ) : Prop :=
  (∀ z ∈ closure b.set, MapsTo (· * z) (closure late.cell.set) early.cell.set) ∧
  ∀ x ∈ closure late.cell.set, depth < scale x * (early.age - late.age)

end Bin

variable (G) in
structure Pane (S : RankPP Mat) where
  atBin : Bin G → Layer S
  scale (b d) : (atBin b d).scale = b.area * d
  complete (b d) : (atBin b d).dst.Complete
  res {b c : Bin G} (h : c ≤ b) : (atBin b).Hom (atBin c)
  res_sp {b c : Bin G} (h : c ≤ b) (d) {a} (p : S.pred a) :
    res h d ((atBin b d).sp p) = (atBin c d).sp p
  res_refl (b : Bin G) (d) {a} (p : (atBin b d).dst.pred a) :
    res (le_refl b) d p = p
  res_trans {b c r : Bin G} (h : c ≤ b) (k : r ≤ c) (d) {a} (p : (atBin b d).dst.pred a) :
    res k d (res h d p) = res (k.trans h) d p
  len_sum {ι : Type} [Fintype ι] (b : Bin G) (c : ι → Bin G) (h : ∀ i, c i ≤ b)
      (hd : Pairwise fun i j => Disjoint (c i).set (c j).set)
      (hs : ∑ i, (c i).area = b.area) (d) {a} (p : (atBin b d).dst.pred a) :
    ∑ i, (atBin (c i) d).dst.len (res (h i) d p) = (atBin b d).dst.len p

namespace Pane
variable {S T : RankPP Mat}

instance : CoeFun (Pane G S) (fun _ => Bin G → Layer S) := ⟨atBin⟩

/-- A generic homomorphism admits a lift to the panes (commuting with all
windows, layers, restriction; length preserving). -/
def Compat (P : Pane G S) (Q : Pane G T) (f : S.Hom T) : Prop :=
  ∃ F : ∀ b, (P b).Hom (Q b),
    (∀ b d {a} (p : S.pred a), F b d ((P b d).sp p) = (Q b d).sp (f p)) ∧
    (∀ b d {a} (p : (P b d).dst.pred a), (Q b d).dst.len (F b d p) = (P b d).dst.len p) ∧
    ∀ {b c : Bin G} (h : c ≤ b) d {a} (p : (P b d).dst.pred a),
      F c d (P.res h d p) = Q.res h d (F b d p)

end Pane

end Strata
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
