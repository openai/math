module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.ZipPost
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Radiance

/-! Choosing a finite monomial grid. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith Toric Shutter
open scoped Ac

variable {B : Base} {L : ℝ} {G : Type} {Y : Yard B L}
variable {ι : Type} [Fintype ι]

/-- Monomial grid. -/
structure Weft (ι : Type) where
  index : ι ↪ ℕ
  test : Finset (ι × Set.Ioo (0 : ℚ) 1)
  car : (test → Bool) → ι → ℝ

namespace Weft
variable (r : Weft ι)

abbrev Row := r.test → Bool

def zip (j : r.test) : Zip :=
  ⟨r.index j.1.1, j.1.2, j.1.2.2.1, j.1.2.2.2⟩

def Agrees (k : r.Row) (x : ι → ℝ) : Prop :=
  ∀ j, if k j then x j.1.1 ≤ (r.zip j).r else ((r.zip j).r : ℝ) ≤ x j.1.1

def toll (S : SectorRay B G) (c : ι → ℝ) (k : r.Row) (i) := S.rate c i (r.car k)

def steps (S : SectorRay B G) (c : ι → ℝ) (N : ℝ) (k : r.Row) (i) :=
  N + r.toll S c k i

def Fits (S : SectorRay B G) (c : ι → ℝ) (mesh : ℝ) :=
  ∀ (k : r.Row) (x : ι → ℝ), x ∈ Set.Icc 0 1 → r.Agrees k x →
    ∀ i, S.rate c i x ≤ r.toll S c k i + mesh

lemma mesh [Fintype G] (e : ι ↪ ℕ) (S : SectorRay B G) (c : ι → ℝ)
    {m} (p : 0 < m) :
    ∃ r : Weft ι, r.index = e ∧ r.Fits S c m := by
  classical
  let I : Set (ι → ℝ) := Set.Icc 0 1
  let D := (I ×ˢ I) ∩ ⋃ i, {z | S.rate c i z.2 + m ≤ S.rate c i z.1}
  have cp : IsCompact D := (isCompact_Icc.prod isCompact_Icc).inter_right <|
    isClosed_iUnion_of_finite fun i => isClosed_le
      (by unfold SectorRay.rate SectorRay.fee; fun_prop)
      (by unfold SectorRay.rate SectorRay.fee; fun_prop)
  let U (a : ι × Set.Ioo (0 : ℚ) 1) := {z : (ι → ℝ) × (ι → ℝ) |
    min (z.1 a.1) (z.2 a.1) < (a.2.1 : ℝ) } ∩ {z | (a.2.1 : ℝ) < max (z.1 a.1) (z.2 a.1)}
  have all : D ⊆ ⋃ a, U a := by
    rintro ⟨x,y⟩ ⟨⟨⟨a,b⟩,⟨c',d⟩⟩,q⟩
    obtain ⟨i,big : S.rate c _ _ + m ≤ _⟩ := Set.mem_iUnion.mp q
    change S.rate c _ y + m ≤ S.rate c _ x at big
    obtain ⟨j,h⟩ : ∃ j, x j ≠ y j := by
      by_contra! k
      rw [funext k] at big; linarith
    obtain ⟨t,l,r⟩ := exists_rat_btwn (show min (x j) (y j) < max (x j) (y j) by grind)

    have lo : 0 < (t : ℝ) := lt_of_le_of_lt (le_min (a j) (c' j)) l
    have hi : (t : ℝ) < 1 := lt_of_lt_of_le r (max_le (b j) (d j))
    exact Set.mem_iUnion.mpr ⟨(j,⟨t,by exact_mod_cast lo,by exact_mod_cast hi⟩),l,r⟩
  obtain ⟨t,h⟩ := cp.elim_finite_subcover U
    (fun _ => (isOpen_lt (by fun_prop) continuous_const).inter
      (isOpen_lt continuous_const (by fun_prop))) all
  let u : Weft ι := ⟨e,t,0⟩
  let r := {u with car := fun k => Classical.epsilon fun y => y ∈ I ∧ u.Agrees k y}
  refine ⟨r,rfl,?_⟩
  intro k x a b i
  let y := r.car k
  obtain ⟨c',d⟩ : y ∈ I ∧ r.Agrees k y := Classical.epsilon_spec (show ∃ y, y ∈ I ∧ u.Agrees k y from ⟨x,a,b⟩)
  change _ ≤ S.rate c _ y + m
  by_contra! lt
  have mem : (x,y) ∈ D := ⟨⟨a,c'⟩,Set.mem_iUnion.mpr ⟨i,lt.le⟩⟩
  obtain ⟨z,q,l,g⟩ := Set.mem_iUnion₂.mp (h mem)
  specialize b ⟨z,q⟩
  specialize d ⟨z,q⟩
  split at b
  · rename_i h; rw [ite_eq_left h] at d
    exact g.not_ge (max_le b d)
  · rename_i h; rw [ite_eq_right h] at d
    exact l.not_ge (le_min b d)


end Weft

variable [Full B.R]

structure Bobbin (s : Shirt Y G) (ι : Type) where
  core : Y.Core
  base : ℝ
  center : ι → ℝ
  grid : Weft ι
  mesh : ℝ

namespace Bobbin
variable {s : Shirt Y G} (b : Bobbin s ι)

abbrev fee := b.grid.toll s.ray b.center
abbrev v := b.grid.steps s.ray b.center b.base

structure Good [Fintype G] : Prop extends
    s.Gate b.grid.zip b.v b.base b.core where
  size : 0 ≤ b.mesh
  fits : b.grid.Fits s.ray b.center b.mesh
  bound (k i) : b.fee k i ≤ b.base

lemma get [ETape.RankAPI] [Fintype G] [∀ i, (s.ray.v i).canSpec.Good]
    (d : s.Valid) (e : ι ↪ ℕ) (c : ι → ℝ) {m} (p : 0 < m) :
    ∃ b : Bobbin s ι, b.Good ∧ b.grid.index = e ∧ b.center = c ∧ b.mesh = m := by
  obtain ⟨r,h,f⟩ := Weft.mesh e s.ray c p
  let v := r.toll s.ray c
  obtain ⟨n,bd⟩ := (Set.finite_range (fun z : r.Row × G => |v z.1 z.2|)).bddAbove
  let N := max n 0
  have k j i : |v j i| ≤ N := le_max_of_le_left (bd ⟨(j,i),rfl⟩)

  have nn j : 0 ≤ r.steps s.ray c N j :=
    fun i => neg_le_iff_add_nonneg'.mp (abs_le.mp (k j i)).1
  have eq j : (∑ i, r.steps s.ray c N j i) = s.g * N := by
    simp [Weft.steps,Weft.toll,Finset.sum_add_distrib,d.ray.rate_zero,
      Shirt.g,Nat.card_eq_fintype_card]
  obtain ⟨A,g⟩ := d.gate (le_max_right n 0) r.zip _ nn eq
  exact ⟨⟨A,N,c,r,m⟩,⟨g,p.le,f,fun j i => (abs_le.mp (k j i)).2⟩,h,rfl,rfl⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bobbin
