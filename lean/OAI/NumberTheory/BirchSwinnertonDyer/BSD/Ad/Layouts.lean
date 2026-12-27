module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ACore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Env
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF.TFKind
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Placement
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Blocks
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Flat H H.Row Filter Topology
open scoped Classical

/-- Planar coordinates in the base: first and second coordinate axes. -/
def coord (x y : ℝ) : Base := PiLp.single 2 0 x + PiLp.single 2 1 y

@[simp] theorem coord_zero : coord 0 0 = 0 := by ext; simp [coord]

/-- A layout for column labels, coded into words on finite legs. -/
structure Rack (I : Type) where
  box : Box Base
  code : I ↪ box.I

variable {I J K L D : Type}

namespace Rack

/-- Pad a row matrix with zero columns. -/
def pad [Zero K] (R : Rack I) (M : Matrix D I K) : Matrix D R.box.I K :=
  fun a => Function.extend R.code (M a) 0

@[simp] theorem pad_code [Zero K] (R : Rack I) (M : Matrix D I K) (a i) :
    R.pad M a (R.code i) = M a i := R.code.injective.extend_apply ..

theorem pad_of_not [Zero K] (R : Rack I) (M : Matrix D I K) (a) {i} (h : i ∉ Set.range R.code) :
    R.pad M a i = 0 := Function.extend_apply' _ _ _ h

/-- Tensor rooted at a probe. -/
@[instance_reducible] def tensor [Zero K] [Finite D] (R : Rack I) (M : Matrix D I K)
    (q : Base) : Ten Base K :=
  ((Box.leg q D).prod R.box).tensor (fun j => R.pad M j.1 j.2)

@[simp] theorem tensor_val [Zero K] [Finite D] (R : Rack I) (M : Matrix D I K) (q : Base) (j) :
    (R.tensor M q).val j = R.pad M j.1 j.2 := rfl

@[instance_reducible] def full (b : Box Base) : Rack b.I := ⟨b, .refl _⟩

@[simp] theorem pad_full [Zero K] (b : Box Base) (M : Matrix D b.I K) :
    (full b).pad M = M :=
  Matrix.ext fun i j => (full b).pad_code M i j

@[instance_reducible] def leg (p : Base) (I : Type) [Finite I] : Rack I :=
  full (Box.leg p I)

@[instance_reducible] def prod (R : Rack I) (S : Rack J) : Rack (I × J) :=
  ⟨R.box.prod S.box, R.code.prodMap S.code⟩

@[simp] theorem prod_code (R : Rack I) (S : Rack J) (i) :
    (R.prod S).code i = (R.code i.1,S.code i.2) := rfl

/-- Supports used for a full tag (always includes zero). -/
def tags (R : Rack I) (S : Rack J) : Finset Base :=
  insert 0 (R.box.support ∪ S.box.support)

@[simp] theorem zero_mem_tags (R : Rack I) (S : Rack J) : 0 ∈ tags R S :=
  Finset.mem_insert_self ..

theorem on_tags_left (R : Rack I) (S : Rack J) : R.box.On (tags R S) := by
  rw [Box.on_iff]
  intro p hp
  simp [tags,hp]

theorem on_tags_right (R : Rack I) (S : Rack J) : S.box.On (tags R S) := by
  rw [Box.on_iff]
  intro p hp
  simp [tags,hp]

-- Tag every point for a binary sum. Use `Bool` with
-- `false` first, `true` second.

/-- Tag certificate for combining two layouts. -/
structure Stack (R : Rack I) (S : Rack J) (T : Rack (I ⊕ J)) where
  on : T.box.On (tags R S)
  left : Box.Emb R.box T.box
  right : Box.Emb S.box T.box
  disjoint {p} (i j) : p ∈ tags R S → ¬ T.box.fmt.agrees p (left i) (right j)
  left_code (i) : T.code (.inl i) = left (R.code i)
  right_code (j) : T.code (.inr j) = right (S.code j)

theorem exists_stack (R : Rack I) (S : Rack J) :
    ∃ T, Nonempty (Stack R S T) := by
  have hb : ∀ b, (cond b S.box R.box).On (tags R S) := by
    rintro (_|_)
    exacts [on_tags_left R S, on_tags_right R S]
  let B := Box.dsumBlocks ⟨_,zero_mem_tags R S⟩ _ hb
  let code i := B.index (Sum.elim (fun i => ⟨false,R.code i⟩)
    (fun j => ⟨true,S.code j⟩) i)
  have inj : Function.Injective code := by
    rintro (i|i) (j|j) h <;> have H := B.index_injective h
    · have hij := sigma_mk_injective H
      rw [R.code.injective hij]
    · cases congrArg Sigma.fst H
    · cases congrArg Sigma.fst H
    · have hij := sigma_mk_injective H
      rw [S.code.injective hij]
  refine ⟨⟨Box.dsum _ _,code,inj⟩, ⟨⟨B.on,B.emb false,B.emb true,?_,fun _=>rfl,fun _=>rfl⟩⟩⟩
  intro p i j hp H
  cases B.disjoint (l:=false) (l':=true) hp H

def sum (R : Rack I) (S : Rack J) : Rack (I ⊕ J) := (exists_stack R S).choose

def stack (R : Rack I) (S : Rack J) : Stack R S (R.sum S) :=
  (exists_stack R S).choose_spec.some

theorem sum_on (R : Rack I) (S : Rack J) : (R.sum S).box.On (tags R S) :=
  (stack R S).on

end Rack

/-- Horizontally normalized finite hub probe, log per diagram. On
full-row matrices use this when the row register isn't empty. Declared
zero on the zero array before subtracting normalization. -/
def Price.cost {lam : ℝ} (P : Price Base lam) [Finite D]
    (R : Rack I) (M : Matrix D I ℂ) (h : ℝ) : ℝ :=
  P.real (R.tensor M (coord h 0)) - (h + lam/2) * Real.log (Nat.card D)

def Price.vol {lam : ℝ} (P : Price Base lam) [Finite D]
    (R : Rack I) (M : Matrix D I ℂ) : ℝ :=
  limUnder atTop (P.cost R M)

/-- Total volume. -/
def Price.total {lam : ℝ} (P : Price Base lam) [Finite D]
    (R : Rack I) (M : Matrix D I ℂ) : ℝ :=
  Nat.card D * P.vol R M

/-- Opposite total volume. Same P; only hub direction changes. -/
def Price.opp {lam : ℝ} (P : Price Base lam) [Finite D]
    (R : Rack I) (M : Matrix D I ℂ) : ℝ :=
  Nat.card D * limUnder atTop (fun h : ℝ =>
    P.real (R.tensor M (coord (-h) 0)) - (h+lam/2) * Real.log (Nat.card D))

namespace Place

variable {p : Place} {A B : Slot}

/-- Column layout at every index, vertical cloud shrinking in the limit. -/
structure Sheet (p : Place) (A : Slot) where
  rack (i : ℕ) : Rack (A i)
  near (ε : ℝ) (h : 0 < ε) : ∀ᶠ i in p.u,
    ∀ x ∈ (rack i).box.support, ∃ y, |y| ≤ ε ∧ x = coord 0 y

namespace Sheet

def leg (A : Slot) (t : ℕ → ℝ) (ht : Tendsto t p.u (𝓝 0)) : p.Sheet A where
  rack i := .leg (coord 0 (t i)) (A i)
  near ε h := by
    filter_upwards [Metric.tendsto_nhds.mp ht ε h] with i hi
    intro x hx
    refine ⟨_,le_of_lt (by simpa using hi : |t i| < ε),?_⟩
    have on : (Rack.leg (coord 0 (t i)) (A i)).box.On {coord 0 (t i)} :=
      Format.leg_on (by simp) _
    exact Finset.mem_singleton.mp ((Box.on_iff _).mp on hx)

def prod (R : p.Sheet A) (S : p.Sheet B) : p.Sheet (A * B) where
  rack i := (R.rack i).prod (S.rack i)
  near ε h := by
    filter_upwards [R.near ε h,S.near ε h] with i hi hj
    intro x hx
    have on := Box.On.prod ((R.rack i).box.on_support.mono (Finset.subset_union_left
        (s₂:=(S.rack i).box.support))) ((S.rack i).box.on_support.mono Finset.subset_union_right)
    exact (Finset.mem_union.mp ((Box.on_iff _).mp on hx)).elim (hi x) (hj x)

def sum (R : p.Sheet A) (S : p.Sheet B) : p.Sheet (A + B) where
  rack i := (R.rack i).sum (S.rack i)
  near ε h := by
    filter_upwards [R.near ε h,S.near ε h] with i hi hj
    intro x hx
    have hx' := (Box.on_iff _).mp ((R.rack i).sum_on (S.rack i)) hx
    rcases Finset.mem_insert.mp hx' with rfl | hx'
    · exact ⟨0,by simpa using h.le,coord_zero.symm⟩
    exact (Finset.mem_union.mp hx').elim (hi x) (hj x)

/-- Zero-cost wiring via separated contractions. Observe direction:
row coefficients of the register are multiplied by f on the right. -/
def Simple (R : p.Sheet A) (S : p.Sheet B) (f : Op A B) : Prop :=
  ∃ k : ∀ i, Ker (R.rack i).box (S.rack i).box ℂ,
    (∀ i a j, (k i).val ((R.rack i).code a) j = (S.rack i).pad (f i) a j) ∧
    p.Pays (fun i => (k i).matrix.opNorm) 0

end Sheet

/-- Deck algebra generated by simple wirings. -/
@[instance_reducible] def layers (p : Place) : Layers where
  Layer := p.Sheet
  links R S := AddSubgroup.closure {f | R.Simple S f}
  root A := Sheet.leg A (fun _ => 0) tendsto_const_nhds
  sum := Sheet.sum
  prod := Sheet.prod

theorem Sheet.Simple.link {R : p.Sheet A} {S : p.Sheet B} {f : Op A B}
    (h : R.Simple S f) : p.layers.Link R S f :=
  AddSubgroup.subset_closure h

/-- Identity generator. -/
@[instance_reducible] def Sheet.gen (R : p.Sheet A) : p.layers.Gen A := ⟨A,R,1,.one⟩

inductive Sheet.Hall : {A : Slot} → p.Sheet A → Prop
  | leg (A : Slot) (t : ℕ → ℝ) (ht : Tendsto t p.u (𝓝 0)) : Hall (Sheet.leg A t ht)
  | sum {A B : Slot} {R : p.Sheet A} {S : p.Sheet B} : Hall R → Hall S → Hall (R.sum S)
  | prod {A B : Slot} {R : p.Sheet A} {S : p.Sheet B} : Hall R → Hall S → Hall (R.prod S)

end Place

/-- Thermal setting on the base. -/
structure Ambient extends Place where
  H : TF Base (AlgebraicClosure ℚ)
  triv : H.Triv
  realizes : H.Realizes
  σ : ℕ → (AlgebraicClosure ℚ →+* ℂ)
  P : ∀ i : ℕ, Price Base (lam i)
  fits : ∀ i, (P i).Fits H (σ i)

/-- Presentation semantics from thermal prices. -/
@[instance_reducible] def Ambient.data (a : Ambient) : RowData where
  toPlace := a.toPlace
  toLayers := a.layers
  raw R i M := (a.P i).total (Place.Sheet.rack R i) M
  opp G i := (a.P i).opp (Place.Sheet.rack G.lay i) (G.row i)
  Portal G := ∃ R, Place.Sheet.Hall R ∧ G = R.gen

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
