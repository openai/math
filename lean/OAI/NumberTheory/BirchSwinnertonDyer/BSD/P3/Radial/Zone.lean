module
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.BooleanSubalgebra
public import Mathlib.Tactic.Linarith


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial

variable {ι : Type}

abbrev Form (ι : Type) := (ι → ℝ) →ₗ[ℝ] ℝ

def ax (i : ι) : Form ι := LinearMap.proj i

def total [Fintype ι] : Form ι := ∑ i, ax i

/-- A finite Boolean combination of linear inequalities. -/
inductive IsZone : Set (ι → ℝ) → Prop
| empty : IsZone ∅
| high (f : Form ι) (a : ℝ) : IsZone {x | a ≤ f x}
| compl {s} : IsZone s → IsZone sᶜ
| union {s t} : IsZone s → IsZone t → IsZone (s ∪ t)

@[ext]
structure Zone (ι : Type) where
  carrier : Set (ι → ℝ)
  isZone : IsZone carrier

namespace Zone

instance : SetLike (Zone ι) (ι → ℝ) where
  coe := carrier
  coe_injective := fun _ _ h => Zone.ext h

instance : BooleanAlgebra (Zone ι) :=
  letI : LE (Zone ι) := ⟨fun a b => a.carrier ⊆ b.carrier⟩
  letI : LT (Zone ι) := ⟨fun a b => a.carrier ⊂ b.carrier⟩
  letI : Top (Zone ι) := ⟨⟨Set.univ, by simpa using (IsZone.empty (ι := ι)).compl⟩⟩
  letI : Bot (Zone ι) := ⟨⟨_, .empty⟩⟩
  letI : Compl (Zone ι) := ⟨fun a => ⟨_, a.isZone.compl⟩⟩
  letI : Max (Zone ι) := ⟨fun a b => ⟨_, a.isZone.union b.isZone⟩⟩
  letI : Min (Zone ι) := ⟨fun a b => ⟨a.carrier ∩ b.carrier,
    by simpa using (a.isZone.compl.union b.isZone.compl).compl⟩⟩
  letI : SDiff (Zone ι) := ⟨fun a b => a ⊓ bᶜ⟩
  letI : HImp (Zone ι) := ⟨fun a b => b ⊔ aᶜ⟩
  SetLike.coe_injective.booleanAlgebra _ Iff.rfl Iff.rfl
    (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl (fun _ => rfl)
    (fun _ _ => rfl) (by intro a b; rw [himp_eq]; rfl)

variable {x : ι → ℝ} {s t : Zone ι}

lemma le_def : s ≤ t ↔ ∀ ⦃x⦄, x ∈ s → x ∈ t := Iff.rfl

@[simp] lemma mem_top : x ∈ (⊤ : Zone ι) := trivial
@[simp] lemma notMem_bot : x ∉ (⊥ : Zone ι) := id
@[simp] lemma mem_compl : x ∈ sᶜ ↔ x ∉ s := Iff.rfl
@[simp] lemma mem_inf : x ∈ s ⊓ t ↔ x ∈ s ∧ x ∈ t := Iff.rfl
@[simp] lemma mem_sup : x ∈ s ⊔ t ↔ x ∈ s ∨ x ∈ t := Iff.rfl
@[simp] lemma mem_sdiff : x ∈ s \ t ↔ x ∈ s ∧ x ∉ t := Iff.rfl

@[simp] lemma mem_finset_inf {α : Type*} {a : Finset α} {f : α → Zone ι} :
    x ∈ a.inf f ↔ ∀ i ∈ a, x ∈ f i := by
  classical
  induction a using Finset.induction with
  | empty => simp
  | @insert i a hi ih => simp [ih]

@[simp] lemma mem_finset_sup {α : Type*} {a : Finset α} {f : α → Zone ι} :
    x ∈ a.sup f ↔ ∃ i ∈ a, x ∈ f i := by
  classical
  induction a using Finset.induction with
  | empty => simp
  | @insert i a hi ih => simp [ih]

def Bdd (s : Zone ι) : Prop := ∀ i : ι, ∃ a b : ℝ, ∀ x ∈ s, x i ∈ Set.Ico a b

def pull {κ : Type} (s : Zone κ) (f : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) : Zone ι where
  carrier := f ⁻¹' s
  isZone := by
    rcases s with ⟨s, hs⟩
    change IsZone (f ⁻¹' s)
    induction hs with
    | empty => exact IsZone.empty
    | high g a => exact IsZone.high (g.comp f) a
    | compl _ ih => exact ih.compl
    | union _ _ i j => exact i.union j

@[simp] lemma mem_pull {κ : Type} {s : Zone κ} {f : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)} :
    x ∈ s.pull f ↔ f x ∈ s := Iff.rfl

end Zone

def high (f : Form ι) (a : ℝ) : Zone ι := ⟨_, .high f a⟩

def slab (f : Form ι) (a b : ℝ) : Zone ι := high f a \ high f b

@[simp] lemma mem_high {f : Form ι} {a : ℝ} {x : ι → ℝ} :
    x ∈ high f a ↔ a ≤ f x := Iff.rfl

@[simp] lemma mem_slab {f : Form ι} {a b : ℝ} {x : ι → ℝ} :
    x ∈ slab f a b ↔ f x ∈ Set.Ico a b := by simp [slab, Set.mem_Ico]

@[simp] lemma ax_apply (i : ι) (x : ι → ℝ) : ax i x = x i := rfl

lemma total_apply [Fintype ι] (x : ι → ℝ) : total x = ∑ i, x i := by simp [total]

/-- Positive-width half-open interval. -/
@[ext]
structure Band where
  lo : ℝ
  width : ℝ
  pos : 0 < width

namespace Band

def hi (I : Band) := I.lo + I.width

instance : Membership ℝ Band := ⟨fun I x => I.lo ≤ x ∧ x < I.lo + I.width⟩

lemma mem {I : Band} {x : ℝ} : x ∈ I ↔ I.lo ≤ x ∧ x < I.lo + I.width := Iff.rfl

def cut (I : Band) (f : Form ι) := slab f I.lo I.hi

@[simp] lemma mem_cut {I : Band} {f : Form ι} {x : ι → ℝ} :
    x ∈ I.cut f ↔ f x ∈ I := mem_slab

def move (I : Band) (a : ℝ) : Band := ⟨a, I.width, I.pos⟩

def scale (I : Band) {r : ℝ} (hr : 0 < r) : Band :=
  ⟨r * I.lo, r * I.width, mul_pos hr I.pos⟩

@[simp] lemma scale_lo (I : Band) {r : ℝ} (hr : 0 < r) :
    (I.scale hr).lo = r * I.lo := rfl
@[simp] lemma scale_width (I : Band) {r : ℝ} (hr : 0 < r) :
    (I.scale hr).width = r * I.width := rfl
@[simp] lemma mul_mem_scale {I : Band} {r x : ℝ} (hr : 0 < r) :
    r * x ∈ I.scale hr ↔ x ∈ I := by
  simp [mem, ← mul_add, mul_le_mul_iff_right₀ hr, mul_lt_mul_iff_right₀ hr]

end Band

/-- Oriented edge, rewriting at the **first** endpoint. -/
@[ext]
structure Edge (ι : Type) where
  i : ι
  j : ι
  ne : i ≠ j

namespace Edge

def rev (e : Edge ι) : Edge ι := ⟨e.j, e.i, e.ne.symm⟩

@[simp] lemma rev_i (e : Edge ι) : e.rev.i = e.j := rfl
@[simp] lemma rev_j (e : Edge ι) : e.rev.j = e.i := rfl
@[simp] lemma rev_rev (e : Edge ι) : e.rev.rev = e := rfl

def pair (e : Edge ι) : Form ι := ax e.i + ax e.j

lemma pair_apply (e : Edge ι) (x : ι → ℝ) : e.pair x = x e.i + x e.j := rfl

@[simp] lemma rev_pair (e : Edge ι) : e.rev.pair = e.pair := add_comm _ _

def Away (e : Edge ι) (k : ι) : Prop := k ≠ e.i ∧ k ≠ e.j

def Apart (e f : Edge ι) : Prop := e.Away f.i ∧ e.Away f.j

def scale (e : Edge ι) (r : ℝ) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := by
  classical
  exact LinearMap.pi fun k => if e.Away k then ax k else r • ax k

@[simp] lemma scale_i (e : Edge ι) (r : ℝ) (x : ι → ℝ) :
    e.scale r x e.i = r * x e.i := by simp [scale, Away]
@[simp] lemma scale_j (e : Edge ι) (r : ℝ) (x : ι → ℝ) :
    e.scale r x e.j = r * x e.j := by simp [scale, Away]

lemma scale_away {e : Edge ι} {k : ι} (h : e.Away k) (r : ℝ) (x : ι → ℝ) :
    e.scale r x k = x k := by simp [scale, h]

end Edge

/-- The coefficient of a linear form. -/
def coeff (f : Form ι) (i : ι) : ℝ := by
  classical exact f (Pi.single i 1)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial
