module

public import OAI.NumberTheory.BSD.C07.Trial.Dial
public import OAI.NumberTheory.BSD.C06.Poly.Tests
import OAI.NumberTheory.BSD.AG.Widths.Sq

/-!
# Rig for one trial

Axis choice, test names and positive shifts. We use one fixed rig for each
permanent trial, pairwise disjoint, and a distinguished rig at a fresh
location for temporary trials. This way no test object needs to be
re-tagged when working with the two-trial moments.

The positive shift is `rayY` at the trial sign `σ` and `rayZ` at `true`;
for each ray separately its `true` and `false` shifts sum to an
axis-diagonal increment.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Trial

@[ext] structure Rig where
  y : Axis
  z : Axis
  u : Axis
  v : Axis
  base_uniform' : Uniform {y,z} .E
  probe_uniform' : Uniform {u,v} .E
  base_ne : y ≠ z
  probe_ne : u ≠ v
  disjoint' : Disjoint ({y,z} : Scope) {u,v}

namespace Rig

variable (r : Rig)

def base : Scope := {r.y, r.z}
def probe : Scope := {r.u, r.v}
def scope : Scope := r.base ∪ r.probe

lemma base_subset : r.base ⊆ r.scope := Finset.subset_union_left
lemma probe_subset : r.probe ⊆ r.scope := Finset.subset_union_right

lemma disj : Disjoint r.base r.probe := r.disjoint'

lemma uniform_base : Uniform r.base .E := r.base_uniform'
lemma uniform_probe : Uniform r.probe .E := r.probe_uniform'

lemma uniform_scope : Uniform r.scope .E := by
  constructor
  · intro i hi
    rcases Finset.mem_union.mp hi with h|h
    · exact r.uniform_base.1 h
    · exact r.uniform_probe.1 h
  · intro i hi
    rcases Finset.mem_union.mp hi with h|h
    · exact r.uniform_base.2 h
    · exact r.uniform_probe.2 h

@[simp] lemma y_mem : r.y ∈ r.base := by simp [base]
@[simp] lemma y_mem_scope : r.y ∈ r.scope := r.base_subset r.y_mem

@[simp] lemma color_y : r.y.color = .E := r.uniform_base.1 r.y_mem
@[simp] lemma div_y : r.y.div = true := r.uniform_base.2 r.y_mem

lemma good_y : GoodRowIn r.base .E r.y.row :=
  .axis r.y_mem r.color_y r.div_y

@[simp] lemma z_mem : r.z ∈ r.base := by simp [base]
@[simp] lemma z_mem_scope : r.z ∈ r.scope := r.base_subset r.z_mem

@[simp] lemma color_z : r.z.color = .E := r.uniform_base.1 r.z_mem
@[simp] lemma div_z : r.z.div = true := r.uniform_base.2 r.z_mem

lemma good_z : GoodRowIn r.base .E r.z.row :=
  .axis r.z_mem r.color_z r.div_z

@[simp] lemma u_mem : r.u ∈ r.probe := by simp [probe]
@[simp] lemma u_mem_scope : r.u ∈ r.scope := r.probe_subset r.u_mem

@[simp] lemma color_u : r.u.color = .E := r.uniform_probe.1 r.u_mem
@[simp] lemma div_u : r.u.div = true := r.uniform_probe.2 r.u_mem

lemma good_u : GoodRowIn r.probe .E r.u.row :=
  .axis r.u_mem r.color_u r.div_u

@[simp] lemma v_mem : r.v ∈ r.probe := by simp [probe]
@[simp] lemma v_mem_scope : r.v ∈ r.scope := r.probe_subset r.v_mem

@[simp] lemma color_v : r.v.color = .E := r.uniform_probe.1 r.v_mem
@[simp] lemma div_v : r.v.div = true := r.uniform_probe.2 r.v_mem

lemma good_v : GoodRowIn r.probe .E r.v.row :=
  .axis r.v_mem r.color_v r.div_v

attribute [simp] base_ne probe_ne

@[simp] lemma z_ne_y : r.z ≠ r.y := r.base_ne.symm
@[simp] lemma v_ne_u : r.v ≠ r.u := r.probe_ne.symm

@[simp] lemma y_ne_u : r.y ≠ r.u :=
  fun h => Finset.disjoint_left.mp r.disj r.y_mem (h.symm ▸ r.u_mem)

@[simp] lemma u_ne_y : r.u ≠ r.y := r.y_ne_u.symm

@[simp] lemma y_ne_v : r.y ≠ r.v :=
  fun h => Finset.disjoint_left.mp r.disj r.y_mem (h.symm ▸ r.v_mem)

@[simp] lemma v_ne_y : r.v ≠ r.y := r.y_ne_v.symm

@[simp] lemma z_ne_u : r.z ≠ r.u :=
  fun h => Finset.disjoint_left.mp r.disj r.z_mem (h.symm ▸ r.u_mem)

@[simp] lemma u_ne_z : r.u ≠ r.z := r.z_ne_u.symm

@[simp] lemma z_ne_v : r.z ≠ r.v :=
  fun h => Finset.disjoint_left.mp r.disj r.z_mem (h.symm ▸ r.v_mem)

@[simp] lemma v_ne_z : r.v ≠ r.z := r.z_ne_v.symm

open scoped Quaternion

def test (q : Fin 4) : EP.Test :=
  ⟨r.u, r.v, .mk (qb q) (qb.norm_eq_one q), r.div_u, r.div_v, r.probe_ne⟩

@[simp] lemma test_a (q : Fin 4) : (r.test q).a = r.u := rfl
@[simp] lemma test_b (q : Fin 4) : (r.test q).b = r.v := rfl
@[simp] lemma test_q (q : Fin 4) : ((r.test q).q : ℍ) = qb q := rfl
@[simp] lemma test_scope (q : Fin 4) : (r.test q).scope = r.probe := rfl

open FMat

def diag (a c : ℝ) : Width := a • outer r.y.row + c • outer r.z.row
def tip (u v : ℝ) : Width := u • outer r.u.row + v • outer r.v.row
def shaft : Width := r.tip 1 1

lemma shaft_eq : r.shaft = outer r.u.row + outer r.v.row := by simp [shaft, tip]

@[simp] lemma test_diag (q : Fin 4) (u v : ℝ) : (r.test q).diag u v = r.tip u v := rfl

def rayY (d : Dial) (σ : Bool) : Width :=
  (δ : ℝ) • outer ((d.r : ℝ) • r.y.row - sign σ • r.v.row)

def rayZ (d : Dial) (σ : Bool) : Width :=
  (δ : ℝ) • outer ((d.s : ℝ) • r.z.row + sign σ • r.u.row)

def step (d : Dial) (σ : Bool) : Width :=
  r.shaft + (r.rayY d σ + r.rayZ d true)

lemma diag_in (a c : ℝ) : (r.diag a c).In r.base :=
  .add (r.good_y.outer.2.smul a) (r.good_z.outer.2.smul c)

lemma tip_in (u v : ℝ) : (r.tip u v).In r.probe :=
  .add (r.good_u.outer.2.smul u) (r.good_v.outer.2.smul v)

lemma shaft_in : r.shaft.In r.probe := r.tip_in _ _

lemma rayY_in (d : Dial) (σ : Bool) : (r.rayY d σ).In r.scope :=
  .smul (.outer (Finsupp.support_sub.trans (Finset.union_subset
    (Finsupp.support_smul.trans (Axis.support_row_subset r.y_mem_scope))
    (Finsupp.support_smul.trans (Axis.support_row_subset r.v_mem_scope))))) _

lemma rayZ_in (d : Dial) (σ : Bool) : (r.rayZ d σ).In r.scope :=
  .smul (.outer (Finsupp.support_add.trans (Finset.union_subset
    (Finsupp.support_smul.trans (Axis.support_row_subset r.z_mem_scope))
    (Finsupp.support_smul.trans (Axis.support_row_subset r.u_mem_scope))))) _

lemma step_in (d : Dial) (σ : Bool) : (r.step d σ).In r.scope :=
  .add (r.shaft_in.mono r.probe_subset) (.add (r.rayY_in d σ) (r.rayZ_in d true))

end Rig

/-- Numbering with 0 for the temporary trial. -/
def rigIndex : Option Index → ℕ
  | none => 0
  | some i => (Countable.exists_injective_nat Index).choose i + 1

lemma rigIndex_injective : Function.Injective rigIndex := by
  intro i j h
  cases i <;> cases j <;> simp [rigIndex] at h ⊢
  exact (Countable.exists_injective_nat Index).choose_spec h

/-- Cast with definitional simplifications at 0,1. -/
def rigTag (n : ℕ) : ℝ := if n = 0 then 0 else if n = 1 then 1 else n

lemma rigTag_eq (n : ℕ) : rigTag n = (n : ℝ) := by
  by_cases h : n = 0
  · simp [rigTag, h]
  by_cases h' : n = 1
  · simp [rigTag, h']
  simp [rigTag, h, h']

def rigAxis (i : Option Index) (n : Fin 4) : Axis :=
  ⟨.E, true, rigTag (4 * rigIndex i + n.val)⟩

lemma rigAxis_inj {i j : Option Index} {n m : Fin 4} :
    rigAxis i n = rigAxis j m ↔ i = j ∧ n = m := by
  constructor
  · intro h
    have k := congrArg Axis.tag h
    simp only [rigAxis, rigTag_eq, Nat.cast_inj] at k
    exact ⟨rigIndex_injective (by omega), by omega⟩
  · rintro ⟨rfl,rfl⟩; rfl

lemma rigAxis_uniform (i : Option Index) (n m : Fin 4) :
    Uniform {rigAxis i n, rigAxis i m} .E := by
  simp [Uniform, AllDiv, rigAxis]

def rig (i : Option Index) : Rig where
  y := rigAxis i 0
  z := rigAxis i 1
  u := rigAxis i 2
  v := rigAxis i 3
  base_uniform' := rigAxis_uniform ..
  probe_uniform' := rigAxis_uniform ..
  base_ne := by simp [rigAxis_inj]
  probe_ne := by simp [rigAxis_inj]
  disjoint' := by simp [rigAxis_inj]

lemma rig_none_y : (rig none).y = ⟨.E, true, 0⟩ := rfl
lemma rig_none_z : (rig none).z = ⟨.E, true, 1⟩ := rfl

lemma rig_disjoint {i j : Option Index} (h : i ≠ j) :
    Disjoint (rig i).scope (rig j).scope := by
  simp [Rig.scope, Rig.base, Rig.probe, rig, rigAxis_inj, h.symm]

end OAI.NumberTheory.BSD.C07.Trial
