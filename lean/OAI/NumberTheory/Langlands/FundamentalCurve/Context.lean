module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.Data.Setoid.Basic
public import Mathlib.Data.Fin.Tuple.Basic

/-! # Contexts and substitutions
Defs fc:topos:context. Finite legs indexed in order by `Fin n`; clusters specified by an
equivalence relation. Closed under formal substitutions including empty context.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open CategoryTheory

/-- A context with legs indexed by `Fin n`; `part` partitions the legs into clusters. -/
structure Context (Z : Type) where
  n : ℕ
  part : Setoid (Fin n)

namespace Context

variable {Z : Type}

/-- Single input label. -/
@[ext] structure Label (c : Context Z) where
  leg : Fin c.n
  z : Z

/-- Cluster-respecting assignment of labels. -/
@[ext] structure Subst (c d : Context Z) where
  label (j : Fin d.n) : Label c
  good ⦃i j⦄ : d.part.r i j → c.part.r (label i).leg (label j).leg

/-- Free context: only singleton clusters. -/
abbrev free (Z : Type) (n : ℕ) : Context Z := ⟨n, ⊥⟩

/-- Single cluster (or empty). -/
abbrev cluster (Z : Type) (n : ℕ) : Context Z := ⟨n, ⊤⟩

variable {c d e : Context Z} {n : ℕ}

@[simp] lemma free_n : (free Z n).n = n := rfl
@[simp] lemma cluster_n : (cluster Z n).n = n := rfl

@[simp] lemma free_rel (i j) : (free Z n).part.r i j ↔ i = j := .rfl
@[simp] lemma cluster_rel (i j) : (cluster Z n).part.r i j := trivial

variable [Monoid Z]

/-- Coordinate label. -/
def coord (c : Context Z) (i : Fin c.n) : Label c := ⟨i, 1⟩

@[simp] lemma leg_coord (i) : (coord c i).leg = i := rfl
@[simp] lemma z_coord (i) : (coord c i).z = 1 := rfl

/-- Pull back a label along a substitution. -/
def Subst.pull (s : Subst c d) (i : Label d) : Label c :=
  ⟨(s.label i.leg).leg, i.z * (s.label i.leg).z⟩

@[simp] lemma Subst.leg_pull (s : Subst c d) (i) :
    (s.pull i).leg = (s.label i.leg).leg := rfl

@[simp] lemma Subst.z_pull (s : Subst c d) (i) :
    (s.pull i).z = i.z * (s.label i.leg).z := rfl

@[simp] lemma Subst.pull_coord (s : Subst c d) (i : Fin d.n) :
    s.pull (coord d i) = s.label i := by ext <;> simp

instance : SmallCategory (Context Z) where
  Hom := Subst
  id c := ⟨coord c, fun _ _ h => h⟩
  comp s t := ⟨fun i => s.pull (t.label i), fun _ _ h => s.good (t.good h)⟩
  id_comp := by intros; ext <;> simp
  comp_id := by intros; ext <;> simp
  assoc := by intros; ext <;> simp [mul_assoc]

@[simp] lemma id_label (i) : (𝟙 c : c ⟶ c).label i = coord c i := rfl

@[simp] lemma comp_label (s : c ⟶ d) (t : d ⟶ e) (i) :
    (s ≫ t).label i = s.pull (t.label i) := rfl

@[simp] lemma id_pull (i) : (𝟙 c : c ⟶ c).pull i = i := by ext <;> simp

@[simp] lemma comp_pull (s : c ⟶ d) (t : d ⟶ e) (i) :
    (s ≫ t).pull i = s.pull (t.pull i) := by ext <;> simp [mul_assoc]

@[ext] lemma hom_ext {s t : c ⟶ d} (h : ∀ i, s.label i = t.label i) : s = t :=
  Subst.ext (funext h)

/-- Any labels form a substitution into a free context. -/
def toFree (l : Fin n → Label c) : c ⟶ free Z n :=
  ⟨l, by intro i j h; obtain rfl := (free_rel i j).mp h; exact c.part.refl' _⟩

@[simp] lemma toFree_label (l : Fin n → Label c) (i) :
    (toFree l).label i = l i := rfl

/-- Any labels form a substitution from a one-cluster context. -/
def fromCluster (d : Context Z) (l : Fin d.n → Label (cluster Z n)) :
    cluster Z n ⟶ d := ⟨l, fun _ _ _ => trivial⟩

@[simp] lemma fromCluster_label (l : Fin d.n → Label (cluster Z n)) (i) :
    (fromCluster d l).label i = l i := rfl

/-- Substitution into a single leg. -/
def Label.toOne (l : Label c) : c ⟶ free Z 1 := toFree fun _ => l

@[simp] lemma Label.toOne_label (l : Label c) (i) : l.toOne.label i = l := rfl

instance : MulAction Z (Label c) where
  smul z i := ⟨i.leg, z * i.z⟩
  one_smul i := Label.ext rfl (one_mul i.z)
  mul_smul z w i := Label.ext rfl (mul_assoc z w i.z)

@[simp] lemma leg_smul (z : Z) (i : Label c) : (z • i).leg = i.leg := rfl
@[simp] lemma z_smul (z : Z) (i : Label c) : (z • i).z = z * i.z := rfl

@[simp] lemma pull_smul (s : c ⟶ d) (z : Z) (i : Label d) :
    s.pull (z • i) = z • s.pull i := by ext <;> simp [mul_assoc]

variable {A : Type*} [MulAction Z A]

/-- Evaluate the substituted tuple. -/
def Label.eval (l : Label c) (x : Fin c.n → A) : A := l.z • x l.leg

/-- Evaluate the substituted tuple. -/
def Subst.act (s : Subst c d) (x : Fin c.n → A) (i : Fin d.n) : A :=
  (s.label i).eval x

@[simp] lemma eval_mk (i) (z : Z) (x : Fin c.n → A) :
    Label.eval (c := c) ⟨i, z⟩ x = z • x i := rfl

@[simp] lemma eval_smul (z : Z) (l : Label c) (x : Fin c.n → A) :
    (z • l).eval x = z • l.eval x := mul_smul _ _ _

@[simp] lemma eval_coord (i) (x : Fin c.n → A) :
    (coord c i).eval x = x i := one_smul _ _

@[simp] lemma eval_pull (s : c ⟶ d) (l) (x : Fin c.n → A) :
    (s.pull l).eval x = l.eval (s.act x) := mul_smul _ _ _

@[simp] lemma id_act (x : Fin c.n → A) : (𝟙 c : c ⟶ c).act x = x :=
  funext fun i => eval_coord i _

@[simp] lemma comp_act (s : c ⟶ d) (t : d ⟶ e) (x : Fin c.n → A) :
    (s ≫ t).act x = t.act (s.act x) :=
  funext fun _ => eval_pull s _ _

@[simp] lemma toFree_act (l : Fin n → Label c) (x : Fin c.n → A) (i) :
    (toFree l).act x i = (l i).eval x := rfl

end Context

end OAI.NumberTheory.Langlands.FundamentalCurve
