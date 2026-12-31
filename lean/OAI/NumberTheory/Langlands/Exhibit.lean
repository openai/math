module

public import OAI.NumberTheory.Langlands.Traffic
public import OAI.NumberTheory.Langlands.Book.Book
public import OAI.NumberTheory.Langlands.ConeDefs
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-!
# Using a subalphabet

Small API for padded alphabets. Additional inactive digits are ubiquitous,
e.g. to achieve sparsity, keep independent registers inside a common book,
or reserve padding for later shear comparisons.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

/-- Exhibit of `A` as a factor of `Ω` (all finite nonempty in applications). -/
structure Exhibit (A Ω : Type) where
  Extra : Type
  [finite : Finite Extra]
  [nonempty : Nonempty Extra]
  code : Ω ≃ A × Extra

namespace Exhibit

attribute [instance] finite nonempty

variable {A D E Ω Ω' : Type} (s : Exhibit A Ω)

/-- Use without padding. -/
def plain (A : Type) : Exhibit A A := ⟨Unit, (Equiv.prodPUnit A).symm⟩

def comp (t : Exhibit D A) : Exhibit D Ω := ⟨t.Extra × s.Extra,
  (s.code.trans (Equiv.prodCongr t.code (Equiv.refl _))).trans (Equiv.prodAssoc ..)⟩

/-- Change big alphabet. -/
def change (e : Ω' ≃ Ω) : Exhibit A Ω' := ⟨s.Extra, e.trans s.code⟩

/-- Relabel the exhibited alphabet. -/
def relabel (e : A ≃ D) : Exhibit D Ω :=
  ⟨s.Extra, s.code.trans (e.prodCongr (Equiv.refl _))⟩

def rot (e : Equiv.Perm A) : Equiv.Perm Ω :=
  (s.relabel e).code.trans s.code.symm

def left [Finite D] [Nonempty D] (s : Exhibit (A × D) Ω) : Exhibit A Ω :=
  s.comp ⟨D, Equiv.refl _⟩

def right [Finite A] [Nonempty A] (s : Exhibit (A × D) Ω) : Exhibit D Ω :=
  s.comp ⟨A, Equiv.prodComm ..⟩

/-- Lift reading (keep padding hidden). -/
def read (r : Reading A) : Reading Ω := (r.prod ⊥).comap s.code

@[simp] theorem same_read (r : Reading A) (a b) :
    (s.read r).part.same a b ↔ r.part.same (s.code a).1 (s.code b).1 := by
  simp [read]

/-- Lift reading with padding fully visible. -/
def seen (r : Reading A) : Reading Ω := (r.prod ⊤).comap s.code

@[simp] theorem same_seen (r : Reading A) (a b) :
    (s.seen r).part.same a b ↔ r.part.same (s.code a).1 (s.code b).1 ∧
      (s.code a).2 = (s.code b).2 := by simp [seen]

/-- Send a point into the big alphabet, leaving padding inactive. -/
def put (z : BookPoint A) : BookPoint Ω := (z.prod 0).comap s.code

def full : BookPoint Ω := s.put (.const 1)
def neg : BookPoint Ω := s.put (.const (-1))

@[simp] theorem put_zero : s.put 0 = 0 := by simp [put]

theorem same_put (z : BookPoint A) (t) (a b) :
    ((s.put z).cut t).same a b ↔
    (z.cut t).same (s.code a).1 (s.code b).1 ∧
    (t ≤ 0 → (s.code a).2 = (s.code b).2) := by
  by_cases h : t ≤ 0 <;> simp [put, BookPoint.cut_comap, BookPoint.cut_prod, h]

@[simp] theorem put_plain (z : BookPoint A) : (plain A).put z = z := by
  ext t a b
  rw [same_put]
  exact and_iff_left (fun _ => rfl)

theorem put_comp (t : Exhibit D A) (z : BookPoint D) :
    (s.comp t).put z = s.put (t.put z) := by
  ext
  simp [same_put, comp, imp_and, and_assoc]

theorem put_change (e : Ω' ≃ Ω) (z : BookPoint A) :
    (s.change e).put z = (s.put z).comap e := rfl

theorem put_relabel (e : A ≃ D) (z : BookPoint D) :
    (s.relabel e).put z = s.put (z.comap e) := rfl

@[simp] theorem put_rot (e : Equiv.Perm A) (z : BookPoint A) :
    (s.put z).comap (s.rot e) = s.put (z.comap e) := by
  ext
  simp [BookPoint.cut_comap, same_put, rot, relabel]

theorem put_left [Finite D] [Nonempty D] (s : Exhibit (A × D) Ω) (z : BookPoint A) :
    s.left.put z = s.put (z.prod 0) :=
  s.put_comp ..

theorem put_right [Finite A] [Nonempty A] (s : Exhibit (A × D) Ω) (z : BookPoint D) :
    s.right.put z = s.put ((0 : BookPoint A).prod z) := by
  rw [right, put_comp]
  congr 1
  ext
  simp only [put, BookPoint.cut_comap, BookPoint.cut_prod]
  exact and_comm

theorem point_read [Finite A] [Finite Ω] (r : Reading A) :
    (s.read r).point = s.put r.point := by
  simp [read, Reading.point_comap, Reading.point_prod, put]

theorem negPoint_seen [Finite A] [Finite Ω] (r : Reading A) :
    (s.seen r).negPoint = s.put r.negPoint := by
  simp [seen, Reading.negPoint_comap, Reading.negPoint_prod, put]

@[simp] theorem energy_put [Finite Ω] [Nonempty Ω] [Finite A] [Nonempty A] (z : BookPoint A) :
    (s.put z).energy = z.energy := by
  simp [put, BookPoint.energy_comap, BookPoint.energy_prod]

end Exhibit

namespace Book

variable {A D Ω : Type} {X : Type*}

section
variable [Dist X] [Zero X]

def onFactor (B : Book Ω X) (s : Exhibit A Ω) : Book A X :=
  (B.relabel s.code).left

theorem onFactor_apply (B : Book Ω X) (s : Exhibit A Ω) (z) :
    B.onFactor s z = B (s.put z) := rfl

@[simp] theorem rate_onFactor (B : Book Ω X) (s : Exhibit A Ω) :
    (B.onFactor s).rate = B.rate := rfl

theorem Sparse.onFactor [Finite Ω] [Nonempty Ω] [Finite A] [Nonempty A]
    {B : Book Ω X} (h : B.Sparse) (s : Exhibit A Ω) :
    (B.onFactor s).Sparse :=
  (h.relabel s.code).left

end

variable [MetricSpace X] [Zero X] [CAT0Cone X] (B : Book Ω X)

theorem opp_const (a : ℝ) : ConeOpposite (B (.const a)) (B (.const (-a))) := by
  rw [ConeOpposite, ← (Page.one Ω).point_const, ← (Page.one Ω).point_const (-a),
    ← map_point_add,
    show (fun _ : Unit => a) + (fun _ => -a) = 0 from funext fun _ => add_neg_cancel _,
    Page.point_zero, map_zero]

theorem parallel_const (a : ℝ) (z : BookPoint Ω) :
    ConeParallel (B (.const a)) (B (.const (-a))) (B z) := by
  refine ⟨B.opp_const a, ?_⟩
  rw [pairing_comm, pairing_comm (B z),
    ← B.pairing_shift (.const a) (-a)]
  have h : ((BookPoint.const a : BookPoint Ω).shift (-a)) = 0 := by
    rw [← (Page.one Ω).point_const, ← Page.point_shift]
    simp [← Pi.zero_def]
  simp [h]

theorem put_opp (s : Exhibit A Ω) :
    ConeOpposite (B s.full) (B s.neg) :=
  (B.onFactor s).opp_const 1

theorem put_parallel (s : Exhibit A Ω) (z : BookPoint A) :
    ConeParallel (B s.full) (B s.neg) (B (s.put z)) :=
  (B.onFactor s).parallel_const 1 z

variable [Finite A] [Finite D] [Nonempty A] [Nonempty D] (s : Exhibit (A × D) Ω)

omit [CAT0Cone X] in
theorem pairing_put_left_right (z w) :
    pairing (B (s.left.put z)) (B (s.right.put w)) = 0 := by
  rw [s.put_left, s.put_right]
  exact (B.onFactor s).pairing_left_right z w

theorem put_prod (z w) :
    B (s.put (z.prod w)) = coneAdd (B (s.left.put z)) (B (s.right.put w)) := by
  rw [s.put_left, s.put_right]
  exact (B.onFactor s).map_prod z w

theorem put_add_full : coneAdd (B s.left.full) (B s.right.full) = B s.full := by
  simp [Exhibit.full, ← B.put_prod, BookPoint.prod_const]

theorem put_add_neg : coneAdd (B s.left.neg) (B s.right.neg) = B s.neg := by
  simp [Exhibit.neg, ← B.put_prod, BookPoint.prod_const]

end Book
end OAI.NumberTheory.Langlands
