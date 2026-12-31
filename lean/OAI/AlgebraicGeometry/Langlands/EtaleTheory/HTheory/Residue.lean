module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Square
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.GAlg.PowerCalc

/-!
# Diagonal class from a resolution

For a square S and resolution ρ, let `e` be the stamp class on B
and `t` its restriction to E. Suppose we have the projective basis
by powers of t and excision (`Residue`). Define the correction map
from H(E) to H(B): constants to zero, positive powers lifted to
powers of e (coefficients pulled via the left projection).

For classes on B the correction of the restriction is always the
same up to a class pulled via π. Applying to eᵈ, we get the
diagonal class `z` on the square:
`π*z = eᵈ - corr(tᵈ)`.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory

open CategoryTheory NumberTheory.Langlands.AG Space

variable {K R : Type} [Field K] [Field R]
variable (T : HTheory K R) {d i n : ℕ}
variable {X : Over (spec K)} {S : Square X d} (ρ : Resolution d S.diag)

namespace Resolution

def e : T.H ρ.B 2 := T.c _ ρ.s.L.cls

def t : T.H ρ.E 2 := T.pull ρ.j 2 (ρ.e T)

abbrev Basis := GAlg.PowerBasis (T.pull ρ.p) d (ρ.t T)

variable {T}

lemma t_eq (h : T.Basic) : ρ.t T = T.c _ (Pic.pull ρ.j.left ρ.s.L.cls) :=
  h.pull_c ρ.spE ρ.spB _ _

lemma basis (h : T.Basic) (b : T.Bundles) (hd : 0 < d) : ρ.Basis T := by
  unfold Basis
  rw [ρ.t_eq h]
  exact b hd ρ.spE S.spX ρ.pb

variable (T)

/-- A slot in the exceptional divisor basis. -/
def slot (s : GAlg.PSlot d n) : T.H X s.j →ₗ[R] T.H ρ.E n :=
  (((T.H ρ.E).cup s.eq).flip ((T.H ρ.E).pow (ρ.t T) s.i.val)).comp (T.pull ρ.p _)

/-- Lift of a slot. -/
def term (s : GAlg.PSlot d n) : T.H X s.j →ₗ[R] T.H ρ.B n :=
  (((T.H ρ.B).cup s.eq).flip ((T.H ρ.B).pow (ρ.e T) s.i.val)).comp (T.pull (ρ.π ≫ S.l) _)

lemma slot_apply (s : GAlg.PSlot d n) (x : T.H X s.j) :
    ρ.slot T s x = (T.H ρ.E).cup s.eq (T.pull ρ.p _ x) ((T.H ρ.E).pow (ρ.t T) s.i.val) := rfl

lemma term_apply (s : GAlg.PSlot d n) (x : T.H X s.j) :
    ρ.term T s x = (T.H ρ.B).cup s.eq (T.pull (ρ.π ≫ S.l) _ x)
      ((T.H ρ.B).pow (ρ.e T) s.i.val) := rfl

lemma pull_term (s : GAlg.PSlot d n) (x : T.H X s.j) :
    T.pull ρ.j n (ρ.term T s x) = ρ.slot T s x := by
  rw [term_apply, GAlg.Hom.map_cup, GAlg.Hom.map_pow, ← pull_comp_apply,
    ← Category.assoc, ρ.w, Category.assoc, S.pair_l, Category.comp_id]
  rfl

variable {T}

@[elab_as_elim]
lemma induction (b : ρ.Basis T) {motive : T.H ρ.E n → Prop}
    (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x+y))
    (slot : ∀ s x, motive (ρ.slot T s x))
    (x) : motive x :=
  GAlg.BasisOver.induction b zero slot add x

lemma surjective (b : ρ.Basis T) (n : ℕ) :
    Function.Surjective (T.pull ρ.j n) := by
  intro x
  change x ∈ LinearMap.range (T.pull ρ.j n)
  induction x using ρ.induction b with
  | zero => exact zero_mem _
  | add _ _ h k => exact add_mem h k
  | slot => exact ⟨_, ρ.pull_term T _ _⟩

end Resolution

/-- Conditions for defining the class. -/
structure Residue : Prop extends Excises T ρ where
  pos : 0 < d
  basis : ρ.Basis T

variable {T ρ}

namespace Residue
variable (h : T.Residue ρ)

def corr : T.H ρ.E n →ₗ[R] T.H ρ.B n :=
  h.basis.desc (fun s => if s.i.val = 0 then 0 else ρ.term T s)

lemma corr_slot (s : GAlg.PSlot d n) (x : T.H X s.j) :
    h.corr (ρ.slot T s x) = if s.i.val = 0 then 0 else ρ.term T s x := by
  unfold corr
  rw [ρ.slot_apply, GAlg.BasisOver.desc_slot]
  split <;> rfl

lemma corr_restrict (x : T.H ρ.E n) :
    x - T.pull ρ.j n (h.corr x) ∈ LinearMap.range (T.pull ρ.p n) := by
  induction x using ρ.induction h.basis with
  | zero => simp
  | add _ _ hx hy =>
    rw [map_add, map_add, add_sub_add_comm]
    exact add_mem hx hy
  | slot s x =>
    rw [h.corr_slot]
    split
    next hs =>
      rw [map_zero, sub_zero]
      cases s with | mk i j eq =>
      cases i with | mk i hi =>
      change i = 0 at hs
      subst i
      obtain rfl : j = n := eq
      exact ⟨x, ((T.H ρ.E).cup_one _ _).symm⟩
    · rw [ρ.pull_term, sub_self]
      exact zero_mem _

lemma exists_class :
    ∃ z, T.pull ρ.π (2*d) z = (T.H ρ.B).pow (ρ.e T) d - h.corr ((T.H ρ.E).pow (ρ.t T) d) := by
  obtain ⟨a, ha⟩ := h.corr_restrict ((T.H ρ.E).pow (ρ.t T) d)
  apply h.descent.lift _ a
  rw [map_sub, GAlg.Hom.map_pow, ha]
  rfl

def z : T.H S.Y (2*d) := h.exists_class.choose

lemma pull_z :
    T.pull ρ.π (2*d) h.z = (T.H ρ.B).pow (ρ.e T) d - h.corr ((T.H ρ.E).pow (ρ.t T) d) :=
  h.exists_class.choose_spec

lemma cup_corr_zero {x : T.H ρ.B i} (hx : (T.H ρ.B).cup rfl x (ρ.e T) = 0)
    (y : T.H ρ.E n) : (T.H ρ.B).cup rfl x (h.corr y) = 0 := by
  induction y using ρ.induction h.basis with
  | zero => simp
  | add _ _ a b => simp [a, b]
  | slot =>
    rw [h.corr_slot]
    split
    · exact map_zero _
    next hs => exact (T.H ρ.B).cup_mul_pow_zero hx (Nat.pos_of_ne_zero hs) _ _ _

lemma cup_z_zero (x : T.H S.Y i) (hx : T.pull S.diag i x = 0) :
    (T.H S.Y).cup rfl x h.z = 0 := by
  have hv : (T.H ρ.B).cup rfl (T.pull ρ.π i x) (ρ.e T) = 0 := by
    apply h.kills
    rw [← pull_comp_apply, ρ.w, pull_comp_apply, hx, map_zero]
  apply h.descent.injective
  rw [map_zero, GAlg.Hom.map_cup, pull_z, map_sub,
    (T.H ρ.B).cup_pow_zero hv h.pos, h.cup_corr_zero hv, sub_self]

lemma central : T.Central S h.z := by
  intro i x
  rw [(T.H S.Y).comm_even_left, ← sub_eq_zero, ← LinearMap.sub_apply,
    ← map_sub]
  apply h.cup_z_zero
  rw [map_sub, ← pull_comp_apply, ← pull_comp_apply, S.pair_l, S.pair_r,
    sub_self]

end Residue

variable {F : T.Filtration}

lemma Filtered.pow (f : T.Filtered F) (hx : SP X)
    {x : T.H X i} (h : x ∈ F X i 1) (n : ℕ) : (T.H X).pow x n ∈ F X (i*n) n := by
  induction n with
  | zero => rw [f.zero hx]; trivial
  | succ n ih => exact f.cup hx (Nat.mul_succ _ _).symm ih h

namespace DRLaws

variable (f : T.DRLaws F) (h : T.Residue ρ)
include f

lemma coord {a} {x : T.H ρ.E n} (hx : x ∈ F ρ.E n a) (s : GAlg.PSlot d n) :
    h.basis.coord x s ∈ F X s.j (a - s.i.val) := by
  suffices ∀ (t) (_ : t = T.c _ (Pic.pull ρ.j.left ρ.s.L.cls))
      (b : GAlg.PowerBasis (T.pull ρ.p) d t),
      b.coord x s ∈ F X s.j (a - s.i.val) from this _ (ρ.t_eq f.basic) h.basis
  rintro _ rfl b
  exact f.filteredBundles h.pos ρ.spE S.spX ρ.pb b hx s

lemma corr {a} {x : T.H ρ.E n} (hx : x ∈ F ρ.E n a) :
    h.corr x ∈ F ρ.B n a := by
  rw [Residue.corr, GAlg.BasisOver.desc_apply]
  apply Submodule.sum_mem
  intro s _
  split
  · exact zero_mem _
  apply f.filtered.anti ρ.spB n (show a ≤ a - s.i.val + s.i.val by omega)
  exact f.filtered.cup ρ.spB s.eq (f.filtered.pull ρ.spB S.spX _ (f.coord h hx s))
    (f.filtered.pow ρ.spB (f.filtered.c ρ.spB _) _)

lemma filtered_z (hr : T.Reflects F ρ.π) : h.z ∈ F S.Y (2*d) d := by
  apply hr
  rw [h.pull_z]
  refine sub_mem (f.filtered.pow ρ.spB (f.filtered.c ρ.spB _) _) (f.corr h ?_)
  rw [ρ.t_eq f.basic]
  exact f.filtered.pow ρ.spE (f.filtered.c ρ.spE _) _

lemma residue (S : Square X d) (hd : 0 < d) :
    ∃ (ρ : Resolution d S.diag) (h : T.Residue ρ), h.z ∈ F S.Y (2*d) d := by
  obtain ⟨ρ, he, hr⟩ := f.excision (S.diagonal hd)
  have h : T.Residue ρ := ⟨he, hd, ρ.basis f.basic f.bundles hd⟩
  exact ⟨ρ, h, f.filtered_z h hr⟩

end DRLaws
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
