module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Ouro.Quilt

/-!
# The equalizer complex in a self-join
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Ouro

open CategoryTheory Category Limits Preadditive HomologicalComplex
open SharedCat Mix

variable {I : Type} [LinearOrder I] {J : Finset I}
variable {C : Type*} [Category* C] [Preadditive C]
variable {M : Mix J J ⥤ C} {d : ℤ}

namespace Quilt

variable [HasFiniteBiproducts C] (Q : Quilt M d)

/-- Difference of pure projections. -/
def diff := src M d - Q.tgt

/-- Copy from pure target into pure source. -/
def copy (n) := Q.head n ≫ Q.tgt.f n ≫ back M d n

/-- Inclusion with copy into the pure source. -/
def incl (n) := Q.head n + Q.copy n

@[reassoc] lemma incl_proj (n) : Q.incl n ≫ Q.proj n = 𝟙 _ := by
  simp only [incl, copy, add_comp, head_proj, assoc, back_proj, comp_zero, add_zero]

lemma diff_f (n) : Q.diff.f n = (src M d).f n - Q.tgt.f n := rfl

lemma incl_diff (n) : Q.incl n ≫ Q.diff.f n = 0 := by
  rw [incl, copy, diff_f, comp_sub, add_comp, add_comp, head_src, zero_add,
    assoc, assoc, back_src, comp_id, assoc _ _ (Q.tgt.f n), assoc, back_tgt,
    comp_zero, comp_zero, add_zero, sub_self]

lemma proj_head_tgt (n) : Q.proj n ≫ Q.head n ≫ Q.tgt.f n = Q.tgt.f n := by
  have := congrArg (· ≫ Q.tgt.f n) (Q.total n)
  simpa only [add_comp, assoc, back_tgt, comp_zero, add_zero, id_comp] using this

lemma split (n) :
    Q.proj n ≫ Q.incl n + Q.diff.f n ≫ back M d n = 𝟙 _ := by
  rw [incl, copy, comp_add, diff_f, sub_comp, ← assoc (Q.head n), ← assoc,
    proj_head_tgt, add_assoc, add_sub_cancel, total]

def δ (i j) := (Q.incl i ≫ (Mixed M d).d i j) ≫ Q.proj j

@[reassoc] lemma comm (i j) :
    Q.δ i j ≫ Q.incl j = Q.incl i ≫ (Mixed M d).d i j := by
  rw [δ, assoc, show Q.proj j ≫ Q.incl j = _ from eq_sub_of_add_eq (Q.split j),
    comp_sub, comp_id, ← assoc _ (Q.diff.f j), assoc (Q.incl i), ← Q.diff.comm,
    ← assoc (Q.incl i), incl_diff, zero_comp, zero_comp, sub_zero]

/-- The subcomplex with pure terms equal. -/
def loop : CochainComplex C ℤ where
  X := Q.X
  d := Q.δ
  shape i j h := by rw [δ, shape _ _ _ h, comp_zero, zero_comp]
  d_comp_d' i j k _ _ := by
    change Q.δ i j ≫ ((Q.incl j ≫ (Mixed M d).d j k) ≫ Q.proj k) = _
    rw [← assoc, comm_assoc, d_comp_d, comp_zero, zero_comp]

def inclusion : Q.loop ⟶ Mixed M d where
  f := Q.incl
  comm' i j _ := (Q.comm i j).symm

lemma zero : Q.inclusion ≫ Q.diff = 0 := by
  ext n
  exact Q.incl_diff n

end Quilt

/-- Elementary complex equalizer trick. -/
lemma factor {K L N P : CochainComplex C ℤ} (i : K ⟶ L) (p : L ⟶ N)
    (r : ∀ n, L.X n ⟶ K.X n) (s : ∀ n, N.X n ⟶ L.X n)
    (mono : ∀ n, i.f n ≫ r n = 𝟙 _) (split : ∀ n, r n ≫ i.f n + p.f n ≫ s n = 𝟙 _)
    (f : P ⟶ L) (zero : f ≫ p = 0) :
    ∃ g : P ⟶ K, g ≫ i = f := by
  let a n := f.f n ≫ r n
  have fac (n) : a n ≫ i.f n = f.f n := by
    have z : f.f n ≫ p.f n = 0 := congrArg (fun g : P ⟶ N => g.f n) zero
    unfold a
    rw [assoc, eq_sub_of_add_eq (split n), comp_sub, comp_id, ← assoc, z, zero_comp, sub_zero]
  have comm (n m) : a n ≫ K.d n m = P.d n m ≫ a m := by
    have : Mono (i.f m) := mono_of_mono_fac (mono m)
    rw [← cancel_mono (i.f m), assoc, ← i.comm, ← assoc, fac, assoc, fac, f.comm]
  exact ⟨⟨a, fun n m _ => comm n m⟩, hom_ext _ _ fac⟩

namespace Quilt

variable [HasFiniteBiproducts C] (Q : Quilt M d)
variable {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D) [F.Additive]
local notation "U" => F.mapHomologicalComplex (ComplexShape.up ℤ)

/-- Factoring through the loop works even after additive base change. -/
lemma via {K : CochainComplex D ℤ}
    (f : K ⟶ (U).obj (Mixed M d)) (z : f ≫ (U).map Q.diff = 0) :
    ∃ g : K ⟶ (U).obj Q.loop, g ≫ (U).map Q.inclusion = f := by
  refine factor _ _ (fun n => F.map (Q.proj n)) (fun n => F.map (back M d n)) ?_ ?_ _ z
  · intro n
    simpa only [F.map_comp, F.map_id] using! congrArg F.map (Q.incl_proj n)
  · intro n
    simpa only [F.map_add, F.map_comp, F.map_id] using! congrArg F.map (Q.split n)

end Quilt

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Ouro
