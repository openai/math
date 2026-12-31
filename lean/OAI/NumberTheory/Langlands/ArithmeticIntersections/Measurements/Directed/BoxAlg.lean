module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Box.BoxMat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.KitBasic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import OAI.NumberTheory.Langlands.BiproData.TensorBiproMat
import OAI.NumberTheory.Langlands.BiproData.BiproBuildMat
import OAI.CategoryTheory.Langlands.TensorUnitCoherence

/-!
# Box matrix calculus
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac

/-! ## Box matrix algebra -/

namespace Box

variable (C : Ac.{0}) [Tensor C] [QLinear C]

lemma mat_spec (x y : Box) (M : Matrix y.Ix x.Ix ℚ) (j i) :
    x.incl C i ≫ₐ x.mat C y M ≫ₐ y.proj C j = M j i • aid _ :=
  (x.basis C).mat_spec (y.basis C) ..

lemma eq_mat_iff (x y : Box) (M : Matrix y.Ix x.Ix ℚ) (f) :
    f = x.mat C y M ↔ ∀ j i, x.incl C i ≫ₐ f ≫ₐ y.proj C j = M j i • aid _ :=
  (x.basis C).eq_mat_iff (y.basis C) ..

lemma mat_id (x : Box) [DecidableEq x.Ix] : x.mat C x 1 = aid _ :=
  (x.basis C).mat_id

lemma mat_add (x y : Box) (M N : Matrix y.Ix x.Ix ℚ) :
    x.mat C y (M + N) = x.mat C y M + x.mat C y N :=
  (x.basis C).mat_add ..

def matHom (x y : Box) : Matrix y.Ix x.Ix ℚ →+ Mor (x.obj C) (y.obj C) :=
  .mk' _ (x.mat_add C y)

lemma mat_mul (x y z : Box) (M : Matrix z.Ix y.Ix ℚ) (N : Matrix y.Ix x.Ix ℚ) :
    x.mat C z (M * N) = x.mat C y N ≫ₐ y.mat C z M := by
  simpa only [mat, Mor.aid_seq] using
    (x.basis C).mat_mul (z.basis C) (y.basis C) M N (aid _) (aid _)

lemma mat_kronecker (x x' y y' : Box) (M : Matrix y.Ix x.Ix ℚ)
    (N : Matrix y'.Ix x'.Ix ℚ) :
    (x.prod x').mat C (y.prod y') (M.kronecker N) =
      x.mat C y M ⊗ₐ x'.mat C y' N := by
  have h := ((x.basis C).tensor (x'.basis C)).replace_mat
    ((y.basis C).tensor (y'.basis C))
    (tLUnit (tUnit C)).symm (tLUnit (tUnit C)).symm (M.kronecker N) (aid _)
  rw [Mor.aid_seq, IsoA.inv_hom, ← tMap_aid,
    BiproData.mat_kronecker (x.basis C)] at h
  exact h

end Box

/-! ## Box matrices are free -/

namespace Kit

variable {C : Ac.{0}} [Tensor C] (k : Kit C)

lemma free_incl (b : Box) (i : b.Ix) : k.Free (b.incl C i) := by
  induction b with
  | zero => exact Empty.elim i
  | one => exact k.free_id _
  | sum _ _ a b =>
    rcases i with i|i
    · exact (a i).seq (k.free_inl _ _)
    · exact (b i).seq (k.free_inr _ _)
  | prod _ _ a b =>
    exact (k.free_lunit _).2.seq ((a i.1).tensor (b i.2))

lemma free_proj (b : Box) (i : b.Ix) : k.Free (b.proj C i) := by
  induction b with
  | zero => exact Empty.elim i
  | one => exact k.free_id _
  | sum _ _ a b =>
    rcases i with i|i
    · exact (k.free_fst _ _).seq (a i)
    · exact (k.free_snd _ _).seq (b i)
  | prod _ _ a b =>
    exact ((a i.1).tensor (b i.2)).seq (k.free_lunit _).1

def freeGroup (X Y : C) : AddSubgroup (Mor X Y) where
  carrier := {f | k.Free f}
  zero_mem' := k.free_zero ..
  add_mem' := Free.add
  neg_mem' := Free.neg

variable [QLinear C]

lemma Free.qsmul {k : Kit C} {X Y : C} {f : Mor X Y} (h : k.Free f) (q : ℚ) :
    k.Free (q • f) := by
  apply k.free_div q.den (by exact_mod_cast q.den_ne_zero)
  rw [← Int.cast_smul_eq_zsmul ℚ, ← mul_smul, Int.cast_natCast,
    Rat.den_mul_eq_num, Int.cast_smul_eq_zsmul ℚ]
  exact (k.freeGroup ..).zsmul_mem h _

lemma free_mat (a b : Box) (M : Matrix b.Ix a.Ix ℚ) : k.Free (a.mat C b M) := by
  rw [Box.mat, BiproData.mat_eq_sum]
  exact k.free_sum fun i _ => (k.free_proj a i).seq (k.free_sum fun j _ =>
    ((k.free_id _).qsmul _).seq (k.free_incl b j))

end Kit

/-! ## Rational matrices between boxes -/

namespace Box

variable {C : Ac.{0}} [Tensor C] [QLinear C]

def Pure (x y : Box) (f : Mor (x.obj C) (y.obj C)) : Prop :=
  ∃ M, x.mat C y M = f

namespace Pure

lemma mat (x y : Box) (M) : Pure x y (x.mat C y M) := ⟨_,rfl⟩

variable {w x y z : Box}
variable {f : Mor (x.obj C) (y.obj C)}

lemma seq {g} (h : Pure x y f) (h' : Pure y z g) : Pure x z (f ≫ₐ g) := by
  obtain ⟨M,rfl⟩ := h
  obtain ⟨N,rfl⟩ := h'
  exact ⟨_, x.mat_mul C y z N M⟩

lemma tensor {g} (h : Pure x y f) (h' : Pure w z g) :
    Pure (x.prod w) (y.prod z) (f ⊗ₐ g) := by
  obtain ⟨M,rfl⟩ := h
  obtain ⟨N,rfl⟩ := h'
  exact ⟨_, x.mat_kronecker C w y z M N⟩

lemma add {g} (h : Pure x y f) (h' : Pure x y g) : Pure x y (f+g) := by
  obtain ⟨M,rfl⟩ := h
  obtain ⟨N,rfl⟩ := h'
  exact ⟨_, x.mat_add C y M N⟩

lemma neg (h : Pure x y f) : Pure x y (-f) := by
  obtain ⟨M,rfl⟩ := h
  exact ⟨_, map_neg (x.matHom C y) M⟩

lemma id (x : Box) : Pure x x (aid (x.obj C)) := by
  classical
  exact ⟨_, x.mat_id C⟩

lemma wl (h : Pure x y f) (z : Box) : Pure (z.prod x) (z.prod y) (z.obj C ◁ₐ f) :=
  (id _).tensor h

lemma wr (h : Pure x y f) (z) : Pure (x.prod z) (y.prod z) (f ▷ₐ z.obj C) :=
  h.tensor (id _)

lemma zero (x y : Box) : Pure (C := C) x y 0 := ⟨_,map_zero (x.matHom C y)⟩

lemma sum {ι : Type*} {s : Finset ι} {f : ι → Mor (x.obj C) (y.obj C)}
    (h : ∀ i ∈ s, Pure (C := C) x y (f i)) : Pure x y (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => add) (zero ..) h

end Pure

end Box

/-! ## Coherence for boxes -/

namespace Box

open CategoryTheory.Langlands

variable (C : Ac.{0}) [Tensor C]

lemma proj_prod (x y : Box) (i j) :
    (x.prod y).proj C (i,j) = x.proj C i ⊗ₐ y.proj C j ≫ₐ (tLUnit _).hom := rfl

lemma braid_proj (x y : Box) (i j) :
    (tBraid _ _).hom ≫ₐ (y.prod x).proj C (j,i) = (x.prod y).proj C (i,j) := by
  rw [proj_prod,proj_prod, ← Mor.seq_assoc, ← tBraid_nat, Mor.seq_assoc,
    tBraid_tLUnit, tLUnit_tUnit]

lemma lunit_proj (x : Box) (i) :
    (tLUnit _).hom ≫ₐ x.proj C i = (one.prod x).proj C ((),i) :=
  (tLUnit_nat _).symm

lemma runit_proj (x : Box) (i) :
    (tRUnit _).hom ≫ₐ x.proj C i = (x.prod one).proj C (i,()) := by
  rw [proj_prod, tLUnit_tUnit]
  exact (tRUnit_nat _).symm

lemma assoc_proj (x y z : Box) (i j k) :
    (tAssoc _ _ _).hom ≫ₐ (x.prod (y.prod z)).proj C (i,j,k) =
      ((x.prod y).prod z).proj C ((i,j),k) := by
  rw [proj_prod,proj_prod,proj_prod,proj_prod]
  let f := (tLUnit (tUnit C)).hom
  have hl :
      x.proj C i ⊗ₐ ((y.proj C j ⊗ₐ z.proj C k) ≫ₐ f) =
        (x.proj C i ⊗ₐ y.proj C j ⊗ₐ z.proj C k) ≫ₐ (tUnit C) ◁ₐ f := by
    rw [tMap_seq_tMap, Mor.seq_aid]
  rw [hl, ← Mor.seq_assoc, ← Mor.seq_assoc, ← tAssoc_nat, Mor.seq_assoc _ (tAssoc ..).hom,
    tTriangle, tMap_seq_tMap, Mor.seq_aid, ← tLUnit_tUnit]

variable [QLinear C]

lemma mat_of_proj (x y : Box) [DecidableEq x.Ix] (e : y.Ix → x.Ix)
    (f : Mor (x.obj C) (y.obj C)) (h : ∀ j, f ≫ₐ y.proj C j = x.proj C (e j)) :
    x.mat C y (.of fun j i => if i = e j then 1 else 0) = f := by
  symm
  rw [eq_mat_iff]
  intro j i
  rw [h, Matrix.of_apply]
  split_ifs with h
  · rw [h, one_smul]; exact (x.basis C).diag _
  · rw [zero_smul]; exact (x.basis C).off h

lemma pure_of_proj (x y : Box) (f : Mor (x.obj C) (y.obj C))
    (h : ∀ j, ∃ i, f ≫ₐ y.proj C j = x.proj C i) :
    Pure x y f := by
  classical
  choose e he using h
  exact ⟨_, mat_of_proj C x y e f he⟩

def Same (x y : Box) (e : IsoA (x.obj C) (y.obj C)) : Prop :=
  Pure x y e.hom ∧ Pure y x e.inv

lemma same_of_perm (x y : Box) (f : IsoA (x.obj C) (y.obj C))
    (e : y.Ix ≃ x.Ix) (h : ∀ j, f.hom ≫ₐ y.proj C j = x.proj C (e j)) :
    Same C x y f :=
  ⟨pure_of_proj C x y _ fun j => ⟨_, h j⟩, pure_of_proj C y x _ fun i => by
    obtain ⟨j,rfl⟩ := e.surjective i
    exact ⟨j, by rw [← h, IsoA.inv_hom_seq]⟩⟩

lemma same_lunit (x : Box) : Same C (one.prod x) x (tLUnit _) :=
  same_of_perm C _ _ _ (Equiv.punitProd x.Ix).symm (lunit_proj C x)

lemma same_runit (x : Box) : Same C (x.prod one) x (tRUnit _) :=
  same_of_perm C _ _ _ (Equiv.prodPUnit x.Ix).symm (runit_proj C x)

lemma same_braid (x y : Box) : Same C (x.prod y) (y.prod x) (tBraid _ _) :=
  same_of_perm C _ _ _ (Equiv.prodComm _ _) (fun ij => braid_proj C x y ij.2 ij.1)

lemma same_assoc (x y z : Box) :
    Same C ((x.prod y).prod z) (x.prod (y.prod z)) (tAssoc _ _ _) :=
  same_of_perm C _ _ _ (Equiv.prodAssoc _ _ _).symm (fun i => assoc_proj C x y z i.1 i.2.1 i.2.2)

end Box

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
