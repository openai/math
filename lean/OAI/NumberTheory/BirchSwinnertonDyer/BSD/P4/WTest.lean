module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOpSingle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois
public import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Testing operations

* `k.Labels g`: the key sees a positive label for this tuple.
* `f.testMat p n g`: matrix at finite precision.
* `WFAt` also asks that pins are off p, matrices continuous in the
  label (using only label 1 for global keys), and at pin keys
  factor through sectors.

No availability or sheaf semantics here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 SharedCat
open scoped Kronecker

variable {I J : Type} {x y z u v : Wrd I}

namespace WKey

/-- Existence of some positive duration, for this Galois tuple.
Global keys impose no condition. -/
def Labels : WKey I → (I → GQ) → Prop
  | glob, _ => True
  | edge i j e, g => ∃ t : ℝ, 0 < (e : Seam) ⟨t, g i / g j⟩
  | pin _ _ s, _ => 0 < (s : ℝ)

def WFAt (k : WKey I) (p : Nat.Primes) : Prop :=
  k.WF ∧ ∀ i v s, k = pin i v s → v ≠ .finite (ratPlace p)

variable (k : WKey I) (g : I → GQ) (i j : I) (e : Cut Seam) (v : Place ℚ) (s : Cut ℝ)
  (p : Nat.Primes)

@[simp] lemma labels_glob : glob.Labels g := trivial
@[simp] lemma labels_edge : (edge i j e).Labels g ↔ ∃ t : ℝ, 0 < (e : Seam) ⟨t, g i / g j⟩ :=
  Iff.rfl
@[simp] lemma labels_pin : (pin i v s).Labels g ↔ 0 < (s : ℝ) := Iff.rfl

@[simp] lemma labels_reaxis (σ : I → J) (g : J → GQ) :
    (k.reaxis σ).Labels g ↔ k.Labels (g ∘ σ) := by cases k <;> rfl

lemma Labels.rev {k : WKey I} {g : I → GQ} (hk : k.Labels g) :
    k.rev.Labels g := by
  cases k with
  | glob | pin => exact hk
  | edge i j e =>
    obtain ⟨t,ht⟩ := hk
    use -t
    change 0 < (e : Seam).transpose _
    rw [Seam.toProfile_transpose, Profile.transpose_apply]
    refine mul_pos (inv_pos.mpr (Real.exp_pos _)) ?_
    change 0 < (e : Seam) ⟨- -t, (g j / g i)⁻¹⟩
    simpa using ht

@[simp] lemma labels_rev : k.rev.Labels g ↔ k.Labels g :=
  ⟨fun h => by simpa using h.rev, Labels.rev⟩

lemma WFAt.wf {p : Nat.Primes} {k : WKey I} (hk : k.WFAt p) : k.WF := hk.1

@[simp] lemma wfAt_glob : (glob : WKey I).WFAt p := by simp [WFAt]
@[simp] lemma wfAt_edge : (edge i j e).WFAt p ↔ i ≠ j ∧ (e : Seam).Compact := by simp [WFAt]
@[simp] lemma wfAt_pin : (pin i v s).WFAt p ↔ v ≠ .finite (ratPlace p) := by
  simp [WFAt]

@[simp] lemma wfAt_rev : k.rev.WFAt p ↔ k.WFAt p := by
  simp only [WFAt, wf_rev]
  cases k <;> simp

lemma WFAt.rev {p : Nat.Primes} {k : WKey I} (hk : k.WFAt p) :
    k.rev.WFAt p := (wfAt_rev ..).mpr hk

lemma WFAt.reaxis {p : Nat.Primes} {k : WKey I} (hk : k.WFAt p)
    {σ : I → J} (h : Function.Injective σ) :
    (k.reaxis σ).WFAt p := by
  refine ⟨hk.wf.reaxis h, ?_⟩
  cases k <;> simp_all

end WKey

namespace WAtom

/-- Finite-precision matrix, evaluated at a single group element. For global
keys only the value at 1 matters. -/
def testMat (a : WAtom x y) (p : Nat.Primes) (n : ℕ) (g : GQ) :
    Matrix y.ι x.ι (ZMod (p.val ^ n)) :=
  (a.mat p g).map (PadicInt.toZModPow n)

structure WFAt (a : WAtom x y) (p : Nat.Primes) : Prop where
  wf : a.WF
  key : a.key.WFAt p
  cont : a.key ≠ .glob → Continuous (a.mat p)
  decomp (i v s) : a.key = .pin i v s → ∀ g h : GQ, h ∈ v.decomp →
    a.mat p (g*h) = a.mat p g

end WAtom

lemma map_kron {m n r s R S : Type*} [Semiring R] [Semiring S]
    (A : Matrix m n R) (B : Matrix r s R) (f : R →+* S) :
    (A ⊗ₖ B).map f = (A.map f) ⊗ₖ (B.map f) := by
  ext; exact map_mul f _ _

namespace WAtom

variable (a : WAtom x y) (p : Nat.Primes) (n : ℕ) (g : GQ)

@[simp] lemma testMat_reaxis (σ : I → J) :
    (a.reaxis σ).testMat p n g = a.testMat p n g := rfl

@[simp] lemma testMat_left (w : Wrd I) :
    (a.left w).testMat p n g =
      (1 : Matrix w.ι w.ι (ZMod (p.val ^ n))) ⊗ₖ a.testMat p n g := by
  rw [testMat, left_mat, map_kron, Matrix.map_one _ (map_zero _) (map_one _)]
  rfl

@[simp] lemma testMat_right (w : Wrd I) :
    (a.right w).testMat p n g =
      a.testMat p n g ⊗ₖ (1 : Matrix w.ι w.ι (ZMod (p.val ^ n))) := by
  rw [testMat, right_mat, map_kron, Matrix.map_one _ (map_zero _) (map_one _)]
  rfl

lemma testMat_cast {n m : ℕ} (h : m ≤ n) :
    (a.testMat p n g).map (ZMod.castHom (pow_dvd_pow _ h) _) = a.testMat p m g := by
  rw [testMat, testMat, ← PadicInt.zmod_cast_comp_toZModPow m n h]
  rfl

variable {a p}

lemma WFAt.left (ha : a.WFAt p) (w : Wrd I) : (a.left w).WFAt p where
  wf := (wf_left ..).mpr ha.wf
  key := ha.key
  cont hk := continuous_matrix fun _ _ => continuous_const.mul ((ha.cont hk).matrix_elem _ _)
  decomp i v s hk g h hh := by rw [left_mat, left_mat, ha.decomp i v s hk g h hh]

lemma WFAt.right (ha : a.WFAt p) (w : Wrd I) : (a.right w).WFAt p where
  wf := (wf_right ..).mpr ha.wf
  key := ha.key
  cont hk := continuous_matrix fun _ _ => ((ha.cont hk).matrix_elem _ _).mul continuous_const
  decomp i v s hk g h hh := by rw [right_mat, right_mat, ha.decomp i v s hk g h hh]

lemma WFAt.reaxis (ha : a.WFAt p) {σ : I → J} (h : Function.Injective σ) :
    (a.reaxis σ).WFAt p where
  wf := ha.wf.reaxis h
  key := ha.key.reaxis h
  cont hk := ha.cont fun eq => hk (by simp [eq])
  decomp i v s hk g t ht := by
    rw [reaxis_key] at hk
    cases heq : a.key <;> rw [heq] at hk
    · cases hk
    · cases hk
    · cases hk
      exact ha.decomp _ _ _ heq g t ht

lemma WF.wfAt (ha : a.WF) (hk : a.key = .glob) (p : Nat.Primes) : a.WFAt p where
  wf := ha
  key := by simp [hk]
  cont := by simp [hk]
  decomp := by simp [hk]

end WAtom

namespace WOp

/-- Finite-precision matrix. -/
def testMat (f : WOp x y) (p : Nat.Primes) (n : ℕ) (g : I → GQ) :
    Matrix y.ι x.ι (ZMod (p.val ^ n)) :=
  (f.mat p g).map (PadicInt.toZModPow n)

def WFAt (f : WOp x y) (p : Nat.Primes) : Prop :=
  f.All fun a => a.WFAt p

variable (f : WOp x y) (k : WOp y z) (l : WOp u v) (a : WAtom x y)
  (p : Nat.Primes) (n : ℕ) (g : I → GQ)

@[simp] lemma testMat_atom :
    (atom a).testMat p n g = a.testMat p n (a.key.label g) := rfl

@[simp] lemma testMat_id (x : Wrd I) : (id x).testMat p n g = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

@[simp] lemma testMat_comp :
    (f.comp k).testMat p n g = k.testMat p n g * f.testMat p n g := Matrix.map_mul

@[simp] lemma testMat_reaxis (σ : I → J) (g : J → GQ) :
    (f.reaxis σ).testMat p n g = f.testMat p n (g ∘ σ) := by
  simp [testMat]

@[simp] lemma testMat_left (w : Wrd I) :
    (f.left w).testMat p n g =
      (1 : Matrix w.ι w.ι (ZMod (p.val ^ n))) ⊗ₖ f.testMat p n g := by
  rw [testMat, mat_left, map_kron, Matrix.map_one _ (map_zero _) (map_one _)]
  rfl

@[simp] lemma testMat_right (w : Wrd I) :
    (f.right w).testMat p n g =
      f.testMat p n g ⊗ₖ (1 : Matrix w.ι w.ι (ZMod (p.val ^ n))) := by
  rw [testMat, mat_right, map_kron, Matrix.map_one _ (map_zero _) (map_one _)]
  rfl

@[simp] lemma testMat_tensor :
    (f.tensor l).testMat p n g = f.testMat p n g ⊗ₖ l.testMat p n g := by
  rw [testMat, mat_tensor, map_kron]
  rfl

lemma testMat_cast {n m : ℕ} (h : m ≤ n) :
    (f.testMat p n g).map (ZMod.castHom (pow_dvd_pow _ h) _) = f.testMat p m g := by
  rw [testMat, testMat, ← PadicInt.zmod_cast_comp_toZModPow m n h]
  rfl

lemma sum_zsmul_testMat {ι : Type*} (t : Finset ι) (z : ι → ℤ) (f : ι → WOp x y) :
    ∑ i ∈ t, z i • (f i).testMat p n g =
      (∑ i ∈ t, z i • (f i).mat p g).map (PadicInt.toZModPow n) := by
  ext
  simp [Matrix.sum_apply, testMat]

@[simp] lemma wfAt_atom : (atom a).WFAt p ↔ a.WFAt p := Iff.rfl
@[simp] lemma wfAt_id (x : Wrd I) : (id x).WFAt p := trivial
@[simp] lemma wfAt_comp : (f.comp k).WFAt p ↔ f.WFAt p ∧ k.WFAt p := Iff.rfl

variable {f k l p}

lemma WFAt.comp (hf : f.WFAt p) (hk : k.WFAt p) : (f.comp k).WFAt p :=
  (wfAt_comp ..).mpr ⟨hf,hk⟩

lemma WFAt.left (hf : f.WFAt p) (w : Wrd I) : (f.left w).WFAt p := by
  rw [WOp.WFAt, all_left]
  exact All.imp hf fun _ ha => ha.left w

lemma WFAt.right (hf : f.WFAt p) (w : Wrd I) : (f.right w).WFAt p := by
  rw [WOp.WFAt, all_right]
  exact All.imp hf fun _ ha => ha.right w

lemma WFAt.tensor (hf : f.WFAt p) (hl : l.WFAt p) : (f.tensor l).WFAt p :=
  (hf.right u).comp (hl.left y)

lemma WFAt.reaxis (hf : f.WFAt p) {σ : I → J} (h : Function.Injective σ) :
    (f.reaxis σ).WFAt p := by
  rw [WOp.WFAt, all_reaxis]
  exact All.imp hf fun _ ha => ha.reaxis h

lemma WFAt.wf (hf : f.WFAt p) : f.WF :=
  All.imp hf fun _ ha => ha.wf

lemma WFAt.keys (hf : f.WFAt p) : ∀ k ∈ f.keys, k.WFAt p := by
  rw [← all_keys]
  exact All.imp hf fun _ ha => ha.key

lemma Single.testMat_eq {k : WKey I} (hf : f.Single k) (p : Nat.Primes) (n : ℕ)
    {g h : I → GQ}
    (he : k.label g = k.label h) :
    f.testMat p n g = f.testMat p n h := by
  simp [testMat, hf.mat_eq p he]

end WOp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
