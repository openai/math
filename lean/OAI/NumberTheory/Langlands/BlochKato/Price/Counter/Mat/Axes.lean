module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Mat.Zip

/-!
# Coherence actions on columns
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Counter

open scoped Classical
variable {O : Type} [CommRing O]

namespace Mat

def fst : Module.End O (Vec O) :=
  Finsupp.lcomapDomain (fun i => Nat.pair i 0)
    (fun _ _ h => (Nat.pair_eq_pair.mp h).1)

def snd : Module.End O (Vec O) :=
  Finsupp.lcomapDomain (fun i => Nat.pair 0 i)
    (fun _ _ h => (Nat.pair_eq_pair.mp h).2)

def sw (i : ℕ) := i.unpair.2.pair i.unpair.1
def lr (i : ℕ) := i.unpair.1.unpair.1.pair (i.unpair.1.unpair.2.pair i.unpair.2)
def rl (i : ℕ) := (i.unpair.1.pair i.unpair.2.unpair.1).pair i.unpair.2.unpair.2

def swap : Module.End O (Vec O) :=
  Finsupp.lcomapDomain sw (Function.LeftInverse.injective (g := sw)
    (fun i => by simp [sw]))

def toRight : Module.End O (Vec O) :=
  Finsupp.lcomapDomain rl (Function.LeftInverse.injective (g := lr)
    (fun i => by simp [rl,lr]))

def toLeft : Module.End O (Vec O) :=
  Finsupp.lcomapDomain lr (Function.LeftInverse.injective (g := rl)
    (fun i => by simp [lr,rl]))

lemma fst_zip (x y : Vec O) :
    fst (zip x y) = y 0 • x := by
  ext i
  change zip x y (i.pair 0) = _
  simp [zip_val, mul_comm]

lemma snd_zip (x y : Vec O) :
    snd (zip x y) = x 0 • y := by
  ext i
  change zip x y (Nat.pair 0 i) = _
  simp [zip_val]

private lemma split (n : ℕ) : ∃ i j, n = Nat.pair i j :=
  ⟨_,_,(Nat.pair_unpair n).symm⟩

lemma swap_zip (x y : Vec O) :
    swap (zip x y) = zip y x := by
  ext i
  change zip x y (sw i) = _
  obtain ⟨i,j,rfl⟩ := split i
  simp [sw, zip_val, mul_comm]

lemma toRight_zip (x y z : Vec O) :
    toRight (zip (zip x y) z) = zip x (zip y z) := by
  ext i
  change zip (zip x y) z (rl i) = _
  obtain ⟨i,j,rfl⟩ := split i
  obtain ⟨j,k,rfl⟩ := split j
  simp [rl, zip_val, mul_assoc]

lemma toLeft_zip (x y z : Vec O) :
    toLeft (zip x (zip y z)) = zip (zip x y) z := by
  ext i
  change zip x (zip y z) (lr i) = _
  obtain ⟨i,k,rfl⟩ := split i
  obtain ⟨i,j,rfl⟩ := split i
  simp [lr, zip_val, mul_assoc]

def L : Module.End O (Mat O) :=
  (post snd).comp (tensor e)

def Rho : Module.End O (Mat O) :=
  (post fst).comp (tensor.flip e)

def Linv : Module.End O (Mat O) :=
  post (zip (cell 0))

def Rinv : Module.End O (Mat O) :=
  post (zip.flip (cell 0))

def B : Mat O →ₗ[O] Mat O →ₗ[O] Mat O :=
  LinearMap.mk₂ O (fun a b => post swap (tensor a b))
    (by simp) (by simp) (by simp) (by simp)

def A : Mat O →ₗ[O] Mat O →ₗ[O] Mat O →ₗ[O] Mat O :=
  LinearMap.mk₂ O (fun a b => (post toRight).comp (tensor (tensor a b)))
    (fun _ _ _ => LinearMap.ext (by simp))
    (fun _ _ _ => LinearMap.ext (by simp))
    (fun _ _ _ => LinearMap.ext (by simp))
    (fun _ _ _ => LinearMap.ext (by simp))

def Ainv : Mat O →ₗ[O] Mat O →ₗ[O] Mat O →ₗ[O] Mat O :=
  LinearMap.mk₂ O (fun a b => (post toLeft).comp ((tensor a).comp (tensor b)))
    (fun _ _ _ => LinearMap.ext (by simp))
    (fun _ _ _ => LinearMap.ext (by simp))
    (fun _ _ _ => LinearMap.ext (by simp))
    (fun _ _ _ => LinearMap.ext (by simp))

@[simp] lemma L_zip (a : Mat O) (x y) :
    run (L a) (zip x y) = x 0 • run a y := by
  rw [L, LinearMap.comp_apply, run_post, tensor_zip, snd_zip, run_e]
  simp [cell_self]

@[simp] lemma Rho_zip (a : Mat O) (x y) :
    run (Rho a) (zip x y) = y 0 • run a x := by
  rw [Rho, LinearMap.comp_apply, LinearMap.flip_apply, run_post, tensor_zip, fst_zip, run_e]
  simp [cell_self]

@[simp] lemma Linv_run (a : Mat O) (x) :
    run (Linv a) x = zip (cell 0) (run a x) := rfl

@[simp] lemma Rinv_run (a : Mat O) (x) :
    run (Rinv a) x = zip (run a x) (cell 0) := rfl

@[simp] lemma B_zip (a b : Mat O) (x y) :
    run (B a b) (zip x y) = zip (run b y) (run a x) := by
  simp [B, swap_zip]

@[simp] lemma A_zip (a b c : Mat O) (x y z) :
    run (A a b c) (zip (zip x y) z) = zip (run a x) (zip (run b y) (run c z)) := by
  simp [A, toRight_zip]

@[simp] lemma Ainv_zip (a b c : Mat O) (x y z) :
    run (Ainv a b c) (zip x (zip y z)) = zip (zip (run a x) (run b y)) (run c z) := by
  simp [Ainv, toLeft_zip]

private lemma post_fix (f : Module.End O (Vec O)) (hf : f (cell 0) = cell 0) :
    post f e = e :=
  ext_run (fun x => by rw [run_post, run_e, map_smul, hf])

lemma Le : L (e : Mat O) = e := by
  rw [L, LinearMap.comp_apply, te]
  apply post_fix
  simpa [cell_self] using snd_zip (cell 0 : Vec O) (cell 0)

lemma Re : Rho (e : Mat O) = e := by
  rw [Rho, LinearMap.comp_apply, LinearMap.flip_apply, te]
  apply post_fix
  simpa [cell_self] using fst_zip (cell 0 : Vec O) (cell 0)

lemma Be : B (e : Mat O) e = e := by
  simp only [B, LinearMap.mk₂_apply, te]
  apply post_fix
  simpa using swap_zip (cell 0 : Vec O) (cell 0)

lemma Ae : A (e : Mat O) e e = e := by
  simp only [A, LinearMap.mk₂_apply, LinearMap.comp_apply, te]
  apply post_fix
  simpa using toRight_zip (cell 0 : Vec O) (cell 0) (cell 0)

end Mat

end OAI.NumberTheory.Langlands.BlochKato.Price.Counter
