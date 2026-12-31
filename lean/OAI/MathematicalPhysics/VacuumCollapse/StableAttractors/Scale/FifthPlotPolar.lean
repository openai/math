module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotMixed
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotNodes
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Exact identities for polarization and mixed coefficients

Internal, no negligibility or analyticity needed.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale

set_option autoImplicit false

open scoped FastAdditive

section Internal

variable (K : Scale) [Cur] {V U E F ι κ : Type*}
variable [AddCommGroup V] [Module ℝ V] [AddCommGroup U] [Module ℝ U]
variable [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
variable (f g : V → E) (v : ι → V) (s : Finset ι) (x : V)

/-! ## Manipulating a list of directions -/

lemma polarD_comm (a b : V) : K.polarD a (K.polarD b f) = K.polarD b (K.polarD a f) := by
  ext x
  unfold polarD
  rw [pcoeff_comm]
  simp only [add_right_comm x (_ • a)]

@[simp] lemma polarAt_empty : K.polarAt f v ∅ = f := by
  simp [polarAt]

lemma polarAt_insert [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∉ s) :
    K.polarAt f v (insert i s) = K.polarD (v i) (K.polarAt f v s) :=
  (Finset.toList_insert hi).foldr_eq' (f := fun i => K.polarD (v i))
    (fun _ _ _ _ _ => K.polarD_comm ..) f

@[simp] lemma polarAt_singleton (i : ι) :
    K.polarAt f v {i} = K.polarD (v i) f := by
  simp [polarAt]

lemma polarAt_polarD (b : V) :
    K.polarAt (K.polarD b f) v s = K.polarD b (K.polarAt f v s) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [polarAt_insert _ _ _ hi, polarAt_insert _ _ _ hi, ih, polarD_comm]

lemma polarAt_insert' [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∉ s) :
    K.polarAt f v (insert i s) = K.polarAt (K.polarD (v i) f) v s := by
  rw [polarAt_insert _ _ _ hi, polarAt_polarD]

lemma polarAt_erase [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∈ s) :
    K.polarAt f v s = K.polarD (v i) (K.polarAt f v (s.erase i)) := by
  rw [← polarAt_insert _ _ _ (Finset.notMem_erase _ _), Finset.insert_erase hi]

lemma polarAt_congr {s : Finset ι} {v w : ι → V} (h : ∀ i ∈ s, v i = w i) :
    K.polarAt f v s = K.polarAt f w s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [polarAt_insert _ _ _ hi, polarAt_insert _ _ _ hi, h.1, ih h.2]

lemma polarAt_zero_dir {s : Finset ι} {v : ι → V} {i : ι} (hi : i ∈ s) (hv : v i = 0) :
    K.polarAt f v s x = 0 := by
  classical
  rw [polarAt_erase _ _ _ hi, hv]
  simp [polarD, pcoeff_const]

lemma polarAt_union [DecidableEq ι] {s t : Finset ι} (hst : Disjoint s t) :
    K.polarAt f v (s ∪ t) = K.polarAt (K.polarAt f v t) v s := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨hit, hst⟩ := Finset.disjoint_insert_left.mp hst
    rw [Finset.insert_union, polarAt_insert, polarAt_insert _ _ _ hi, ih hst]
    simp [hi, hit]

lemma polarAt_map_finset (w : κ → V) (e : ι ↪ κ) :
    K.polarAt f w (s.map e) = K.polarAt f (fun i => w (e i)) s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.map_insert, polarAt_insert, polarAt_insert _ _ _ hi, ih]
    simp [hi]

lemma polar_equiv [Fintype ι] [Fintype κ] (e : κ ≃ ι) :
    K.polar f (fun i => v (e i)) = K.polar f v := by
  simpa [polar] using (congrFun (K.polarAt_map_finset f Finset.univ v e.toEmbedding).symm 0)

/-- Change variables (usually `a` affine). -/
lemma polarAt_comp (a : U → V) {u : ι → U}
    (h : ∀ i ∈ s, ∀ y t, a (y + t • u i) = a y + (t : ℝ) • v i) (y : U) :
    K.polarAt (fun y => f (a y)) u s y = K.polarAt f v s (a y) := by
  classical
  induction s using Finset.induction_on generalizing y with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [polarAt_insert _ _ _ hi, polarAt_insert _ _ _ hi]
    simp only [polarD, ih h.2, h.1]

/-! ## Polarization is natural in the output space -/

lemma polarAt_const [DecidableEq ι] (y : E) :
    K.polarAt (fun _ => y) v s x = if s = ∅ then y else 0 := by
  induction s using Finset.induction_on generalizing x with
  | empty => simp
  | @insert _ _ hi ih => simp [polarAt_insert _ _ _ hi, polarD, ih, pcoeff_const]

lemma polarAt_map {L : Type*} [FunLike L E F] [LinearMapClass L ℝ E F] (A : L) :
    K.polarAt (fun y => A (f y)) v s x = A (K.polarAt f v s x) := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => simp
  | @insert i s hi ih =>
    simp only [polarAt_insert _ _ _ hi, polarD, ih, pcoeff_map]

lemma polarAt_fst (f : V → E × F) :
    (K.polarAt f v s x).1 = K.polarAt (fun y => (f y).1) v s x :=
  (K.polarAt_map f v s x (LinearMap.fst ℝ E F)).symm

lemma polarAt_snd (f : V → E × F) :
    (K.polarAt f v s x).2 = K.polarAt (fun y => (f y).2) v s x :=
  (K.polarAt_map f v s x (LinearMap.snd ℝ E F)).symm

lemma polarAt_apply {G : κ → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]
    (f : V → ∀ i, G i) (j : κ) :
    K.polarAt f v s x j = K.polarAt (fun y => f y j) v s x :=
  (K.polarAt_map f v s x (LinearMap.proj j)).symm

lemma polarAt_zero : K.polarAt (fun _ => (0 : E)) v s x = 0 := by
  classical
  simp [polarAt_const]

lemma polarAt_smul {S : Type*} [DistribSMul S E] [SMulCommClass ℝ S E] (r : S) :
    K.polarAt (fun y => r • f y) v s x = r • K.polarAt f v s x := by
  let : SMulCommClass S ℝ E := SMulCommClass.symm ..
  exact K.polarAt_map f v s x (DistribSMul.toLinearMap ℝ E r)

lemma polarAt_add :
    K.polarAt (fun y => f y + g y) v s x = K.polarAt f v s x + K.polarAt g v s x := by
  simpa only [LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply,
    polarAt_fst, polarAt_snd] using K.polarAt_map (fun y => (f y, g y)) v s x
      (LinearMap.fst ℝ E E + LinearMap.snd ℝ E E)

lemma polarAt_neg : K.polarAt (fun y => - f y) v s x = - K.polarAt f v s x :=
  K.polarAt_map f v s x (-LinearMap.id)

lemma polarAt_sub :
    K.polarAt (fun y => f y - g y) v s x = K.polarAt f v s x - K.polarAt g v s x := by
  simp only [sub_eq_add_neg, polarAt_add, polarAt_neg]

lemma polarAt_sum (t : Finset κ) (f : κ → V → E) :
    K.polarAt (fun y => ∑ i ∈ t, f i y) v s x = ∑ i ∈ t, K.polarAt (f i) v s x := by
  simpa only [LinearMap.sum_apply, LinearMap.proj_apply, polarAt_apply] using
    K.polarAt_map (fun y i => f i y) v s x (∑ i ∈ t, LinearMap.proj i)

lemma polarAt_pcoeff_comm (m : PlotKind) (j : ℤ) (f : V → ℝ → E) :
    K.polarAt (fun y => K.pcoeff m (f y) j) v s x =
      K.pcoeff m (fun t => K.polarAt (fun y => f y t) v s x) j := by
  simp only [pcoeff, polarAt_sum, polarAt_smul]

end Internal

/-! ## Mixed coefficients in scalar variables -/

section Mix

variable (K : Scale) [Cur] {V E F ι κ : Type*}
variable [AddCommGroup V] [Module ℝ V]
variable [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
variable (f g : (ι → ℝ) → E) (s : Finset ι)

lemma mix_def [DecidableEq ι] :
    K.mix f s = K.polarAt f (fun i => Pi.single i 1) s 0 := by
  unfold mix
  congr
  ext
  simp [Pi.single_apply]

@[simp] lemma mix_empty : K.mix f ∅ = f 0 := by simp [mix]

lemma mix_const [DecidableEq ι] (y : E) :
    K.mix (fun _ => y) s = if s = ∅ then y else 0 :=
  K.polarAt_const ..

lemma mix_singleton [DecidableEq ι] (i : ι) :
    K.mix f {i} = K.pcoeff .arc (fun t => f (Pi.single i t)) 1 := by
  simp [mix_def, polarD, ← Pi.single_smul]

lemma mix_zero : K.mix (fun _ => (0 : E)) s = 0 :=
  K.polarAt_zero ..

lemma mix_add : K.mix (fun y => f y + g y) s = K.mix f s + K.mix g s :=
  K.polarAt_add ..

lemma mix_neg : K.mix (fun y => - f y) s = - K.mix f s :=
  K.polarAt_neg ..

lemma mix_sub : K.mix (fun y => f y - g y) s = K.mix f s - K.mix g s :=
  K.polarAt_sub ..

lemma mix_smul {S : Type*} [DistribSMul S E] [SMulCommClass ℝ S E] (r : S) :
    K.mix (fun y => r • f y) s = r • K.mix f s :=
  K.polarAt_smul ..

lemma mix_sum (t : Finset κ) (f : κ → (ι → ℝ) → E) :
    K.mix (fun y => ∑ i ∈ t, f i y) s = ∑ i ∈ t, K.mix (f i) s :=
  K.polarAt_sum ..

lemma mix_map {L : Type*} [FunLike L E F] [LinearMapClass L ℝ E F] (A : L) :
    K.mix (fun y => A (f y)) s = A (K.mix f s) :=
  K.polarAt_map ..

lemma mix_fst (f : (ι → ℝ) → E × F) :
    (K.mix f s).1 = K.mix (fun y => (f y).1) s :=
  K.polarAt_fst ..

lemma mix_snd (f : (ι → ℝ) → E × F) :
    (K.mix f s).2 = K.mix (fun y => (f y).2) s :=
  K.polarAt_snd ..

lemma mix_apply {G : κ → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]
    (f : (ι → ℝ) → ∀ i, G i) (j : κ) :
    K.mix f s j = K.mix (fun y => f y j) s :=
  K.polarAt_apply ..

lemma mix_pcoeff_comm (m : PlotKind) (j : ℤ) (f : (ι → ℝ) → ℝ → E) :
    K.mix (fun y => K.pcoeff m (f y) j) s =
      K.pcoeff m (fun t => K.mix (fun y => f y t) s) j :=
  K.polarAt_pcoeff_comm ..

lemma mix_comp_finset (f : V → E) (x : V) (v : ι → V)
    {s t : Finset ι} (hst : s ⊆ t) :
    K.mix (fun r => f (x + ∑ i ∈ t, r i • v i)) s = K.polarAt f v s x := by
  classical
  rw [mix_def, polarAt_comp K f v s]
  · simp
  · intro i hi r u
    simp [Pi.single_apply, add_smul, Finset.sum_add_distrib, ite_smul, hst hi, add_assoc]

lemma mix_comp [Fintype ι] (f : V → E) (x : V) (v : ι → V) :
    K.mix (fun r => f (x + ∑ i, r i • v i)) s = K.polarAt f v s x :=
  K.mix_comp_finset f x v (Finset.subset_univ _)

lemma mix_comp_zero [Fintype ι] (f : V → E) (v : ι → V) :
    K.mix (fun r => f (∑ i, r i • v i)) s = K.polarAt f v s 0 := by
  simpa using K.mix_comp s f 0 v

lemma polar_eq_mix [Fintype ι] (f : V → E) (v : ι → V) :
    K.polar f v = K.mix (fun r => f (∑ i, r i • v i)) Finset.univ :=
  (K.mix_comp_zero ..).symm

lemma mix_insert [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∉ s) :
    K.mix f (insert i s) = K.mix (K.polarD (Pi.single i 1) f) s := by
  rw [mix_def, mix_def, polarAt_insert' _ _ _ hi]

lemma mix_coord [DecidableEq ι] (j : ι) :
    K.mix (fun r => r j) s = if s = {j} then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi _ =>
    have hd : K.polarD (Pi.single i 1) (fun (r : ι → ℝ) => r j) =
        fun _ => if j = i then 1 else 0 := by
      funext
      simp only [polarD, Pi.add_apply, Pi.smul_apply, pcoeff_add, pcoeff_const, pcoeff_arc_smul]
      simp [Pi.single_apply]
    rw [mix_insert _ _ hi, hd, mix_const]
    by_cases hs : s = ∅
    · simp [hs, eq_comm]
    · have : insert i s ≠ {j} := by
        intro e
        have := congrArg Finset.card e
        simp [hi, hs] at this
      simp [hs, this]

lemma mix_coord_smul [DecidableEq ι] (j : ι) (y : E) :
    K.mix (fun r => r j • y) s = if s = {j} then y else 0 := by
  let L : ℝ →ₗ[ℝ] E := .toSpanSingleton ℝ E y
  change K.mix (fun r => L (r j)) s = _
  rw [mix_map, mix_coord]
  simp [L]

end Mix

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale
