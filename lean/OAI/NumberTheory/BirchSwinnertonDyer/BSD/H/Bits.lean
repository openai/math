module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Ink.Shade
public import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Digit modules: extension of scalars of additive groups to Ink
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

open TensorProduct

/-- Digit vectors over Fontaine scalars. -/
abbrev Bits (p : Nat.Primes) (D : Type*) [AddCommGroup D] :=
  Ink p ⊗[ℤ] D

namespace Bits

variable (p : Nat.Primes)
  {D D' D'' : Type*} [AddCommGroup D] [AddCommGroup D'] [AddCommGroup D'']
  {M : Type*} [AddCommGroup M] [Module (Ink p) M]


def inc : D →+ Bits p D :=
  (TensorProduct.mk ℤ _ _ 1).toAddMonoidHom

lemma smul_inc (a : Ink p) (x : D) :
    a • inc p x = a ⊗ₜ[ℤ] x := by
  change a • ((1 : Ink p) ⊗ₜ[ℤ] x) = _
  rw [smul_tmul', smul_eq_mul, mul_one]

@[elab_as_elim] theorem inductionOn {p : Nat.Primes} {motive : Bits p D → Prop}
    (z : Bits p D)
    (inc : ∀ (a : Ink p) (x : D), motive (a • inc p x))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive z := by
  refine TensorProduct.inductionOn z ?_ add
  · exact fun a x => smul_inc p a x ▸ inc a x

lemma ext {f g : Bits p D →ₗ[Ink p] M}
    (h : ∀ x, f (inc p x) = g (inc p x)) : f = g :=
  LinearMap.ext fun z => inductionOn z (by simp [h]) (by intros; simp_all)

def lift (f : D →+ M) : Bits p D →ₗ[Ink p] M :=
  f.toIntLinearMap.liftBaseChange _

lemma lift_tmul (f : D →+ M) (a) (x) : lift p f (a ⊗ₜ[ℤ] x) = a • f x := by simp [lift]

@[simp] lemma lift_inc (f : D →+ M) (x) : lift p f (inc p x) = f x :=
  (lift_tmul ..).trans (one_smul ..)
def map (f : D →+ D') : Bits p D →ₗ[Ink p] Bits p D' :=
  f.toIntLinearMap.baseChange _

lemma map_tmul (f : D →+ D') (a) (x) :
    map p f (a ⊗ₜ[ℤ] x) = a ⊗ₜ[ℤ] f x := by simp [map]

@[simp] lemma map_inc (f : D →+ D') (x) : map p f (inc p x) = inc p (f x) := map_tmul ..

@[simp] lemma map_id : map p (.id D) = .id := ext p (by simp)

lemma map_comp (f : D' →+ D'') (g : D →+ D') :
    map p (f.comp g) = (map p f).comp (map p g) := ext p (by simp)

lemma lift_comp (f : D' →+ M) (g : D →+ D') :
    lift p (f.comp g) = (lift p f).comp (map p g) := ext p (by simp)

lemma map_add_hom (f g : D →+ D') : map p (f+g) = map p f + map p g := ext p (by simp)

lemma map_surjective {f : D →+ D'} (hf : Function.Surjective f) :
    Function.Surjective (map p f) := LinearMap.baseChange_surjective _ hf

lemma lift_surjective {f : D →+ M} (hf : Function.Surjective f) :
    Function.Surjective (lift p f) :=
  fun x => by obtain ⟨y,rfl⟩ := hf x; exact ⟨_,lift_inc p f y⟩

lemma map_injective {f : D →+ D'} (hf : Function.Injective f) :
    Function.Injective (map p f) :=
  Module.Flat.lTensor_preserves_injective_linearMap (M := Ink p) f.toIntLinearMap hf

lemma map_exact {f : D →+ D'} {g : D' →+ D''} (h : Function.Exact f g) :
    Function.Exact (map p f) (map p g) :=
  Module.Flat.lTensor_exact (Ink p) (f := f.toIntLinearMap) (g := g.toIntLinearMap) h

lemma map_eq_zero_nsmul {f : D →+ D'} {n : ℕ}
    (h : ∀ x, f x = 0 ↔ ∃ y, x = n • y) (x : Bits p D) :
    map p f x = 0 ↔ ∃ y, x = n • y := by
  let g : D →+ D := n • (.id D)
  have hg : map p g = n • LinearMap.id := ext p (by simp [g])
  have e : Function.Exact g f := fun x => (h x).trans (exists_congr fun _ => eq_comm)
  rw [map_exact p e x, hg, Set.mem_range]
  exact exists_congr fun _ => eq_comm

def equiv (e : D ≃+ D') : Bits p D ≃ₗ[Ink p] Bits p D' :=
  e.toIntLinearEquiv.baseChange _ _ _ _

lemma equiv_linearMap (e : D ≃+ D') :
    (equiv p e).toLinearMap = map p e := rfl

lemma equiv_apply (e : D ≃+ D') (x) : equiv p e x = map p e x := rfl

@[simp] lemma equiv_symm (e : D ≃+ D') : (equiv p e).symm = equiv p e.symm := rfl

@[simp] lemma equiv_inc (e : D ≃+ D') (x) : equiv p e (inc p x) = inc p (e x) :=
  by rw [equiv_apply, map_inc]; rfl

section

variable (D D') in
def prod : Bits p (D × D') ≃ₗ[Ink p] Bits p D × Bits p D' :=
  TensorProduct.prodRight ..

@[simp] lemma prod_inc (x : D × D') :
    prod p D D' (inc p x) = (inc p x.1, inc p x.2) := by
  simp [prod, inc]

lemma prod_fst (x : Bits p (D × D')) :
    (prod p D D' x).1 = map p (.fst D D') x := by
  induction x using inductionOn with
  | inc => simp
  | add x y hx hy => simp [hx,hy]

lemma prod_snd (x : Bits p (D × D')) :
    (prod p D D' x).2 = map p (.snd D D') x := by
  induction x using inductionOn with
  | inc => simp
  | add x y hx hy => simp [hx,hy]

variable {ι : Type*} [Finite ι] (E : ι → Type*) [∀ i, AddCommGroup (E i)]

def pi : Bits p (∀ i, E i) ≃ₗ[Ink p] (∀ i, Bits p (E i)) := by
  classical
  letI := Fintype.ofFinite ι
  exact TensorProduct.piRight ..

@[simp] lemma pi_inc (x : ∀ i, E i) :
    pi p E (inc p x) = fun i => inc p (x i) := by
  simp [pi, inc]

lemma pi_apply (x : Bits p (∀ i, E i)) (i) :
    pi p E x i = map p (Pi.evalAddMonoidHom E i) x := by
  induction x using inductionOn with
  | inc => simp
  | add x y hx hy => simp [hx,hy]

end

/-- Frobenius shift on digit vectors. -/
def phi (j : ℤ) : Bits p D ≃+ Bits p D :=
  (TensorProduct.congr
    (Font.phi j).toAddEquiv.toIntLinearEquiv
    (LinearEquiv.refl ℤ D)).toAddEquiv

lemma phi_tmul (j : ℤ) (a : Ink p) (x : D) :
    phi p j (a ⊗ₜ[ℤ] x) = Font.phi j a ⊗ₜ[ℤ] x := by simp [phi]

@[simp] lemma phi_inc (j : ℤ) (x : D) :
    phi p j (inc p x) = inc p x := by simp [inc, phi_tmul]

lemma phi_smul (j : ℤ) (a : Ink p) (x : Bits p D) :
    phi p j (a • x) = Font.phi j a • phi p j x := by
  induction x using TensorProduct.inductionOn with
  | tmul => simp [smul_tmul', phi_tmul]
  | add x y hx hy => simp [hx,hy]

lemma phi_map (j : ℤ) (f : D →+ D') (x : Bits p D) :
    phi p j (map p f x) = map p f (phi p j x) := by
  induction x using inductionOn with
  | inc => simp [phi_smul]
  | add x y hx hy => simp [hx,hy]

lemma phi_add (i j : ℤ) (x : Bits p D) :
    phi p (i+j) x = phi p i (phi p j x) := by
  induction x using inductionOn with
  | inc => simp [phi_smul, Font.phi_add]
  | add x y hx hy => simp [hx,hy]

@[simp] lemma phi_zero (x : Bits p D) : phi p 0 x = x := by
  apply (phi p 0).injective; rw [← phi_add, add_zero]

lemma phi_symm (j : ℤ) :
    (phi p j (D := D)).symm = phi p (-j) := by
  apply AddEquiv.ext; intro x
  apply (phi p j).injective
  rw [AddEquiv.apply_symm_apply, ← phi_add, add_neg_cancel, phi_zero]

lemma phi_mem_slide (j : ℤ) (b : ℝ) (x : Bits p D) :
    phi p j x ∈ Ink.slide ((p:ℝ)^j * b) (⊤ : Submodule (Ink p) _) ↔
    x ∈ Ink.slide b (⊤ : Submodule (Ink p) _) := by
  rw [Ink.mem_slide_top, Ink.mem_slide_top, ← Ink.phi_shade,
    (phi p j).surjective.exists]
  simp [← phi_smul]

def intEquiv : Bits p ℤ ≃ₗ[Ink p] Ink p :=
  TensorProduct.AlgebraTensorModule.rid ..

@[simp] lemma intEquiv_inc (z : ℤ) : intEquiv p (inc p z) = z := by
  simp [intEquiv, inc, AlgebraTensorModule.rid_tmul, zsmul_eq_mul]

def cycle (n : ℕ) : Ink p →ₗ[Ink p] Bits p (ZMod n) :=
  (map p (Int.castRingHom (ZMod n)).toAddMonoidHom).comp (intEquiv p).symm.toLinearMap

lemma cycle_surjective (n : ℕ) : Function.Surjective (cycle p n) :=
  (map_surjective p (f := (Int.castRingHom (ZMod n)).toAddMonoidHom)
    ZMod.intCast_surjective).comp (intEquiv p).symm.surjective

@[simp] lemma cycle_intCast (n : ℕ) (z : ℤ) : cycle p n z = inc p (z : ZMod n) := by
  rw [cycle, LinearMap.comp_apply, ← intEquiv_inc, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, map_inc]; rfl

lemma cycle_zero_iff (n : ℕ) (x : Ink p) :
    cycle p n x = 0 ↔ (n : Ink p) ∣ x := by
  rw [cycle, LinearMap.comp_apply, LinearEquiv.coe_coe,
    map_eq_zero_nsmul p (n := n) (h := fun z => by
      change (z : ZMod n) = 0 ↔ _
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [dvd_def])]
  rw [(intEquiv p).symm.surjective.exists]
  simp only [← map_nsmul, EmbeddingLike.apply_eq_iff_eq]
  simp [dvd_def]

@[simp] lemma cycle_one (n : ℕ) : cycle p n 1 = inc p (1 : ZMod n) := by
  simpa using cycle_intCast p n 1

lemma cycle_apply (n : ℕ) (x : Ink p) : cycle p n x = x • inc p (1 : ZMod n) := by
  rw [← cycle_one, ← map_smul, smul_eq_mul, mul_one]

lemma nsmul_eq_zero {n : ℕ} (h : ∀ x : D, n • x = 0) (x : Bits p D) :
    n • x = 0 := by
  induction x using inductionOn with
  | inc => rw [smul_comm, ← map_nsmul, h, map_zero, smul_zero]
  | add x y hx hy => simp [hx,hy]

end Bits
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
