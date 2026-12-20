module
public import OAI.NumberTheory.BSD.RADCOM.C02.PP.Mat
public import Mathlib.Algebra.Module.LinearMap.Basic

/-! # Matrix operations -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.PP

open scoped Classical

variable {ι : Type*} {A B C D E F Z : Rows ι}

namespace Mat

/-! ## ℚ-linear category -/

@[simp] lemma assoc (f : Mat C D) (g : Mat B C) (h : Mat A B) :
    (f ⋄ g) ⋄ h = f ⋄ g ⋄ h :=
  ext fun i => Matrix.mul_assoc (f i) (g i) (h i)

@[simp] lemma id_comp (f : Mat A B) : id ⋄ f = f := ext fun _ => by simp

@[simp] lemma comp_id (f : Mat A B) : f ⋄ id = f := ext fun _ => by simp

@[simp] lemma zero_comp (f : Mat A B) : (0 : Mat B C) ⋄ f = 0 := ext fun _ => by simp

@[simp] lemma comp_zero (f : Mat B C) : f ⋄ (0 : Mat A B) = 0 := ext fun _ => by simp

@[simp] lemma add_comp (f g : Mat B C) (h : Mat A B) :
    (f + g) ⋄ h = f ⋄ h + g ⋄ h :=
  ext fun i => Matrix.add_mul (f i) (g i) (h i)

@[simp] lemma comp_add (f : Mat B C) (g h : Mat A B) :
    f ⋄ (g + h) = f ⋄ g + f ⋄ h :=
  ext fun i => Matrix.mul_add (f i) (g i) (h i)

@[simp] lemma smul_comp (q : ℚ) (f : Mat B C) (g : Mat A B) :
    (q • f) ⋄ g = q • (f ⋄ g) :=
  ext fun _ => by simp

@[simp] lemma comp_smul (q : ℚ) (f : Mat B C) (g : Mat A B) :
    f ⋄ (q • g) = q • (f ⋄ g) :=
  ext fun _ => by simp

def post (f : Mat B C) : Mat A B →ₗ[ℚ] Mat A C where
  toFun g := f ⋄ g
  map_add' := comp_add f
  map_smul' q := comp_smul q f

def pre (g : Mat A B) : Mat B C →ₗ[ℚ] Mat A C where
  toFun f := f ⋄ g
  map_add' f f' := add_comp f f' g
  map_smul' q f := smul_comp q f g

@[simp] lemma post_apply (f : Mat B C) (g : Mat A B) : f.post g = f ⋄ g := rfl

@[simp] lemma pre_apply (f : Mat B C) (g : Mat A B) : g.pre f = f ⋄ g := rfl

@[simp] lemma neg_comp (f : Mat B C) (g : Mat A B) :
    (-f) ⋄ g = -(f ⋄ g) := map_neg (pre g) f

@[simp] lemma comp_neg (f : Mat B C) (g : Mat A B) :
    f ⋄ (-g) = -(f ⋄ g) := map_neg (post f) g

@[simp] lemma sub_comp (f g : Mat B C) (h : Mat A B) :
    (f - g) ⋄ h = f ⋄ h - g ⋄ h := map_sub (pre h) f g

@[simp] lemma comp_sub (f : Mat B C) (g h : Mat A B) :
    f ⋄ (g - h) = f ⋄ g - f ⋄ h := map_sub (post f) g h

lemma sum_comp {I : Type*} (s : Finset I) (f : I → Mat B C) (h : Mat A B) :
    (∑ i ∈ s, f i) ⋄ h = ∑ i ∈ s, f i ⋄ h := map_sum (pre h) f _

lemma comp_sum {I : Type*} (f : Mat B C) (s : Finset I) (g : I → Mat A B) :
    f ⋄ (∑ i ∈ s, g i) = ∑ i ∈ s, f ⋄ g i := map_sum (post f) g _

@[simp] lemma tr_tr (f : Mat A B) : f.tr.tr = f := rfl
@[simp] lemma tr_zero : (0 : Mat A B).tr = 0 := rfl
@[simp] lemma tr_add (f g : Mat A B) : (f + g).tr = f.tr + g.tr := rfl
@[simp] lemma tr_id : (id : Mat A A).tr = id := ext fun _ => by simp
@[simp] lemma tr_comp (f : Mat B C) (g : Mat A B) : (f ⋄ g).tr = g.tr ⋄ f.tr :=
  ext fun i => Matrix.transpose_mul (f i) (g i)

lemma comp_send_apply (f : Mat B C) (g : ∀ i, A i → B i) (i c a) :
    (f ⋄ send (A := A) g) i c a = f i c (g i a) := by
  simp [Matrix.mul_apply, send_apply]

lemma tr_send_comp_apply (f : ∀ i, C i → B i) (g : Mat A B) (i c a) :
    ((send (A := C) f).tr ⋄ g) i c a = g i (f i c) a := by
  simp [Matrix.mul_apply, send_apply]

lemma comp_gate_apply (f : Mat B C) (g : A.Gate B) (i c a) :
    (f ⋄ gate g) i c a = f i c (g i a) :=
  comp_send_apply (A := A) f _ ..

@[simp] lemma tr_gate (g : A.Gate B) : (gate g).tr = gate g.symm := by
  ext i a b
  simp [gate, send_apply, Rows.Gate.symm, Equiv.eq_symm_apply, eq_comm]

lemma gate_comp_apply (f : B.Gate C) (g : Mat A B) (i c a) :
    (gate f ⋄ g) i c a = g i ((f i).symm c) a := by
  have h : gate f = (gate f.symm).tr := (tr_gate f.symm).symm
  rw [h]
  exact tr_send_comp_apply (C := C) _ g _ _ _

@[simp] lemma gate_refl (A : Rows ι) : gate (.refl A) = id := rfl

lemma gate_trans (f : A.Gate B) (g : B.Gate C) :
    gate (f.trans g) = gate g ⋄ gate f := by
  ext
  rw [comp_gate_apply]
  rfl

end Mat

/-! ## Isomorphisms -/

namespace Iso

attribute [simp] hom_inv inv_hom

@[simp] lemma hom_inv_assoc (e : Iso A B) (g : Mat Z B) : e.hom ⋄ e.inv ⋄ g = g := by
  rw [← Mat.assoc, hom_inv, Mat.id_comp]

@[simp] lemma inv_hom_assoc (e : Iso A B) (g : Mat Z A) : e.inv ⋄ e.hom ⋄ g = g := by
  rw [← Mat.assoc, inv_hom, Mat.id_comp]

def refl (A : Rows ι) : Iso A A where
  hom := .id
  inv := .id
  hom_inv := Mat.id_comp _
  inv_hom := Mat.id_comp _

def symm (e : Iso A B) : Iso B A := ⟨e.inv, e.hom, e.hom_inv, e.inv_hom⟩

def trans (e : Iso A B) (f : Iso B C) : Iso A C where
  hom := f.hom ⋄ e.hom
  inv := e.inv ⋄ f.inv
  hom_inv := by simp
  inv_hom := by simp

@[simp] lemma refl_hom (A : Rows ι) : (refl A).hom = .id := rfl
@[simp] lemma refl_inv (A : Rows ι) : (refl A).inv = .id := rfl
@[simp] lemma symm_hom (e : Iso A B) : e.symm.hom = e.inv := rfl
@[simp] lemma symm_inv (e : Iso A B) : e.symm.inv = e.hom := rfl
@[simp] lemma trans_hom (e : Iso A B) (f : Iso B C) : (e.trans f).hom = f.hom ⋄ e.hom := rfl
@[simp] lemma trans_inv (e : Iso A B) (f : Iso B C) : (e.trans f).inv = e.inv ⋄ f.inv := rfl

@[ext] lemma ext {e f : Iso A B} (h : e.hom = f.hom) : e = f := by
  have k : e.inv = f.inv := by
    simpa using congrArg (fun m => e.inv ⋄ m ⋄ f.inv) h.symm
  cases e; cases f
  cases h; cases k; rfl

def tr (e : Iso A B) : Iso B A where
  hom := e.hom.tr
  inv := e.inv.tr
  hom_inv := by rw [← Mat.tr_comp, inv_hom, Mat.tr_id]
  inv_hom := by rw [← Mat.tr_comp, hom_inv, Mat.tr_id]

def gate (g : A.Gate B) : Iso A B where
  hom := .gate g
  inv := .gate g.symm
  hom_inv := by
    have h : g.symm.trans g = .refl _ := funext fun i => Equiv.ext (g i).apply_symm_apply
    rw [← Mat.gate_trans, h, Mat.gate_refl]
  inv_hom := by
    have h : g.trans g.symm = .refl _ := funext fun i => Equiv.ext (g i).symm_apply_apply
    rw [← Mat.gate_trans, h, Mat.gate_refl]

lemma gate_hom (g : A.Gate B) : (gate g).hom = Mat.gate g := rfl
lemma gate_inv (g : A.Gate B) : (gate g).inv = Mat.gate g.symm := rfl

end Iso

/-! ## Biproducts -/

namespace Mat

lemma fst_comp_apply (f : Mat Z (A.sum B)) (i a z) :
    (fst ⋄ f) i a z = f i (.inl a) z :=
  tr_send_comp_apply (C := A) _ f i a z

lemma comp_inl_apply (f : Mat (A.sum B) Z) (i z a) :
    (f ⋄ inl) i z a = f i z (.inl a) :=
  comp_send_apply (A := A) f _ i z a

@[simp] lemma fst_inl : (fst : Mat (A.sum B) A) ⋄ inl = id := by
  ext
  rw [fst_comp_apply]
  simp [inl, send_apply, Matrix.one_apply]

@[simp] lemma fst_inl_assoc (f : Mat Z A) :
    (fst : Mat (A.sum B) A) ⋄ inl ⋄ f = f := by
  rw [← assoc, fst_inl, id_comp]

@[simp] lemma fst_inr : (fst : Mat (A.sum B) A) ⋄ inr = 0 := by
  ext
  rw [fst_comp_apply]
  simp [inr, send_apply]

@[simp] lemma fst_inr_assoc (f : Mat Z B) :
    (fst : Mat (A.sum B) A) ⋄ inr ⋄ f = 0 := by
  rw [← assoc, fst_inr, zero_comp]

lemma snd_comp_apply (f : Mat Z (A.sum B)) (i b z) :
    (snd ⋄ f) i b z = f i (.inr b) z :=
  tr_send_comp_apply (C := B) _ f i b z

lemma comp_inr_apply (f : Mat (A.sum B) Z) (i z b) :
    (f ⋄ inr) i z b = f i z (.inr b) :=
  comp_send_apply (A := B) f _ i z b

@[simp] lemma snd_inl : (snd : Mat (A.sum B) B) ⋄ inl = 0 := by
  ext
  rw [snd_comp_apply]
  simp [inl, send_apply]

@[simp] lemma snd_inl_assoc (f : Mat Z A) :
    (snd : Mat (A.sum B) B) ⋄ inl ⋄ f = 0 := by
  rw [← assoc, snd_inl, zero_comp]

@[simp] lemma snd_inr : (snd : Mat (A.sum B) B) ⋄ inr = id := by
  ext
  rw [snd_comp_apply]
  simp [inr, send_apply, Matrix.one_apply]

@[simp] lemma snd_inr_assoc (f : Mat Z B) :
    (snd : Mat (A.sum B) B) ⋄ inr ⋄ f = f := by
  rw [← assoc, snd_inr, id_comp]

lemma ext_into {f g : Mat Z (A.sum B)} (h : fst ⋄ f = fst ⋄ g) (k : snd ⋄ f = snd ⋄ g) :
    f = g := by
  ext i (a|b) z
  · rw [← fst_comp_apply, ← fst_comp_apply, h]
  · rw [← snd_comp_apply, ← snd_comp_apply, k]

lemma ext_out {f g : Mat (A.sum B) Z} (h : f ⋄ inl = g ⋄ inl) (k : f ⋄ inr = g ⋄ inr) :
    f = g := by
  ext i z (a|b)
  · rw [← comp_inl_apply, ← comp_inl_apply, h]
  · rw [← comp_inr_apply, ← comp_inr_apply, k]

/-- Vertical pairing. -/
def pair (f : Mat Z A) (g : Mat Z B) : Mat Z (A.sum B) :=
  inl ⋄ f + inr ⋄ g

@[simp] lemma fst_pair (f : Mat Z A) (g : Mat Z B) : fst ⋄ f.pair g = f := by simp [pair]

@[simp] lemma snd_pair (f : Mat Z A) (g : Mat Z B) : snd ⋄ f.pair g = g := by simp [pair]

lemma pair_comp (f : Mat C A) (g : Mat C B) (h : Mat Z C) :
    f.pair g ⋄ h = (f ⋄ h).pair (g ⋄ h) := by simp [pair]

@[simp] lemma fst_pair_assoc (f : Mat C A) (g : Mat C B) (h : Mat Z C) :
    fst ⋄ f.pair g ⋄ h = f ⋄ h := by rw [← assoc, fst_pair]

@[simp] lemma snd_pair_assoc (f : Mat C A) (g : Mat C B) (h : Mat Z C) :
    snd ⋄ f.pair g ⋄ h = g ⋄ h := by rw [← assoc, snd_pair]

lemma pair_proj (f : Mat Z (A.sum B)) : (fst ⋄ f).pair (snd ⋄ f) = f :=
  ext_into (by simp) (by simp)

lemma pair_fst_snd : (fst.pair snd : Mat (A.sum B) (A.sum B)) = id :=
  ext_into (by simp) (by simp)

lemma biprod : (inl ⋄ fst : Mat (A.sum B) (A.sum B)) + inr ⋄ snd = id :=
  pair_fst_snd

/-- Block diagonal. -/
def diag (f : Mat A C) (g : Mat B D) : Mat (A.sum B) (C.sum D) :=
  (f ⋄ fst).pair (g ⋄ snd)

@[simp] lemma fst_diag (f : Mat A C) (g : Mat B D) :
    fst ⋄ f.diag g = f ⋄ fst :=
  fst_pair ..

@[simp] lemma fst_diag_assoc (f : Mat A C) (g : Mat B D) (h : Mat Z (A.sum B)) :
    fst ⋄ f.diag g ⋄ h = f ⋄ fst ⋄ h := by rw [← assoc, fst_diag, assoc]

@[simp] lemma diag_inl (f : Mat A C) (g : Mat B D) :
    f.diag g ⋄ inl = inl ⋄ f := by
  unfold diag
  apply ext_into <;> simp

@[simp] lemma diag_inl_assoc (f : Mat A C) (g : Mat B D) (h : Mat Z A) :
    f.diag g ⋄ inl ⋄ h = inl ⋄ f ⋄ h := by rw [← assoc, diag_inl, assoc]

@[simp] lemma snd_diag (f : Mat A C) (g : Mat B D) :
    snd ⋄ f.diag g = g ⋄ snd :=
  snd_pair ..

@[simp] lemma snd_diag_assoc (f : Mat A C) (g : Mat B D) (h : Mat Z (A.sum B)) :
    snd ⋄ f.diag g ⋄ h = g ⋄ snd ⋄ h := by rw [← assoc, snd_diag, assoc]

@[simp] lemma diag_inr (f : Mat A C) (g : Mat B D) :
    f.diag g ⋄ inr = inr ⋄ g := by
  unfold diag
  apply ext_into <;> simp

@[simp] lemma diag_inr_assoc (f : Mat A C) (g : Mat B D) (h : Mat Z B) :
    f.diag g ⋄ inr ⋄ h = inr ⋄ g ⋄ h := by rw [← assoc, diag_inr, assoc]

@[simp] lemma id_diag_id : (id : Mat A A).diag (id : Mat B B) = id :=
  ext_into (by simp) (by simp)

lemma diag_comp_diag (f : Mat C E) (g : Mat D F) (h : Mat A C) (k : Mat B D) :
    f.diag g ⋄ h.diag k = (f ⋄ h).diag (g ⋄ k) :=
  ext_into (by simp) (by simp)

end Mat

namespace Iso

def diag (e : Iso A C) (f : Iso B D) : Iso (A.sum B) (C.sum D) where
  hom := e.hom.diag f.hom
  inv := e.inv.diag f.inv
  hom_inv := by simp [Mat.diag_comp_diag]
  inv_hom := by simp [Mat.diag_comp_diag]

-- Keep the iso opaque to simp by default so adjacent cancellations still match.
lemma diag_hom (e : Iso A C) (f : Iso B D) : (e.diag f).hom = e.hom.diag f.hom := rfl
lemma diag_inv (e : Iso A C) (f : Iso B D) : (e.diag f).inv = e.inv.diag f.inv := rfl

end Iso

/-! ## Tensor -/

namespace Mat

@[simp] lemma id_prod_id : (id : Mat A A) ⊡ (id : Mat B B) = id := by
  ext i ⟨a,b⟩ ⟨a',b'⟩
  by_cases h : a = a' <;> simp [prod_apply, Matrix.one_apply, Rows.prod, h]

@[simp] lemma zero_prod (g : Mat B D) : (0 : Mat A C) ⊡ g = 0 := by
  ext; simp [prod_apply]

@[simp] lemma prod_zero (f : Mat A C) : f ⊡ (0 : Mat B D) = 0 := by
  ext; simp [prod_apply]

lemma add_prod (f f' : Mat A C) (g : Mat B D) : (f + f') ⊡ g = f ⊡ g + f' ⊡ g := by
  ext; simp [prod_apply, add_mul]

lemma prod_add (f : Mat A C) (g g' : Mat B D) : f ⊡ (g + g') = f ⊡ g + f ⊡ g' := by
  ext; simp [prod_apply, mul_add]

@[simp] lemma tr_prod (f : Mat A C) (g : Mat B D) : (f ⊡ g).tr = f.tr ⊡ g.tr := rfl

@[simp] lemma prod_comp_prod (f : Mat C E) (g : Mat D F) (h : Mat A C) (k : Mat B D) :
    f ⊡ g ⋄ h ⊡ k = (f ⋄ h) ⊡ (g ⋄ k) := by
  ext i a b
  rw [comp_val, Matrix.mul_apply, prod_apply, comp_val, comp_val, Matrix.mul_apply,
    Matrix.mul_apply, Finset.sum_mul_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by rw [prod_apply, prod_apply, mul_mul_mul_comm]

@[simp] lemma prod_comp_prod_assoc (f : Mat C E) (g : Mat D F) (h : Mat A C) (k : Mat B D)
    (m : Mat Z (A.prod B)) :
    f ⊡ g ⋄ h ⊡ k ⋄ m = (f ⋄ h) ⊡ (g ⋄ k) ⋄ m := by rw [← assoc, prod_comp_prod]

lemma send_prod (f : ∀ i, A i → C i) (g : ∀ i, B i → D i) :
    send (A := A) (B := C) f ⊡ send (A := B) (B := D) g =
    send (A := A.prod B) (B := C.prod D) fun i p => (f i p.1, g i p.2) := by
  ext i ⟨c,d⟩ ⟨a,b⟩
  rw [prod_apply, send_apply, send_apply, send_apply]
  by_cases h : c = f i a <;> simp [Rows.prod, h]

lemma gate_prod (f : A.Gate C) (g : B.Gate D) :
    gate (f.prod g) = gate f ⊡ gate g := by
  unfold gate
  rw [send_prod]
  rfl

lemma swap_natural (f : Mat A C) (g : Mat B D) :
    gate (.swap C D) ⋄ f ⊡ g = g ⊡ f ⋄ gate (.swap A B) := by
  ext
  rw [gate_comp_apply, comp_gate_apply, prod_apply, prod_apply, mul_comm]
  rfl

lemma assoc_natural (f : Mat A D) (g : Mat B E) (h : Mat C F) :
    gate (.assoc D E F) ⋄ (f ⊡ g) ⊡ h = f ⊡ g ⊡ h ⋄ gate (.assoc A B C) := by
  ext
  rw [gate_comp_apply, comp_gate_apply, prod_apply, prod_apply, prod_apply, prod_apply,
    mul_assoc]
  rfl

lemma runit_natural (f : Mat A B) :
    gate (.runit B) ⋄ f ⊡ id = f ⋄ gate (.runit A) := by
  ext
  rw [gate_comp_apply, comp_gate_apply, prod_apply, id_val, Matrix.one_apply,
    ite_eq_left (Subsingleton.elim _ _), mul_one]
  rfl

end Mat

namespace Iso

def prod (e : Iso A C) (f : Iso B D) : Iso (A.prod B) (C.prod D) where
  hom := e.hom ⊡ f.hom
  inv := e.inv ⊡ f.inv
  hom_inv := by simp
  inv_hom := by simp

lemma prod_hom (e : Iso A C) (f : Iso B D) : (e.prod f).hom = e.hom ⊡ f.hom := rfl
lemma prod_inv (e : Iso A C) (f : Iso B D) : (e.prod f).inv = e.inv ⊡ f.inv := rfl

end Iso
end OAI.NumberTheory.BSD.RADCOM.PP
