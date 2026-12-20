module
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Canon
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Group

/-!
# Deck translation abstractly

Given L identified by canonical iso with M (on a proper-connected
group space), we have an action on L by each translation fixing M
*literally*. In practice M is pulled from a lower space, ensuring
such invariance.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.AG.Line

open CategoryTheory Space

variable {A B : Type} [CommRing A] [CommRing B]
variable {X Y : Space A} [Space.Group X] [Space.Group Y]

variable (L M : Line X) (t : pt A ⟶ X)

/-- Deck factor for L by identification with M. -/
def shiftFactor : X.Fn :=
  (L-M).canon 0 * (translate t).comap ((M-L).canon 0)

/-- Translation (evaluation at x+t) with correction by deck factor. -/
def shift : X.Fn →ₗ[A] X.Fn where
  toFun s := L.shiftFactor M t * (translate t).comap s
  map_add' _ _ := by rw [map_add,mul_add]
  map_smul' _ _ := by rw [map_smul,mul_smul_comm]; rfl

theorem shift_def (s : X.Fn) :
    L.shift M t s = L.shiftFactor M t * (translate t).comap s := rfl

theorem shift_def' (s : X.Fn) :
    L.shift M t s =
      (L-M).canon 0 * (translate t).comap ((M-L).canon 0 * s) := by
  rw [shift_def, shiftFactor, map_mul, mul_assoc]

@[simp] theorem shiftFactor_isUnit : IsUnit (L.shiftFactor M t) :=
  (canon_isUnit ..).mul ((canon_isUnit ..).map _)

@[simp] theorem shiftFactor_isUnit_apply {R} (x : X R) : IsUnit (L.shiftFactor M t x) :=
  (L.shiftFactor_isUnit ..).map (Fn.eval x)

@[simp] theorem shiftFactor_self : L.shiftFactor L t = 1 := by simp [shiftFactor]

@[simp] theorem shift_self (s : X.Fn) : L.shift L t s = (translate t).comap s := by
  simp [shift_def]

section
variable [X.ProperConnected]

theorem shift_canon_mul (s : X.Fn) :
    L.shift M t ((L-M).canon 0 * s) =
      (L-M).canon 0 * (translate t).comap s := by
  rw [shift_def', ← mul_assoc, canon_mul_symm, one_mul]

@[simp] theorem shift_zero (s : X.Fn) : L.shift M 0 s = s := by
  rw [shift_def', translate_zero, id_comap, ← mul_assoc, canon_mul_symm, one_mul]

theorem shift_add (u : pt A ⟶ X) (s : X.Fn) :
    L.shift M (t+u) s = L.shift M t (L.shift M u s) := by
  rw [shift_def', L.shift_def' M u, shift_canon_mul, translate_add, comp_comap]

theorem shift_injective : Function.Injective (L.shift M t) :=
  Function.LeftInverse.injective (g := L.shift M (-t))
    (fun _ => by rw [← shift_add, neg_add_cancel, shift_zero])

end

namespace Ready

variable {L M t} {N L' M' : Line X}

theorem shiftFactor_mem (h : (L-M).Ready 0) (he : M.pull (translate t) = M) :
    L.shiftFactor M t ∈ (L - L.pull (translate t)).sects := by
  have k := Line.mul_mem h.canon_mem ((M-L).comap_mem (translate t) h.symm.canon_mem)
  rw [pull_sub,he,sub_add_sub_cancel] at k
  exact k

theorem shift_mem (h : (L-M).Ready 0) (he : M.pull (translate t) = M)
    {s : X.Fn} (hs : s ∈ L.sects) :
    L.shift M t s ∈ L.sects :=
  mul_mem_sub (h.shiftFactor_mem he) (L.comap_mem _ hs)

variable [X.ProperConnected]

theorem shiftFactor_add (h : (L-M).Ready 0) (h' : (L'-M').Ready 0) (t : pt A ⟶ X) :
    (L+L').shiftFactor (M+M') t = L.shiftFactor M t * L'.shiftFactor M' t := by
  rw [shiftFactor, shiftFactor, shiftFactor, add_sub_add_comm, h.canon_add h',
      add_sub_add_comm, h.symm.canon_add h'.symm, map_mul, mul_mul_mul_comm]

theorem shift_mul (h : (L-M).Ready 0) (h' : (L'-M').Ready 0) (t : pt A ⟶ X)
    (s s' : X.Fn) :
    (L+L').shift (M+M') t (s*s') = L.shift M t s * L'.shift M' t s' := by
  rw [shift_def, shift_def, shift_def, h.shiftFactor_add h', map_mul, mul_mul_mul_comm]

theorem shiftFactor_trans (h : (L-M).Ready 0) (k : (M-N).Ready 0)
    (t : pt A ⟶ X) :
    L.shiftFactor N t = L.shiftFactor M t * M.shiftFactor N t := by
  rw [shiftFactor, shiftFactor, shiftFactor, k.canon_trans h, h.symm.canon_trans k.symm,
      mul_comm ((N-M).canon 0), map_mul, mul_mul_mul_comm]

/-- Changing the lower line doesn't affect the operator if the
canonical iso between lower lines is invariant. -/
theorem shift_eq (h : (L-M).Ready 0) (k : (N-M).Ready 0)
    (hi : (translate t).comap ((N-M).canon 0) = (N-M).canon 0) :
    L.shift M t = L.shift N t := by
  apply LinearMap.ext
  intro s
  have hm : M.shiftFactor N t = 1 := by rw [shiftFactor, hi, canon_mul_symm]
  rw [shift_def, shift_def, h.shiftFactor_trans k.symm, hm, mul_one]

theorem cpull_shift {f : X ⟶ Y} {P Q : Line Y}
    (h : (L-M).Ready 0) (k : (P-Q).Ready 0)
    (hf : f.Additive)
    (hm : (M - Q.pull f).Ready 0)
    (hi : (translate t).comap ((M - Q.pull f).canon 0) = (M - Q.pull f).canon 0)
    (s : Y.Fn) :
    P.cpull f L 0 (P.shift Q (t ≫ f) s) = L.shift M t (P.cpull f L 0 s) := by
  have hb := k.pull f hf.zero_comp
  rw [pull_sub] at hb
  have hl := (hb.symm.trans hm).trans h
  have swap :
      (M - L).canon 0 * (L - P.pull f).canon 0 =
        (M - Q.pull f).canon 0 * (Q.pull f - P.pull f).canon 0 := by
    rw [← hl.canon_trans h.symm, hb.symm.canon_trans hm]
  rw [cpull_def, cpull_def, shift_def', shift_def',
      map_mul, k.comap_canon f hf.zero_comp, pull_sub,
      ← mul_assoc, ← hb.canon_trans hl, hm.canon_trans h, mul_assoc]
  rw [← mul_assoc ((M - L).canon _), swap,
      mul_assoc ((M - Q.pull f).canon _) _ (f.comap s),
      map_mul (translate t).comap, hi,
      ← comp_comap, ← hf.translate_comp, comp_comap, map_mul f.comap,
      k.symm.comap_canon f hf.zero_comp, pull_sub]

theorem extend_shiftFactor (h : (L-M).Ready 0) (t : pt A ⟶ X) (φ : A →+* B) :
    X.extend φ (L.shiftFactor M t) = (L.base φ).shiftFactor (M.base φ) (t.base φ) := by
  rw [shiftFactor, map_mul, extend_comap, base_translate,
      h.extend_canon, h.symm.extend_canon, base_sub, base_sub]
  rfl

theorem extend_shift (h : (L-M).Ready 0) (t : pt A ⟶ X) (φ : A →+* B) (s : X.Fn) :
    X.extend φ (L.shift M t s) =
      (L.base φ).shift (M.base φ) (t.base φ) (X.extend φ s) := by
  rw [shift_def, map_mul, h.extend_shiftFactor, extend_comap, base_translate]
  rfl

end Ready

variable {t}

theorem translate_nsmul {n : ℕ} (ht : n • t = 0) :
    translate t ≫ (n • 𝟙 X) = n • 𝟙 X := by
  rw [(Hom.Additive.id.nsmul n).translate_comp, Hom.comp_nsmul,
      Category.comp_id, ht, translate_zero, Category.comp_id]

theorem pull_nsmul_translate {n : ℕ} (ht : n • t = 0) :
    (L.pull (n • 𝟙 X)).pull (translate t) = L.pull (n • 𝟙 X) := by
  rw [← pull_comp, translate_nsmul ht]

variable {L M}

theorem Ready.canon_invariant_nsmul [X.ProperConnected] {n : ℕ}
    (h : L.Ready 0) (ht : n • t = 0) :
    (translate t).comap ((L.pull (n • 𝟙 X)).canon 0) = (L.pull (n • 𝟙 X)).canon 0 := by
  rw [← h.comap_canon (n • 𝟙 X) (by simp), ← comp_comap, translate_nsmul ht]

theorem shift_cpull_nsmul [X.ProperConnected] {n : ℕ}
    (ht : n • t = 0) (s : X.Fn) :
    L.shift (M.pull (n • 𝟙 X)) t (M.cpull (n • 𝟙 X) L 0 s) =
      M.cpull (n • 𝟙 X) L 0 s := by
  rw [cpull_def, shift_canon_mul, ← comp_comap, translate_nsmul ht]

theorem Ready.cpull_shift_nsmul [X.ProperConnected] {n : ℕ}
    {f : X ⟶ Y} {P Q : Line Y}
    (h : (L - M.pull (n • 𝟙 X)).Ready 0) (k : (P - Q.pull (n • 𝟙 Y)).Ready 0)
    (hf : f.Additive) (hm : (M - Q.pull f).Ready 0)
    (ht : n • t = 0) (s : Y.Fn) :
    P.cpull f L 0 (P.shift (Q.pull (n • 𝟙 Y)) (t ≫ f) s) =
      L.shift (M.pull (n • 𝟙 X)) t (P.cpull f L 0 s) := by
  have e : M.pull (n • 𝟙 X) - (Q.pull (n • 𝟙 Y)).pull f =
      (M - Q.pull f).pull (n • 𝟙 X) := by
    rw [pull_sub, ← pull_comp, ← pull_comp, Hom.comp_nsmul, hf.nsmul_comp,
        Category.comp_id, Category.id_comp]
  apply h.cpull_shift k hf
  · rw [e]; exact hm.pull _ (by simp)
  · rw [e]; exact hm.canon_invariant_nsmul ht

end OAI.NumberTheory.BSD.RADCOM.AG.Line
