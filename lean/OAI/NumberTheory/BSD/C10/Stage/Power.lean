module

public import OAI.NumberTheory.BSD.C10.Stage.Basic
public import OAI.NumberTheory.BSD.C10.Stage.PPower
public import OAI.NumberTheory.BSD.C10.Stage.Product
import OAI.NumberTheory.BSD.C09.Quaternion.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.XStage
open Function MeasureTheory
open scoped Quaternion Matrix

variable {I J K : Idx} {Ω Λ Γ : Sample}

/-! ## Alignment -/

section

/-- A stage morphism allowing change of samples and probes. -/
structure Aligned (s : XStage I Ω) (t : XStage J Λ) (f : s.p.Emb t.p)
    (M : Matrix I J ℍ) (π : Λ → Ω) : Prop where
  B : t.B.submatrix f.anc id = s.B * M
  X : ∀ x, (t.X x).submatrix f.anc = s.X (π x)
  surj : Surjective π
  law : MeasurePreserving π Λ.law Ω.law

variable {s : XStage I Ω} {t : XStage J Λ} {u : XStage K Γ}
  {f : s.p.Emb t.p} {M : Matrix I J ℍ} {π : Λ → Ω}

lemma Emb.aligned {v : XStage I Ω} (g : s.Emb v) :
    s.Aligned v g.emb 1 id where
  B := by rw [g.B, Matrix.mul_one]
  X := g.X
  surj := surjective_id
  law := .id _

namespace Aligned

lemma trans {g : t.p.Emb u.p} {N : Matrix J K ℍ} {q : Γ → Λ}
    (h : s.Aligned t f M π) (k : t.Aligned u g N q) :
    s.Aligned u (f.trans g) (M * N) (π ∘ q) where
  B := by
    rw [← Matrix.mul_assoc, ← h.B]
    change (u.B.submatrix g.anc id).submatrix f.anc id = _
    rw [k.B]; rfl
  X x := by
    rw [comp_apply, ← h.X, ← k.X]
    rfl
  surj := h.surj.comp k.surj
  law := h.law.comp k.law

lemma varX (h : s.Aligned t f M π) (Z : QHerm J) (x : Λ) :
    (t.varX Z x).submatrix f.anc = s.varX (Z.cong M) (π x) := by
  unfold XStage.varX
  rw [QHerm.cong_cong, ← h.X, ← h.B]
  rfl

lemma legal (h : s.Aligned t f M π) {Z} (hZ : t.Legal Z) :
    s.Legal (Z.cong M) := by
  intro x
  obtain ⟨y, rfl⟩ := h.surj x
  rw [← h.varX]
  exact f.ok_submatrix (hZ y)

lemma shift (h : s.Aligned t f M π) (Z : QHerm J) (hZ : t.Legal Z) :
    (s.shift _ (h.legal hZ)).Aligned (t.shift Z hZ) f M π where
  B := h.B
  X := h.varX Z
  surj := h.surj
  law := h.law

end Aligned

lemma cong_qpushH {A B : Type} [Fintype B] (Z : QHerm B) (a : A → B) :
    Z.cong (qpush a)ᴴ = Z.submatrix a := by
  classical
  rw [qpushH_eq_submatrix]
  exact (QHerm.submatrix_eq_cong_one Z a).symm

namespace Aligned

variable {a : I → J}

lemma varX_sub (h : s.Aligned t f (qpush a)ᴴ π) (Z : QHerm J) (x : Λ) :
    (t.varX Z x).submatrix f.anc = s.varX (Z.submatrix a) (π x) := by
  rw [h.varX, cong_qpushH]

lemma legal_sub (h : s.Aligned t f (qpush a)ᴴ π) {Z} (hZ : t.Legal Z) :
    s.Legal (Z.submatrix a) := by
  rw [← cong_qpushH]
  exact h.legal hZ

lemma B_sub (h : s.Aligned t f (qpush a)ᴴ π) (ha : Injective a) :
    t.B.submatrix f.anc a = s.B := by
  change (t.B.submatrix f.anc id).submatrix id a = _
  rw [h.B, ← mul_qpush, Matrix.mul_assoc, qpushH_mul_qpush ha, Matrix.mul_one]

end Aligned
end

/-! ## Power -/

variable (s : XStage .unit Ω)

/-- The stage for a word of copies of a one-site stage.
Samples are independent over letters. -/
@[implicit_reducible] def pow (I : Idx) : XStage I (Ω.pow I) where
  p := s.p.pow I
  B := repeatCol I s.B
  X x := blockHerm (fun i => s.X (x i))
  cont := by fun_prop
  ok _ := s.p.pow_ok (fun i => s.ok _)

lemma pow_p (I : Idx) : (s.pow I).p = s.p.pow I := rfl

lemma pow_B (I : Idx) : (s.pow I).B = repeatCol I s.B := rfl

lemma pow_X (I : Idx) (x) :
    (s.pow I).X x = blockHerm (fun i => s.X (x i)) := rfl

lemma pow_B_apply (i : I) (u j) :
    (s.pow I).B (i, u) j = if i = j then s.B u () else 0 :=
  repeatCol_apply ..

lemma pow_X_apply (x) (i j : I) (u v) :
    ((s.pow I).X x).m (i, u) (j, v) =
      if i = j then (s.X (x i)).m u v else 0 :=
  blockHerm_apply ..

lemma split_pow (I : Idx) :
    (s.pow I).Split (.pow I Ω) Prod.fst where
  split _ _ _ := rfl
  B := .const (by
    rintro ⟨i, u⟩ j hij
    rw [pow_B_apply, ite_eq_right (show i ≠ j from hij)])
  X := {
    cross := by
      rintro x ⟨i, u⟩ ⟨j, v⟩ hij
      rw [pow_X_apply, ite_eq_right (show i ≠ j from hij)]
    locality := by
      rintro x y ⟨i, u⟩ ⟨j, v⟩ (h : x i = y i)
      rw [pow_X_apply, pow_X_apply, h]
  }

lemma aligned_single (I : Idx) (i : I) :
    s.Aligned (s.pow I) (s.p.single I i) (qpush (unitInj i))ᴴ
      (fun x => x i) where
  B := by
    apply Matrix.ext
    intro u j
    change (s.pow I).B (i, u) j = _
    rw [pow_B_apply]
    obtain rfl|hne := eq_or_ne i j
    · rw [ite_eq_left rfl]
      exact (mul_qpushH_apply (unitInj i).injective s.B u ()).symm
    · rw [ite_eq_right hne, mul_qpushH_apply_of_notMem]
      rintro ⟨v,hv⟩
      exact hne hv
  X x := QHerm.ext (Matrix.ext fun u v =>
    (s.pow_X_apply x i i u v).trans (ite_eq_left rfl))
  surj x := ⟨fun _ => x,rfl⟩
  law := measurePreserving_eval _ i

lemma aligned_inj (I J : Idx) (a : I ↪ J) :
    (s.pow I).Aligned (s.pow J) (s.p.inj I J a) (qpush a)ᴴ
      (fun x i => x (a i)) where
  B := by
    apply Matrix.ext
    rintro ⟨i, u⟩ j
    change (s.pow J).B (a i, u) j = _
    rw [pow_B_apply]
    by_cases h : j ∈ Set.range a
    · obtain ⟨k,rfl⟩ := h
      rw [mul_qpushH_apply a.injective, pow_B_apply]
      simp only [a.injective.eq_iff]
    · rw [mul_qpushH_apply_of_notMem h, ite_eq_right]
      exact fun e => h ⟨i,e⟩
  X x := by
    apply QHerm.ext
    apply Matrix.ext
    rintro ⟨i, u⟩ ⟨j, v⟩
    change ((s.pow J).X x).m (a i, u) (a j, v) = _
    rw [pow_X_apply, pow_X_apply]
    simp only [a.injective.eq_iff]
  surj := a.injective.surjective_comp_right
  law := Ω.measure_res a

namespace Emb

variable {s} {t v : XStage .unit Ω}

def pow (f : s.Emb t) (I : Idx) :
    (s.pow I).Emb (t.pow I) where
  emb := f.emb.pow I
  B := by
    apply Matrix.ext
    rintro ⟨i, u⟩ j
    change (t.pow I).B (i, f.anc u) j = _
    rw [pow_B_apply, pow_B_apply, ← f.B]
    rfl
  X x := by
    apply QHerm.ext
    apply Matrix.ext
    rintro ⟨i, u⟩ ⟨j, w⟩
    change ((t.pow I).X x).m (i, f.anc u) (j, f.anc w) = _
    rw [pow_X_apply, pow_X_apply, ← f.X]
    rfl

@[simp] lemma pow_emb (f : s.Emb t) :
    (f.pow I).emb = f.emb.pow I := rfl

@[simp] lemma pow_anc (f : s.Emb t) :
    (f.pow I).anc = (Embedding.refl I).prodMap f.anc := rfl

@[simp] lemma pow_hom (f : s.Emb t) :
    (f.pow I).hom = f.hom.pow I := rfl

@[simp] lemma refl_pow (s : XStage .unit Ω) :
    (refl s).pow I = refl (s.pow I) := rfl

@[simp] lemma pow_trans (f : s.Emb t) (g : t.Emb v) :
    (f.pow I).trans (g.pow I) = (f.trans g).pow I := rfl

end Emb
end OAI.NumberTheory.BSD.C10.XStage
