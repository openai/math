module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms.Maps
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms.VectorField.Contract
import Mathlib.Tactic.Abel

/-!
# Restriction to a divisor
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
  {f : R →+* A} {g : R →+* B}

lemma surj_grade {i : A →+* B} (h : Allows f g i) (hs : Function.Surjective i)
    {b : Forms g} {n} (hb : b ∈ grade g n) :
    ∃ a ∈ grade f n, map i h a = b := by
  induction b, hb using grade_induction with
  | sym b l hl =>
    obtain ⟨a,rfl⟩ := hs b
    choose j hj using hs
    exact ⟨_, sym_mem f a (l.map j) (by simpa), by simp [map_sym, Function.comp_def, hj]⟩
  | add _ _ _ _ ih jh =>
    obtain ⟨a,ha,rfl⟩ := ih
    obtain ⟨b,hb,rfl⟩ := jh
    exact ⟨_, (grade f _).add_mem ha hb, map_add _ _ _⟩

/-- Predicate: restriction to principal closed subscheme. -/
structure Cut (f : R →+* A) (g : R →+* B) (i : A →+* B) (t : A) : Prop where
  comm : ∀ r, i (f r) = g r
  surj : Function.Surjective i
  zero : i t = 0
  dvd : ∀ a, i a = 0 → t ∣ a

namespace Cut

variable {i : A →+* B} {t : A} (h : Cut f g i t)

lemma allows (h : Cut f g i t) : Allows f g i :=
  .of_comm (RingHom.id R) _ h.comm

/-- Span `t`, `dt`. -/
def span (f : R →+* A) (t : A) : AddSubgroup (Forms f) where
  carrier := {ω | ∃ x y, ω = t • x + D f t * y}
  zero_mem' := ⟨0,0,by simp⟩
  add_mem' := by
    rintro _ _ ⟨x,y,rfl⟩ ⟨x',y',rfl⟩
    exact ⟨x+x', y+y', by rw [smul_add, mul_add]; abel⟩
  neg_mem' := by
    rintro _ ⟨x,y,rfl⟩
    exact ⟨-x,-y,by rw [mul_neg, smul_neg, neg_add]⟩

lemma D_mul_span (a : A) {ω : Forms f} (hω : ω ∈ span f t) :
    D f a * ω ∈ span f t := by
  obtain ⟨x,y,rfl⟩ := hω
  refine ⟨D f a * x, -(D f a * y), ?_⟩
  rw [mul_add, mul_smul_comm, ← mul_assoc, D_skew, neg_mul, mul_neg, mul_assoc]

include h

lemma D_mul_span_of_zero (a : A) (ha : i a = 0) (x : Forms f) :
    D f a * x ∈ span f t := by
  obtain ⟨b,rfl⟩ := h.dvd a ha
  refine ⟨D f b * x, b • x, ?_⟩
  rw [D_mul, add_mul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm]

lemma sym_congr (a a' : A) (ha : i a = i a') (l l' : List A)
    (hl : l.map i = l'.map i) : sym f a l - sym f a' l' ∈ span f t := by
  induction l generalizing l' with
  | nil =>
    cases l' <;> simp at hl
    obtain ⟨b,e⟩ := h.dvd (a - a') (by rw [map_sub,ha,sub_self])
    exact ⟨C f b,0,by rw [sym_nil, sym_nil, ← map_sub, e, map_mul, C_mul, mul_zero, add_zero]⟩
  | cons x l ih =>
    cases l' with
    | nil => simp at hl
    | cons y l' =>
      simp only [List.map_cons, List.cons.injEq] at hl
      rw [← D_sym, ← D_sym]
      have e : i (x-y) = 0 := by rw [map_sub,hl.1,sub_self]
      have H := (span f t).add_mem (D_mul_span x (ih _ hl.2))
        (h.D_mul_span_of_zero _ e (sym f a' l'))
      rwa [mul_sub, map_sub, sub_mul, sub_add_sub_cancel] at H

lemma mem_span (ω : Forms f) (hz : map i h.allows ω = 0) : ω ∈ span f t := by
  let q := QuotientAddGroup.mk' (span f t)
  choose j hj using h.surj
  let s (b : B) (l : List B) := q (sym f (j b) (l.map j))
  have hs (a : A) (l) : s (i a) (l.map i) = q (sym f a l) :=
    QuotientAddGroup.eq_iff_sub_mem.mpr
      (h.sym_congr _ _ (hj _) _ _ (by simp [Function.comp_def, hj]))
  have li (l : List B) : ∃ r : List A, r.map i = l :=
    ⟨l.map j, by simp [Function.comp_def, hj]⟩
  have G : Good g s := by
    constructor
    · intro a b l
      obtain ⟨a,rfl⟩ := h.surj a
      obtain ⟨b,rfl⟩ := h.surj b
      obtain ⟨l,rfl⟩ := li l
      rw [← map_add, hs, hs, hs, (good f).add, map_add]
    · intro a l x y r
      obtain ⟨a,rfl⟩ := h.surj a
      obtain ⟨x,rfl⟩ := h.surj x
      obtain ⟨y,rfl⟩ := h.surj y
      obtain ⟨l,rfl⟩ := li l; obtain ⟨r,rfl⟩ := li r
      simp only [← map_add, ← List.map_cons, ← List.map_append, hs]
      rw [(good f).sum]
    · intro a l x y r
      obtain ⟨a,rfl⟩ := h.surj a
      obtain ⟨x,rfl⟩ := h.surj x
      obtain ⟨y,rfl⟩ := h.surj y
      obtain ⟨l,rfl⟩ := li l; obtain ⟨r,rfl⟩ := li r
      simp only [← map_mul, ← List.map_cons, ← List.map_append, hs]
      rw [(good f).prod, map_add]
    · intro a l x r
      obtain ⟨a,rfl⟩ := h.surj a
      obtain ⟨l,rfl⟩ := li l; obtain ⟨r,rfl⟩ := li r
      rw [← h.comm, ← List.map_cons, ← List.map_append, hs, (good f).const, map_zero]
    · intro a l x r
      obtain ⟨a,rfl⟩ := h.surj a
      obtain ⟨x,rfl⟩ := h.surj x
      obtain ⟨l,rfl⟩ := li l; obtain ⟨r,rfl⟩ := li r
      rw [← List.map_cons, ← List.map_cons, ← List.map_append, hs, (good f).alt, map_zero]
  have e (ω) : q ω = lift g s G (map i h.allows ω) := by
    induction ω using induction with
    | sym => rw [map_sym, lift_sym, hs]
    | add _ _ ih jh => rw [map_add, ih, jh, map_add, map_add]
  apply (QuotientAddGroup.eq_zero_iff ω).mp
  change q ω = _
  rw [e, hz, map_zero]

lemma map_rel (x y : Forms f) : map i h.allows (t • x + D f t * y) = 0 := by
  rw [map_add, map_form_smul, map_mul, map_D, h.zero, zero_smul, map_zero, zero_mul, add_zero]

omit h in
lemma proj_D_mul_zero (ω : Forms f) : proj f 0 (D f t * ω) = 0 := by
  induction ω using induction with
  | sym => simp [D_sym, proj_sym]
  | add _ _ ih jh => rw [mul_add, map_add, ih, jh, add_zero]

omit h in
lemma proj_D_mul_succ (ω : Forms f) (n) :
    proj f (n+1) (D f t * ω) = D f t * proj f n ω := by
  induction ω using induction with
  | sym =>
    simp only [D_sym, proj_sym, List.length_cons, Nat.add_left_inj]
    split <;> simp [D_sym]
  | add _ _ ih jh => rw [mul_add, map_add, ih, jh, map_add, mul_add]

lemma pieces_zero {ω} (hω : ω ∈ grade f 0) (hz : map i h.allows ω = 0) :
    ∃ x ∈ grade f 0, ω = t • x := by
  obtain ⟨x,y,e⟩ := h.mem_span _ hz
  refine ⟨_, proj_mem x, ?_⟩
  rw [← mem_grade.mp hω, e, map_add, proj_smul, proj_D_mul_zero, add_zero]

lemma pieces {ω} {n} (hω : ω ∈ grade f (n+1)) (hz : map i h.allows ω = 0) :
    ∃ x ∈ grade f (n+1), ∃ y ∈ grade f n, ω = t • x + D f t * y := by
  obtain ⟨x,y,e⟩ := h.mem_span _ hz
  refine ⟨_, proj_mem x, _, proj_mem y, ?_⟩
  rw [← mem_grade.mp hω, e, map_add, proj_smul, proj_D_mul_succ]

lemma dlog_mul {ω} {n} (hω : ω ∈ grade f n) (hz : map i h.allows ω = 0) :
    ∃ z ∈ grade f (n+1), map i h.allows z = 0 ∧ D f t * ω = t • z := by
  obtain ⟨x,y,e⟩ := h.mem_span _ hz
  refine ⟨_,proj_mem (D f t * x),?_,?_⟩
  · rw [proj_D_mul_succ, map_mul, map_D, h.zero, map_zero, zero_mul]
  have hm : D f t * ω ∈ grade f (n+1) := by
    simpa [Nat.add_comm] using mul_mem_grade (D_mem f t) hω
  rw [← mem_grade.mp hm, e, mul_add, ← mul_assoc, D_sq, zero_mul, add_zero,
    mul_smul_comm, proj_smul]

lemma residue_unique (V : VectorField f) (hv : V.v t = 1)
    (ω x : Forms f) (e : D f t * ω = t • x) :
    map i h.allows ω = 0 := by
  apply_fun V.contract at e
  rw [V.contract_D_mul, hv, one_smul, map_smul, sub_eq_iff_eq_add] at e
  rw [e]
  exact h.map_rel ..

end Cut
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms
