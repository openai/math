module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms.Coords

/-!
# Boxes of forms with prescribed coefficient groups
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms

variable {R A : Type} [CommRing R] [CommRing A] {f : R →+* A} {ι : Type} {x : ι → A}

def box (f : R →+* A) (x : ι → A) (n : ℕ) (I : AddSubgroup A) :
    AddSubgroup (Forms f) :=
  AddSubgroup.closure {ω | ∃ a ∈ I, ∃ l : List ι, l.length = n ∧ sym f a (l.map x) = ω}

variable {n : ℕ} {I : AddSubgroup A}

lemma mem_box {a : A} (ha : a ∈ I) (l : List ι) (hl : l.length = n) :
    sym f a (l.map x) ∈ box f x n I :=
  AddSubgroup.subset_closure ⟨_,ha,_,hl,rfl⟩

@[elab_as_elim]
lemma box_induction {P : Forms f → Prop} (ω : Forms f) (hω : ω ∈ box f x n I)
    (gen : ∀ a ∈ I, ∀ l : List ι, l.length = n → P (sym f a (l.map x)))
    (zero : P 0) (add : ∀ a b, P a → P b → P (a+b)) : P ω := by
  suffices P ω ∧ P (-ω) from this.1
  induction hω using AddSubgroup.closure_induction with
  | mem a ha =>
    obtain ⟨b,hb,l,hl,rfl⟩ := ha
    exact ⟨gen _ hb _ hl, by rw [← sym_neg]; apply gen _ (I.neg_mem hb) _ hl⟩
  | zero => exact ⟨zero, by simpa⟩
  | add a b _ _ ih jh =>
    exact ⟨add _ _ ih.1 jh.1, by rw [neg_add]; exact add _ _ ih.2 jh.2⟩
  | neg a _ ih => exact ⟨ih.2, by simpa using ih.1⟩

lemma box_le {G : AddSubgroup (Forms f)}
    (h : ∀ a ∈ I, ∀ l : List ι, l.length = n → sym f a (l.map x) ∈ G) :
    box f x n I ≤ G :=
  fun _ hmem => box_induction _ hmem h G.zero_mem (fun _ _ => G.add_mem)

lemma box_mono {J : AddSubgroup A} (h : I ≤ J) :
    box f x n I ≤ box f x n J :=
  box_le fun _ ha _ hl => mem_box (h ha) _ hl

lemma smul_mem_box {J : AddSubgroup A} {a : A} {ω : Forms f}
    (ha : ∀ b ∈ I, a*b ∈ J) (hω : ω ∈ box f x n I) :
    a • ω ∈ box f x n J := by
  refine box_induction _ hω ?_ ?_ ?_
  · intros; rw [smul_sym]; exact mem_box (ha _ ‹_›) _ ‹_›
  · simp
  · intro _ _ h h'; rw [smul_add]; exact add_mem h h'

lemma mul_mem_box {m : ℕ} {J K : AddSubgroup A} {a b : Forms f}
    (ha : a ∈ box f x n I) (hb : b ∈ box f x m J)
    (h : ∀ i ∈ I, ∀ j ∈ J, i*j ∈ K) :
    a*b ∈ box f x (n+m) K := by
  refine box_induction _ ha ?_ ?_ ?_
  · intro i hi l hl
    refine box_induction _ hb ?_ ?_ ?_
    · intro j hj r hr
      rw [sym_mul_sym, ← List.map_append]
      exact mem_box (h _ hi _ hj) _ (by simp [hl,hr])
    · simp
    · intros; rw [mul_add]; exact add_mem ‹_› ‹_›
  · simp
  · intros; rw [add_mul]; exact add_mem ‹_› ‹_›

lemma grade_of_box {ω : Forms f} (h : ω ∈ box f x n I) : ω ∈ grade f n :=
  (box_le (G := (grade f n).toAddSubgroup)
    fun _ _ _ hl => sym_mem _ _ _ (by simp [hl])) h

variable [LinearOrder ι]

lemma wedge_sort (f : R →+* A) (x : ι → A) (l : List ι) :
    wedge f x l = 0 ∨ ∃ r : Rows ι l.length, ∃ a : ℤ, wedge f x l = a • wedge f x r.val := by
  induction l with
  | nil => exact .inr ⟨⟨[], by simp⟩, 1, (one_smul _ _).symm⟩
  | cons i l ih =>
    rw [wedge_cons]
    rcases ih with e | ⟨r,a,e⟩
    · left; simp [e]
    rw [e, mul_smul_comm, ← wedge_cons]
    rcases wedge_insert f x i r.val r.property.2 with e | ⟨s,b,len,_,hs,e⟩
    · left; simp [e]
    exact .inr ⟨⟨s, by simp [len,r.property.1], hs⟩, a*b, by rw [e, smul_smul]⟩

omit [LinearOrder ι] in
lemma smul_wedge (f : R →+* A) (x : ι → A) (l : List ι) (a : A) :
    a • wedge f x l = sym f a (l.map x) := by rw [wedge, smul_sym, mul_one]

def Coords.coeff (h : Coords f x) (l : Rows ι n) : Forms f →+ A :=
  ((h.basis n).coord l).toAddMonoidHom.comp
    ((proj f n).codRestrict (grade f n) proj_mem)

lemma Coords.coeff_apply (h : Coords f x) (l : Rows ι n) {ω : Forms f}
    (hω : ω ∈ grade f n) :
    h.coeff l ω = (h.basis n).repr ⟨ω,hω⟩ l := by
  change (h.basis n).repr ⟨proj f n ω,_⟩ l = _
  simp only [mem_grade.mp hω]

lemma Coords.coeff_mem (h : Coords f x) {ω : Forms f}
    (hω : ω ∈ box f x n I) (l : Rows ι n) : h.coeff l ω ∈ I := by
  refine box_induction _ hω ?_ ?_ ?_
  · intro a ha r hr
    subst n
    rw [← smul_wedge]
    rcases wedge_sort f x r with e | ⟨s,b,e⟩
    · simp [e]
    rw [e, smul_comm, map_zsmul]
    apply zsmul_mem
    have hmem : a • wedge f x s.val ∈ grade f r.length :=
      (grade f _).smul_mem a (row f x s).prop
    rw [h.coeff_apply _ hmem]
    change (h.basis _).repr (a • row f x s) l ∈ I
    rw [map_smul, ← h.basis_apply, Module.Basis.repr_self]
    classical
    by_cases h : s = l <;> simp [h,ha]
  · simp
  · intro _ _ ih jh; rw [map_add]; exact add_mem ih jh

lemma Coords.box_iff [Finite ι] (h : Coords f x) {ω : Forms f} :
    ω ∈ box f x n I ↔ ω ∈ grade f n ∧ ∀ l : Rows ι n, h.coeff l ω ∈ I := by
  refine ⟨fun hω => ⟨grade_of_box hω, h.coeff_mem hω⟩, ?_⟩
  rintro ⟨hω,H⟩
  let : Fintype (Rows ι n) := @Fintype.ofFinite _ rows_finite
  have e := congrArg (grade f n).subtype ((h.basis n).sum_repr ⟨ω,hω⟩)
  rw [map_sum] at e
  change (grade f n).subtype ⟨ω,hω⟩ ∈ _
  rw [← e]
  apply sum_mem
  intro l _
  rw [h.basis_apply, ← h.coeff_apply _ hω]
  rw [map_smul]
  change _ • wedge f x l.val ∈ _
  rw [smul_wedge]
  exact mem_box (H l) _ l.property.1

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms
