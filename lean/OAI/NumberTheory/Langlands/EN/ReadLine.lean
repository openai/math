module

public import OAI.NumberTheory.Langlands.EN.ReadingDefs
public import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.CAT0Sector

/-!
# Reading lines and tags

The positive ray depends only on the partition of the label into fibers.
The full line may depend also on the chosen complement.
-/

public section

namespace OAI.NumberTheory.Langlands.EN

open Lab

variable {K : LabelKit} {G : Geo K} {A B C D : Lab K}

lemma Piece.exists_factor (p : Piece A B) (f : Map A C)
    (h : ∀ a b, p a = p b → f a = f b) :
    ∃ g : Map B C, ∀ a, g (p a) = f a := by
  obtain ⟨c⟩ := (inferInstance : Nonempty p.rest)
  exact ⟨(f.comp p.coord.symm.toMap).comp ((Map.id B).pair (.const B _ c)),
    fun a => h _ _ (p.apply_symm _)⟩

lemma Piece.exists_relabel (p : Piece A B) (q : Piece A C)
    (h : ∀ a b, p a = p b ↔ q a = q b) :
    ∃ e : Gate B C, ∀ a, e (p a) = q a := by
  obtain ⟨g,hg⟩ := p.exists_factor q.toMap fun a b => (h a b).mp
  obtain ⟨f,hf⟩ := q.exists_factor p.toMap fun a b => (h a b).mpr
  simp only [Piece.toMap_apply] at hg hf
  refine ⟨⟨⟨g,f,?_,?_⟩, g.isMap⟩, hg⟩
  · intro b
    obtain ⟨a,rfl⟩ := p.surjective b
    rw [hg,hf]
  · intro c
    obtain ⟨a,rfl⟩ := q.surjective c
    rw [hf,hg]

/-- Allow unequal complement registers. -/
lemma push_anchor_control' (G : Geo K) (g : Gate (A.prod B) (A.prod C))
    (hg : ∀ x, (g x).1 = x.1) {s t : ℝ} (h : t ≤ s) :
    push g (anchor G A s ⊗ₑ anchor G B t) = anchor G A s ⊗ₑ anchor G C t := by
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  let e := (FiberGate.ofGate g hg).atVal a
  apply push_injective ((Gate.refl A).prod e.symm)
  rw [← push_trans, push_prod, push_refl, push_anchor]
  exact push_anchor_control G _ hg h

section

variable (G : Geo K)

@[simp] lemma readLine_zero (p : Piece A B) : readLine G p 0 = 0 := by
  rw [readLine, anchor_zero, zero_tens_zero, push_zero]

lemma readLine_fst (A B : Lab K) (t : ℝ) :
    readLine G (.fst A B) t = anchor G A t ⊗ₑ 0 :=
  push_refl _

lemma readLine_snd (A B : Lab K) (t : ℝ) :
    readLine G (.snd A B) t = 0 ⊗ₑ anchor G B t :=
  push_swap _ _

lemma readLine_all (A : Lab K) (t : ℝ) :
    readLine G (.all A) t = anchor G A t :=
  push_prodUnit _

lemma readLine_empty (A : Lab K) (t : ℝ) :
    readLine G (.empty A) t = 0 := by
  rw [readLine, Subsingleton.elim (anchor G K.unit t) 0, zero_tens_zero, push_zero]

lemma readLine_pull (p : Piece A B) (e : Gate C A) (t : ℝ) :
    readLine G (p.pull e) t = push e.symm (readLine G p t) :=
  push_trans p.coord.symm e.symm _

lemma readLine_relabel (p : Piece A B) (e : Gate B C) (t : ℝ) :
    readLine G (p.relabel e) t = readLine G p t := by
  change push ((e.symm.prod (.refl _)).trans p.coord.symm) (anchor G _ t ⊗ₑ 0) = _
  rw [push_trans, push_prod, push_anchor, push_refl, readLine]

lemma readLine_prod (p : Piece A B) (q : Piece C D) (t : ℝ) :
    readLine G (p.prod q) t = readLine G p t ⊗ₑ readLine G q t := by
  change push ((Gate.shuffle B D p.rest q.rest).trans (p.coord.symm.prod q.coord.symm))
    (anchor G _ t ⊗ₑ 0) = _
  rw [push_trans, anchor_prod, ← zero_tens_zero, push_shuffle, push_prod]
  rfl

lemma readLine_comp (q : Piece B C) (p : Piece A B) (t : ℝ) :
    readLine G (q.comp p) t = push p.coord.symm (readLine G q t ⊗ₑ 0) := by
  change push (((Gate.assoc ..).symm.trans
    (q.coord.symm.prod (.refl _))).trans p.coord.symm) (anchor G _ t ⊗ₑ 0) = _
  rw [push_trans, push_trans, ← zero_tens_zero, push_assoc_symm, push_prod, push_refl]
  rfl

lemma readLine_compl (p : Piece A B) (t : ℝ) :
    readLine G p.compl t = push p.coord.symm (0 ⊗ₑ anchor G p.rest t) :=
  (push_trans (.swap p.rest B) p.coord.symm (anchor G p.rest t ⊗ₑ 0)).trans
    (congrArg _ (push_swap ..))

lemma readLine_congr (p q : Piece A B) (h : ∀ a, p a = q a)
    {t : ℝ} (ht : 0 ≤ t) :
    readLine G p t = readLine G q t := by
  rw [readLine, readLine, eq_push_iff, Gate.symm_symm, ← push_trans]
  have he : ∀ x, ((p.coord.symm.trans q.coord) x).1 = x.1 :=
    fun x => (h _).symm.trans (p.apply_symm x)
  simpa only [anchor_zero] using push_anchor_control' G _ he ht

lemma readLine_eq (p : Piece A B) (q : Piece A C) (h : ∀ a b, p a = p b ↔ q a = q b)
    {t : ℝ} (ht : 0 ≤ t) :
    readLine G p t = readLine G q t := by
  obtain ⟨e,he⟩ := p.exists_relabel q h
  rw [← readLine_relabel G p e]
  exact readLine_congr G _ _ he ht

lemma push_readLine (e : Gate A C) (p : Piece A B) (q : Piece C D)
    (h : ∀ a b, p a = p b ↔ q (e a) = q (e b)) {t : ℝ} (ht : 0 ≤ t) :
    push e (readLine G p t) = readLine G q t := by
  rw [readLine_eq G p (q.pull e) h ht, readLine_pull, push_push_symm]

lemma dist_readLine (p : Piece A B) (s t : ℝ) :
    dist (readLine G p s) (readLine G p t) = |s-t| * √(rate G B) := by
  rw [readLine, readLine, dist_push, dist_tens_tens_right, dist_anchor]

lemma lon_readLine (p : Piece A B) (t : ℝ) :
    lon (readLine G p t) = t * rate G B := by
  rw [readLine, lon_push, lon_tens, lon_anchor, lon_zero, add_zero]

lemma interp_readLine (p : Piece A B) (s t : ℝ) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    interp (readLine G p s) (readLine G p t) r = readLine G p ((1-r)*s + r*t) := by
  rw [readLine, readLine, readLine, ← push_interp, interp_tens, interp_self, interp_anchor _ _ _ _ hr hr']

lemma dilate_readLine [IsCone G] (p : Piece A B) (t : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    dilate r (readLine G p t) = readLine G p (r*t) := by
  rw [readLine, readLine, ← push_dilate, dilate_tens, dilate_anchor _ _ _ hr, dilate_zero]

lemma rate_piece (p : Piece A B) :
    rate G A = rate G B + rate G p.rest :=
  (rate_gate G p.coord).trans (rate_prod ..)

lemma rate_piece_le (p : Piece A B) : rate G B ≤ rate G A := by
  rw [rate_piece G p]
  exact le_add_of_nonneg_right (rate_nonneg ..)

/-! ### Tags -/

lemma tag_def (p : Piece A B) :
    tag G p = push p.coord.symm (anchor G B 1 ⊗ₑ 0) := rfl

lemma tag_fst (A B : Lab K) :
    tag G (.fst A B) = anchor G A 1 ⊗ₑ 0 := readLine_fst ..

lemma tag_snd (A B : Lab K) :
    tag G (.snd A B) = 0 ⊗ₑ anchor G B 1 := readLine_snd ..

lemma tag_all (A : Lab K) :
    tag G (.all A) = anchor G A 1 := readLine_all ..

lemma tag_empty (A : Lab K) :
    tag G (.empty A) = 0 := readLine_empty ..

lemma tag_pull (p : Piece A B) (e : Gate C A) :
    tag G (p.pull e) = push e.symm (tag G p) := readLine_pull ..

lemma tag_relabel (p : Piece A B) (e : Gate B C) :
    tag G (p.relabel e) = tag G p := readLine_relabel ..

lemma tag_prod (p : Piece A B) (q : Piece C D) :
    tag G (p.prod q) = tag G p ⊗ₑ tag G q := readLine_prod ..

lemma tag_comp (q : Piece B C) (p : Piece A B) :
    tag G (q.comp p) = push p.coord.symm (tag G q ⊗ₑ 0) := readLine_comp ..

lemma tag_compl (p : Piece A B) :
    tag G p.compl = push p.coord.symm (0 ⊗ₑ anchor G p.rest 1) := readLine_compl ..

lemma tag_congr (p q : Piece A B) (h : ∀ a, p a = q a) :
    tag G p = tag G q :=
  readLine_congr G p q h zero_le_one

lemma tag_eq (p : Piece A B) (q : Piece A C) (h : ∀ a b, p a = p b ↔ q a = q b) :
    tag G p = tag G q :=
  readLine_eq G p q h zero_le_one

lemma push_tag (e : Gate A C) (p : Piece A B) (q : Piece C D)
    (h : ∀ a b, p a = p b ↔ q (e a) = q (e b)) :
    push e (tag G p) = tag G q :=
  push_readLine G e p q h zero_le_one

lemma lon_tag (p : Piece A B) : lon (tag G p) = rate G B := by
  rw [tag, lon_readLine, one_mul]

lemma dist_tag_zero (p : Piece A B) : dist (tag G p) 0 = √(rate G B) := by
  simpa only [tag, readLine_zero, sub_zero, abs_one, one_mul] using dist_readLine G p 1 0

lemma dist_tag_zero_sq (p : Piece A B) : dist (tag G p) 0 ^ 2 = rate G B := by
  rw [dist_tag_zero, Real.sq_sqrt (rate_nonneg ..)]

lemma tag_of_rate_zero (p : Piece A B) (h : rate G B = 0) : tag G p = 0 := by
  rw [← dist_eq_zero, dist_tag_zero, h, Real.sqrt_zero]

lemma pairing_tag_compl (p : Piece A B) : pairing (tag G p) (tag G p.compl) = 0 := by
  rw [tag_compl, tag_def, pairing_push, pairing_tens, pairing_zero, zero_pairing, add_zero]

lemma pairing_tag_comp (p : Piece A B) (q : Piece B C) :
    pairing (tag G (q.comp p)) (tag G p) = rate G C := by
  rw [tag_comp, tag_def G p, pairing_push, pairing_tens, pairing_zero, add_zero, ← lon_eq, lon_tag]

lemma dist_tag_comp_sq (p : Piece A B) (q : Piece B C) :
    dist (tag G (q.comp p)) (tag G p) ^ 2 = rate G B - rate G C := by
  rw [dist_sq_eq, dist_tag_zero_sq, dist_tag_zero_sq, pairing_tag_comp]
  ring

variable [IsCone G]

lemma dilate_tag (p : Piece A B) {t : ℝ} (ht : 0 ≤ t) :
    dilate t (tag G p) = readLine G p t := by
  rw [tag, dilate_readLine _ _ _ ht, mul_one]

lemma coneAdd_tag_compl (p : Piece A B) :
    coneAdd (tag G p) (tag G p.compl) = anchor G A 1 := by
  rw [tag_compl, tag_def, ← push_coneAdd, coneAdd_tens, coneAdd_zero,
    coneAdd_zero_left, ← anchor_prod, push_anchor]

lemma coneAdd_tag_comp (p : Piece A B) (q : Piece B C) :
    coneAdd (tag G (q.comp p)) (tag G (q.compl.comp p)) = tag G p := by
  rw [tag_comp, tag_comp, ← push_coneAdd, coneAdd_tens, coneAdd_zero, coneAdd_tag_compl, tag_def]

end

end OAI.NumberTheory.Langlands.EN
