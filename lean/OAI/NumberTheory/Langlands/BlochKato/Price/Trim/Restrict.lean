module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Trim.Step

/-! # Subintervals from two steps -/

set_option autoImplicit false
open Filter Topology NNReal

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Trim

open scoped Ac

@[expose] public section

variable {C : Ac} [Tensor C]

section
variable {i j : ℝ} {r s t : Rank C}

/-- A pair of steps: keep suffix length p, then prefix of that, fraction q. -/
def Duet (i j : ℝ) (r s t : Rank C) : Prop :=
  Step (1 - i) r s ∧ Step ((j - i) / (1 - i)) s.op t.op

lemma Duet.criterion (h : Duet i j r s t) {e : Quote C} (hc : Cheap r.dim e) :
    CoversCut r i j e ↔ ∀ {X Y} (f : Mor X Y), t.val f ≤ e.val f := by
  let q := (j - i) / (1 - i)
  have a := separates r (1 - i) q e
  rw [sub_sub_cancel, show q * _ = _ from div_mul_cancel₀ (j - i) h.1.pos.ne',
    add_sub_cancel] at a
  rw [a, h.1.criterion (Cheap.mix r hc h.2.pos.le h.2.le_one)]
  have he : Cheap s.dim e := h.1.dim.symm ▸ hc
  refine Iff.trans ?_ ((h.2.criterion he.op).trans
    ⟨fun b _ _ f => b f.op, fun b _ _ f => b f.unop⟩)
  constructor
  · intro k X Y f
    have l : s.val f.unop ≤ e.val f.unop ^ q * (r.dim X.unop) ^ (1 - q) := k _
    rw [mul_comm, ← h.1.dim] at l
    exact l
  · intro k X Y f
    change s.val f ≤ e.val f ^ q * (r.dim Y) ^ (1 - q)
    rw [mul_comm, ← h.1.dim]
    exact k f.op

lemma Duet.isTrim (h : Duet i j r s t) : IsTrim r i j t := by
  have hd : t.dim = r.dim := (show t.dim = s.dim from h.2.dim).trans h.1.dim
  have soft : Soft r.dim t.quoted := by rw [← hd]; exact soft_rank t
  exact ⟨hd, ⟨soft, (h.criterion (.soft soft)).mpr (fun _ => le_rfl)⟩,
    fun k => (h.criterion (.soft k.toSoft)).mp k.cover⟩

lemma IsTrim.unique (h : IsTrim r i j s) (h' : IsTrim r i j t) : s = t := by
  ext X Y f
  exact le_antisymm (h.least h'.candidate f) (h'.least h.candidate f)

lemma IsTrim.eq_trim (h : IsTrim r i j t) : t = r.trim i j := by
  have ex : ∃ s, IsTrim r i j s := ⟨_, h⟩
  rw [Rank.trim, dite_eq_left ex]
  exact h.unique ex.choose_spec

lemma Duet.scalar (h : Duet i j r s t) (a : Mor (tUnit C) (tUnit C)) :
    t.val a = r.val a ^ (j - i)⁻¹ := by
  have l := mul_pos h.2.pos h.1.pos
  rw [div_mul_cancel₀ _ h.1.pos.ne'] at l
  have k : s.val a = t.val a ^ ((j - i) / (1 - i)) := h.2.scalar a.op
  rw [h.1.scalar, k, ← rpow_mul _ ((j - i) / _), div_mul_cancel₀ _ h.1.pos.ne',
    ← rpow_mul, mul_inv_cancel₀ l.ne', rpow_one]
end

variable (r : Rank C)

lemma whole : r.trim 0 1 = r := by
  symm
  apply IsTrim.eq_trim
  refine ⟨rfl, ⟨soft_rank r, fun f => ?_⟩, fun k _ _ f => ?_⟩
  · simp [Rank.quoted]
  · simpa using k.cover f

lemma Step.eq_trim {i : ℝ} {s : Rank C} (h : Step (1 - i) r s) : s = r.trim i 1 := by
  have iff (e : Quote C) : CoversCut r i 1 e ↔ Covers r (1 - i) e := by
    simp [CoversCut, Covers]
  exact IsTrim.eq_trim ⟨h.dim, ⟨by rw [← h.dim]; exact soft_rank s, (iff _).mpr h.covers⟩,
    fun k => (h.criterion (.soft k.toSoft)).mp ((iff _).mp k.cover)⟩

theorem Cut.duet {i j : ℝ} (cut : Cut i j) : Duet i j r (r.trim i 1) (r.trim i j) := by
  obtain ⟨l, m, u⟩ := cut
  have p : 0 < 1 - i := by linarith
  have q : 0 < j - i := by linarith
  obtain ⟨s, h⟩ := exists_step r p (by linarith)
  obtain ⟨t, k⟩ := exists_step s.op (div_pos q p) ((div_le_one p).mpr (by linarith))
  have D : Duet i j r s t.op := ⟨h, k⟩
  rwa [← h.eq_trim r, ← D.isTrim.eq_trim]

open Entropy.Moment

theorem rightStep {p : ℝ} (hp : 1 ≤ p) : Step p⁻¹ r (R r p) := by
  simpa [R] using ((right_cut hp).duet r).1

theorem roots {X Y : C} (f : Mor X Y) {p : ℝ} (hp : 1 ≤ p) :
    RowRoots r p f := by
  have h := (rightStep r hp).roots f
  rw [inv_inv] at h
  exact h

/-- Quote lifted through the discounts of the cut. -/
def marked (a b : ℝ) (e : Quote C) : Quote C :=
  ⟨fun {X Y} f => r.dim X ^ a * e.val f ^ (b - a) * r.dim Y ^ (1 - b)⟩

lemma Cheap.mark {e : Quote C} (h : Cheap r.dim e) {a b : ℝ} (k : Cut a b) :
    Cheap r.dim (marked r a b e) := by
  obtain ⟨l, m, u⟩ := k
  have p : 0 < 1 - a := by linarith
  have s : Cheap r.dim ⟨fun {X _} _ => r.dim X⟩ := (cheap_target r.op).op
  convert s.geo (h.mix r (div_nonneg (sub_nonneg.mpr m.le) p.le)
    ((div_le_one p).mpr (by linarith))) l (by linarith) using 1
  unfold marked Mix
  congr 1
  funext X Y f
  rw [mul_rpow, ← rpow_mul, ← rpow_mul, sub_mul, one_mul,
    div_mul_cancel₀ _ p.ne', sub_sub_sub_cancel_right, mul_assoc]

lemma mark_criterion {i j a b : ℝ} (cut : Cut i j) (cut' : Cut a b)
    {e : Quote C} (h : Cheap r.dim e) :
    CoversCut r (i + (j - i) * a) (i + (j - i) * b) e ↔ CoversCut (r.trim i j) a b e := by
  unfold CoversCut
  have d := cut.duet r
  rw [d.isTrim.dim]
  refine Iff.trans ?_ (d.criterion (h.mark r cut'))
  obtain ⟨l, m, u⟩ := cut
  obtain ⟨l', m', u'⟩ := cut'
  unfold CoversCut marked
  congr! 4 with X Y f
  have p := sub_nonneg.mpr m.le
  rw [mul_rpow, mul_rpow, ← rpow_mul, ← rpow_mul, ← rpow_mul, ← mul_assoc, ← mul_assoc,
    ← rpow_add_of_nonneg _ l (mul_nonneg l' p),
    mul_assoc (_ * _) _ (_ ^ (1 - j)),
    ← rpow_add_of_nonneg _ (mul_nonneg (sub_nonneg.mpr u') p) (sub_nonneg.mpr u)]
  ring_nf

theorem nest {i j a b : ℝ} (cut : Cut i j) (cut' : Cut a b) :
    (r.trim i j).trim a b = r.trim (i + (j - i) * a) (i + (j - i) * b) := by
  have d := (cut.duet r).isTrim
  have k := (cut'.duet (r.trim i j)).isTrim
  have soft := k.candidate.toSoft
  rw [d.dim] at soft
  exact IsTrim.eq_trim ⟨k.dim.trans d.dim,
    ⟨soft, (mark_criterion r cut cut' (.soft soft)).mpr k.candidate.cover⟩,
    fun c => k.least ⟨by rw [d.dim]; exact c.toSoft,
      (mark_criterion r cut cut' (.soft c.toSoft)).mp c.cover⟩⟩

end

end Trim

end OAI.NumberTheory.Langlands.BlochKato.Price
