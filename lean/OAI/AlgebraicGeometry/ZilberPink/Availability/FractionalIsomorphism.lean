module

import OAI.AlgebraicGeometry.ZilberPink.Availability.BlockShear
public import OAI.AlgebraicGeometry.ZilberPink.Availability.Fraction

/-! Composition, fractional isomorphisms. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups
open Nonstandard Grid

variable [M : World] [Arith M] [BandRules M]

variable {i j l : Type}
open ValuedLattice Matrix

variable {ρ : ★ℝ} {b : ValuedLattice ρ} {J K : Band}
variable [FrameIx i] [FrameIx j] [FrameIx l]
variable [Fintype i] [Fintype j] [Fintype l]

variable {f : Matrix j i (★ℚ_[2])} {g : Matrix l j (★ℚ_[2])}

lemma qpush_mul (h : MaxEntry Limited g) (k : MaxEntry Limited f)
    (x : b.Obj (J.line i)) :
    qpush (g*f) x = qpush g (qpush f x) := by
  rw [((numerator_spec h).mul (numerator_spec k)).push,Band.pMap_mul,push_comp]; rfl

lemma qpull_mul (h : MaxEntry Limited g) (k : MaxEntry Limited f)
    (x : b.Obj (J.line l)) :
    qpull (g*f) x = qpull f (qpull g x) := by
  rw [((numerator_spec h).mul (numerator_spec k)).pull,Band.pMap_mul,pull_comp]; rfl

variable [DecidableEq i] [DecidableEq j]

lemma qpush_one (x : b.Obj (J.line i)) : qpush (1 : Matrix i i _) x = x := by
  rw [← Matrix.map_one dyMap (map_zero _) (map_one _),(numer_dy _).push,
    Band.pMap_one,push_id]

lemma qpull_one (x : b.Obj (J.line i)) : qpull (1 : Matrix i i _) x = x := by
  rw [← Matrix.map_one dyMap (map_zero _) (map_one _),(numer_dy _).pull,
    Band.pMap_one,pull_id]

/-- Transport a band object back through a bounded dyadic change of marking. -/
def untwist (G : GL i (★ℚ_[2])) (x : b.Obj (J.line i)) :=
  qpull G.val x

variable {G : GL i (★ℚ_[2])}

lemma untwist_dy (g : GL i (★ℤ_[2])) (x : b.Obj (J.line i)) :
    untwist (dyGL g) x = pull (J.pMap g.val) x :=
  (numer_dy _).pull _

lemma untwist_one (x : b.Obj (J.line i)) : untwist 1 x = x := qpull_one _

lemma untwist_mul {H : GL i (★ℚ_[2])} (h : Both Limited G) (k : Both Limited H)
    (x : b.Obj (J.line i)) : untwist (G*H) x = untwist H (untwist G x) :=
  qpull_mul h.val k.val _

lemma untwist_push (h : Both Limited G) (x : b.Obj (J.line i)) :
    untwist G x = qpush G⁻¹.val x := by
  apply eq_of_forall_le_iff
  intro y
  rw [untwist, ← qgc]
  exact ⟨fun e => by
    have := (qgc G⁻¹.val).monotone_l e
    rwa [← qpush_mul h.back h.val,Units.inv_mul,qpush_one] at this,
    fun e => by
    have := (qgc G.val).monotone_l e
    rwa [← qpush_mul h.val h.back,Units.mul_inv,qpush_one] at this⟩

lemma twist_kernel (b : ValuedLattice ρ) (h : Both Limited G) :
    (J.pMap (numerator G.val)).kernel.mass ρ = 0 := by
  rw [← pull_bot_iff (b:=b)]
  change untwist G ⊥ = _
  rw [untwist_push h,(qgc _).l_bot]

lemma restrict_untwist (h : Both Limited G) (e : K ≤ J) (x : b.Obj (J.line i)) :
    restrict K (untwist G x) = untwist G (restrict K x) := by
  rw [untwist_push h,untwist_push h]
  exact (Band.twines_pMap _).restrict_push_iso (twist_kernel b h.inv) e x

lemma untwist_rise (G : GL i (★ℚ_[2])) (x : b.Obj (K.line i)) :
    untwist G (pull (Band.rise _ J K) x) = pull (Band.rise _ J K) (untwist G x) := by
  unfold untwist qpull
  rw [← pull_comp,← pull_comp,(Band.twines_pMap _).1]

lemma untwist_size (h : Both Limited G) (x : b.Obj (J.line i)) :
    size (untwist G x) = size x := by
  rw [untwist_push h]
  exact size_push_iso (twist_kernel b h.inv) _

lemma untwist_sup (h : Both Limited G) (x y : b.Obj (J.line i)) :
    untwist G (x ⊔ y) = untwist G x ⊔ untwist G y := by
  simp only [untwist_push h]
  exact (qgc _).l_sup

lemma untwist_square_pull {H : GL j (★ℚ_[2])} {f' : Matrix j i (★ℚ_[2])}
    (h : Both Limited G) (k : Both Limited H) (m : MaxEntry Limited f) (n : MaxEntry Limited f')
    (e : f * G.val = H.val * f') (y : b.Obj (J.line j)) :
    untwist G (qpull f y) = qpull f' (untwist H y) := by
  rw [untwist,← qpull_mul m h.val,e,qpull_mul k.val n]; rfl

lemma untwist_square_push {H : GL j (★ℚ_[2])} {f' : Matrix j i (★ℚ_[2])}
    (h : Both Limited G) (k : Both Limited H) (m : MaxEntry Limited f) (n : MaxEntry Limited f')
    (e : f * G.val = H.val * f') (x : b.Obj (J.line i)) :
    untwist H (qpush f x) = qpush f' (untwist G x) := by
  rw [untwist_push k,untwist_push h,← qpush_mul k.back m,← qpush_mul n h.back,
    ← msq_inv e]

lemma untwist_pair {H : GL j (★ℚ_[2])}
    (h : Both Limited G) (k : Both Limited H)
    (x : b.Obj (J.line i)) (y : b.Obj (J.line j)) :
    untwist (i := i ⊕ j) (by exact glSum (G,H)) (pair x y) = pair (untwist G x) (untwist H y) := by
  rw [pair_eq_sup, pair_eq_sup,untwist_sup (h.sum k),
    ← Band.pMap_matInl, ← Band.pMap_matInr]
  simp only [← (numer_dy _).push,map_matInl,map_matInr]
  rw [untwist_square_push h (h.sum k) max_inl max_inl (msq_matInl G.val H.val),
    untwist_square_push k (h.sum k) max_inr max_inr (msq_matInr G.val H.val)]

end OAI.AlgebraicGeometry.ZilberPink.Availability
