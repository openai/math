module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hum.Hush
public import OAI.NumberTheory.Langlands.Rack.Panel
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hum.HumLaw
import OAI.NumberTheory.Langlands.Rack.SignedOps

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hum
open Rack Ranked
universe u v
variable {C : Ac.{u}} [Tensor C] [Rows C] {S : LMS C} {A : Row C} {Ω : Type v}
  {J : JensenTest Ω} {g : Gens S Ω} {x : Ω → S A} {e : ℝ}

lemma transfer_mono {x y : Ω → S A} (T : Transfer J (S A))
    (bx : HasBound x) (by' : HasBound y) (h : ∀ i, x i ≤ y i) : T x ≤ T y := by
  have b := T.gap_le bx by'
  simp_rw [gap_eq_zero.mpr (h _), Mean.const] at b
  exact gap_eq_zero.mp (le_antisymm b (gap_nonneg ..))
/-- Approximate movement suffices. -/
lemma hush_of_move {P : Panel J S} (hp : g ≤ P.m) (bx : HasBound x)
    (he : dist (x J.center) (P.T.map A x) ≤ e) : Hush J g x e := by
  intro B h l z hl hz
  have L := hl.performs hp
  have Z := hz.performs hp
  have e1 := ((edge h L.pos Z.pos _ _).trans (gap_dist ..)).trans he
  apply (sub_le_iff_le_add'.mp e1).trans
  apply add_le_add_left
  unfold hum
  rw [Mean.const_mul]
  gcongr
  · exact div_nonneg h.sum.dim_pos.le A.dim_pos.le
  · rw [← (P.T.map h.sum).rank (Z.bounded.btSup (bx.lmsSum h L.bounded)),
      ← P.T.sum h bx L.bounded]
    apply rk_mono
    have bs := bx.lmsSum h L.bounded
    have b := Z.bounded.btSup bs
    exact sup_le (transfer_mono _ Z.bounded b fun _ => le_sup_left)
      (transfer_mono _ bs b fun _ => le_sup_right)


/-- Discard a marked spectator. -/
lemma hush_unpad [NatTransferWorks.{u,v}] (hg : Joint J S g)
    {R} {p : Ω → S R} (hp : Mark J S g p)
    (h : Hush J g (fun i => S.mul (p i) (x i)) e) : Hush J g x e := by
  intro B k l z hl hz
  have sp := hp.signed .pos
  have a := h ((Row.Same.refl R).mul k) (sp.mul hl)
    ((sp.mul hz).act (.mulSum ..))
  simp_rw [pad, Mean.add, Mean.const_mul, hp.rank hg] at a
  linarith
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hum
