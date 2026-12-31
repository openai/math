module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock.Bench.Issue
import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Anchor

/-!
# Paying for elementary rows

Split a thin stencil into drivers corrected to exact post bounds.
This pays for a pivot at any positive small amount.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock.Bench
open Binomial MPoly

variable {g : Speed} {ι R : Type} [CommRing R] (B : Bench g ι R)

lemma earn_particle {x : R} {c : Box ι} {w : ℝ}
    (hx : B.r.Particle B.D x c)
    (hc : 0 ≤ c) (hw : 0 ≤ w) (hc' : c ≤ pad w) :
    B.shop.Earn (2*(w*g.N + B.D)+1) ⊤ (.buy x fun _ => (c,1,0)) := by
  classical
  obtain ⟨s,rfl,ht,hf⟩ := hx
  have clip z (hz : z ∈ s.support) :=
    post_clip g.N_pos B.frame.tol hc (hf.price z (Finsupp.mem_support_iff.mp hz))
  choose! y hy hy' using clip
  let atom z := s z * B.r.move (-y z)
  apply Shop.earn_drivers (s.support.image atom)
  · apply le_trans (Nat.cast_le (α := ℝ) |>.mpr Finset.card_image_le)
    exact ht.card (hf.bounded g.N_pos hc')
      (add_nonneg (mul_nonneg hw g.N_pos'.le) B.frame.tol)
  · intro _ hm
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hm
    apply B.r.laws.mono (B.r.laws.mul (hf.piece z) (B.r.move_shift _))
    rw [add_right_comm, ← post_add, ← sub_eq_add_neg]
    refine (add_le_add (hy' z hz) le_rfl).trans ?_
    rw [← pad_add, ← add_div,add_right_comm, ← two_mul]
    exact pad_mono B.frame.tol_small
  · intro b W hb hg _
    apply W.sum
    intro z hz
    have eq : s z = atom z * B.r.move (y z) := by
      unfold atom
      rw [mul_assoc,mul_comm (B.r.move _),B.r.move_neg,mul_one]
    rw [eq]
    apply W.mono (W.mul (hg _ (Finset.mem_image_of_mem atom hz))
      (hb (moves_free g B.r ∅ (y z))))
    exact ⟨(zero_add _).trans_le (hy z hz),le_of_eq (add_zero _),le_of_eq (add_zero _)⟩

public theorem elementary {f : Film} {X : Label} {F r w : ℝ} {a : ℚ} {k : ℕ}
    (h : B.Ready f X F) (hw : 0 ≤ w) (hx : env B.read X ≤ pad w)
    (ha : 0 < a) (ha' : a ≤ 1) (hk : B.Match a k)
    (he : B.r.Particle B.D (B.v.write f a) (env B.read ((a:ℝ) • rawCost f)))
    (hr : 2*((a*w)*g.N + B.D)+1 + 1 ≤ r)
    (hd : 1 ≤ a*F) :
    B.shop.Earn r ⊤ (B.row f X F 0) := by
  have h0 : 0 ≤ (a:ℝ) := Rat.cast_nonneg.mpr ha.le
  rw [map_smul] at he
  have buy := B.earn_particle ((hk.twin h.integral).symm.particle
    (he.mono (smul_le_smul_of_nonneg_left (env_mono _ h.raw) h0)))
    (smul_nonneg h0 (env_nonneg _ h.nonneg)) (mul_nonneg h0 hw)
    (by rw [pad_mul]; exact smul_le_smul_of_nonneg_left hx h0)
  apply Shop.Earn.mono _ hr
  apply buy.trans
  refine issue_plain h ha ha' hk ?_
  intro b W _ hp
  apply W.mono hp
  exact ⟨le_rfl,hd,by simp [tag]⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock.Bench
