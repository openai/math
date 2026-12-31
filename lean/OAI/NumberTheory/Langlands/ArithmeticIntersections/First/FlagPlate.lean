module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Plate.PlateClear
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard.Thread
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard.Flag
import OAI.NumberTheory.Langlands.FirstDetect

/-! # Galois operations on a plate -/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Plate
open Outboard OrdFrame

variable [Fire] {o : OrdFrame} {B : Base} {T : PlaceTower} {C : GField → ℝ}
  {N : Sky o.kit B.R} [B.Regular] [N.Good] {P : Plate N T C}
  {n : ℕ} (m : o.Axes) (v : FinPlace (T.K n))
local notation "K" => T.K n

open scoped Ac

namespace Ready

open ArithmeticGeometry.Langlands

variable [BoxBranchAPI] [N.Grouped]
  (r : P.Ready) {p q : Piece (T.K n)} {σ : (T.K n).G} (h : Turns σ p.f q.f)

include v r h in
lemma flag_wide (W : o.Width) (pw : p.f.mass ≤ W.w) (qw : q.f.mass ≤ W.w) :
    (P.machine.gen.map (arrow W W (flag σ m))).push ((r.board n m).cut p W)
      ≤ (r.board n m).cut q W := by
  apply P.machine.detect_send v _ (r.full.slot_fin p.step) (r.full.slot_fin q.step)
  intro a b hab
  erw [(r.board n m).strip v pw hab,(r.board n m).strip v qw hab]
  exact h.entry _ (diskWorks v P p) (diskWorks v P q) m hab le_rfl

lemma flag_voice (r : P.Ready) (h : Turns σ p.f q.f) (l : o.Axes) :
    (r.board n l).Voice p q (flag σ m) 0 where
  fits e := flag_fits σ m (by simpa using e)
  honed {U V} e := by
    have le : V.w ≤ U.w := by simpa using e
    obtain ⟨W,g⟩ := higher o (max (max p.f.mass q.f.mass) U.w)
    rw [max_le_iff,max_le_iff] at g
    obtain ⟨⟨pw,qw⟩,uw⟩ := g
    have d : rad K m W U 0 ≫ₐ arrow V U (flag σ m) =
        arrow W W (flag σ m) ≫ₐ rad K m W V 0 := by
      rw [rad_zero,rad_zero,arrow_comp _ _ _ _ _ (flag_fits _ _ le),
        arrow_comp _ _ _ _ _ (Fits.id (le.trans uw))]
      rfl
    let y := r.board n m
    change (y.M.gen.map (arrow V U (flag σ m))).push (y.cut p U) ≤ y.cut q V
    rw [← y.rise (.zero uw), ← Mor.seq_push, ← AF.map_seq,d,AF.map_seq,Mor.seq_push,
      ← y.rise (.zero (le.trans uw)) q]
    obtain ⟨v⟩ : Nonempty (FinPlace K) := inferInstance
    exact Mor.push_mono _ (r.flag_wide m v h W pw qw)

end Ready
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Plate

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard

open OrdFrame Mixed _root_.NumberField

lemma Turns.colored {F : GField} (σ : F.G) {L : ℝ} (B : Box L)
    (A : Set F.G) :
    Turns σ (B.colored ((σ⁻¹ * ·) ⁻¹' A)) (B.colored A) := by
  intro t g
  rw [Box.bar_apply,Box.bar_apply]
  simp
  split_ifs with h k k
  · rfl
  · exact (k ⟨h.1, by simpa using (show σ⁻¹ * (σ * g) ∈ A from h.2)⟩).elim
  · refine (h ⟨k.1,?_⟩).elim
    change σ⁻¹ * (σ*g) ∈ A
    simpa using k.2
  · rfl

variable {o : OrdFrame} (F : GField) (m : o.Axes)

/-- Radix operations are scalar matrices with the stated bound. -/
lemma matrix_factor {i : Ix} (h : 0 ≤ i) :
    ∃ A : Mat F m m, Bound A i.degree ∧ matrix A = scaleOp (factor i) := by
  classical
  refine ⟨fun n => (factor i n) • (1 : Matrix (m.ι n) _ (𝓞 F)), ?_, ?_⟩
  · refine ⟨Gauge.ofWidth (widthOf o i h), Filter.Eventually.of_forall fun n j k => ?_⟩
    change house (algebraMap (𝓞 F) F ((factor i n • (1 : Matrix (m.ι n) _ (𝓞 F))) j k))
      ≤ (factor i n : ℝ)
    rw [Matrix.smul_apply,Matrix.one_apply]
    split
    · simp
      exact_mod_cast (house_intCast (K:=F) (factor i n)).le
    · simp [house]
  · funext n
    refine AddMonoidHom.ext fun z => ?_
    rw [matrix_apply,Matrix.smul_mulVec,Matrix.one_mulVec,scaleOp_apply]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard
