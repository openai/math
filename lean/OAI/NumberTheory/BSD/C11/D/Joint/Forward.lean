module

public import OAI.NumberTheory.BSD.C11.D.Joint.Spec
public import OAI.NumberTheory.BSD.C11.D.Joint.Cross
import OAI.NumberTheory.BSD.C11.D.Joint.Lift
import OAI.NumberTheory.BSD.Cat.Form.ChartOps
import OAI.NumberTheory.BSD.C11.D.Random.Pi

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C11.D.Display

open HeckeWeil.AR ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj Paints

variable {C : Stage} [C.Full] {V : C.Obj}
variable {ι S : Type} [Fintype S] {g : Display V ι S}

/-- Estimate the degree of a diagonalized cut by counting lanes.
Only integrality in the forward direction is needed. -/
theorem Diagonal.le_degree
    {J : Type} [Fintype J] {A : (C.copies J V).Cut} {d}
    (h : g.Diagonal d A)
    {D : ColumnChart V} (hs : D.base.SplitsBlocks g.blocks)
    (hρ : ∀ a, D.Integral (g.ρ a)) (ht : ∀ b, D.Integral (g.shift b)) :
    (D.copies J).reg A ∧
      ∑ s, d s * D.base.d (g.blocks.block s) ≤ (D.copies J).d A := by
  classical
  obtain ⟨I,f,hI,hf,hentry,rfl⟩ := h
  simp only [← blocks_mask]
  have hi := (D.integral_copies f).mpr fun j i => by
    obtain ⟨a,b,hab⟩ := hentry j i
    rw [hab]
    exact (Chart.Integral.comp (ht b) (hρ a) :)
  let B := Cut.pi fun j => g.blocks.mask (I j)
  have he : (D.copies J).extd B ≤ (D.copies J).extd (f.map B) := hi.le_map hf B
  have hr := (D.reg_copies_pi _).mpr fun j => hs.reg_mask (I j)
  have hr' := (D.copies J).extd_ne_bot.mp
    (ne_bot_of_le_ne_bot ((D.copies J).extd_ne_bot.mpr hr) he)
  rw [(D.copies J).extd_eq hr, (D.copies J).extd_eq hr', WithBot.coe_le_coe] at he
  refine ⟨hr', le_trans (le_of_eq ?_) he⟩
  rw [D.d_copies_pi (fun j => hs.reg_mask (I j))]
  simp_rw [hs.d_mask]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, ← hI s, Nat.card_eq_fintype_card,
    Fintype.card_subtype, nsmul_eq_mul, Int.cast_natCast]

namespace Host

variable [Fintype ι] {κ : Type} [Fintype κ] {k : Set.Ioc (0:ℝ) 1}
variable {H : MatrixDegree (Paint.mono κ k) V.Cut} {e : (Paint.mono κ k).Euler}
  {r : S → (Paint.mono κ k).Swatch}
variable [AtlasGap] {L : Lines ι S}
variable (h : g.Host H e r) (hL : L.Good)
include h hL

theorem lattice
    {X} (hX : 0 ≤ X) (y : ι → ℤ) {I : Type} [Fintype I]
    {F : I → ShaFiniteness.F V.Cut} (hF : ∀ i, (g.degree L y).Regular (F i))
    {a} (ha : 0 ≤ a) {G} (m : H.Maximizer (ask X F a) G) :
    (g.degree L y).Regular G ∧
      ∑ s, g.laneWeight s * (X ⬝ₘ r s) * (L.q s y) +
        ∑ i, a i * (g.degree L y).spread (F i) ≤
          (g.degree L y).spread G := by
  obtain ⟨D,hD,hρ,ht⟩ := h.acts X hX
  have hs : D.base.SplitsBlocks g.blocks := hD.symm ▸ h.block.splits X
  obtain ⟨K,J,hdiag,-,hb,htop,anti,lim⟩ := (g.atlas hL).exists_seq_score y
    (fun T R => g.Diagonal (fun s => T.1 + L.q s y)
      ((((g.atlas hL).wing y).row T).evalPi R).range) (g.diagonal_often hL y)
  rw [g.degree_eq hL] at hF ⊢
  refine Degree.pass_scores _ _ (fun n => by simp [Wing.score, hb]) htop
    (fun _ => ⟨_, Wing.lipschitz_score _ _ _⟩) anti lim hF ha fun n => ?_
  obtain ⟨hr,hd⟩ := (hdiag n).le_degree hs hρ ht
  refine m.returns_score hX ha hD hr (n := (K n).1) (le_trans (le_of_eq ?_) hd)
    (fun B => by rw [Wing.score, Row.len_test _ _ (hb n)])
  rw [hs.top, hD, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by
    rw [h.block.view_rate hX, Int.cast_add, add_mul, laneWeight]
    congr 1
    exact mul_comm _ _

local notation "P" => Paint.duo κ ι k 1

public theorem flows (hv : g.ValidMatrix L) :
    H.Flows (g.matrix L) (fun X Y =>
      Paint.jointEuler e g.laneWeight r L.rate ((P).pour false X) ((P).pour true Y)) := by
  intro X hX _ _ F hF a ha G m
  have cp := hv.captures
  have hy y := h.lattice hL hX y (fun i => cp.regular.mp (hF i) y) ha m
  have hr := cp.regular.mpr fun y => (hy y).1
  have hlo :
      ∑ s, (g.laneWeight s * (X ⬝ₘ r s)) • L.rate s +
        ∑ i, a i • (g.matrix L).spread (F i) ≤ (g.matrix L).spread G := by
    refine le_of_latticeProbe fun y => ?_
    simp only [Paint.dot_add_right, Paint.dot_sum_right, Paint.dot_smul_right,
      hL.latticeProbe_dot_rate, cp.spread hr, cp.spread (hF _)]
    exact (hy y).2
  refine ⟨hr, fun Y hY => ?_⟩
  dsimp only
  rw [Paint.jointEuler_cross]
  simpa only [Paint.dot_add_right, Paint.dot_sum_right, Paint.dot_smul_right, mul_assoc]
    using (inkD ι).dot_mono_right hY hlo

end Host
end OAI.NumberTheory.BSD.C11.D.Display
