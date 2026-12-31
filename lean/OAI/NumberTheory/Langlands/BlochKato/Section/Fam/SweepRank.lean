module

public import OAI.NumberTheory.Langlands.BlochKato.Section.SweepAsymptotic
public import OAI.NumberTheory.Langlands.BlochKato.Section.GenericScene
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.AxisAPI
import OAI.NumberTheory.Langlands.BlochKato.Section.FamSym.AxisSymmetry
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ApartMore

/-!
# Applying sweep at generic rank
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open ArithmeticIntersections.Packet Mark

open _root_.Filter _root_.Topology
open scoped RankMetric

namespace Fam

open ArithmeticGeometry.Langlands Combinatorics.Langlands

variable {D : DivSys} {F : Fam D} [Scene F] [F.Sound]

section
variable [BasicAPI]

omit [Scene F] in
theorem tendsto_sweep {x} (hx : x ≤ F.scalar 0) :
    Tendsto (fun p => sweepLen F.ell p x / p^2) atTop (𝓝 (rk (F.gen x))) := by
  have k : Tendsto (fun p : ℝ => fun _ : Bool => p) atTop atTop := by
    refine tendsto_atTop.2 fun w => ?_
    filter_upwards [eventually_ge_atTop (w false), eventually_ge_atTop (w true)] with p a b
    intro i; cases i <;> assumption
  have h := (F.basic.tendsto_gen_width ((F.small_scalar _).mono hx) ⊥).comp k
  rw [F.gen_bot, gap, inf_bot_eq, rk_bot, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with p hp
  simp [vol, max_eq_left hp, sweepLen, sq]

variable (F) in
private def body (x) := F.scalar 0 ⊓ F.rep x

omit [Scene F] in
private theorem body_gen {x} (hx : F.Actual x) : F.gen (F.body x) = x := by
  rw [body, F.gen_inf, F.basic.gen_scalar, hx.eq, top_inf_eq]

omit [BasicAPI] [F.Sound] in
private theorem body_sym (x) (g : Sym) :
    F.body (g • x) = g • F.body x := by
  unfold body
  rw [← F.sym_rep, smul_eq_ren, smul_eq_ren,
    OrderIso.map_inf, (F.ren g).scalar]

theorem rk_inf_ge (hs : F.Swept) {x y : F.Generic} (ha : Apart x y)
    (hx : F.Actual x) (hy : F.Actual y) : rk x * rk y ≤ rk (x ⊓ y) := by
  have he : Apart (F.body x) (F.body y) :=
    ((ha.map _ (body_sym _)).symm.map _ (body_sym _)).symm
  have a : F.body x ≤ F.scalar 0 := inf_le_left
  have b : F.body y ≤ F.scalar 0 := inf_le_left
  obtain ⟨s⟩ := hs
  have j := s.rank_mul_le (r := fun z => rk (F.gen z)) (fun _ => tendsto_sweep)
    a b (inf_le_left.trans a) le_rfl he
  rwa [F.gen_inf, body_gen hx, body_gen hy] at j

end

section

variable [AxisAPI]

private theorem raise_left (hl : F.Localized) {x y : F.Generic} (ha : Apart x y)
    (h : ∀ x : F.Generic, Apart x y → F.Good x → rk (x ⊓ y) = rk x * rk y) :
    rk (x ⊓ y) = rk x * rk y := by
  have c : IsClosed {x | rk (x ⊓ y) = rk x * rk y} := by
    exact isClosed_eq (continuous_rk.comp (continuous_id.inf continuous_const))
      (continuous_rk.mul continuous_const)
  apply c.closure_subset
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨z,hz,hd⟩ := Metric.mem_closure_iff.mp (F.ax.dense_good x) ε hε
  obtain ⟨g,hy,hx⟩ := (hl.generic z).relocate_fix ha.symm
  refine ⟨_,h _ hy (((F.ren g).good_generic _).mpr hz),?_⟩
  rw [← hx,(RankAction.isometry _ g).dist_eq]
  exact hd

theorem bare_of_rk_inf_le [BasicAPI] (hs : F.Swept) (hl : F.Localized)
    (h : ∀ x y : F.Generic, Apart x y → F.Good x → F.Good y → rk (x ⊓ y) ≤ rk x * rk y) :
    BareProduct F.Generic where
  supported := hl.generic
  one := F.basic.rk_top
  rk_inf ha := by
    refine raise_left hl ha (fun x he hx => ?_)
    rw [inf_comm,mul_comm]
    have eq := raise_left hl he.symm fun y hd hy =>
      le_antisymm (h y x hd hy hx) (rk_inf_ge hs hd hy.1 hx.1)
    exact eq

end

end Fam

end OAI.NumberTheory.Langlands.BlochKato.Section
