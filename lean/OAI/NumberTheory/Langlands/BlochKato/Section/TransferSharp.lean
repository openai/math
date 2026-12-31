module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Unfold
public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.ExactStrip
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ApartMore
import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.Valid.SunRay
import OAI.NumberTheory.Langlands.IsSolarOps
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.Valid.ViewBuild

/-!
# Pointwise transfer of sharpness to a dominated gauge
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open ArithmeticIntersections.Packet

variable {D : DivSys} {F : Fam D} [Scene F]

namespace Scope.Unfolds

variable {W : Type} [Lattice W] {R : Scope F.Generic W} [RoomAPI] [SunAPI]

theorem sharp (s : R.Unfolds) (h : R.Valid) {x y} (a : Apart x y) : R.Sharp x y := by
  intro w
  let e (x : F.Generic) := dilate w.val (Score2.ind x)
  have a' : Apart (e x) (e y) := by
    have u := a.symm.map Score2.ind (fun g => (Score2.smul_ind ..).symm)
    have v := u.symm.map Score2.ind (fun g => (Score2.smul_ind ..).symm)
    exact Fam.apart_scale (Fam.apart_scale v.symm w.val).symm w.val
  have ex z : R.sun (e z) = (R.color w z).val.val := by
    unfold e
    rw [Score2.dilate_eq, ← h.send_prism, Score2.toScore_scale, Score2.toScore_ind,
      (h.prism.sends_scale_ind _ w.prop).send_eq, Prism.strip_eq_shift _ (w := w) (sub_zero _),
      shift_zero, h.rect_prism]
  have d := s.dist_eq h a'
  rw [dist_eq_d₂, dist_eq_d₂] at d
  have q := h.solar.map_inf_of_d₂_eq d
  have ee : e x ⊓ e y = e (x ⊓ y) := by
    ext t : 2
    simp only [e, Score2.dilate_eq, Score2.toScore_inf, Score.ge_inf, Score2.toScore_scale,
      Score2.toScore_ind, Score.ge_scale _ w.prop, Score.ge_ind]
    split_ifs <;> simp
  rw [ee, ex, ex, ex] at q
  ext : 2
  exact q

end Scope.Unfolds

namespace Fam

open Combinatorics.Langlands

variable {x y : F.Generic}

private theorem induction_apart (h : F.Localized) (a : Apart x y)
    (P : F.Generic → Prop) (c : IsClosed {x | P x})
    (i : ∀ x, F.Actual x → Apart x y → P x) : P x := by
  apply c.closure_subset
  refine Metric.mem_closure_iff.mpr fun ε he => ?_
  obtain ⟨_,⟨u,rfl⟩,d⟩ := Metric.mem_closure_iff.mp (F.dense_gen x) ε he
  obtain ⟨g,b,e⟩ := (h.generic (F.gen u)).relocate_fix a.symm
  refine ⟨_, i _ (by rw [F.sym_gen]; exact F.actual_gen _) b, ?_⟩
  calc
    dist x (g • F.gen u) = dist (g • x) (g • F.gen u) := by rw [e]
    _ = _ := (RankAction.isometry _ g).dist_eq _ _
    _ < ε := d

private theorem extend_sharp {W : Type} [Lattice W] [Scope.RoomAPI] {R : Scope F.Generic W}
    (v : R.Valid) (h : F.Localized)
    (i : ∀ x y, F.Actual x → F.Actual y → Apart x y → R.Sharp x y)
    (a : Apart x y) : R.Sharp x y := by
  intro w
  let := Ranked.metricSpace (R.Win w)
  have := RankMetric.topologicalLattice (R.Win w)
  have := RankMetric.topologicalLattice F.Generic
  have c : Continuous (R.color w) := (v.tint w).continuous
  refine induction_apart h a (fun x =>
    R.color w (x ⊓ y) = R.color w x ⊓ R.color w y)
    (isClosed_eq (c.comp (continuous_id.inf continuous_const)) (c.inf continuous_const))
    (fun x hx b => induction_apart h b.symm
      (fun y => R.color w (x ⊓ y) = R.color w x ⊓ R.color w y)
      (isClosed_eq (c.comp (continuous_const.inf continuous_id)) (continuous_const.inf c))
      (fun y hy b => i x y hx hy b.symm w))

variable [F.Sound] [OrdinaryAPI] [UnfoldAPI] [Scope.RoomAPI] [Scope.SunAPI]

theorem sharp_total (s : F.SweepFacts) (l : F.Localized)
    {d} (hd : 0 ≤ d) {H} (v : (F.totalScope d F.free H).Valid) (i)
    (dom : ∀ {M N : F.Model}, M ≤ N → M.charges i = N.charges i → H M = H N)
    (a : Apart x y) : (F.totalScope d F.free H).Sharp x y := by
  apply extend_sharp v l _ a
  intro x y hx hy b w
  let R := F.axisScope d F.free i
  let Q := F.totalScope d F.free H
  let t := R.strip 0 (0 + w.val)
  have hxy := hx.inf hy
  have le : t (x ⊓ y) ≤ t x ⊓ t y :=
    le_inf (Model.spec_mono le_rfl le_rfl inf_le_left)
      (Model.spec_mono le_rfl le_rfl inf_le_right)
  have charges : (t (x ⊓ y)).charges i = (t x ⊓ t y).charges i := by
    have hm : 0 < D.deg d i := by
      by_contra! n
      have z : D.deg d i = 0 := le_antisymm n (D.deg_nonneg hd i)
      have u : F.free ≤ twist d F.free := by simpa using twist_mono hd F.free
      have k := F.ord.spec_charges F.actual_top F.free hd i
      rw [z, zero_mul, add_zero, F.ord.spec_top u] at k
      have base (r : ℝ) : H (twist (r • d) F.free) = r := v.height_base _
      have e : (0 : ℝ) = 1 := by
        rw [← base 0, ← base 1, zero_smul, twist_zero, one_smul]
        exact dom u k.symm
      exact zero_ne_one e
    have vr := F.valid_axisScope hd F.free hm
    have seen {z} (hz : F.Actual z) : R.Sees (t z) :=
      vr.sees_strip (by simpa using w.prop.le) hz
    have p {z} (hz : F.Actual z) : R.pt (t z) = (R.color w z).val.val :=
      (vr.fm.pt_strip w 0 hz).trans (shift_zero _)
    have e : R.pt (t (x ⊓ y)) = R.pt (t x ⊓ t y) := by
      rw [vr.fm.pt_inf (seen hx) (seen hy), p hx, p hy, p hxy,
        (UnfoldAPI.axis s hd hm).sharp vr b w]
      rfl
    have k := congrArg rk e
    rw [vr.fm.rk_pt (seen hxy), vr.fm.rk_pt (vr.sees_inf (seen hx) (seen hy))] at k
    exact sub_left_inj.mp ((div_left_inj' hm.ne').mp k)
  have p : Q.pt (t (x ⊓ y)) = Q.pt (t x ⊓ t y) := by
    apply eq_of_le_of_rk_ge (v.pt_mono trivial trivial le)
    rw [v.fm.rk_pt trivial, v.fm.rk_pt trivial]
    exact (dom le charges).ge
  have f {z} (hz : F.Actual z) : Q.pt (t z) = (Q.color w z).val.val :=
    (v.fm.pt_strip w 0 hz).trans (shift_zero _)
  rw [v.fm.pt_inf trivial trivial, f hx, f hy, f hxy] at p
  ext : 2
  exact p

end Fam

end OAI.NumberTheory.Langlands.BlochKato.Section
