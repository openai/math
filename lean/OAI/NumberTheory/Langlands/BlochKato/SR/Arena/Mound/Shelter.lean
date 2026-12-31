module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Arena.Mound.NoteLimit
import OAI.NumberTheory.Langlands.BlochKato.SR.Realign
import OAI.NumberTheory.Langlands.BlochKato.SR.Printed

/-!
# Passive Grove and stability
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab _root_.Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

namespace Arena.Mound
variable {A : Arena T} {r : Root A.toVenue} (h : A.Mound r)
include h
variable {b c : T.R}

lemma chart (j : Join a b c) (x y : A.g.X a) (P Q) :
    dist (A.g.ins j x P) (A.g.ins j y Q) ^ 2 = dist x y ^ 2 + dist P Q ^ 2 / A.g.n := by
  have d := ((h.tracks a x y).pow 2).add ((h.good.toRunning.chart_dist b P Q).pow 2)
  rw [mul_pow,Real.sq_sqrt (by unfold speed; positivity),
    show speed n * dist P Q ^ 2 = dist P Q ^ 2 / A.g.n by rw [h.slots,speed]; ring] at d
  exact tendsto_nhds_unique
    ((h.dist_tendsto (h.ins j P (h.sees x)) (h.ins j Q (h.sees y))).pow 2)
    (d.congr fun _ => (T.ins_dist ..).symm)

lemma ins_good (j : Join a b c) (P o) :
    Raises (side (A.g.d a) o) (side (A.g.d c) o) (fun x => A.g.ins j x P) := by
  intro x hx
  obtain ⟨u,hu,m,t⟩ := h.lift o hx
  have g := t.add (h.good.toRunning.side_tiny false o b P)
  rw [add_zero] at g
  refine h.upper o (h.ins j P hu) g ?_
  filter_upwards [m,h.good.toRunning.side_slope false b P] with i mi s
  obtain ⟨p,q⟩ := r.note_ins j i o P mi (s o).mem
  exact ⟨p,q.ge⟩

lemma law : A.g.Law where
  n_pos := by rw [h.slots]; have := T.cast.n_pos; positivity
  chart := h.chart
  ins_o j := h.eq (h.ins j _ (h.seat _)) (h.seat _) (fun _ => r.seat_ins ..)
  ins_good := h.ins_good
  assoc e x P Q :=
    h.eq (h.ins _ _ (h.ins _ _ (h.sees x))) (h.ins _ _ (h.sees x))
      (fun _ => T.ins_assoc _ e ..)
  drop_ins j x P :=
    h.eq (h.drop j (h.ins j P (h.sees x))) (h.sees x) (fun _ => T.ins_cut ..)
  drop_le j x y :=
    le_of_tendsto_of_tendsto'
      (h.dist_tendsto (h.drop j (h.sees x)) (h.drop j (h.sees y)))
      (h.tracks _ x y) (fun _ => T.cut_dist ..)
  drop_good j o x hx := by
    obtain ⟨u,hu,m,t⟩ := h.lift o hx
    refine h.upper o (h.drop j hu) t ?_
    filter_upwards [m,h.good.toRunning.primed] with i mi pi using r.note_cut j i pi o mi
  drop_square e x Q :=
    h.eq (h.drop _ (h.ins _ _ (h.sees x))) (h.ins _ _ (h.drop _ (h.sees x)))
      (fun _ => T.cut_square _ h.good.toRunning e ..)

lemma heat (o) (x : A.g.X a) (hx : x ∈ (side (A.g.d a) o).dom) {t} (ht : 0 ≤ t) :
    A.warm a x t ∈ (side (A.g.d a) o).dom ∧
      side (A.g.d a) o x + ∑ j ∈ Finset.range (A.s.K+1),
        stakeW A.s.C j * A.gain o x (radii j) (radii j+t) ≤ side (A.g.d a) o (A.warm a x t) := by
  obtain ⟨u,hu,m,d⟩ := h.lift o hx
  have g (s) : Tendsto (fun i => t + (A.call o i (u i) (s+t) - A.call o i (u i) s))
      T.U.f (𝓝 (A.gain o x s (s+t))) := by
    rw [Arena.gain, add_sub_cancel_left, add_sub_assoc]
    exact (h.calls _ _ _ hu hu).const_add _
  refine h.upper o (h.warm t hu) (d.add (tendsto_finsetSum _ fun _ _ => (g _).const_mul _)) ?_
  filter_upwards [m] with i mi using r.note_warm i o mi ht

lemma hot : A.heat.Law (mass n m) where
  iso a {t} _ :=
    Isometry.of_dist_eq fun x y =>
      tendsto_nhds_unique
        (h.dist_tendsto (h.warm t (h.sees x)) (h.warm t (h.sees y)))
        ((h.tracks a x y).congr fun _ => (dist_warm ..).symm)
  move a x {t} _ := by
    rw [show mass n m + A.g.mass a = T.size a by
      rw [Grove.mass, h.slots, Screen.size, speed]; ring]
    exact tendsto_nhds_unique
      ((h.dist_tendsto (h.warm t (h.sees x)) (h.sees x)).pow 2)
      (tendsto_const_nhds.congr fun _ => (h.good.toRunning.warm_reg ..).symm)
  raises a o {_} ht x hx := by
    obtain ⟨m,g⟩ := h.heat o x hx ht
    exact ⟨m,(le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (stakeW.pos A.s.cpos _).le (h.gain _ _ _ ht))).trans g⟩
  split {_ _ _} j x t {u} _ :=
    h.unique (h.warm u (h.ins j _ (h.sees x))) (h.ins j _ (h.warm u (h.sees x)))
      (h.good.toRunning.bulb_ins j _ t u)

lemma stable : A.Stable where
  toGood := h.good
  law := h.law
  capped := h.capped
  hot := h.hot
  slots := h.slots
  dist_rep := h.tracks _
  ins j x P := h.ins j P (h.sees x)
  warm x t := h.warm t (h.sees x)
  stakeJ := h.stakes
  lip _ _ _ _ _ := Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact h.sq_J ..)
  heat {a} o x t hx ht := by
    rw [show ((A.G o).d a).h = side (A.g.d a) o by cases o <;> rfl] at hx ⊢
    exact le_sub_iff_add_le'.mpr (h.heat o x hx ht).2

end Arena.Mound
end OAI.NumberTheory.Langlands.BlochKato.SR
