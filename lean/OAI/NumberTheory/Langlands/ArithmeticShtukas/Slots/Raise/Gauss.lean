module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Thin
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Grades
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.StageGrid
import Mathlib.Tactic.Linarith

/-!
# Gauss upper bound for raised words

Use thin samples on the short blocks of a ramp, then the stage
estimate, then erase overhead by grade superadditivity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise

open scoped Ac

open Filter Topology
variable [Serre.Available.{0}] [Brew]
variable {I : Type} {U : UFrame I} {B : Cloud}
local notation "E" => U.brew (fun _ => B)
local notation "F" => U.bconst B
variable {D : DiskChart} {G : Pod.Gens B D} {S : Seed U G}

namespace Kit
variable [B.Central] (k : Kit S)
variable {c a b s : ℝ} {w : Wave D I}
variable {X Y : B.N} {n : ℕ}
local notation "rk" => Wires.crk (Cloud.W E)
local notation "ρ" => Wires.rank (Cloud.W E)

omit [Serre.Available] [Brew] in
private lemma sample (D : DiskChart) (hc : 0 < c) (r : ℝ) (hr : 0 < r) :
    ∃ z, c < D.val z ∧ D.val z - c < r := by
  obtain ⟨z,hz,h⟩ := ((D.sample c hc).eventually
    (Ioo_mem_nhdsGT (show c < c+r by linarith))).exists
  exact ⟨z,hz, by linarith⟩

include k

lemma g_nonneg (hc : 0 < c) (f : G.Expr n X Y) (d : ℝ) :
    0 ≤ G.pod.gauss c d f.eval := by
  obtain ⟨z,hz,_⟩ := sample D hc _ one_pos
  exact (B.W.crk_nonneg ..).trans (k.law.upper (f.at_eval.poly) hc d z hz.le)

lemma mean_le (hc : 0 < c) (f : G.Expr n X Y) (d : ℝ) {z} (hz : c ≤ D.val z) :
    sampleMean f d z ≤ G.pod.gauss c d f.eval := by
  rw [sampleMean, DiskChart.mean, div_le_iff₀ (patch_card ..), mul_comm, ← nsmul_eq_mul,
    ← Finset.sum_const]
  exact Finset.sum_le_sum fun _ _ =>
    k.law.upper (f.at_eval.poly) hc d _ (by rw [D.rot_val]; exact hz)

theorem upper (hw : High w c) (ha : 0 < a) (f : G.Expr n X Y) (d : ℝ) :
    rk d (k.act c w a f) ≤ a * G.pod.gauss c d f.eval := by
  rcases le_or_gt d 0 with hd|hd
  · rw [crk_nonpos _ hd]
    exact mul_nonneg ha.le (k.g_nonneg hw.pos f d)
  have hE : 0 < 4 + d/c := by linarith [div_pos hd hw.pos]
  refine (k.adds_act hw f d).cap (fun _ _ => (E).W.crk_nonneg ..)
    (ρ (F X) + ρ (F Y)) hd hE ha ?_
  intro t ht td
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 from one_pos), k.near hw.pos (2*c) f d ht]
    with b hb h N hN x hx
  obtain ⟨r⟩ := ramp_exists (sample D hw.pos) hw.pos ht hd hb.1 hb.2.le hN hx
  let p : Stage k w c t d x b N := ⟨r,hw,hb.1,ht,td⟩
  let g i := k.act (p.v i) (p.pt i) b f
  have bound (i) : rk d (g i) ≤ b * (G.pod.gauss c d f.eval + t) := by
    have e : rk d (g i) - b * sampleMean f d (p.z i) ≤ t*b :=
      (le_abs_self _).trans (h (p.v i) (p.z i) (p.v0 i).le le_rfl (p.v2 i))
    have m := k.mean_le hw.pos f d (p.v0 i).le
    linarith only [e, mul_le_mul_of_nonneg_left m hb.1.le]
  have est := p.grid.estimate (k.act c w x f) g (fun _ hi _ hj =>
    p.comm (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) f)
  rw [max_eq_left hd.le, Finset.card_range, k.rank hb.1, k.rank p.posa,
    mul_comm d x] at est
  refine est.trans (add_le_add_left ?_ _)
  rw [mul_assoc, ← Finset.card_range N, ← nsmul_eq_mul, ← Finset.sum_const]
  simpa only [Finset.card_range] using
    Finset.sum_le_sum (s := Finset.range N) (fun i _ => bound i)

theorem lower (hc : 0 < c) {z : D.Pt} (hz : c ≤ D.val z) (ha : 0 < a)
    (f : G.Expr n X Y) (d : ℝ) :
    a * sampleMean f d z ≤ rk d (k.act c (.fixed z) a f) := by
  apply (k.adds_act (.fixed hc hz) f d).extend ha
  intro t ht
  filter_upwards [k.near hc (D.val z) f d ht] with b h
  linarith only [(abs_le.mp (h c z le_rfl hz le_rfl)).1]

end Kit
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise
