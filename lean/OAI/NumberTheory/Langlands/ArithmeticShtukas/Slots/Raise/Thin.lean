module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Act
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Separate
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.OrderClosed

/-! Tilted patches through thin slots. -/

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
variable {c a : ℝ}
local notation "L" => Active.wl (Wires.Running.active (Cloud.R E))
variable {X Y : B.N} {n : ℕ}
local notation "rk" => Wires.crk (Cloud.W E)
local notation "ρ" => Wires.rank (Cloud.W E)
local notation "ℓ" => Length.sb (len (Cloud.C E))
local notation "tips" => 𝓝[>] (0:ℝ)

variable {r : ℝ}
include k

lemma joint_small (hr : 0 < r) (u : ℝ) (d : ℝ)
    (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ a in tips, ∀ c, 0 < c → c ≤ u → ∀ x, strip r u x →
      ℓ (knot (k.proj c (.point x) a n) d (D.patch n)) ≤ ε*a := by
  have cont : Continuous (fun a => u*a) := continuous_const.mul continuous_id'
  have small : ∀ᶠ a in tips, u*a < ε/2 :=
    (cont.continuousWithinAt).eventually (gt_mem_nhds (by simpa using half_pos he))
  filter_upwards [self_mem_nhdsWithin, k.plain_joint hr u d n (half_pos he), small] with
    a ha h hu c hc hcu x hx
  change 0 < a at ha
  have cost := (k.A c a).ker_h d
  rw [k.fee hc ha, k.rank ha] at cost
  have ca := (mul_le_mul_of_nonneg_right hcu ha.le).trans hu.le
  refine (knot_pre (S.proj (.point x) a n) d (k.A c a).h (D.patch n)).trans ?_
  linarith only [h x hx, cost, mul_le_mul_of_nonneg_right ca ha.le]

lemma leak_cmp {x} (hw : High (.point x) c) (ha : 0 < a) (f : G.Expr n X Y) (g) (d : ℝ) :
    rk d (leak (k.proj c (.point x) a n g)
      (k.act c (.point x) a f) (aim U x f g)) ≤ miss S f a x g d :=
  leak_raise _ _ _ _ (k.rAct hw ha f)

lemma patch_size (ha : 0 < a) (n : ℕ) :
    ρ (S.T a) = ∑ g ∈ D.patch n, ρ (S.patch n g a) := by
  rw [k.rank ha, Finset.sum_congr rfl (fun _ hg => k.rank_patch ha hg),
    Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (patch_card D n).ne']

def sampleMean (f : G.Expr n X Y) (d : ℝ) :=
  D.mean n (fun y => B.W.crk d (f.eval y))

lemma sample_eq (ha : 0 < a) (f : G.Expr n X Y) (d : ℝ) (z : D.Pt) :
    a * sampleMean f d z =
      ∑ g ∈ D.patch n, ρ (S.patch n g a) * rk d (aim U (fun _ => z) f g) := by
  rw [sampleMean, DiskChart.mean, ← mul_div_assoc, ← div_mul_eq_mul_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g hg
  rw [k.rank_patch ha hg, aim_fix, Wires.crk, Wires.crk, (U.bdiag B).mat_rk]

lemma near (hr : 0 < r) (u : ℝ) (f : G.Expr n X Y) (d : ℝ) {ε} (he : 0 < ε) :
    ∀ᶠ a in tips, ∀ c z, r ≤ c → c ≤ D.val z → D.val z ≤ u →
      |rk d (k.act c (.fixed z) a f) - a * sampleMean f d z| ≤ ε*a := by
  let m := max (ρ (F X)) (ρ (F Y))
  have hm : 0 ≤ m := le_max_of_le_left ((E).W.rank_nonneg _)
  have pos : 0 < m+1 := by linarith
  let δ := ε/(m+1)
  have hd : 0 < δ := div_pos he pos
  filter_upwards [self_mem_nhdsWithin, k.joint_small hr u d n hd, miss_sum k.h f d hd]
    with a ha j h c z hr' hz hu
  have hc := hr.trans_le hr'
  specialize j c hc (hz.trans hu) (fun _ => z) (fun _ => ⟨hr'.trans hz, hu⟩)
  rw [k.sample_eq ha f d z]
  refine (compare_rows (k.proj c (.fixed z) a n) _ _ _ _ (k.patch_size ha n)).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_right j hm)
    ((Finset.sum_le_sum (fun _ _ => k.leak_cmp (.fixed hc hz) ha f _ d)).trans
      (h (fun _ => z)))).trans ?_
  have e : δ*(m+1)=ε := div_mul_cancel₀ ε pos.ne'
  rw [← e]
  linarith

lemma zero_level (f : G.Expr 0 X Y) {ε} (he : 0 < ε) :
    ∀ᶠ a in tips, ∀ d, 0 < d → ∀ c, 0 < c → ∀ z, c ≤ D.val z →
      rk d (k.act c (.fixed z) a f - L (S.T a) ((U.bdiag B).mat (f.eval z))) ≤
        (ε*d + B.W.rank X * c * a) * a := by
  filter_upwards [self_mem_nhdsWithin, miss_small k.h f he] with a ha e d hd c hc z hz
  let v := L (S.T a) ((U.bdiag B).mat (f.eval z))
  have u : Raised ((k.A c a).extBy (F X)) ((k.A c a).extBy (F Y)) 0 v v :=
    raised_zero.mpr ((k.A c a).pg.commute_all _)
  refine (((k.rAct (.fixed hc hz) ha f).sub u).crk d).trans ?_
  have h1 := D.one_mem 0
  specialize e (fun _ => z) 1 h1 d hd
  have size : ρ (S.T a) = ρ (S.patch 0 1 a) := by
    rw [k.rank ha, k.rank_patch ha h1, k.patch, Finset.card_singleton, Nat.cast_one, div_one]
  rw [miss, aim_fix, D.rot_one,
    ← leak_once _ _ _ _ (k.h.proj_pure _ ha _ _ h1)
      (k.h.proj_epic _ ha _ _ h1 d) size] at e
  dsimp only [Gauge.extBy]
  rw [k.fee hc ha, (E).R.rank_tensor, rank_F, k.rank ha]
  exact (add_le_add_left e _).trans (by linarith)

end Kit
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise
