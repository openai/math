module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.K10.Far.Overtone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Special

/-!
# Horizontal bars at a germ

Generic estimates. See `Bar` for the fixed-fixed and cheap-cheap identities.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open _root_.CategoryTheory CategoryTheory MonoidalCategory Limits Filter Topology Set SharedCat H

set_option autoImplicit false
namespace Tape.K10.Far

section
variable {A : Arith} {X : A.C} (ω : Ultrafilter ℝ) (u v : ℝ → Cut X)

def meanRank := ω.toFilter.limUnder (fun n => size (u n))
def meanDir := ω.toFilter.limUnder (fun n => dirDist (u n) (v n))

lemma lim_rank :
    Tendsto (fun n => size (u n)) ω.toFilter (𝓝 (meanRank ω u)) :=
  tendsto_lim _ _ _ _ fun _ => ⟨size_nonneg _,size_mono le_top⟩

lemma lim_dir :
    Tendsto (fun n => dirDist (u n) (v n)) ω.toFilter (𝓝 (meanDir ω u v)) :=
  tendsto_lim _ _ _ _ fun _ => ⟨dirDist_nonneg ..,(dirDist_le_size ..).trans (size_mono le_top)⟩

lemma meanRank_nonneg : 0 ≤ meanRank ω u :=
  ge_of_tendsto' (lim_rank ..) fun _ => size_nonneg _

lemma meanRank_le : meanRank ω u ≤ mass X :=
  le_of_tendsto' (lim_rank ..) fun n => by
    simpa using size_mono (show u n ≤ ⊤ from le_top)
end

namespace Germ

variable (G : Germ) {A : Arith} [Shifts A] {X Y : A.C} [Bundle X]

def bar (b : ℝ) (u : ℝ → Cut X) : G.Stage b X :=
  G.lift (fun i => (i.2.slice A b).sp (u i.1))

lemma dir_bar (b) (u v : ℝ → Cut X) :
    Tendsto (fun i : ℝ × Chair => (i.2.slice A b).fee (u i.1) (v i.1) / i.2.σ) G.ultra.toFilter
      (𝓝 (dirDist (G.bar b u) (G.bar b v))) :=
  G.dir_lift ..

variable [H.Good A]
variable {b : ℝ} {u v : ℝ → Cut X}

lemma bar_top (b : ℝ) : G.bar b (fun _ => (⊤ : Cut X)) = ⊤ := by
  simp only [bar, Depth.sp_top]
  rfl

lemma π_bar {d} (h : d ≤ b) (hu : ∀ n, Visible (u n)) :
    G.π h (G.bar b u) = G.bar d u := by
  rw [bar, π_lift]
  exact congrArg G.lift (funext fun _ => Depth.project_sp _ (hu _))

lemma bar_mono (b : ℝ) (hu : ∀ n, Visible (u n)) (hv : ∀ n, Visible (v n)) (h : u ≤ v) :
    G.bar b u ≤ G.bar b v :=
  G.lift_le (Eventually.of_forall fun _ => Depth.sp_mono _ (hu _) (hv _) (h _))

lemma size_bar (hb : 0 ≤ b) (hu : ∀ n, Visible (u n)) {r : ℝ}
    (h : Tendsto (fun n => size (u n)) G.ω.toFilter (𝓝 r)) :
    size (G.bar b u) = b * r := by
  refine tendsto_nhds_unique (G.len_lift _)
    (((tendsto_map'_iff.mp h).const_mul b).congr' (Eventually.of_forall fun i => ?_))
  dsimp only
  rw [Depth.size_sp _ (hu _), Chair.slice_cost _ _ hb, ← mul_assoc,
    mul_div_cancel_right₀ _ i.2.σ_pos.ne', Function.comp_apply, mul_comm]

lemma dir_bar_le (hb : 0 ≤ b) (hu : ∀ n, Visible (u n)) (hv : ∀ n, Visible (v n))
    {r : ℝ} (h : ∀ n, dirDist (u n) (v n) ≤ r) :
    dirDist (G.bar b u) (G.bar b v) ≤ b * r :=
  le_of_tendsto' (G.dir_bar ..) fun i => by
    rw [div_le_iff₀ i.2.σ_pos, mul_comm b r, mul_assoc, ← Chair.slice_cost _ A hb]
    exact (Depth.fee_le _ (hu _) (hv _)).trans
      (mul_le_mul_of_nonneg_right (h _) (Depth.cost_nonneg _))

section
variable [Bundle Y]

lemma dir_bar_push (b : ℝ) (f : X ⟶ Y) [Mono f] (hs : Saturated (imageSubobject f))
    (hu : ∀ n, Visible (u n)) (hv : ∀ n, Visible (v n)) :
    dirDist (G.bar b (fun n => pushCut f (u n))) (G.bar b (fun n => pushCut f (v n))) =
      dirDist (G.bar b u) (G.bar b v) :=
  tendsto_nhds_unique (G.dir_bar ..) ((G.dir_bar b u v).congr' (Eventually.of_forall fun i => by
    dsimp only
    rw [Depth.fee_push _ _ hs (hu _) (hv _)]))

lemma dir_bar_pull (b : ℝ) (f : Y ⟶ X) [Epi f]
    (hu : ∀ n, Visible (u n)) (hv : ∀ n, Visible (v n)) :
    dirDist (G.bar b (fun n => pullCut f (u n))) (G.bar b (fun n => pullCut f (v n))) =
      dirDist (G.bar b u) (G.bar b v) :=
  tendsto_nhds_unique (G.dir_bar ..) ((G.dir_bar b u v).congr' (Eventually.of_forall fun i => by
    dsimp only
    rw [Depth.fee_pull _ _ (hu _) (hv _)]))

variable {s t : ℝ → Cut Y}

lemma dir_bar_box_left (b : ℝ)
    (hu : ∀ n, Visible (u n)) (hv : ∀ n, Visible (v n)) (hs : ∀ n, Visible (s n)) :
    dirDist (G.bar b (fun n => box (u n) (s n))) (G.bar b (fun n => box (v n) (s n))) =
      dirDist (G.bar b u) (G.bar b v) * (mass Y - meanRank G.ω s) := by
  refine tendsto_nhds_unique (G.dir_bar ..)
    (((G.dir_bar b u v).mul
      (tendsto_const_nhds.sub (tendsto_map'_iff.mp (lim_rank G.ω s)))).congr'
      (Eventually.of_forall fun _ => ?_))
  dsimp only [Function.comp_apply]
  rw [Depth.fee_box_left _ (hu _) (hv _) (hs _), div_mul_eq_mul_div]

lemma dir_bar_box_right (b : ℝ)
    (hu : ∀ n, Visible (u n)) (hs : ∀ n, Visible (s n)) (ht : ∀ n, Visible (t n)) :
    dirDist (G.bar b (fun n => box (u n) (s n))) (G.bar b (fun n => box (u n) (t n))) =
      (mass X - meanRank G.ω u) * dirDist (G.bar b s) (G.bar b t) := by
  refine tendsto_nhds_unique (G.dir_bar ..)
    (((tendsto_const_nhds.sub (tendsto_map'_iff.mp (lim_rank G.ω u))).mul
      (G.dir_bar b s t)).congr' (Eventually.of_forall fun _ => ?_))
  dsimp only [Function.comp_apply]
  rw [Depth.fee_box_right _ (hu _) (hs _) (ht _), mul_div_assoc]

lemma dir_bar_box_left_le (b : ℝ)
    (hu : ∀ n, Visible (u n)) (hv : ∀ n, Visible (v n)) (hs : ∀ n, Visible (s n)) :
    dirDist (G.bar b (fun n => box (u n) (s n))) (G.bar b (fun n => box (v n) (s n))) ≤
      dirDist (G.bar b u) (G.bar b v) * mass Y := by
  rw [G.dir_bar_box_left b hu hv hs]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (meanRank_nonneg ..)) (dirDist_nonneg ..)

end

omit [H.Good A] in
lemma lim_runoff {d} (h : d ≤ b) (u v p : ℝ → Cut X) :
    Tendsto (fun i : ℝ × Chair =>
      runoff (i.2.slice_mono A h) (u i.1) (v i.1) (p i.1) / i.2.σ) G.ultra.toFilter
      (𝓝 (dirDist (G.π h (G.bar b u ⊓ G.bar b v)) (G.bar d p))) :=
  G.dir_lift ..

lemma π_inf_box [Bundle Y] {d} (h : d ≤ b) {p : ℝ → Cut X} {s : ℝ → Cut Y}
    (hu : ∀ n, Visible (u n)) (hv : ∀ n, Visible (v n))
    (hp : ∀ n, Visible (p n)) (hs : ∀ n, Visible (s n))
    (le : G.π h (G.bar b u ⊓ G.bar b v) ≤ G.bar d p) :
    G.π h (G.bar b (fun n => box (u n) (s n)) ⊓ G.bar b (fun n => box (v n) (s n))) ≤
      G.bar d (fun n => box (p n) (s n)) := by
  have t := (G.lim_runoff h u v p).mul ((tendsto_const_nhds (x := mass Y)).sub
    (tendsto_map'_iff.mp (lim_rank G.ω s)))
  rw [dirDist_eq_zero.mpr le, zero_mul] at t
  rw [← dirDist_eq_zero]
  refine tendsto_nhds_unique (G.lim_runoff ..) (t.congr' (Eventually.of_forall fun _ => ?_))
  dsimp only [Function.comp_apply]
  rw [runoff_box _ (hu _) (hv _) (hp _) (hs _), div_mul_eq_mul_div]

/-- Limiting intersection excess at this germ. -/
def excess (b : ℝ) (u v : ℝ → Cut X) :=
  meanDir G.ω u v * b - dirDist (G.bar b u) (G.bar b v)

omit [H.Good A] in
lemma lim_excess (hb : 0 ≤ b) (u v : ℝ → Cut X) :
    Tendsto (fun i : ℝ × Chair => (i.2.slice A b).excess (u i.1) (v i.1) / i.2.σ)
      G.ultra.toFilter (𝓝 (G.excess b u v)) := by
  refine (((tendsto_map'_iff.mp (lim_dir G.ω u v)).mul_const b).sub (G.dir_bar ..)).congr'
    (Eventually.of_forall fun i => ?_)
  dsimp only [Function.comp_apply]
  rw [Depth.excess, sub_div, Chair.slice_cost _ _ hb, ← mul_assoc,
    mul_div_cancel_right₀ _ i.2.σ_pos.ne']

lemma excess_nonneg (hb : 0 ≤ b) (hu : ∀ n, Visible (u n)) (hv : ∀ n, Visible (v n)) :
    0 ≤ G.excess b u v :=
  ge_of_tendsto' (G.lim_excess hb ..) fun i =>
    div_nonneg (Depth.excess_nonneg _ (hu _) (hv _)) i.2.σ_pos.le

lemma excess_mono {d} (hd : 0 ≤ d) (h : d ≤ b)
    (hu : ∀ n, Visible (u n)) (hv : ∀ n, Visible (v n)) :
    G.excess d u v ≤ G.excess b u v :=
  le_of_tendsto_of_tendsto' (G.lim_excess hd ..) (G.lim_excess (hd.trans h) ..) fun i =>
    div_le_div_of_nonneg_right (Depth.excess_mono (i.2.slice_mono A h) (hu _) (hv _)) i.2.σ_pos.le

lemma dir_bar_le_of_tendsto (hb : 0 ≤ b)
    (hu : ∀ n, Visible (u n)) (hv : ∀ n, Visible (v n)) {r : ℝ}
    (h : Tendsto (fun n => dirDist (u n) (v n)) G.ω.toFilter (𝓝 r)) :
    dirDist (G.bar b u) (G.bar b v) ≤ b * r := by
  rw [mul_comm, tendsto_nhds_unique h (lim_dir ..)]
  exact sub_nonneg.mp (G.excess_nonneg hb hu hv)

lemma dist_bar_le (hb : 0 ≤ b)
    (hu : ∀ n, Visible (u n)) (hv : ∀ n, Visible (v n))
    {r : ℝ} (h : ∀ n, dist (u n) (v n) ≤ r) :
    dist (G.bar b u) (G.bar b v) ≤ b * r := by
  rw [dist_eq_dirDist_add]
  refine (add_le_add (G.dir_bar_le_of_tendsto hb hu hv (lim_dir ..))
    (G.dir_bar_le_of_tendsto hb hv hu (lim_dir ..))).trans ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (le_of_tendsto' ((lim_dir ..).add (lim_dir ..))
    (fun n => (dist_eq_dirDist_add ..).symm.trans_le (h n))) hb

lemma bar_eq_of_tendsto (b)
    (hu : ∀ n, Visible (u n)) (hv : ∀ n, Visible (v n))
    (h : Tendsto (fun n => dist (u n) (v n)) G.ω.toFilter (𝓝 0))
    (hb : 0 ≤ b) :
    G.bar b u = G.bar b v := by
  rw [← dist_le_zero, dist_eq_dirDist_add]
  refine (add_le_add (G.dir_bar_le_of_tendsto hb hu hv (lim_dir ..))
    (G.dir_bar_le_of_tendsto hb hv hu (lim_dir ..))).trans ?_
  rw [← mul_add, tendsto_nhds_unique ((lim_dir G.ω u v).add (lim_dir G.ω v u))
    (h.congr' (Eventually.of_forall fun _ => dist_eq_dirDist_add ..)), mul_zero]

lemma bar_inf_of_excess (hb : 0 ≤ b) (hu : ∀ n, Visible (u n)) (hv : ∀ n, Visible (v n))
    (hex : G.excess b u v = 0) :
    G.bar b (fun n => u n ⊓ v n) = G.bar b u ⊓ G.bar b v := by
  have hi : ∀ n, Visible (u n ⊓ v n) := fun _ => (hu _).inf (hv _)
  refine le_antisymm (le_inf (G.bar_mono b hi hu (fun _ => inf_le_left))
    (G.bar_mono b hi hv (fun _ => inf_le_right))) ?_
  simp only [bar, ← lift_inf, ← dirDist_eq_zero]
  rw [← hex]
  exact tendsto_nhds_unique (G.dir_lift ..)
    ((G.lim_excess hb u v).congr' (Eventually.of_forall fun _ =>
      congrArg (· / _) (Depth.excess_inf _ (hu _) (hv _))))

lemma bar_sup_of_excess (hb : 0 ≤ b) (hu : ∀ n, Visible (u n)) (hv : ∀ n, Visible (v n))
    (hex : G.excess b u v = 0) :
    G.bar b (fun n => u n ⊔ v n) = G.bar b u ⊔ G.bar b v := by
  have hi : ∀ n, Visible (u n ⊔ v n) := fun _ => (hu _).sup (hv _)
  refine le_antisymm ?_ (sup_le (G.bar_mono b hu hi (fun _ => le_sup_left))
    (G.bar_mono b hv hi (fun _ => le_sup_right)))
  simp only [bar, ← lift_sup, ← dirDist_eq_zero]
  rw [← hex]
  exact tendsto_nhds_unique (G.dir_lift ..)
    ((G.lim_excess hb u v).congr' (Eventually.of_forall fun _ =>
      congrArg (· / _) (Depth.excess_sup _ (hu _) (hv _))))

end Germ
end Tape.K10.Far
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
