module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Agg
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Ferry
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Avg.Map
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Degree

/-!
# Generic aggregation laws
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith Filter
open scoped Ac Topology

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {ι : I → Type}

namespace Agg

structure Primed (A : Agg U R S ι) : Prop extends A.Ready where
  ferry : Ferry A.p

variable {A : Agg U R S ι} {X Y Z : Grid R ι} (h : A.Primed)
include h

namespace Primed

theorem row_neutral (hX : X.Good U) : ∀ᶠ i in U.f, (A.row X i).Neutral := by
  have := h.neutralTensor
  exact hX.neutral.mono fun i hi => (h.valid i).neutral_bundle _ hi

theorem ui (hX : X.Good U) : UI U (A.row X) := by
  apply h.ferry.ui (h.row_neutral hX)
  obtain ⟨M,hM⟩ := hX.bounded
  have := A.finite
  have := A.nonempty
  exact ⟨M,hM.mono fun i hi => ((h.valid i).rank_bundle _).trans_le (avgReal.le hi)⟩

theorem neutral (hX : X.Good U) : (A.bundle X).Neutral :=
  h.ferry.neutral (A.bridge X (h.ui hX)) (h.row_neutral hX)

theorem top (hX : X.Good U) : A.Cut X (fun _ _ => ⊤) ⊤ :=
  ⟨hX, h.ui hX, h.ferry.of_eventuallyEq (h.ferry.top _) (Eventually.of_forall
    fun i => ((A.avg i).cut_top _).symm)⟩

theorem bot (hX : X.Good U) : A.Cut X (fun _ _ => ⊥) ⊥ :=
  ⟨hX, h.ui hX, h.ferry.of_eventuallyEq (h.ferry.bot _) (Eventually.of_forall
    fun i => ((A.avg i).cut_bot _).symm)⟩

theorem inf {c b d e} (hc : A.Cut X c b) (hd : A.Cut X d e) :
    A.Cut X (fun i j => c i j ⊓ d i j) (b ⊓ e) :=
  ⟨hc.good, hc.ui, h.ferry.of_eventuallyEq (h.ferry.inf hc.cut hd.cut) (Eventually.of_forall
    fun i => ((A.avg i).cut_inf _ _ _).symm)⟩

theorem sup {c b d e} (hc : A.Cut X c b) (hd : A.Cut X d e) :
    A.Cut X (fun i j => c i j ⊔ d i j) (b ⊔ e) :=
  ⟨hc.good, hc.ui, h.ferry.of_eventuallyEq (h.ferry.sup hc.cut hd.cut) (Eventually.of_forall
    fun i => ((A.avg i).cut_sup _ _ _).symm)⟩

theorem rank {c b} (hc : A.Cut X c b) :
    Tendsto (fun i => avgReal (fun j => (R i).rank (c i j).obj)) U.f (𝓝 (S.rank b.obj)) :=
  (h.ferry.rank hc.cut).congr fun i => (h.valid i).rk_cut _ _

theorem uniq {c b d} (hc : A.Cut X c b) (hd : A.Cut X c d) : b = d :=
  h.ferry.uniq hc.cut hd.cut

theorem lower (hX : X.Good U) (c : X.Cuts) {r : ℝ}
    (hc : ∀ᶠ i in U.f, ∀ j, (r : EReal) ≤ (X i j).d (c i j)) :
    A.Cut X c (A.cut X c) ∧ (r : EReal) ≤ (A.bundle X).d (A.cut X c) := by
  have := A.finite
  have := A.nonempty
  have hh : ∀ᶠ i in U.f, (r : EReal) ≤ (A.row X i).d (A.rowCut X c i) := by
    filter_upwards [hc] with i hi
    simpa only [avgReal.const] using (h.valid i).le_d _ _ (fun _ => r) hi
  obtain ⟨u,hu,hu'⟩ := h.ferry.lower (A.bridge X (h.ui hX)) hh
  have hc' : A.Cut X c u := ⟨hX, h.ui hX, hu⟩
  rw [h.uniq hc'.self hc']
  exact ⟨hc',hu'⟩

theorem congr {c b} {d : X.Cuts} (hc : A.Cut X c b)
    (hd : Most U.f fun i j => c i j = d i j) : A.Cut X d b := by
  have := A.finite
  have := A.nonempty
  refine ⟨hc.good, hc.ui, h.ferry.congr hc.cut ?_⟩
  have e (i) : dist (A.rowCut X c i) (A.rowCut X d i) =
      avgReal (fun j => rdist (c i j) (d i j)) := by
    change rdist ((A.avg i).cut _ _) ((A.avg i).cut _ _) = _
    rw [rdist_eq, ← Avg.cut_sup, ← Avg.cut_inf, (h.valid i).rk_cut, (h.valid i).rk_cut,
      ← avgReal.sub]
    simp only [rdist_eq]
  simp_rw [e]
  have h' : Most U.f fun i j => rdist (c i j) (d i j) = 0 :=
    hd.mono fun _ _ => rdist_eq_zero.mpr
  obtain ⟨M,hM⟩ := hc.good.bounded
  apply h'.tendsto_avg (Eventually.of_forall fun _ _ => rdist_nonneg ..) (M := M)
  filter_upwards [hM] with i hi
  intro j
  rw [rdist_eq]
  refine (sub_le_self _ ?_).trans ?_
  · simpa only [Sb.rk_bot] using rk_mono (bot_le (a := c i j ⊓ d i j))
  · exact (rk_mono le_top).trans ((Sb.rk_top _).trans_le (hi j))

/-!
### Maps
-/

omit h in
abbrev route (A : Agg U R S ι) (σ : Perm ι) (f : X.Arrows Y) (i) :=
  (A.avg i).route (X i) (Y i) (σ i) (f i)

theorem map_eq (σ : Perm ι) (f : X.Arrows Y) (hx : X.Good U) (hy : Y.Good U) :
    A.map X Y σ f =
      (A.bridge X (h.ui hx)).mor (A.bridge Y (h.ui hy)) (route A σ f) :=
  A.p.totalMor_of _ _ (h.ui hx) (h.ui hy) _

theorem push (σ : Perm ι) (f : X.Arrows Y) {c b} (d : Y.Cuts) (hy : Y.Good U)
    (hc : A.Cut X c b)
    (hd : Most U.f fun i j =>
      ((X i j).map (Y i (σ i j)) (f i j (σ i j))).push (c i j) = d i (σ i j)) :
    A.Cut Y d ((A.mapG X Y σ f).push b) := by
  let d' : Y.Cuts := fun i j =>
    (Avg.fiber (X i) (Y i) (f i) ((σ i).symm j) j).push (c i ((σ i).symm j))
  refine h.congr (c := d') ?_ ?_
  · rw [mapG, h.map_eq σ f hc.good hy]
    refine ⟨hy, h.ui hy, h.ferry.of_eventuallyEq (h.ferry.push _ (route A σ f) hc.cut) ?_⟩
    exact Eventually.of_forall fun i => (A.avg i).push _ _ (σ i) (f i) _
  · refine (hd.perm fun i => (σ i).symm).mono fun i j hj => ?_
    rw [Equiv.apply_symm_apply] at hj
    exact hj

theorem pull (σ : Perm ι) (f : X.Arrows Y) {d e} (c : X.Cuts) (hx : X.Good U)
    (hd : A.Cut Y d e)
    (hc : Most U.f fun i j =>
      ((X i j).map (Y i (σ i j)) (f i j (σ i j))).pull (d i (σ i j)) = c i j) :
    A.Cut X c ((A.mapG X Y σ f).pull e) := by
  refine h.congr ?_ hc
  rw [mapG, h.map_eq σ f hx hd.good]
  refine ⟨hx, h.ui hx, h.ferry.of_eventuallyEq (h.ferry.pull _ (route A σ f) hd.cut) ?_⟩
  exact Eventually.of_forall fun i => (A.avg i).pull _ _ (σ i) (f i) (h.valid i) _

/-- Agreement on most summands. -/
theorem mor_eq {B C} (e : Bridge A.p B C) (hx : X.Good U) {f g}
    (hfg : Most U.f fun i j =>
      (A.avg i).incl (X i) j ≫ₐ f i = (A.avg i).incl (X i) j ≫ₐ g i) :
    (A.bridge X (h.ui hx)).mor e f = (A.bridge X (h.ui hx)).mor e g := by
  classical
  let c : X.Cuts := fun i j =>
    if (A.avg i).incl (X i) j ≫ₐ f i = (A.avg i).incl (X i) j ≫ₐ g i then ⊤ else ⊥
  have hc : A.Cut X c ⊤ := h.congr (h.top hx) (hfg.mono fun _ _ h => (ite_eq_left h).symm)
  refine h.ferry.eq_mor e hc.cut (Eventually.of_forall fun i => (A.avg i).cut_le_ker _ _ _ _ ?_)
  intro j
  rw [Mor.seq_sub]
  dsimp only [c]
  split <;> simp_all only [sub_self, or_true, true_or]

theorem laws : A.Laws where
  ui := h.ui
  neutral := h.neutral
  uniq := h.uniq
  congr := h.congr
  top := h.top
  bot := h.bot
  inf := h.inf
  sup := h.sup
  rank := h.rank
  lower := h.lower
  push := h.push
  pull := h.pull
  map_id {X} σ f hx hid := by
    rw [h.map_eq σ f hx hx, ← h.ferry.aid (A.bridge X (h.ui hx))]
    refine h.mor_eq _ hx (hid.mono fun i j hij => ?_)
    rw [Mor.seq_aid]
    exact (A.avg i).incl_id _ (σ i) (f i) j hij
  map_seq σ τ υ f g k hx hy hz hfg := by
    rw [h.map_eq σ f hx hy, h.map_eq τ g hy hz, h.map_eq υ k hx hz, ← h.ferry.seq]
    refine h.mor_eq _ hx (hfg.mono fun i j hij => ?_)
    exact (A.avg i).incl_seq _ _ (σ i) (f i) _ (τ i) (υ i) (g i) (k i) j hij

end Primed

end Agg

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
