module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.EngineBox
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ChPhaseGap
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Local
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll

/-!
# From discrete kicks to tracks

A string of short flights on a sparse grid can be viewed as a track,
with a relative error estimate through any limited time difference.
This is useful, in particular, for reducing the matching/stability of
the many stationary equations in Ci to the through ray BVP.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch

set_option autoImplicit false
@[expose] public section
noncomputable section

open Bichar Ultra Param
open scoped FastInstances FastInstances.Normed

local notation "yc" => Budget.level YY

namespace Grid
variable (G : Grid)

/-- A step covering `t`: choose the first one to allow exact starting point. -/
def index (t : ℝ) : ℕ :=
  if G.start = t then G.lo
  else
    let s := G.steps.filter fun i => t ≤ G.time (i+1)
    if h : s.Nonempty then s.min' h else G.lo

lemma index_start : G.index G.start = G.lo := ite_eq_left rfl

abbrev window := Set.Icc G.start G.stop

lemma Fits.index {G : Grid} {C : Studio} (h : G.Fits C) {t : ℝ} (ht : t ∈ G.window) :
    G.index t ∈ G.steps ∧ t ∈ Set.Icc (G.time (G.index t)) (G.time (G.index t+1)) := by
  by_cases he : G.start = t
  · rw [← he, index_start]
    exact ⟨h.lo_mem, le_rfl, (h.2 _ h.lo_mem).2.1⟩
  let s := G.steps.filter fun i => t ≤ G.time (i+1)
  have hs : s.Nonempty := by
    refine ⟨_, Finset.mem_filter.mpr ⟨h.last_mem, ?_⟩⟩
    rw [show G.hi - 1 + 1 = G.hi by have := h.1; omega]
    exact ht.2
  let i := s.min' hs
  have eq : G.index t = i := (ite_eq_right he).trans (dite_eq_left hs)
  rw [eq]
  obtain ⟨hi,hv⟩ := Finset.mem_filter.mp (s.min'_mem hs)
  refine ⟨hi, ?_, hv⟩
  have hi' : G.lo ≤ i ∧ i < G.hi := G.mem_steps.mp hi
  by_cases hj : G.lo = i
  · rw [← hj]
    exact ht.1
  refine le_of_not_gt fun he => ?_
  have hm : i ≤ i - 1 := by
    refine s.min'_le _ (Finset.mem_filter.mpr ⟨G.mem_steps.mpr (by omega), ?_⟩)
    rw [show i - 1 + 1 = i by omega]
    exact he.le
  omega

end Grid

namespace Walk

/-- Position on a single flight (which we may continue outside its slot). -/
def over (r : Walk) (g : Met) (G : Grid) (i : ℕ) (t : ℝ) : Phase :=
  ray g (G.time i) (r i) t

/-- Piecewise ray track. -/
def track (r : Walk) (g : Met) (G : Grid) : Track :=
  fun t => r.over g G (G.index t) t

lemma track_start (r : Walk) (g : Met) (G : Grid) :
    r.track g G G.start = r G.lo := by
  unfold track over
  rw [Grid.index_start]
  exact ray_self ..

end Walk

variable {B : Budget}

/-- Discrete relative kick bounds. `price` models allowed error at
a given momentum size, e.g. a power or just a constant. -/
structure Walk.Trip [Scale] (B : Budget) (price : Hy (ℝ → ℝ))
    (C : Hy Studio) (g : Hy Met) (G : Hy Grid) (r : Hy Walk) : Prop where
  valid : Studio.Valid C
  medium : Medium C.lo g
  good : Grid.Good G C
  level : yc ≤ B
  price_ok (x y : Hy ℝ) : Ev (0 < x) → Ev (0 < y) → x ≐[yc] y → price x ≲[B] price y
  nonzero (i : Hy ℕ) : Ev (i ∈ G.steps) → Ev ((r i).2 ≠ 0)
  tiny (i : Hy ℕ) : Ev (i ∈ G.steps) → price ‖(r i).2‖ ≺[B] 1
  jump (i : Hy ℕ) : Ev (i ∈ G.steps) → Ev (i+1 < G.hi) →
    phaseErr ‖(r i).2‖ (r.arrival g G i) (r (i+1)) ≲[B] price ‖(r i).2‖

namespace Walk.Trip
open scoped FilterAll

private lemma err_triangle {k : ℝ} (hk : 0 ≤ k) (a b c : Phase) :
    phaseErr k a c ≤ phaseErr k a b + phaseErr k b c := by
  unfold phaseErr
  rw [add_add_add_comm _ (_ / _) _ (_ / _), ← add_div]
  exact add_le_add (norm_sub_le_norm_sub_add_norm_sub ..)
    (div_le_div_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub ..) hk)

private lemma step_bound (e : ℕ → Phase) (i j : ℕ) (h : i ≤ j)
    {K d : ℝ} (hk : 0 ≤ K) (hd : 0 ≤ d)
    (ht : ↑(j-i) * d ≤ (1:ℝ)/2)
    (step : ∀ k, (i ≤ k ∧ k < j ∧ phaseErr K (e i) (e k) ≤ 1/2) →
      |phaseErr K (e k) (e (k+1))| ≤ d) :
    phaseErr K (e i) (e j) ≤ ↑(j-i) * d := by
  induction j, h using Nat.le_induction with
  | base => simp [phaseErr]
  | succ j hij ih =>
    have tj : ↑(j-i) * d ≤ (1:ℝ)/2 :=
      le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hd) ht
    have h0 := ih tj (fun k hk => step k ⟨hk.1, hk.2.1.trans (Nat.lt_succ_self _), hk.2.2⟩)
    rw [Nat.succ_sub hij, Nat.cast_succ, add_mul, one_mul]
    exact (err_triangle hk ..).trans (add_le_add h0
      (le_trans (le_abs_self _) (step j ⟨hij, Nat.lt_succ_self _, h0.trans tj⟩)))

private lemma freq_cmp {a b : Hy Phase} (ha : Ev (0 < ‖a.2‖))
    (he : Ev (phaseErr ‖a.2‖ a b ≤ 1/2)) :
    ‖a.2‖ ≐[yc] ‖b.2‖ := by
  have cmp : Ev (‖a.2‖ ≤ 2 * ‖b.2‖ ∧ ‖b.2‖ ≤ 2 * ‖a.2‖) := by
    filter_upwards [ha, he] with i ha he
    unfold phaseErr at he
    have h := (div_le_iff₀ ha).mp ((le_add_of_nonneg_left (norm_nonneg _)).trans he)
    obtain ⟨h1, h2⟩ := abs_le.mp ((abs_norm_sub_norm_le ..).trans h)
    constructor <;> linarith only [ha, h1, h2]
  exact ⟨.norm_of_le cmp.left (.mul_left (.const 2) .rfl),
    .norm_of_le cmp.right (.mul_left (.const 2) .rfl)⟩

variable {i j : Hy ℕ}

/-- Internal induction: if every neighboring pair is close, with a price
small and comparable whenever frequency is comparable, start to finish stays
at that price (since we take limited many steps). -/
private lemma close_chain (e : Hy (ℕ → Phase)) (d : Hy ℝ)
    (level : yc ≤ B) (ij : Ev (i ≤ j)) (short : Lim ↑(j-i))
    (hp : Ev (0 < ‖(e i).2‖)) (tiny : d ≺[B] 1)
    (step : ∀ k : Hy ℕ, Ev (i ≤ k) → Ev (k < j) →
      ‖(e i).2‖ ≐[yc] ‖(e k).2‖ → PhaseGap B d (e k) (e (k+1))) :
    PhaseGap B d (e i) (e j) := by
  let K : Hy ℝ := ‖(e i).2‖
  obtain ⟨c, cok, cp, h⟩ := B.uniform
    (fun k : ℕ => i ≤ k ∧ k < j ∧ phaseErr K (e i) (e k) ≤ 1/2)
    (fun k => phaseErr K (e k) (e (k+1))) (fun _ => d) fun k hk =>
      let r := freq_cmp hp hk.right.right
      (step k hk.left hk.right.left r).bound_at (r.2.mono level)
  have cost : ↑(j-i) * (c * |d|) ≲[B] d :=
    .mul_left (Budget.Bound.mono short level) (.mul_left (B.bound_one.mpr cok) (.abs .rfl))
  have half := (cost.trans_strict tiny).strict.lt_mul (show (0:ℝ) < 1/2 by norm_num)
  simp only [abs_one, mul_one] at half
  refine .of_err level (hp.mono fun h => norm_pos_iff.mp h) tiny (.trans (.of_le ?_ ?_) cost)
  · exact .of_forall (by intro; unfold phaseErr; positivity)
  · filter_upwards [ij,hp,cp,half,h] with n hij hpos hc ht hs
    exact step_bound e i j hij hpos.le (mul_nonneg hc.le (abs_nonneg d))
      ((le_abs_self _).trans ht.le) hs

variable [Scale] {price : Hy (ℝ → ℝ)} {C : Hy Studio}
  {g : Hy Met} {G : Hy Grid} {r : Hy Walk} {s t : Hy ℝ}
  (h : Trip B price C g G r)
include h

lemma time_near (hi : Ev (i ∈ G.steps)) : NearTime C.lo (G.time i) :=
  h.valid.near_start (h.good.slot hi)

lemma pos (hi : Ev (i ∈ G.steps)) : Ev (0 < ‖(r i).2‖) :=
  (h.nonzero i hi).mono fun h => norm_pos_iff.mpr h

lemma over_pos (hi : Ev (i ∈ G.steps)) (ht : Lim (t - G.time i)) :
    Ev (0 < ‖(r.over g G i t).2‖) :=
  have hn := h.time_near hi
  (h.medium.ray_nonzero hn (hn.trans (.of_lim h.valid.ok ht)) (h.nonzero i hi)).mono
    fun h => norm_pos_iff.mpr h

lemma over_freq (hi : Ev (i ∈ G.steps)) (ht : Lim (t - G.time i)) :
    ‖(r.over g G i t).2‖ ≐[yc] ‖(r i).2‖ :=
  h.medium.freq (h.time_near hi) ht (h.nonzero i hi)

private lemma gap_over_step (hi : Ev (i ∈ G.steps)) (hs : Ev (i+1 < G.hi))
    (ht : Lim (t - G.time i)) :
    PhaseGap B (price ‖(r i).2‖) (r.over g G i t) (r.over g G (i+1) t) := by
  have slot := h.good.slot hi
  have lim := h.valid.short slot
  have hn := h.time_near hi
  have hn' := h.valid.near_stop slot
  have p : PhaseGap B (price ‖(r i).2‖) (r.over g G i (G.time (i+1))) (r (i+1)) :=
    .of_err_at h.level (h.medium.ray_nonzero hn hn' (h.nonzero i hi)) (h.tiny i hi)
      (h.pos hi) ((h.over_freq hi lim).2.mono h.level) (h.jump i hi hs)
  exact (h.medium.gap hn' (Budget.Bound.gap_trans ht (.gap_symm lim)) p).congr
    (h.medium.ray_comp hn hn' (hn.trans (.of_lim h.valid.ok ht)) (h.nonzero i hi)) (.of_forall rfl)

private lemma gap_of_le (hi : Ev (i ∈ G.steps)) (hj : Ev (j ∈ G.steps)) (ij : Ev (i ≤ j))
    (ti : Lim (t - G.time i)) (tj : Lim (t - G.time j)) :
    PhaseGap B (price ‖(r i).2‖) (r.over g G i t) (r.over g G j t) := by
  have li := hi.mono fun h => (G.mem_steps.mp h).1
  have jr := hj.mono fun h => (G.mem_steps.mp h).2
  have dur : Lim (G.time j - G.time i) := Budget.Bound.gap_trans (.gap_symm tj) ti
  have short := (h.good.sparse i j
    (filter_all _ => ⟨¡li,¡ij,(¡jr).le⟩)).trans (.add dur .rfl)
  refine close_chain (fun k => r.over g G k t) _ h.level ij short
    (h.over_pos hi ti) (h.tiny i hi) ?_
  intro k ik kj cmp
  have ks : Ev (k+1 < G.hi) := filter_all _ => lt_of_le_of_lt ¡kj ¡jr
  have lk : Ev (G.lo ≤ k) := filter_all _ => (¡li).trans ¡ik
  have kr : Ev (k < G.hi) := filter_all _ => (¡kj).trans ¡jr
  have hk : Ev (k ∈ G.steps) := filter_all _ => G.mem_steps.mpr ⟨¡lk,¡kr⟩
  have ki : Lim (G.time k - G.time i) :=
    Budget.Bound.trans (.of_le
      (filter_all _ => sub_nonneg.mpr ((¡h.good.fits).mono ¡li ¡ik (¡kr).le))
      (filter_all _ => sub_le_sub_right ((¡h.good.fits).mono ¡lk (¡kj).le (¡jr).le) _)) dur
  have tk : Lim (t - G.time k) := Budget.Bound.gap_trans ti (.gap_symm ki)
  exact (h.gap_over_step hk ks tk).mono (h.price_ok _ _ (h.pos hk) (h.pos hi)
    (((h.over_freq hk tk).symm.trans cmp.symm).trans (h.over_freq hi ti)))

lemma gap_over (hi : Ev (i ∈ G.steps)) (hj : Ev (j ∈ G.steps))
    (ti : Lim (t - G.time i)) (tj : Lim (t - G.time j)) :
    PhaseGap B (price ‖(r i).2‖) (r.over g G i t) (r.over g G j t) := by
  rcases ev_or.mp (show Ev (i ≤ j ∨ j ≤ i) from .of_forall (le_total ..)) with e|e
  · exact h.gap_of_le hi hj e ti tj
  · have p := h.gap_of_le hj hi e tj ti
    exact p.symm.mono (h.price_ok _ _ (h.pos hj) (h.pos hi)
      (((h.over_freq hj tj).symm.trans p.ratio).trans (h.over_freq hi ti)))

lemma index_mem (ht : Ev (t ∈ G.window)) : Ev (G.index t ∈ G.steps) :=
  filter_all _ => ((¡h.good.fits).index ¡ht).1

lemma index_lim (ht : Ev (t ∈ G.window)) : Lim (t - G.time (G.index t)) :=
  Budget.Bound.trans (.of_le
    (filter_all _ => sub_nonneg.mpr ((¡h.good.fits).index ¡ht).2.1)
    (filter_all _ => sub_le_sub_right ((¡h.good.fits).index ¡ht).2.2 _))
    (h.valid.short (h.good.slot (h.index_mem ht)))

lemma near (ht : Ev (t ∈ G.window)) : NearTime C.lo t :=
  (h.time_near (h.index_mem ht)).trans (.of_lim h.valid.ok (h.index_lim ht))

lemma track_pos (ht : Ev (t ∈ G.window)) : Ev (0 < (r.track g G).freq t) :=
  h.over_pos (h.index_mem ht) (h.index_lim ht)

lemma track_nonzero (ht : Ev (t ∈ G.window)) : Ev ((r.track g G t).2 ≠ 0) :=
  (h.track_pos ht).mono fun h => norm_pos_iff.mp h

lemma track_tiny (ht : Ev (t ∈ G.window)) : price ((r.track g G).freq t) ≺[B] 1 :=
  have hi := h.index_mem ht
  (h.price_ok _ _ (h.track_pos ht) (h.pos hi) (h.over_freq hi (h.index_lim ht))).trans_strict
    (h.tiny _ hi)

lemma gap_track (ht : Ev (t ∈ G.window)) (hi : Ev (i ∈ G.steps)) (ti : Lim (t - G.time i)) :
    PhaseGap B (price ‖(r i).2‖) (r.over g G i t) (r.track g G t) :=
  h.gap_over hi (h.index_mem ht) ti (h.index_lim ht)

lemma kick (hs : Ev (s ∈ G.window)) (ht : Ev (t ∈ G.window)) (lim : Lim (t - s)) :
    PhaseGap B (price ((r.track g G).freq s)) (ray g s (r.track g G s) t) (r.track g G t) := by
  have hi := h.index_mem hs
  have p := h.gap_track ht hi (Budget.Bound.gap_trans lim (h.index_lim hs))
  have e := h.medium.ray_comp (h.time_near hi) (h.near hs) (h.near ht) (h.nonzero _ hi)
  exact (p.mono (h.price_ok _ _ (h.pos hi) (h.track_pos hs)
    (h.over_freq hi (h.index_lim hs)).symm)).congr (e.mono Eq.symm) (.of_forall rfl)

lemma err (hs : Ev (s ∈ G.window)) (ht : Ev (t ∈ G.window)) (lim : Lim (t - s)) :
    (r.track g G).err g s t ≲[B] price ((r.track g G).freq s) :=
  (h.kick hs ht lim).bound_at
    ((h.medium.freq (h.near hs) lim (h.track_nonzero hs)).1.mono h.level)

omit h [Scale] in
lemma time_mem {C : Studio} {G : Grid} (h : G.Fits C) {i : ℕ} (l : G.lo ≤ i) (r : i ≤ G.hi) :
    G.time i ∈ G.window :=
  ⟨h.mono le_rfl l r, h.mono l r le_rfl⟩

lemma input (hi : Ev (i ∈ G.steps)) :
    PhaseGap B (price ‖(r i).2‖) (r i) (r.track g G (G.time i)) :=
  (h.gap_track (filter_all _ =>
    let e := G.mem_steps.mp ¡hi
    time_mem ¡h.good.fits e.1 e.2.le)
    hi Budget.Bound.gap_self).congr (.of_forall (ray_self ..)) (.of_forall rfl)

lemma arrival (hi : Ev (i ∈ G.steps)) :
    PhaseGap B (price ‖(r i).2‖) (r.arrival g G i) (r.track g G (G.time (i+1))) :=
  h.gap_track (filter_all _ =>
    let e := G.mem_steps.mp ¡hi
    time_mem ¡h.good.fits (e.1.trans (Nat.le_succ _)) e.2)
    hi (h.valid.short (h.good.slot hi))

end Walk.Trip

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch
