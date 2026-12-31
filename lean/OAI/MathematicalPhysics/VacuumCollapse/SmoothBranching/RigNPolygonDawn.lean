module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Shop.RigNPolygonSail
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Short sailing near the center

Nonstandard tools and estimates for short legs. Use a periodic chamber background,
with smooth parameter variation (through some Banach space), regular with timelike
vertical on the central axis. For legs starting sufficiently close to that axis,
use a single recentering to do all estimates with fixed Banach-space smooth maps.
This handles the local analysis of polygon shooting, spacing and continuation
(Nb; Xl2). In particular:

* `Ticket`, `Hop`: short flights, shooting, stability, two-point estimate.
* `Fleeting`: any short link must coincide in travel time; spacing by
  vertical variation.
* `Winch`, `Repair`: repairing a pair of legs by a tiny common correction.

The nonstandard arguments use absolute orders (no relative levels here).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Rig.Shop
open Shop.Extensions
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Set Filter Matrix Bichar Ultra
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Notation and helpers -/

scoped notation:50 x:51 " ↝ₛ " a:51 => Near (𝓝 a) x

/-- Introduce hyper-variables and assumptions from an internal implication. -/
scoped macro "ship " "(" xs:ident+ ")" : tactic => do
  let mut result ← `(tactic| skip)
  for x in xs.reverse do
    result ← `(tactic| ((first | apply ev_imp.mpr | apply ev_forall.mpr); intro $x:ident; $result))
  return result

section

variable {E : Type} [NormedAddCommGroup E] {x y : Hy E} {a : E}

lemma near0 : x ↝ₛ 0 ↔ ‖x‖ ≺ 1 := by
  simpa only [dist_zero_right] using near_nhds_iff (a := 0) (x := x)

lemma near_shadow [ProperSpace E] (hx : ‖x‖ ≲ 1) : ∃ b, x ↝ₛ b := by
  obtain ⟨C, _, he⟩ := hx
  apply exists_near_of_norm_le (C := C)
  simpa using he

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Near.shNZ (hx : x ↝ₛ a) (he : ‖x‖ ≐ 1) : a ≠ 0 := by
  rintro rfl
  exact near0.mp hx he.2

lemma near_app [ProperSpace E] (hx : ‖x‖ ≐ 1) : ∃ b, x ↝ₛ b ∧ b ≠ 0 := by
  obtain ⟨b, hb⟩ := near_shadow hx.1
  exact ⟨b, hb, hb.shNZ hx⟩

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Near.shB (hx : x ↝ₛ a) : ‖x‖ ≲ 1 := by
  obtain ⟨C, hC⟩ := hx.bounded
  apply Bound.of_at C
  filter_upwards [hC.2] with i hi
  simpa using hi.le

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Near.shS (hx : x ↝ₛ a) (ha : a ≠ 0) : ‖x‖ ≐ 1 :=
  ⟨hx.shB, of_not_not fun h => ha (hx.unique (near0.mpr h))⟩

end

section
variable {x : Hy ℝ} {a : ℝ}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Near.shR (hx : x ↝ₛ a) : x ≲ 1 := by
  simpa only [Bound, Real.norm_eq_abs, abs_abs] using hx.shB

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Near.shA (hx : x ↝ₛ a) (ha : a ≠ 0) : x ≐ 1 :=
  ⟨hx.shR, of_not_not fun h => ha (hx.unique (near_zero_iff.mpr h))⟩

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Near.sh0 (hx : x ↝ₛ 0) : x ≺ 1 := near_zero_iff.mp hx

end

/-- Close up to some scale. -/
def Close {E : Type} [NormedAddCommGroup E] (d : Hy ℝ) (x y : Hy E) : Prop :=
  ‖x - y‖ ≲ d

scoped notation:50 x:51 " ≋[" d "] " y:51 => Close d x y

namespace Close

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {x y z : Hy E} {d e : Hy ℝ}

lemma est (h : x ≋[d] y) : ‖x - y‖ ≲ d := h

lemma distB (h : x ≋[d] y) : dist x y ≲ d := by simpa only [dist_eq_norm] using h.est

lemma exact_dist : x ≋[‖x - y‖] y := Bound.rfl

lemma mono (h : x ≋[d] y) (he : d ≲ e) : x ≋[e] y := h.est.trans he

lemma refl (x : Hy E) : x ≋[d] x := by
  simp only [Close, sub_self, norm_zero]
  exact Bound.zero

lemma rfl : x ≋[d] x := refl _

lemma symm (h : x ≋[d] y) : y ≋[d] x :=
  (Bound.of_ev_eq (.of_forall (norm_sub_rev _ _))).trans h.est

lemma tighten {a : Hy ℝ} (hab : a ≲ d) (h : Ev (‖x - y‖ ≤ a)) : x ≋[d] y :=
  (Bound.of_le (.of_forall (norm_nonneg _)) h).trans hab

lemma trans (h : x ≋[d] y) (g : y ≋[d] z) : x ≋[d] z := by
  apply tighten (h.est.add g.est)
  exact .of_forall (norm_sub_le_norm_sub_add_norm_sub ..)

lemma of_eq (he : Ev (x = y)) : x ≋[d] y := by
  apply tighten Bound.zero
  filter_upwards [he] with i hi
  rw [hi, sub_self, norm_zero]

lemma like {u v : Hy E} (h : u ≋[d] v) (he : Ev (x - y = u - v)) : x ≋[d] y := by
  apply tighten h.est
  filter_upwards [he] with i hi
  rw [hi]

lemma congr {u v : Hy E} (h : u ≋[d] v) (he : Ev (u=x)) (he' : Ev (v=y)) : x ≋[d] y :=
  (of_eq he).symm.trans (h.trans (of_eq he'))

lemma at_zero : x ≋[d] 0 ↔ ‖x‖ ≲ d := by simp only [Close, sub_zero]

lemma real {s t : Hy ℝ} : s ≋[d] t ↔ s - t ≲ d := by
  simp only [Close, Bound, Real.norm_eq_abs, abs_abs]

lemma val {s t : Hy ℝ} (h : s ≋[d] t) : s - t ≲ d := real.mp h

lemma origin : e ≋[e] 0 := by simpa only [real, sub_zero] using Bound.refl e

lemma near {a : E} (h : x ≋[d] y) (hx : x ↝ₛ a) (hd : d ≺ 1) : y ↝ₛ a :=
  hx.trans_dist (near_zero_iff.mpr (h.distB.trans_strict hd))

@[elab_without_expected_type]
lemma add {u v : Hy E} (h : x ≋[d] y) (g : u ≋[d] v) : x + u ≋[d] y + v := by
  apply tighten (h.est.add g.est)
  exact .of_forall (by intro; rw [add_sub_add_comm]; exact norm_add_le ..)

@[elab_without_expected_type]
lemma neg (h : x ≋[d] y) : -x ≋[d] -y := h.symm.like (.of_forall (neg_sub_neg ..))

@[elab_without_expected_type]
lemma sub {u v : Hy E} (h : x ≋[d] y) (g : u ≋[d] v) : x - u ≋[d] y - v := by
  simpa only [sub_eq_add_neg] using h.add g.neg

@[elab_without_expected_type]
lemma pair {u v : Hy F} (h : x ≋[d] y) (g : u ≋[d] v) : (x, u) ≋[d] (y, v) := by
  apply tighten (h.est.add g.est)
  exact .of_forall (max_le (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (norm_nonneg _)))

@[elab_without_expected_type]
lemma fst {u v : Hy (E × F)} (h : u ≋[d] v) : u.1 ≋[d] v.1 :=
  tighten h.est (.of_forall (le_max_left ..))

@[elab_without_expected_type]
lemma snd {u v : Hy (E × F)} (h : u ≋[d] v) : u.2 ≋[d] v.2 :=
  tighten h.est (.of_forall (le_max_right ..))

variable [NormedSpace ℝ E]

lemma scale {t : Hy ℝ} (h : x ≋[d] y) (ht : t ≲ e) : t • x ≋[e * d] t • y := by
  apply tighten (ht.abs.mul h.est)
  exact .of_forall (by intro; rw [← smul_sub, norm_smul, Real.norm_eq_abs])

lemma smul_right {s t : Hy ℝ} (h : s ≋[d] t) (hx : ‖x‖ ≲ e) : s • x ≋[d * e] t • x := by
  apply tighten (h.val.abs.mul hx)
  exact .of_forall (by intro; rw [← sub_smul, norm_smul, Real.norm_eq_abs])

variable [NormedSpace ℝ F]

@[elab_without_expected_type]
lemma cd {a : E} {f : E → F} (h : x ≋[d] y) (hx : x ↝ₛ a) (hy : y ↝ₛ a)
    (hf : ContDiffAt ℝ 1 f a) : f x ≋[d] f y := by
  obtain ⟨K, s, hs, hl⟩ := hf.exists_lipschitzOnWith
  apply Bound.trans _ h.distB
  apply Bound.of_at (K : ℝ)
  filter_upwards [hx.mem hs, hy.mem hs] with i hi hi'
  rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg dist_nonneg, ← dist_eq_norm]
  exact hl.dist_le_mul _ hi _ hi'

@[elab_without_expected_type]
lemma clm (h : x ≋[d] y) (L : E →L[ℝ] F) : L x ≋[d] L y := by
  apply Bound.trans _ h.est
  apply Bound.of_at ‖L‖
  exact .of_forall (by intro; dsimp only; rw [abs_norm, abs_norm, ← map_sub]; exact L.le_opNorm _)

end Close

section
variable {n : ℕ} {x y : Hy (V n)} {s t d : Hy ℝ}

@[elab_without_expected_type]
lemma Close.txV (hs : s ≋[d] t) (hx : x ≋[d] y) : tx s x ≋[d] tx t y :=
  (hs.pair hx).clm (txCLE n).toContinuousLinearMap

@[elab_without_expected_type]
lemma Close.spV {u v : Hy (V (n + 1))} (h : u ≋[d] v) : sp u ≋[d] sp v :=
  h.clm (spCLM n)

@[elab_without_expected_type]
lemma Close.compV (h : x ≋[d] y) (i : Fin n) : x i ≋[d] y i :=
  h.clm (ContinuousLinearMap.proj i)

@[elab_without_expected_type]
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Near.shTx {a b} (hs : s ↝ₛ a) (hx : x ↝ₛ b) : tx s x ↝ₛ tx a b :=
  (hs.prodMk hx).map_nhds (txCLE n).continuousAt

@[elab_without_expected_type]
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Near.shSp {u : Hy (V (n + 1))} {b} (h : u ↝ₛ b) : sp u ↝ₛ sp b :=
  h.map_nhds (spCLM n).continuous.continuousAt

end

lemma Close.postV {x y : Hy (V 4)} {d} (h : x ≋[d] y) (t : Hy ℝ) :
    post t x ≋[d] post t y := h.like (.of_forall (post_sub ..))

/-! ## Station and charts -/

/-- Infinitesimally close (spatially) to the central axis. -/
def Central (x : Hy (V 4)) := sp x ↝ₛ 0

/-- Periodic station metrics in chamber coordinates. -/
class Radio where
  M : ℝ → Met
  loop : ℝ

export Radio (M)

section
variable [Radio]

def cycleShift (n : ℤ) : ℝ := n * Radio.loop

structure Chart where
  E : Type
  [grp : NormedAddCommGroup E]
  [space : NormedSpace ℝ E]
  [complete : CompleteSpace E]
  G : E → Met
  key : ℝ → E
  cd : ContDiffAt ℝ 1 key 0
  scene (t : ℝ) : Scene G (key 0) (tx t 0)
  good : ∀ᶠ θ in 𝓝 (0:ℝ), ∀ n : ℤ, shift (cycleShift n) (M θ) = G (key θ)

attribute [instance] Chart.grp Chart.space Chart.complete

class OnAir : Prop where
  loop_pos : 0 < Radio.loop
  chart : Nonempty Chart

namespace Chart

variable (c : Chart)

lemma zero : M 0 = c.G (c.key 0) := by
  simpa [cycleShift] using c.good.self_of_nhds 0

end Chart

/-- After recentering by some whole number of periods. -/
def Here (x : Hy (V 4)) (t : ℝ) : Prop :=
  ∃ n : Hy ℤ, post (-cycleShift n) x ↝ₛ tx t 0

variable {x y : Hy (V 4)} {t : ℝ} {θ φ d e : Hy ℝ} {v : Hy (V 3)}

lemma Here.center (hx : Here x t) : Central x := by
  obtain ⟨n, h⟩ := hx
  simpa only [sp_tx, post_sp] using! h.shSp

lemma Here.close (hx : Here x t) (h : x ≋[e] y) (he : e ≺ 1) : Here y t := by
  obtain ⟨n, hx⟩ := hx
  exact ⟨n, (h.postV _).near hx he⟩

lemma Here.echo (hx : Here x t) (hd : ‖y - x‖ ≺ 1) : Here y t :=
  hx.close Close.exact_dist.symm hd

def hub (t : ℝ) := M 0 (tx t 0)

section
variable [OnAir]

lemma plumb (t) : Plumb (hub t) := by
  obtain ⟨c⟩ := OnAir.chart
  rw [hub, c.zero]
  exact (c.scene t).plumb

lemma Central.here (hx : Central x) : ∃ t, Here x t := by
  have h : Ev (∃ n, (post (-cycleShift n) x) 0 ∈ Icc 0 Radio.loop) := by
    apply Ev.of_forall
    intro
    obtain ⟨n, hn⟩ := (existsUnique_sub_zsmul_mem_Ico OnAir.loop_pos (x 0) 0).exists
    rw [zero_add, zsmul_eq_mul] at hn
    exact ⟨n, Ico_subset_Icc_self hn⟩
  obtain ⟨n, hn⟩ := ev_exists.mp h
  obtain ⟨t, _, ht⟩ := near_of_isCompact isCompact_Icc hn
  refine ⟨t, n, (ht.shTx hx).congr (.of_forall ?_)⟩
  intro
  exact (congrArg (tx _) (post_sp (-cycleShift n) x).symm).trans (tx_sp _)

end

lemma Chart.decode (c : Chart) (hθ : θ ↝ₛ 0) : c.key θ ↝ₛ c.key 0 :=
  hθ.map_nhds c.cd.continuousAt

lemma Chart.code (c : Chart) (hθ : θ ↝ₛ 0) (n : Hy ℤ) :
    Ev (c.G (c.key θ) = shift (cycleShift n) (M θ)) := by
  filter_upwards [hθ.ev c.good] with i hi using (hi n).symm

variable [OnAir]

lemma Here.m_look (hx : Here x t) (hθ : θ ↝ₛ 0) : M θ x ↝ₛ hub t := by
  obtain ⟨c⟩ := OnAir.chart
  obtain ⟨n, hx⟩ := hx
  rw [hub, c.zero]
  apply (((c.decode hθ).prodMk hx).map_nhds (c.scene t).cd.continuousAt).congr
  filter_upwards [c.code hθ n] with i hi
  rw [hi, shift_post, post_neg_post]

lemma Central.plumb_at (hx : Central x) (hθ : θ ↝ₛ 0) : Ev (Plumb (M θ x)) := by
  obtain ⟨c⟩ := OnAir.chart
  obtain ⟨t, n, hx⟩ := hx.here
  filter_upwards [((c.decode hθ).prodMk hx).ev (c.scene t).near, c.code hθ n] with i hi he
  rwa [he, shift_post, post_neg_post] at hi

lemma Central.m_close (hx : Central x) (hθ : θ ↝ₛ 0)
    (hd : d ≺ 1) (hy : x ≋[d] y) (hp : θ ≋[d] φ) : M θ x ≋[d] M φ y := by
  obtain ⟨c⟩ := OnAir.chart
  obtain ⟨t, n, hx⟩ := hx.here
  have hφ := hp.near hθ hd
  have hf := (hp.cd hθ hφ c.cd).pair (hy.postV (-cycleShift n))
  have hs := (c.decode hθ).prodMk hx
  apply (hf.cd hs (hf.near hs hd) (c.scene t).cd1).congr
  · filter_upwards [c.code hθ n] with i hi
    rw [hi, shift_post, post_neg_post]
  · filter_upwards [c.code hφ n] with i hi
    rw [hi, shift_post, post_neg_post]

/-! ## Uniformity of short travel -/

/-- Standard regime for either a short flight or a sail. -/
structure Ticket (θ : Hy ℝ) (x : Hy (V 4)) (d : Hy ℝ) (v : Hy (V 3)) : Prop where
  tune : θ ↝ₛ 0
  center : Central x
  short : d ↝ₛ 0
  weight : ‖v‖ ≐ 1

/-- An observable regular on the travel scale. -/
structure Signal {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (F : Met → V 4 → ℝ → V 3 → B) : Prop where
  shift_eq (g x t d v) : F (shift t g) x d v = F g (post t x) d v
  cd (c : Chart) (t : ℝ) {p : V 3} : p ≠ 0 →
    ContDiffAt ℝ 1 (fun y => F (c.G y.1) y.2.1 y.2.2.1 y.2.2.2)
      (c.key 0, tx t 0, 0, p)

omit [OnAir] in
lemma fly_signal : Signal fly :=
  ⟨fun _ _ _ _ _ => fly_shift .., fun c t _ hp => ((c.scene t).takeoff hp).1⟩

omit [OnAir] in
lemma wind_signal : Signal wind :=
  ⟨fun _ _ _ _ _ => wind_shift .., fun c t _ hp => (c.scene t).cd_wind hp⟩

omit [OnAir] in
lemma sail_signal : Signal sail :=
  ⟨fun _ _ _ _ _ => sail_shift .., fun c t _ hp => ((c.scene t).launch hp).1⟩

namespace Signal

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {F : Met → V 4 → ℝ → V 3 → B}
    (h : Signal F)

include h

omit [OnAir] in
lemma code (c : Chart) (hθ : θ ↝ₛ 0) (n : Hy ℤ) (x : Hy (V 4)) (d : Hy ℝ) (v : Hy (V 3)) :
    Ev (F (c.G (c.key θ)) (post (-cycleShift n) x) d v = F (M θ) x d v) := by
  filter_upwards [c.code hθ n] with i hi
  rw [hi, h.shift_eq, post_neg_post]

lemma look {a} (hθ : θ ↝ₛ 0) (hx : Here x t) (hd : d ↝ₛ 0) (hv : v ↝ₛ a) (ha : a ≠ 0) :
    F (M θ) x d v ↝ₛ F (M 0) (tx t 0) 0 a := by
  obtain ⟨c⟩ := OnAir.chart
  obtain ⟨n, hx⟩ := hx
  rw [c.zero]
  exact (((c.decode hθ).prodMk (hx.prodMk (hd.prodMk hv))).map_nhds
    (h.cd c t ha).continuousAt).congr (h.code c hθ n ..)

lemma close {w : Hy (V 3)} {d' : Hy ℝ}
    (k : Ticket θ x d v) (he : e ≺ 1)
    (hp : θ ≋[e] φ) (hy : x ≋[e] y) (hd : d ≋[e] d') (hv : v ≋[e] w) :
    F (M θ) x d v ≋[e] F (M φ) y d' w := by
  obtain ⟨c⟩ := OnAir.chart
  obtain ⟨t, n, hx⟩ := k.center.here
  obtain ⟨a, ha, ha'⟩ := near_app k.weight
  have hφ := hp.near k.tune he
  have hb := (c.decode k.tune).prodMk (hx.prodMk (k.short.prodMk ha))
  have hg := (hp.cd k.tune hφ c.cd).pair ((hy.postV (-cycleShift n)).pair (hd.pair hv))
  exact (hg.cd hb (hg.near hb he) (h.cd c t ha')).congr
    (h.code c k.tune n ..) (h.code c hφ n ..)

lemma frozen (k : Ticket θ x d v) :
    F (M θ) x d v ≋[d] F (M θ) x 0 v :=
  h.close k k.short.sh0 .rfl .rfl .origin .rfl

lemma smooth (k : Ticket θ x d v) :
    Ev (ContDiffAt ℝ 1 (fun y => F (M y.1) y.2.1 y.2.2.1 y.2.2.2) (θ, x, d, v)) := by
  obtain ⟨c⟩ := OnAir.chart
  obtain ⟨t, n, hx⟩ := k.center.here
  obtain ⟨a, ha, ha'⟩ := near_app k.weight
  have hb := (c.decode k.tune).prodMk (hx.prodMk (k.short.prodMk ha))
  filter_upwards [hb.ev ((h.cd c t ha').eventually (by decide)),
    k.tune.ev (c.cd.eventually (by decide)), k.tune.ev c.good.eventually_nhds]
    with i hi hc he
  have hm : ContDiffAt ℝ 1 (fun y => (c.key y.1, post (-cycleShift n) y.2.1, y.2.2))
      (θ, x, d, v) :=
    (contDiffAt_fst.shopAt hc (x := (θ, x, d, v))).prodMk
      ((contDiffAt_snd.fst.add contDiffAt_const).prodMk contDiffAt_snd.snd)
  apply (hm.shopAt hi).congr_of_eventuallyEq
  filter_upwards [(continuous_fst.tendsto (θ, x, d, v)).eventually he] with y hy
  rw [← hy n, h.shift_eq, post_neg_post]

end Signal

lemma Here.wind {a} (hx : Here x t) (hθ : θ ↝ₛ 0) (hd : d ↝ₛ 0)
    (hv : v ↝ₛ a) (ha : a ≠ 0) :
    wind (M θ) x d v ↝ₛ Bichar.vel (hub t) a := by
  have h := wind_signal.look hθ hx hd hv ha
  rw [wind_zero] at h
  exact h

lemma Here.ice {a} (hx : Here x t) (hθ : θ ↝ₛ 0) (hd : d ↝ₛ 0)
    (hv : v ↝ₛ a) (ha : a ≠ 0) :
    sail (M θ) x d v ↝ₛ ice (hub t) a := by
  have h := sail_signal.look hθ hx hd hv ha
  rwa [sail_zero (plumb t) ha] at h

namespace Ticket

variable (k : Ticket θ x d v)
include k

lemma flight : Ev (air (M θ) x d v) := by
  obtain ⟨c⟩ := OnAir.chart
  obtain ⟨t, n, hx⟩ := k.center.here
  obtain ⟨a, ha, ha'⟩ := near_app k.weight
  have hb := (c.decode k.tune).prodMk (hx.prodMk (k.short.prodMk ha))
  filter_upwards [hb.ev ((c.scene t).takeoff ha').2, c.code k.tune n] with i hi he
  rwa [he, air_shift, post_neg_post] at hi

lemma green : Ev (Green (M θ) x d v) := by
  obtain ⟨c⟩ := OnAir.chart
  obtain ⟨t, n, hx⟩ := k.center.here
  obtain ⟨a, ha, ha'⟩ := near_app k.weight
  have hb := (c.decode k.tune).prodMk (hx.prodMk (k.short.prodMk ha))
  filter_upwards [hb.ev ((c.scene t).green ha'), c.code k.tune n] with i hi he
  rw [he] at hi
  simpa only [post_neg_post] using hi.unshift

lemma wind_weight : ‖wind (M θ) x d v‖ ≐ 1 := by
  obtain ⟨t, hx⟩ := k.center.here
  obtain ⟨a, ha, ha'⟩ := near_app k.weight
  exact (hx.wind k.tune k.short ha ha').shS ((plumb t).vel_ne ha')

lemma blown_close : wind (M θ) x d v ≋[d] Bichar.vel (M θ x) v :=
  (wind_signal.frozen k).trans (.of_eq (.of_forall (wind_zero ..)))

lemma fly_close : fly (M θ) x d v ≋[d] (sp x, v) :=
  (fly_signal.frozen k).trans (.of_eq (.of_forall (fly_zero ..)))

lemma frozen : sail (M θ) x d v ≋[d] ice (M θ x) v := by
  obtain ⟨a, ha, ha'⟩ := near_app k.weight
  apply (sail_signal.frozen k).trans
  apply Close.of_eq
  filter_upwards [k.center.plumb_at k.tune, ha.ev_ne (.const 0) ha'] with i hi hv using sail_zero hi hv

end Ticket

structure Bright (s : Hy Stroke) : Prop where
  r : s.r ≐ 1
  pos : Ev (0 < s.r)
  i : ‖s.i‖ ≲ 1
  j : ‖s.j‖ ≲ 1
  i0 : s.i 0 ≐ 1
  j0 : s.j 0 ≐ 1
  p : ‖s.p‖ ≐ 1
  q : ‖s.q‖ ≐ 1

lemma Ticket.bright (k : Ticket θ x d v) : Bright (sail (M θ) x d v) := by
  obtain ⟨t, hx⟩ := k.center.here
  obtain ⟨a, ha, ha'⟩ := near_app k.weight
  have h := hx.ice k.tune k.short ha ha'
  have hp := (plumb t).pull_ne ha'
  have hp' : (ice (hub t) a).p ≠ 0 := by rwa [ice_p]
  have hr := (plumb t).pos ha'
  have hi := (plumb t).wav_pos hp
  exact ⟨h.fst.shA hr.ne', h.fst.ev_pos hr,
    h.snd.fst.shB, h.snd.snd.shB, (h.snd.fst.apply 0).shA hi.ne',
    (h.snd.snd.apply 0).shA hi.ne',
    h.snd.fst.shSp.shS hp', h.snd.snd.shSp.shS hp'⟩

lemma Here.reverse {a} (hx : Here x t) (hθ : θ ↝ₛ 0) (hd : d ↝ₛ 0)
    {w : Hy (V 3)} (hv : v ↝ₛ a) (hw : w ↝ₛ a) (ha : a ≠ 0)
    (he : Ev (fan (M θ) x d w = v)) :
    Ev ((sail (M θ) x d v).r = height (M θ x) w ∧
        (sail (M θ) x d v).p = puller (M θ x) w) := by
  obtain ⟨c⟩ := OnAir.chart
  obtain ⟨n, hx⟩ := hx
  have hb := ((c.decode hθ).prodMk (hx.prodMk (hd.prodMk hv))).prodMk hw
  filter_upwards [hb.ev ((c.scene t).launch ha).2.2, c.code hθ n, he] with i hi heq he'
  rw [heq, fan_shift, helm_shift, post_neg_post] at hi
  rw [sail, hi he']; exact ⟨rfl, sp_wav ..⟩
end

/-! ## Some estimate helpers -/

section
variable {E : Type} [NormedAddCommGroup E] {x y : Hy E}

lemma same_norm_of_gap (hd : ‖y - x‖ ≺ ‖x‖) : ‖y‖ ≐ ‖x‖ := by
  have h : Ev (|‖y‖ - ‖x‖| ≤ ‖y - x‖) := .of_forall (abs_norm_sub_norm_le ..)
  ugrow [hd, h]

lemma same_gap (hd : ‖y - x‖ ≺ ‖x‖) {d} (hx : ‖x‖ ≐ d) : ‖y‖ ≐ d :=
  (same_norm_of_gap hd).trans hx

lemma Close.same {e d} (h : x ≋[e] y) (he : e ≺ d) (hx : ‖x‖ ≐ d) : ‖y‖ ≐ d :=
  same_gap (h.symm.est.trans_strict (he.trans_bound hx.2)) hx

end

section
variable {x y : Hy ℝ}

lemma near_num (hx : x ≲ 1) : ∃ b, x ↝ₛ b :=
  near_shadow (by simpa only [Real.norm_eq_abs] using hx.abs)

lemma near_unit (hx : x ≐ 1) : ∃ b, x ↝ₛ b ∧ b ≠ 0 := by
  obtain ⟨b, hb⟩ := near_num hx.1
  exact ⟨b, hb, by rintro rfl; exact hb.sh0 hx.2⟩

end

/-! ## Comparing endpoints -/

structure Hop (θ d : Hy ℝ) (x y : Hy (V 4)) : Prop where
  tune : θ ↝ₛ 0
  center : Central x
  short : d ↝ₛ 0
  pos : Ev (0 < d)
  size : ‖sp (y - x)‖ ≐ d

section
variable {θ φ d e : Hy ℝ} {x y x' y' : Hy (V 4)}

lemma Close.throw (hx : x ≋[e] x') (hy : y ≋[e] y') (d : Hy ℝ) :
    throwV d x y ≋[d⁻¹ * e] throwV d x' y' :=
  (hy.sub hx).spV.scale Bound.rfl

namespace Hop
open SmoothBranching.Extensions

variable (k : Hop θ d x y)
include k

lemma ticket : Ticket θ x d (throwV d x y) := by
  refine ⟨k.tune, k.center, k.short, ?_⟩
  simp only [throwV, norm_smul, Real.norm_eq_abs]
  ugrow [k.pos, k.size]

lemma move (he : e ≺ d)
    (hp : θ ≋[d⁻¹ * e] φ) (hx : x ≋[e] x') (hy : y ≋[e] y') : Hop φ d x' y' :=
  ⟨hp.near k.tune (by ugrow [he]), hx.spV.near k.center (he.trans k.short.sh0),
   k.short, k.pos, (hy.sub hx).spV.same he k.size⟩

variable [Radio] [OnAir]

lemma bright : Bright (serve (M θ) d x y) := k.ticket.bright

lemma solves (he : Ev (late (M θ) d x y = 0)) :
    Ev ((serve (M θ) d x y).Solves (M θ) x y) := by
  filter_upwards [k.ticket.green, k.pos, he] with i hi hp he' using green_exact hi hp.ne' he'

lemma stable (he : e ≺ d)
    (hp : θ ≋[d⁻¹ * e] φ) (hx : x ≋[e] x') (hy : y ≋[e] y') :
    serve (M θ) d x y ≋[d⁻¹ * e] serve (M φ) d x' y' :=
  sail_signal.close k.ticket (by ugrow [he]) hp
    (hx.mono (by ugrow [k.short.sh0, k.pos])) .rfl (hx.throw hy d)

lemma late_close (he : e ≺ d)
    (hp : θ ≋[d⁻¹ * e] φ) (hx : x ≋[e] x') (hy : y ≋[e] y') :
    late (M θ) d x y ≋[e] late (M φ) d x' y' :=
  (hy.compV 0).sub ((hx.compV 0).add
    (((k.stable he hp hx hy).fst.scale (Bound.refl d)).mono (by ugrow [])))

lemma late_smooth :
    Ev (ContDiffAt ℝ 1 (fun i => late (M i.1) d i.2.1 i.2.2) (θ, x, y)) := by
  filter_upwards [sail_signal.smooth k.ticket] with i hi
  have hs : ContDiffAt ℝ 1 Prod.snd (θ, x, y) := contDiffAt_snd
  have hv : ContDiffAt ℝ 1 (fun i => throwV d i.2.1 i.2.2) (θ, x, y) :=
    (contDiffAt_const (c := d⁻¹)).smul ((hs.snd.sub hs.fst).sp)
  have hu := (contDiffAt_fst.prodMk (hs.fst.prodMk
    ((contDiffAt_const (c := d)).prodMk hv))).shopAt hi
  exact hs.snd.shopTick.sub (hs.fst.shopTick.add (contDiffAt_const.mul hu.fst))

end Hop

@[elab_without_expected_type]
lemma dot_est {n} {u v : Hy (V n)} (hu : ‖u‖ ≲ d) (hv : ‖v‖ ≲ e) :
    u ⬝ᵥ v ≲ d * e := by
  obtain ⟨C, _, h⟩ := (isBoundedBilinearMap_dotProduct (n := Fin n)).bound
  refine Bound.trans (.of_at C (.of_forall ?_)) (hu.mul hv)
  intro
  rw [abs_mul, abs_norm, abs_norm, ← mul_assoc]
  exact h u v

@[elab_without_expected_type]
lemma Close.dot_left {n} {u v z : Hy (V n)} (h : u ≋[d] v) (hz : ‖z‖ ≲ e) :
    u ⬝ᵥ z ≋[d * e] v ⬝ᵥ z := by
  simpa only [real, ← sub_dotProduct] using dot_est h.est hz

@[elab_without_expected_type]
lemma Close.mul_left {u v z : Hy ℝ} (h : u ≋[d] v) (hz : z ≲ e) :
    u * z ≋[d * e] v * z := by
  simpa only [real, ← sub_mul] using h.val.mul hz

lemma Close.walkV (h : x ≋[e] y) {t : Hy ℝ} (ht : t ≲ 1) :
    x ≋[e] walk x y t := by
  have hz : 0 ≋[e] y - x := h.like (.of_forall (zero_sub _ |>.trans (neg_sub ..)))
  simpa only [walk, add_zero, smul_zero, one_mul] using
    ((Close.refl x).add (hz.scale ht))

section
variable [Radio] [OnAir]

/-- Two-point estimate for defect with coefficients at nominal endpoints `x y`.
Neighborhood scale `e`; the endpoints we're comparing are closer on scale `s`. -/
lemma Hop.two_point {X Y X' Y' : Hy (V 4)} {s : Hy ℝ} (k : Hop θ d x y)
    (he : e ≺ d) (hp : θ ≋[d⁻¹ * e] φ)
    (hx : x ≋[e] X) (hy : y ≋[e] Y) (hs : s ≲ e)
    (hx' : X ≋[s] X') (hy' : Y ≋[s] Y') :
    (serve (M θ) d x y).j 0 * (late (M φ) d X' Y' - late (M φ) d X Y)
      ≋[d⁻¹ * e * s]
      (serve (M θ) d x y).j ⬝ᵥ (Y' - Y) - (serve (M θ) d x y).i ⬝ᵥ (X' - X) := by
  have aux {t : Hy ℝ} (ht : Ev (t ∈ Icc 0 1)) :
      x ≋[e] walk X X' t ∧ y ≋[e] walk Y Y' t := by
    obtain ⟨_, _, hh⟩ := near_of_isCompact isCompact_Icc ht
    exact ⟨hx.trans ((hx'.walkV hh.shR).mono hs), hy.trans ((hy'.walkV hh.shR).mono hs)⟩
  have hg : Ev (∀ t ∈ Icc 0 1, Green (M φ) (walk X X' t) d
      (throwV d (walk X X' t) (walk Y Y' t))) := by
    ship (t ht)
    exact (k.move he hp (aux ht).1 (aux ht).2).ticket.green
  have hmm := (k.pos.and hg).mono fun hi => mean_late hi.1.ne' hi.2
  obtain ⟨t, ht⟩ := ev_exists.mp hmm
  have hw := k.stable he hp (aux ht.left).1 (aux ht.left).2
  have hl := ((k.move he hp hx hy).late_close (hs.trans_strict he) .rfl hx' hy').symm.val
  have hL := (hw.snd.snd.compV 0).mul_left hl
  have hR := (hw.snd.snd.dot_left hy'.symm.est).sub (hw.snd.fst.dot_left hx'.symm.est)
  exact hL.trans ((Close.of_eq ht.right).trans hR.symm)

end

/-! ## Rigidity of any short join -/

def lag (x y : V 4) := y 0 - x 0

def Link (g : Met) (x y : V 4) : Prop :=
  x 0 ≤ y 0 ∧ ∃ p : V 3, Lives g (x 0) (sp x, p) (y 0) ∧
    (ray g (x 0) (sp x, p) (y 0)).1 = sp y

lemma Link.shift_eq (g t x y) :
    Link (shift t g) x y ↔ Link g (post t x) (post t y) := by
  simp only [Link, post_time, post_sp, lives_shift, ray_shift, add_le_add_iff_right]

lemma Link.normed {g : Met} {x y} (h : Link g x y) :
    ∃ p : V 3, ‖p‖ = 1 ∧ sp (y - x) = lag x y • wind g x (lag x y) p := by
  obtain ⟨p, hl, he⟩ := h.2
  have hp : p ≠ 0 := hl.start.2
  have hp' := norm_pos_iff.mpr hp
  have ht : x 0 + lag x y = y 0 := add_sub_cancel ..
  have ha : air g x (lag x y) p := by rwa [air, ht]
  exact ⟨‖p‖⁻¹ • p, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp'.ne'],
    by rw [wind_smul (inv_pos.mpr hp'), blown ha, fly, ht, he, sp_sub]⟩

section
variable [Radio]

structure Fleeting (θ : Hy ℝ) (x y : Hy (V 4)) : Prop where
  tune : θ ↝ₛ 0
  center : Central x
  short : lag x y ↝ₛ 0
  link : Ev (Link (M θ) x y)

namespace Fleeting
variable (h : Fleeting θ x y)
include h

lemma wind_exists : ∃ p : Hy (V 3),
    Ticket θ x (lag x y) p ∧ Ev (sp (y - x) = lag x y • wind (M θ) x (lag x y) p) := by
  have hb := h.link.mono fun hi => hi.normed
  obtain ⟨p, hp⟩ := ev_exists.mp hb
  refine ⟨p, ⟨h.tune, h.center, h.short, ?_⟩, hp.right⟩
  ugrow [hp.left]

variable [OnAir]

lemma speed : ‖sp (y - x)‖ ≐ lag x y := by
  obtain ⟨p, k, he⟩ := h.wind_exists
  have hh : Ev (‖sp (y - x)‖ = |lag x y| * ‖wind (M θ) x (lag x y) p‖) := by
    filter_upwards [he] with i hi
    rw [hi, norm_smul, Real.norm_eq_abs]
  ugrow [hh, k.wind_weight]

lemma hook (hd : Ev (0 < d)) (hs : lag x y ≐ d)
    {p : Hy (V 3)} (k : Ticket θ x (lag x y) p)
    (he : Ev (sp (y - x) = lag x y • wind (M θ) x (lag x y) p)) :
    Ev (lag x y = d * (serve (M θ) d x y).r ∧
      dir (serve (M θ) d x y).p = dir p) := by
  let r : Hy ℝ := d⁻¹ * lag x y
  let w : Hy (V 3) := r • Bichar.vel (M θ x) p
  obtain ⟨t, hx⟩ := k.center.here
  obtain ⟨p₀, hp, hp₀⟩ := near_app k.weight
  obtain ⟨c, hr, hc⟩ := near_unit (x := r) (by unfold r; ugrow [hs, hd])
  have hv := (((hx.m_look h.tune).prodMk hp).map_nhds
    (cd_vel (n := 1) (plumb t).sliced hp₀).continuousAt)
  have hw := hr.smul hv
  have h0 := smul_ne_zero hc ((plumb t).vel_ne hp₀)
  have ht : Ev (r • wind (M θ) x (lag x y) p = throwV d x y) := by
    filter_upwards [he] with i hi
    rw [throwV, hi, smul_smul]
  have ht' := (hr.smul (hx.wind h.tune h.short hp hp₀)).congr ht
  have hlag : Ev (d * r = lag x y) := hd.mono fun hi => mul_inv_cancel_left₀ hi.ne' _
  have hr0 : Ev (0 < r) := by
    have hb : Ev (0 ≤ lag x y) := h.link.mono fun hi => sub_nonneg.mpr hi.1
    unfold r; ugrow [hb, hs, hd]
  have hf : Ev (fan (M θ) x d w = throwV d x y ∧ height (M θ x) w = r) := by
    filter_upwards [h.center.plumb_at h.tune, hp.ev_ne (.const 0) hp₀, hr0, hlag, ht]
      with i hm hpi hi hli hti
    obtain ⟨h1, h2⟩ := hm.recognize hpi hi d
    rw [hli, hti] at h1
    exact ⟨h1, h2⟩
  have hd' := near_zero_iff.mpr (hs.2.trans_strict h.short.sh0)
  have hb := hx.reverse h.tune hd' ht' hw h0 hf.left
  filter_upwards [hb, hf.right, hlag, h.center.plumb_at h.tune, hr0,
    hp.ev_ne (.const 0) hp₀] with i hi hfi hli hm hr' hp'
  rw [serve, hi.1, hi.2, hfi, hli]
  have hw' : w ≠ 0 := smul_ne_zero hr'.ne' (hm.vel_ne hp')
  have e := hm.vel_pull hw'
  rw [hfi] at e
  exact ⟨rfl, (vel_eq_iff hm.sliced (hm.pull_ne hw') hp').mp
    (smul_right_injective _ hr'.ne' e)⟩

lemma caught (hd : Ev (0 < d)) (hs : lag x y ≐ d) :
    Ev (lag x y = d * (serve (M θ) d x y).r) := by
  obtain ⟨p, k, he⟩ := h.wind_exists
  exact (h.hook hd hs k he).left

/-- Two short links with nearby endpoints on scale `d`. If the change of spatial
displacement is of lower order, so is the change of lag. -/
lemma collision (h' : Fleeting φ x' y')
    (hx : x ≋[d] x') (hp : θ ≋[d] φ) (hz : ‖sp (y' - x') - sp (y - x)‖ ≺ d) :
    lag x' y' - lag x y ≺ d := by
  by_cases hl : lag x y ≺ d
  · have hb := h.speed.1.trans_strict hl
    have hc : Ev (‖sp (y' - x')‖ ≤ ‖sp (y' - x') - sp (y - x)‖ + ‖sp (y - x)‖) :=
      .of_forall (norm_le_norm_sub_add ..)
    ugrow [hl, hb, hz, hc, h'.speed]
  have hl' : d ≲ lag x y := of_not_not hl
  have hgap := hz.trans_bound (hl'.trans h.speed.2)
  have hs := (same_norm_of_gap hgap).trans h.speed
  have hs' : lag x' y' ≐ lag x y := ⟨h'.speed.2.trans hs.1, hs.2.trans h'.speed.1⟩
  have hb : Ev (0 < lag x y) := by
    have hb : Ev (0 ≤ lag x y) := h.link.mono fun hi => sub_nonneg.mpr hi.1
    ugrow [hb, hl', hz]
  have hk : Hop θ (lag x y) x y := ⟨h.tune, h.center, h.short, hb, h.speed⟩
  let e : Hy ℝ := (lag x y)⁻¹ * ‖sp (y' - x') - sp (y - x)‖
  have hv : throwV (lag x y) x' y' ≋[e] throwV (lag x y) x y :=
    Close.exact_dist.scale Bound.rfl
  have he : lag x y * e ≺ d := by unfold e; ugrow [hz]
  let f : Hy ℝ := |d| + |e|
  have hdf : d ≲ f := by unfold f; ugrow []
  have hef : e ≲ f := by unfold f; ugrow []
  have hf : lag x y * f ≺ d := by unfold f; ugrow [h.short.sh0, he, hz]
  have hf' : f ≺ 1 := by ugrow [hf, hl']
  have hm := (sail_signal.close hk.ticket hf' (hp.mono hdf) (hx.mono hdf)
    .rfl (hv.symm.mono hef))
  have hm' : (serve (M φ) (lag x y) x' y').r - (serve (M θ) (lag x y) x y).r ≲ f :=
    hm.symm.fst.val
  have hn := ((Bound.refl (lag x y)).mul hm').trans_strict hf
  apply (Bound.of_ev_eq ?_).trans_strict hn
  filter_upwards [h.caught hb ⟨Bound.rfl, Bound.rfl⟩, h'.caught hb hs'] with i hi hi'
  rw [mul_sub, ← hi', ← hi]

end Fleeting
end
end

/-! ## Pair correction

Two adjacent desired legs, nearly working but with small defects, can be
made exact by displacing the common end (or, more precisely, the two
ends near the common corner, displacing both by exactly the same amount).
Use dual vectors computed only once at nominal endpoints. Contracting
iteration will find the correction. We spell out also continuity under
perturbation, while all estimates are in force.
-/

structure Winch where
  d : ℝ
  S : ℝ
  a : ℝ
  b : ℝ
  u : V 4
  v : V 4

namespace Winch

variable (w : Winch)

def move (p : ℝ × ℝ) := p.1 • w.u + p.2 • w.v

@[simp] lemma move_zero : w.move 0 = 0 := by simp [move]

lemma move_sub (p q) : w.move (p - q) = w.move p - w.move q := by
  simp only [move, Prod.fst_sub, Prod.snd_sub, sub_smul]
  abel

def left (g : Met) (x y : V 4) (p) :=
  w.a * late g w.d x (y + w.move p)

def right (g : Met) (y z : V 4) (p) :=
  w.b * late g w.d (y + w.move p) z

def turn (g : Met) (x y y' z : V 4) (p) :=
  (p.1 - w.left g x y p, p.2 + w.right g y' z p)

def halt (g : Met) (x y y' z : V 4) :=
  Classical.epsilon fun p => ‖p‖ ≤ w.S ∧ w.turn g x y y' z p = p

def patch (g x y y' z) := w.move (w.halt g x y y' z)

lemma patch_shift (g x y y' z t) :
    w.patch (shift t g) x y y' z = w.patch g (post t x) (post t y) (post t y') (post t z) := by
  simp only [patch, halt, turn, left, right, late_shift, post_add]

private lemma compact_halt {f : ℝ × ℝ → ℝ × ℝ} {S : ℝ} (hS : 0 ≤ S)
    (h0 : ‖f 0‖ ≤ S / 2)
    (hl : ∀ p q, ‖p‖ ≤ S → ‖q‖ ≤ S → ‖f p - f q‖ ≤ ‖p - q‖ / 2) :
    ∃ p, ‖p‖ ≤ S ∧ f p = p := by
  let K : Set (ℝ × ℝ) := {p | ‖p‖ ≤ S}
  have hc : IsCompact K := by
    simpa only [Metric.closedBall, dist_zero_right] using isCompact_closedBall (0 : ℝ × ℝ) S
  have hm : ‖(0 : ℝ × ℝ)‖ ≤ S := by rwa [norm_zero]
  have hf : LipschitzOnWith 1 f K := by
    refine LipschitzOnWith.of_dist_le_mul fun p hp q hq => ?_
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using (hl p q hp hq).trans
      (half_le_self (norm_nonneg _))
  obtain ⟨p, hp, he⟩ := hc.exists_isMinOn ⟨0, hm⟩ (hf.continuousOn.sub continuousOn_id).norm
  have hp' : ‖f p‖ ≤ S :=
    (norm_le_norm_sub_add (f p) (f 0)).trans (by
      have hb := hl p 0 hp hm
      rw [sub_zero] at hb
      linarith only [hb, h0, show ‖p‖ ≤ S from hp])
  have he' : ‖f p - p‖ ≤ ‖f (f p) - f p‖ := he hp'
  by_cases h : f p = p
  · exact ⟨p, hp, h⟩
  exact False.elim ((half_lt_self (norm_pos_iff.mpr (sub_ne_zero.mpr h))).not_ge
    (he'.trans (hl _ _ hp' hp)))

variable [Radio]

structure Ready (θ : ℝ) (x y y' z : V 4) : Prop where
  nonneg : 0 ≤ w.S
  scales : w.a ≠ 0 ∧ w.b ≠ 0
  start : ‖w.turn (M θ) x y y' z 0‖ ≤ w.S / 2
  lip (p q) : ‖p‖ ≤ w.S → ‖q‖ ≤ w.S →
    ‖w.turn (M θ) x y y' z p - w.turn (M θ) x y y' z q‖ ≤ ‖p - q‖ / 2
  cont (p) : ‖p‖ ≤ w.S →
    ContinuousAt (fun i => w.turn (M i.1) i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2 p) (θ, x, y, y', z)

namespace Ready
variable {w} {θ x y y' z} (h : w.Ready θ x y y' z)
include h

lemma halted :
    ‖w.halt (M θ) x y y' z‖ ≤ w.S ∧
    w.turn (M θ) x y y' z (w.halt (M θ) x y y' z) = w.halt (M θ) x y y' z :=
  Classical.epsilon_spec (compact_halt h.nonneg h.start h.lip)

lemma exact_pair :
    late (M θ) w.d x (y + w.patch (M θ) x y y' z) = 0 ∧
    late (M θ) w.d (y' + w.patch (M θ) x y y' z) z = 0 := by
  have h1 := congrArg Prod.fst h.halted.2
  have h2 := congrArg Prod.snd h.halted.2
  simp only [turn, left, right, sub_eq_self, add_eq_left, mul_eq_zero, h.scales.1, h.scales.2,
    false_or] at h1 h2
  exact ⟨h1, h2⟩

lemma speed {p} (hp : ‖p‖ ≤ w.S) :
    dist (w.halt (M θ) x y y' z) p ≤ 2 * dist (w.turn (M θ) x y y' z p) p := by
  have ht := dist_triangle (w.halt (M θ) x y y' z) (w.turn (M θ) x y y' z p) p
  have hd := h.lip _ p h.halted.1 hp
  rw [← dist_eq_norm, h.halted.2, ← dist_eq_norm] at hd
  linarith only [ht, hd]

end Ready

lemma continuous_patch :
    ContinuousOn (fun i : ℝ × V 4 × V 4 × V 4 × V 4 => w.patch (M i.1) i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2)
      {i | w.Ready i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2} := by
  let K := {i : ℝ × V 4 × V 4 × V 4 × V 4 | w.Ready i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2}
  let f := fun i : ℝ × V 4 × V 4 × V 4 × V 4 => w.halt (M i.1) i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2
  have hf : ContinuousOn f K := by
    rintro ⟨θ, x, y, y', z⟩ (h : w.Ready ..)
    have hc := h.cont _ h.halted.1
    have ht := ((hc.continuousWithinAt (s := K)).tendsto.dist
      (tendsto_const_nhds (x := w.halt (M θ) x y y' z))).const_mul 2
    dsimp only at ht
    rw [h.halted.2, dist_self, mul_zero] at ht
    refine tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht)
    filter_upwards [self_mem_nhdsWithin] with _ hi using Ready.speed hi h.halted.1
  exact (hf.fst.smul continuousOn_const).add (hf.snd.smul continuousOn_const)

end Winch

structure DualBasis (i j u v : V 4) : Prop where
  iu : i ⬝ᵥ u = 1
  iv : i ⬝ᵥ v = 0
  ju : j ⬝ᵥ u = 0
  jv : j ⬝ᵥ v = 1

variable [Radio]

/-- Regime for repairing a pair.
`x,y,z` are nominal data. `L` controls size of the dual basis and
`e` is a neighborhood scale. -/
structure Repair (w : Hy Winch) (L e : Hy ℝ)
    (x y z : Hy (V 4)) (θ : Hy ℝ) (X Y Y' Z : Hy (V 4)) : Prop where
  left : Hop 0 w.d x y
  right : Hop 0 w.d y z
  pos : Ev (0 < w.S)
  a : Ev (w.a = (serve (M 0) w.d x y).j 0)
  b : Ev (w.b = (serve (M 0) w.d y z).j 0)
  dual : Ev (DualBasis (serve (M 0) w.d x y).j (serve (M 0) w.d y z).i w.u w.v)
  u : ‖w.u‖ ≲ L
  v : ‖w.v‖ ≲ L
  small : e ≺ w.d
  gap : L * e ≺ w.d
  margin : L * w.S ≲ e
  tx : x ≋[e] X
  ty : y ≋[e] Y
  ty' : y ≋[e] Y'
  tz : z ≋[e] Z
  tune : 0 ≋[w.d⁻¹ * e] θ
  lateLeft : late (M θ) w.d X Y ≺ w.S
  lateRight : late (M θ) w.d Y' Z ≺ w.S

namespace Repair

variable {w : Hy Winch} {L e θ : Hy ℝ} {x y z X Y Y' Z : Hy (V 4)}
variable (h : Repair w L e x y z θ X Y Y' Z)
include h

lemma twist {p q : Hy (ℝ × ℝ)} {s : Hy ℝ} (hp : p ≋[s] q) :
    w.move p ≋[L * s] w.move q :=
  ((hp.fst.smul_right h.u).add (hp.snd.smul_right h.v)).mono
    (Bound.of_ev_eq (.of_forall (mul_comm ..)))

lemma twist_size {p : Hy (ℝ × ℝ)} (hp : ‖p‖ ≲ w.S) : ‖w.move p‖ ≲ L * w.S := by
  have g := h.twist (Close.at_zero.mpr hp)
  simp only [Winch.move_zero] at g
  exact Close.at_zero.mp g

lemma inside {p : Hy (ℝ × ℝ)} (hp : ‖p‖ ≲ w.S) {V : Hy (V 4)} (hv : y ≋[e] V) :
    y ≋[e] V + w.move p := by
  have g := ((Close.at_zero.mpr (h.twist_size hp)).mono h.margin).symm
  simpa only [add_zero] using hv.add g

lemma left' {p : Hy (ℝ × ℝ)} (hp : ‖p‖ ≲ w.S) : Hop θ w.d X (Y + w.move p) :=
  h.left.move h.small h.tune h.tx (h.inside hp h.ty)

lemma right' {p : Hy (ℝ × ℝ)} (hp : ‖p‖ ≲ w.S) : Hop θ w.d (Y' + w.move p) Z :=
  h.right.move h.small h.tune (h.inside hp h.ty') h.tz

variable [OnAir]

lemma residual {p q : Hy (ℝ × ℝ)} (hp : ‖p‖ ≲ w.S) (hq : ‖q‖ ≲ w.S) :
    w.turn (M θ) X Y Y' Z p ≋[w.d⁻¹ * e * (L * ‖p - q‖)] w.turn (M θ) X Y Y' Z q := by
  have hs : L * ‖p - q‖ ≲ e :=
    ((Bound.refl L).mul (((Close.at_zero.mpr hp).trans
      (Close.at_zero.mpr hq).symm).est)).trans h.margin
  have hd := (h.twist (Close.exact_dist (x := p) (y := q))).symm
  have hl := h.left.two_point h.small h.tune h.tx (h.inside hq h.ty) hs .rfl
    ((Close.refl Y).add hd)
  have hr := h.right.two_point h.small h.tune (h.inside hq h.ty') h.tz hs
    ((Close.refl Y').add hd) .rfl
  unfold Winch.turn
  have i : p.1 - w.left (M θ) X Y p ≋[w.d⁻¹ * e * (L * ‖p - q‖)] q.1 - w.left (M θ) X Y q := by
    apply hl.symm.like
    filter_upwards [h.a, h.dual] with i hi g
    rw [sub_self, dotProduct_zero, sub_zero, add_sub_add_left_eq_sub,
      ← Winch.move_sub, Winch.move.eq_def w (p - q), dotProduct_add, dotProduct_smul,
      dotProduct_smul, g.iu, g.iv,
      smul_eq_mul, mul_one, smul_zero, add_zero, Prod.fst_sub, ← hi, mul_sub]
    exact sub_sub_sub_comm ..
  have j : p.2 + w.right (M θ) Y' Z p ≋[w.d⁻¹ * e * (L * ‖p - q‖)] q.2 + w.right (M θ) Y' Z q := by
    apply hr.like
    filter_upwards [h.b, h.dual] with i hi g
    rw [sub_self, dotProduct_zero, add_sub_add_left_eq_sub,
      ← Winch.move_sub, Winch.move.eq_def w (p - q), dotProduct_add, dotProduct_smul,
      dotProduct_smul, g.ju, g.jv,
      smul_zero, smul_eq_mul, mul_one, zero_add, Prod.snd_sub, ← hi, mul_sub]
    rw [add_sub_add_comm, zero_sub, sub_neg_eq_add, add_comm]
    rfl
  exact i.pair j

lemma scales : w.a ≐ 1 ∧ w.b ≐ 1 :=
  ⟨by ugrow [h.a, h.left.bright.j0], by ugrow [h.b, h.right.bright.j0]⟩

lemma start : Ev (‖w.turn (M θ) X Y Y' Z 0‖ ≤ w.S / 2) := by
  have L : Ev (|w.a * late (M θ) w.d X Y| ≤ w.S / 2) := by
    ugrow [h.scales.1, h.lateLeft, h.pos]
  have R : Ev (|w.b * late (M θ) w.d Y' Z| ≤ w.S / 2) := by
    ugrow [h.scales.2, h.lateRight, h.pos]
  filter_upwards [L, R] with i hl hr
  simpa only [Winch.turn, Winch.left, Winch.right, Winch.move_zero, add_zero, Prod.fst_zero,
    zero_sub, Prod.snd_zero, zero_add, Prod.norm_def, norm_neg, Real.norm_eq_abs] using max_le hl hr

lemma ready : Ev (w.Ready θ X Y Y' Z) := by
  have hl : Ev (∀ p q, ‖p‖ ≤ w.S → ‖q‖ ≤ w.S →
      ‖w.turn (M θ) X Y Y' Z p - w.turn (M θ) X Y Y' Z q‖ ≤ ‖p - q‖ / 2) := by
    ship (p q hp hq)
    have g := h.residual (p := p) (q := q) (by ugrow [hp]) (by ugrow [hq])
    ugrow [g.est, h.gap]
  have hc : Ev (∀ p, ‖p‖ ≤ w.S →
      ContinuousAt (fun i => w.turn (M i.1) i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2 p)
        (θ, X, Y, Y', Z)) := by
    ship (p hp)
    have hb : ‖p‖ ≲ w.S := by ugrow [hp]
    filter_upwards [(h.left' hb).late_smooth, (h.right' hb).late_smooth] with i hi hj
    have f : ContDiffAt ℝ 1 Prod.fst (θ, X, Y, Y', Z) := contDiffAt_fst
    have c : ContDiffAt ℝ 1 (fun _ => w.move p) (θ, X, Y, Y', Z) := contDiffAt_const
    have l := (f.prodMk (contDiffAt_snd.fst.prodMk
      (contDiffAt_snd.snd.fst.add c))).shopAt hi
    have r := (f.prodMk ((contDiffAt_snd.snd.snd.fst.add c).prodMk
      contDiffAt_snd.snd.snd.snd)).shopAt hj
    exact (continuousAt_const.sub (continuousAt_const.mul l.continuousAt)).prodMk
      (continuousAt_const.add (continuousAt_const.mul r.continuousAt))
  have hs : Ev (w.a ≠ 0 ∧ w.b ≠ 0) := by ugrow [h.scales]
  filter_upwards [h.pos, hs, h.start, hl, hc] with i hp hi hj hk hh using ⟨hp.le, hi, hj, hk, hh⟩

lemma patched : ‖w.patch (M θ) X Y Y' Z‖ ≲ L * w.S :=
  h.twist_size (Bound.of_le (.of_forall (norm_nonneg _)) (h.ready.mono fun hi => hi.halted.1))

end Repair

end Rig.Shop

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
