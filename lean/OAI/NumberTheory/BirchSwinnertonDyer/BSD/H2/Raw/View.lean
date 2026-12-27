module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Theory
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Tits
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Maps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Mix

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2


open _root_.Filter Filter Topology Set CategoryTheory MonoidalCategory CAT

namespace Raw

variable {G : Rig} {A B C : G}

structure View (X : Raw G) [X.Geo] where
  sky : Raw G
  [geo : sky.Geo]
  [cone : sky.Conical]
  obeys {L : Law} : X.Obeys L → sky.Obeys L
  look {A : G} : sky.pt A → Direction (X.pt A)
  dist_look {A : G} (x y : sky.pt A) : dist (look x) (look y) = dist x y
  look_zero (A : G) : look (0 : sky.pt A) = 0
  look_shift {A : G} (t s : ℝ) (x : sky.pt A) :
    (look (shift s x)).flow 0 t = shift (max t 0 * s) ((look x).flow 0 t)
  look_act {A B : G} (t : ℝ) (e : A ≅ B) (x : sky.pt A) :
    (look (e ◃ x)).flow 0 t = e ◃ (look x).flow 0 t
  look_ten {A B : G} (t : ℝ) (x : sky.pt A) (y : sky.pt B) :
    (look (x ⊗ₛ y)).flow 0 t = (look x).flow 0 t ⊗ₛ (look y).flow 0 t
  look_blk {A B C : G} (t : ℝ) (s : SumFrame A B C) (x : sky.pt A) (y : sky.pt B) :
    (look s⟬x,y⟭).flow 0 t = s⟬(look x).flow 0 t, (look y).flow 0 t⟭
  tracks_sup {A : G} (x y : sky.pt A) :
    Tracks (look (x ⊔ y)) fun t => (look x).flow 0 t ⊔ (look y).flow 0 t
  tracks_inf {A : G} (x y : sky.pt A) :
    Tracks (look (x ⊓ y)) fun t => (look x).flow 0 t ⊓ (look y).flow 0 t
  tracks_proj {A B C : G} (s : SumFrame A B C) (z : sky.pt C) :
    Tracks (look (prj s z)) fun t => prj s ((look z).flow 0 t)
  tracks_restr {A B C : G} (s : SumFrame A B C) (z : sky.pt C) :
    Tracks (look (rst s z)) fun t => rst s ((look z).flow 0 t)

attribute [instance] View.geo View.cone

namespace View

variable {X : Raw G} [X.Geo] (V : X.View) {t : ℝ}

structure Perfect : Prop where
  tight : V.sky.AllTight
  surj {A : G} (D : Direction (X.pt A)) :
    Near 0 (D.flow 0 1) → ∃ x, V.look x = D

theorem speed (x : V.sky.pt A) : (V.look x).speed = dist 0 x := by
  simpa [V.look_zero] using V.dist_look 0 x

def one (x : V.sky.pt A) : X.pt A := (V.look x).flow 0 1

@[simp] theorem one_zero : V.one (0 : V.sky.pt A) = 0 := by simp [one, V.look_zero]

theorem shift_one (s : ℝ) (x : V.sky.pt A) : V.one (shift s x) = shift s (V.one x) := by
  simp [one, V.look_shift]

theorem norm_one (x : V.sky.pt A) : dist (V.one 0) (V.one x) = dist 0 x := by
  rw [one_zero, one, Direction.dist_flow_one, speed]

theorem mono (t : ℝ) (A : G) :
    Monotone (fun x : V.sky.pt A => (V.look x).flow 0 t) := by
  intro x y h
  rcases le_total t 0 with ht|ht
  · simp [Direction.start _ _ ht]
  have tr := V.tracks_sup x y
  rw [sup_eq_right.mpr h] at tr
  have ha := tr.approx 0
  have he : V.look y = ha.dir := tr.unique ha.tracks
  dsimp only
  rw [he]
  apply ge_of_tendsto (ha.project 0 ht)
  filter_upwards [eventually_ge_atTop t] with s hs
  exact ((Direction.flow_radial_div _ _ ht hs).eq_mix (in_div ht hs)).le.trans
    (mix_mono _ le_rfl le_sup_left)

theorem near_iff (x : V.sky.pt A) : Near 0 (V.one x) ↔ Near 0 x := by
  rw [← V.one_zero (A := A)]
  have m : Monotone (V.one (A := A)) := V.mono 1 A
  refine ⟨fun h => ?_, near_of_radial _ m V.shift_one 0 V.norm_one⟩
  have harea (x y : V.sky.pt A) : area (V.one x) (V.one y) ≤ area x y := by
    apply area_le_area
    intro t _
    rw [← V.shift_one]
    exact gap_map_le _ m (vol_of_radial _ V.shift_one 0 V.norm_one) ..
  apply near_iff_area_sum.mpr
  apply (area_sum_le ..).antisymm
  rw [← V.norm_one, ← h.area_sum]
  exact add_le_add (harea ..) (harea ..)

theorem vol_one (x : V.sky.pt A) : vol (V.one x) = vol x := by
  simpa using vol_of_radial _ V.shift_one 0 V.norm_one x 0

theorem mix_look (r : ℝ) (x y : V.sky.pt A) :
    V.look (mix r x y) = mix r (V.look x) (V.look y) :=
  map_mix_of_dist _ 1 (fun _ _ => by rw [V.dist_look, one_mul]) ..

theorem scale_look (r : ℝ) (x : V.sky.pt A) : V.look (scale r x) = scale r (V.look x) :=
  map_scale_of_mix _ (V.look_zero A) V.mix_look ..

theorem vol_look (ht : 0 ≤ t) (x : V.sky.pt A) : vol ((V.look x).flow 0 t) = t * vol x := by
  simpa [one, V.scale_look, Direction.scale_flow _ ht, vol_scale ht] using V.vol_one (scale t x)

end View

/-- A radial path is exactly the orbit of a direction. -/
theorem exists_direction_of_radial {P : Type*} [MetricSpace P] [Busemann P]
    [CompleteSpace P] (o : P) (f : ℝ → P)
    (h : ∀ (s t : ℝ), 0 < t → max s 0 ≤ t → f s = mix (max s 0 / t) o (f t)) :
    ∃ D : Direction P, D.flow o = f := by
  have ha : ApproxRay o f := by
    intro ε hε
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs t ht
    rw [h s t (hs.trans_le ht) (by rwa [max_eq_left hs.le]), max_eq_left hs.le,
      dist_self, zero_div]
    exact hε
  refine ⟨ha.dir, funext fun s => ?_⟩
  rw [← Direction.flow_max]
  apply tendsto_nhds_unique (ha.project o (le_max_right s 0))
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (max s 0)] with t ht
  exact h _ _ (lt_of_le_of_lt (le_max_right ..) ht) ht.le

theorem flow_max_mix {P : Type*} [MetricSpace P] [Busemann P] (D : Direction P)
    (o : P) {s t : ℝ} (h : max s 0 ≤ t) :
    D.flow o s = mix (max s 0 / t) o (D.flow o t) := by
  simpa using (D.flow_radial_div o (le_max_right ..) h).eq_mix (in_div (le_max_right ..) h)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Raw
