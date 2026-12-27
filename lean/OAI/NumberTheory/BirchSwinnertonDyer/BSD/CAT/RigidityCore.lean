module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Rigidity.Sector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT


open Set _root_.Filter Filter Topology

namespace Rigidity

variable {X : Type*} [MetricSpace X] [Busemann X] (o : X) {s t : ℝ}

def l : Ultrafilter ℝ := Ultrafilter.of atTop
theorem sub : (l : Filter ℝ) ≤ atTop := Ultrafilter.of_le _

abbrev Micro (o : X) := UL l (fun r => Zoom.zoom r o)

def microPoint (x : X) (t : ℝ) : Micro o :=
  UL.mk _ _ (fun r => Zoom.zoom r (mix (t/r) o x))

theorem rep (x : X) (ht : 0 ≤ t) :
    (microPoint o x t).Rep (fun r => Zoom.zoom r (mix (t/r) o x)) := by
  apply UL.Bd.rep
  refine ⟨t*dist o x, sub ?_⟩
  filter_upwards [eventually_gt_atTop t] with r hr
  have hr' := ht.trans_lt hr
  rw [dist_comm, Zoom.dist_zoom hr', dist_mix_left (in_div ht hr.le),
    ← mul_assoc, mul_div_cancel₀ _ hr'.ne']

theorem ray (x : X) : Ray (microPoint o x) (dist o x) := by
  intro s t hs ht
  apply tendsto_nhds_unique_of_eventuallyEq
    ((rep o x hs).dist_lim (rep o x ht)) tendsto_const_nhds
  apply sub
  filter_upwards [eventually_ge_atTop s, eventually_ge_atTop t, eventually_gt_atTop (0:ℝ)]
    with r h1 h2 hr
  rw [Zoom.dist_zoom hr, dist_mix_mix (in_div hs h1) (in_div ht h2),
    ← sub_div, abs_div, abs_of_pos hr, ← mul_assoc,mul_div_cancel₀ _ hr.ne']

def len (x y : X) (t : ℝ) : ℝ := dist (microPoint o x t) (microPoint o y t)

theorem len_dom (x y : X) (ht : 0 ≤ t) (hs : s ∈ Icc 0 1) :
    s*len o x y t ≤ t * dist (mix s o x) (mix s o y) := by
  rcases hs.1.eq_or_lt with h|h
  · subst s; simp
  apply le_of_tendsto (((rep o x ht).dist_lim (rep o y ht)).const_mul s)
  apply sub
  filter_upwards [eventually_gt_atTop (0:ℝ), eventually_ge_atTop (t/s)] with r hr h1
  rw [Zoom.dist_zoom hr]
  have hm := in_div (div_nonneg ht hr.le) ((div_le_iff₀ hr).mpr ((div_le_iff₀' h).mp h1))
  have g := dist_mix_right_le hm o (mix s o x) (mix s o y)
  rw [mix_comp hm hs,mix_comp hm hs,div_mul_cancel₀ _ h.ne'] at g
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g hr.le) h.le).trans
  exact le_of_eq (by field_simp)

theorem len_le (x y : X) : len o x y 1 ≤ dist x y := by
  simpa using len_dom o x y zero_le_one ⟨zero_le_one,le_rfl⟩

theorem len_scale (x y : X) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    s * len o x y t ≤ t * len o x y s := by
  apply ge_of_tendsto (((rep o x hs).dist_lim (rep o y hs)).const_mul t)
  apply sub
  filter_upwards [eventually_gt_atTop s] with r h
  have hr := hs.trans_lt h
  have g := mul_le_mul_of_nonneg_left (len_dom o x y ht (in_div hs h.le)) hr.le
  rw [← mul_assoc, mul_div_cancel₀ _ hr.ne'] at g
  rw [Zoom.dist_zoom hr,mul_left_comm t]
  exact g

theorem sector (x y : X) :
    Sector (microPoint o x) (microPoint o y) (dist o x) (dist o y) (len o x y 1) :=
  ⟨ray o x, ray o y, fun t ht => by
    simpa [len] using le_antisymm (len_scale o x y ht zero_le_one)
      (len_scale o x y zero_le_one ht)⟩

theorem len_opposite (x y : X) (h : dist x o + dist o y = dist x y) :
    len o x y 1 = dist x y := by
  refine (len_le ..).antisymm ?_
  apply ge_of_tendsto ((rep o x zero_le_one).dist_lim (rep o y zero_le_one))
  apply sub
  filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
  have hr' := zero_lt_one.trans_le hr
  rw [Zoom.dist_zoom hr', ← div_le_iff₀' hr']
  have hm := in_div zero_le_one hr
  have g := dist_triangle4 x (mix (1/r) o x) (mix (1/r) o y) y
  rw [dist_comm x (mix ..),dist_mix_right hm,dist_mix_right hm,
    dist_comm o x,← h] at g
  rw [← h]
  simp only [div_eq_mul_inv] at g ⊢
  linarith only [g]

theorem Flux.cat0 (F : Flux X) : CAT0 X := by
  apply CAT0.of_mid' (hasMix X)
  intro x y o hm z
  have : Busemann (Micro o) := busemann_ul _ _ (fun _ => F.zoom _)
  have f : Flux (Micro o) := flux_ul _ _ (fun _ => F.zoom _)
  have he : dist o x = dist o y := by rw [dist_comm,hm.left,hm.right]; ring
  have opp : len o x y 1 = 2*dist o x := by
    rw [len_opposite,dist_comm o x,hm.left]
    · ring
    · rw [hm.left,hm.right]; ring
  have sy := sector o y z
  rw [← he] at sy
  have g := (sector o x z).opposite f sy opp
  rw [dist_comm o x,hm.left] at g
  rw [dist_comm z o,dist_comm z x,dist_comm z y]
  have gl (a) : len o a z 1 ^ 2 ≤ dist a z ^ 2 :=
    pow_le_pow_left₀ dist_nonneg (len_le o a z) 2
  linarith only [g,gl x,gl y]

end Rigidity

theorem CrossingIneq.cat0_core {X : Type*} [MetricSpace X] [Busemann X]
    (h : CrossingIneq X) : CAT0 X := Rigidity.Flux.cat0 (Rigidity.flux h)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT
