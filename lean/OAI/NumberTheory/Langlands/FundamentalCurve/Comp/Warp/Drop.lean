module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Warp
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Reel.DropGate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Multi-axis vertical drop (§16, lower replacement). -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open Shutter
variable {C : Ac} [Abel C] {X : C}
variable {σ : Type*} {b : BaseGeo X}
open Reel
namespace Warp

variable [Measured C] [LengthComplete C] {ι : Type*} (w : Warp b σ ι)
variable (s : ι → Stamp σ) (g : ∀ i, Threshold b (s i).z)

def gates : Hand w.panel := fun i => (w.pair i).gate (s i) (g i)
def beams : Hand w.panel := fun i =>
  ⟨(w.pair i).beam (s i) (g i), wall_panel ((w.pair i).beam_wall _ _)⟩
def ray := (w.across.cohere (w.beams s g)).meet

def tails : Hand w.panel := fun i =>
  ⟨((w.pair i).h.pre (s i).p (g i).lo)ᶜ, fun _ h => (h.2.1 ..).compl⟩

lemma gates_le_ray (u) : cell (w.gates s g) (b.age u) ≤ (w.ray s g).lit := by
  rw [ray,Cohere.meet_lit]
  exact le_iInf fun i => (cell_le _ _ i).trans inf_le_left

lemma gates_le_tails (u) : cell (w.gates s g) (b.age u) ≤ cell (w.tails s g) (b.age u) :=
  le_cell (fun i => (cell_le _ _ i).trans inf_le_right) (cell_le_base ..)

lemma ray_age (u) : (w.ray s g).Keeps (b.age u) :=
  (w.across.cohere _).meet_keeps fun i => (w.beams s g i).2 _ (w.fixed u i)

lemma ray_tail (i t) : (w.ray s g).Keeps ((w.pair i).h.pre (s i).p t).dim := by
  apply Cohere.meet_keeps
  intro j
  by_cases h : j = i
  · cases h; exact (wall_hor ((w.pair i).beam_wall _ _) t).2
  exact (w.across h (w.beams s g j).2 (fun _ k => k.2.1 ..)).2

def seeds (δ : ℝ) (j : ∀ i, Seed σ (g i).lo) : Hand w.panel :=
  fun i => (w.pair i).seed δ (j i)

/-- Error rectangle family. -/
def dropped (B : ℝ) (d : ι → ℝ) (i : ι) : Stamp σ := ⟨(s i).p,d i,(s i).cost B⟩

lemma ray_drops {B} (hb : ∀ i, (g i).x ≤ B) (hy : ∀ i, 0 ≤ (s i).y) (d : ι → ℝ) (u δ) (j : ∀ i, Seed σ (g i).lo)
    (hd : ∀ i, d i ≤ (s i).y) (hz : ∀ i, B * ((s i).y - d i) ≤ (j i).t - (g i).lo) :
    (w.ray s g).castOn (cell (w.seeds s g δ j) (b.age u)) ≤ w.box u (dropped s B d) := by
  let a := w.ray s g
  let X' := cell (w.seeds s g δ j) (b.age u)
  refine le_cell (fun i => ?_) ((a.cast_mono (cell_le_base ..)).trans (w.ray_age ..))
  have tail : X' ≤ ((w.pair i).h.pre (s i).p (j i).t).dim := by
    rw [(w.pair i).h.tail _ (j i).p]
    exact (cell_le _ _ i).trans inf_le_right
  have beam : a.castOn X' ≤ ((w.pair i).beam (s i) (g i)).lit := by
    refine (a.cast_lit _).trans ?_
    unfold a ray
    rw [Cohere.meet_lit]
    exact iInf_le (fun i => ((w.beams s g) i).1.lit) i
  exact le_inf
    ((le_inf beam ((a.cast_mono tail).trans (w.ray_tail ..))).trans
      ((w.pair i).beam_drop _ _ (hb i) (hd i) (hz i)))
    (beam.trans ((w.pair i).beam_horizontal _ _ (hb i) (hy i)))

variable [Fintype ι]

lemma ray_cone (k : ∀ i, (w.pair i).Homogeneous) (e) :
    (w.ray s g).Keeps (w.cone e) :=
  (w.across.cohere _).meet_keeps fun i =>
    w.keeps_cone (w.beams s g i).2 ((w.pair i).beam_diag _ _ (k i)) _


lemma drop_sector {B} (hb : 0 < B)
    (sp : ∀ i, (w.pair i).Spreads) (k : ∀ i, (w.pair i).Homogeneous)
    {e Q} (over : (b.band.pre B).dim ≤ Q) (hq : w.cone e ≤ Q)
    {u r} (hu : 0 ≤ u) (hr : u + (∑ i, (s i).z) + r < e)
    (errors : ∀ d : ι → ℝ, (∀ i, d i ≤ (s i).y) →
      r ≤ ∑ i, B * ((s i).y - d i) → w.box u (dropped s B d) ≤ Q) :
    w.box u s ≤ Q := by
  by_cases hn : w.box u s = ⊥
  · simp [hn]
  have hy := fun i => (w.box_pos hn i).1.le
  obtain ⟨δ,hδ,small⟩ : ∃ δ : ℝ, 0 < δ ∧
      u + (∑ i, (s i).z) + r + (∑ _i : ι, (b.L * δ + δ)) < e := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    let m : ℝ := Fintype.card ι
    have hpos : 0 < m * (b.L + 1) + 1 := by
      have := b.pos
      dsimp [m]; positivity
    let y := u + (∑ i, (s i).z) + r
    let δ := (e-y)/(m*(b.L+1)+1)
    have hp := div_pos (sub_pos.mpr hr) hpos
    refine ⟨δ,hp,?_⟩
    change 0 < δ at hp
    have eq : δ * (m*(b.L+1)+1) = e-y := div_mul_cancel₀ _ hpos.ne'
    change y + m * (b.L * δ + δ) < e
    linarith only [eq,hp]
  refine w.across.tensor (w.fixed _) _ (fun i g => (w.pair i).gate (s i) g)
    (fun i _ h => (sp i).gates _ h) (fun g => ?_)
  let a := w.ray s g
  change cell (w.gates s g) _ ≤ Q
  by_cases hg : ∀ i, (g i).x ≤ B
  swap
  · obtain ⟨i,hi⟩ := not_forall.mp hg
    exact (cell_le _ _ i).trans <| inf_le_left.trans <| inf_le_right.trans <|
      (b.band.mono (le_of_not_ge hi)).2.trans over
  rw [← cast_eq_of_le (w.gates_le_ray s g u)]
  refine ((a.cast_mono (w.gates_le_tails ..))).trans ?_
  rw [castOn,Mor.push_le_iff]
  refine w.across.tensor (w.fixed _) _ (fun i (j : Seed σ (g i).lo) => (w.pair i).seed δ j)
    (fun i _ h => (sp i).seeds _ hδ h) (fun j => ?_)
  rw [← Mor.push_le_iff]
  by_cases good : u + ∑ i, ((j i).stamp δ).cost b.L < e
  · refine le_trans ?_ hq
    refine (a.cast_mono (le_trans ?_ (w.box_cone (s:=fun i => (j i).stamp δ) hu good))).trans (w.ray_cone s g k e)
    exact le_cell (fun i => (cell_le _ _ i).trans inf_le_left) (cell_le_base ..)
  let d i := (s i).y - ((j i).t - (g i).lo)/B
  have hd i : d i ≤ (s i).y :=
    sub_le_self _ (div_nonneg (sub_nonneg.mpr (j i).le) hb.le)
  have eq i : B * ((s i).y - d i) = (j i).t - (g i).lo := by
    rw [show _ - d i = _ from sub_sub_cancel (s i).y _, mul_div_cancel₀ _ hb.ne']
  refine (w.ray_drops s g hg hy d u δ j hd (fun i => (eq i).le)).trans (errors d hd ?_)
  have sum : ∑ i, ((j i).stamp δ).cost b.L ≤
      ∑ i, ((s i).z + B * ((s i).y - d i) + (b.L * δ + δ)) := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [eq]
    change b.L * δ + ((j i).t + δ) ≤ _
    linarith only [(g i).le]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at sum
  linarith only [small,sum,good]


omit [Fintype ι] in
lemma band_box (t u) : (b.band.pre t).Keeps (w.box u s) :=
  (keeps_iInf fun i => ((w.pair i).band_stamp ..).symm.1).inf (b.keeps ..)

lemma band_cone (t e) : (b.band.pre t).Keeps (w.cone e) :=
  keeps_iSup fun _ => keeps_iSup fun _ => keeps_iSup fun _ => keeps_iSup fun _ => w.band_box ..

variable (sp : ∀ i, (w.pair i).Spreads) (k : ∀ i, (w.pair i).Homogeneous)
include sp k

/-- Lower replacement with charge multiplier B at frequencies through B. -/
lemma drop_band {B e Q} (hb : 0 < B)
    (hq : (b.band.pre B).lit ⊓ w.cone e ≤ Q)
    {u r} (hu : 0 ≤ u) (hr : u + (∑ i, (s i).z) + r < e)
    (errors : ∀ d : ι → ℝ, (∀ i, d i ≤ (s i).y) →
      r ≤ ∑ i, B * ((s i).y - d i) → (b.band.pre B).lit ⊓ w.box u (dropped s B d) ≤ Q) :
    (b.band.pre B).lit ⊓ w.box u s ≤ Q := by
  rw [← (w.band_box ..).cast_eq,castOn,Mor.push_le_iff]
  refine w.drop_sector s hb sp k ?_ ?_ hu hr ?_
  · rw [← Mor.push_le_iff, ← castOn, cast_eq_bot.mpr le_rfl]
    exact bot_le
  · rw [← Mor.push_le_iff, ← castOn, (w.band_cone ..).cast_eq]
    exact hq
  intro d hd hz
  rw [← Mor.push_le_iff, ← castOn, (w.band_box ..).cast_eq]
  exact errors d hd hz

/-- Actual economic rectangle criterion (despite coarse vertical price
in the definition of the cone). Age price unchanged. -/
lemma box_band {B e} (hb : 0 < B) {u} (hu : 0 ≤ u)
    (h : u + (∑ i, (s i).cost B) < e) :
    (b.band.pre B).lit ⊓ w.box u s ≤ w.cone e := by
  rw [show (∑ i, (s i).cost B) = _ from Finset.sum_add_distrib] at h
  have t : (∑ i, B * (s i).y) < e - (u + ∑ i, (s i).z) := by linarith
  obtain ⟨r,lo,hi⟩ := exists_between t
  refine w.drop_band s sp k hb inf_le_right hu (by exact add_comm _ r ▸ (lt_sub_iff_add_lt.mp hi)) ?_
  intro d _ hd
  refine inf_le_right.trans (le_trans ?_ bot_le)
  by_contra! hn
  have hn' : w.box u (dropped s B d) ≠ ⊥ := fun he => hn he.le
  apply lo.not_ge
  exact hd.trans (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (sub_le_self _ (w.box_pos hn' i).1.le) hb.le)

/-- Lower replacement criterion. If Q contains the matching cone at e, it contains
any rectangle of horizontal cost + age below e, modulo error rectangles with
decreased vertical coordinates. The available total vertical drop times Λ
is any `r` strictly below the slack at e. Also valid for negative slacks. -/
lemma drop
    {e Q} (hq : w.cone e ≤ Q)
    {u r} (hu : 0 ≤ u) (hr : u + (∑ i, (s i).z) + r < e)
    (errors : ∀ d : ι → ℝ, (∀ i, d i ≤ (s i).y) →
      r ≤ ∑ i, b.L * ((s i).y - d i) → w.box u (dropped s b.L d) ≤ Q) :
    w.box u s ≤ Q := by
  rw [← top_inf_eq (w.box u s), ← show (b.band.pre b.L).lit = ⊤ by simp [BaseGeo.L]]
  exact w.drop_band s sp k b.pos (inf_le_right.trans hq) hu hr fun d hd hz => inf_le_right.trans (errors d hd hz)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Warp
