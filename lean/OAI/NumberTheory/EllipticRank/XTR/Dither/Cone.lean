module
public import OAI.NumberTheory.RankCircuits.XTrop.Residue
public import OAI.NumberTheory.RankCircuits.HX.DimPi
public import OAI.NumberTheory.RankCircuits.NSA.Step
public import OAI.NumberTheory.RankCircuits.NSA.RAvg
public import OAI.NumberTheory.RankCircuits.Tally.NSA

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Dither
open NSA Growth Tally HX HX.Obj Classical
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

/-- Step width. -/
structure Tilt (G : Scale) where
  b : ℕˢ
  mod : G.Mod b
  one : 1 ≤ b

namespace Tilt
variable (t : Tilt G)

def m := t.b + t.b*t.b
abbrev Row := HFin t.m
abbrev Col := HFin (2*t.m)

def B : G.R := G.res t.b
def M : G.R := G.res t.m

theorem mod_m : G.Mod t.m := by unfold m; xrtrop +cash only [t.mod]

instance : G.Small (HFin t.b) := Scale.small_hFin t.mod
instance : G.Small t.Row := Scale.small_hFin t.mod_m
instance : G.Small t.Col := Scale.small_hFin (by xrtrop +cash only [t.mod_m])

theorem B_pos : 0 < t.B := by unfold B; xrtrop +cash only [t.mod,t.one]
theorem M_pos : 0 < t.M := by unfold M m; xrtrop +cash only [t.mod,t.one]
theorem MB : t.M = t.B + t.B*t.B := by unfold B M m; xrtrop +cash only [t.mod]

end Tilt

/-- A legal rank profile with controlled increments. -/
theorem cone (t : Tilt G)
    (r : ℕˢ → ℕˢ → G.R) (hr : Legal r)
    (D e : G.R) (he : 0 ≤ e)
    (lo : ∀ i j, 0 ≤ r i j)
    (cap : ∀ j, r t.m j ≤ r t.m (2*t.m))
    (inc : ∀ i < t.m, ∀ j, 0 ≤ r (i+1) j - r i j ∧ r (i+1) j - r i j ≤ D)
    (step : ∀ i < t.m, ∀ j < 2*t.m,
      D/2 - e + (r (i+1) j - r i j)/2 ≤
        (r (i+1) (j+1) - r i (j+1)) + (r (i+1) (j+1) - r (i+1) j)) :
    t.M * (D - 2*e) - 4*t.B*D ≤ r t.m (2*t.m) := by
  let R (i : ℕˢ) := Scale.sum (fun j : HFin t.b => r (t.b+i) (2*i+hval j))
  have lR : Legal R := by unfold R; legal
  let c := t.B * (D - 2*e) - 3*D
  have drift (i) (hi : i < t.b*t.b) : c ≤ R (i+1) - R i := by
    have u : t.b + i < t.m := by exact add_lt_add_right hi _
    let v (j : ℕˢ) := r (t.b+i+1) (2*i+j) - r (t.b+i) (2*i+j)
    let w (j : ℕˢ) := v j * 3/2 + v (j+1)
    have lw : Legal w := by unfold w v; legal
    have vb (j) : 0 ≤ v j ∧ v j ≤ D := inc _ u _
    have wb : w t.b - w 0 ≤ 3*D := by
      unfold w
      trop only [vb 0,vb (0+1),vb t.b,vb (t.b+1)]
    have o : t.B = G.res (hcard (HFin t.b)) := by rw [hcard_hFin]; rfl
    suffices t.B * (D - 2*e) ≤ R (i+1) - R i + (w t.b - w 0) by
      unfold c
      trop only [wb,this]
    rw [o, ← lw.sum_step]
    unfold R
    focus_sum
    intro j
    have zj : 2*i+hval j+1 < 2*t.m := by
      unfold Tilt.m
      standardize with hi
      norm_num; omega
    have yj : 2*i+hval j < 2*t.m := by standardize with zj; omega
    unfold w v
    rw [← add_assoc t.b, show 2*(i+1)+hval j = 2*i+hval j+1+1 by ring]
    simp only [← add_assoc]
    trop only [step _ u _ yj, step _ u _ zj]
  have := Scale.small_hFin (show G.Mod (↑(t.b*t.b)) by xrtrop +cash only [t.mod])
  have o : t.B*t.B = G.res (hcard (HFin (t.b*t.b))) := by
    rw [hcard_hFin]
    unfold Tilt.B
    xrtrop +cash only [t.mod]
  have diag : t.B*t.B*c ≤ R (t.b*t.b) - R 0 := by
    rw [o, ← lR.sum_step]
    focus_sum
    intro i
    rw [one_mul]
    exact drift (hval i) (by standardize; exact i.isLt)
  have low : t.B*t.B*c ≤ t.B * r t.m (2*t.m) := by
    apply diag.trans
    rw [show t.B = G.res (hcard (HFin t.b)) by rw [hcard_hFin]; rfl]
    unfold R
    focus_sum
    intro j
    rw [one_mul]
    exact sub_le_self _ (lo ..) |>.trans (cap _)
  rw [t.MB]
  have h := (mul_le_mul_iff_right₀ t.B_pos).mp
    ((mul_assoc t.B t.B c) ▸ low)
  unfold c at h
  nlinarith only [h,mul_nonneg t.B_pos.le he]
