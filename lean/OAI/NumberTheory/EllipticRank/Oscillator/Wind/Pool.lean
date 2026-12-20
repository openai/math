module
public import OAI.NumberTheory.EllipticRank.Oscillator.Wind.Wind

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

namespace Drift

open Arena.Pt

variable {A : Arena topS} {V : A.Obj}
variable (z : V.Pt)

def calm (x : V.Pt) := scl.Mod (x.d z).val
def drop (x : topS.R) := scl.res x.val

private theorem calm_pair {x y} (a : calm z x) (b : calm z y) :
    scl.Mod (x.d y).val := by
  unfold calm at *
  rtrop [x.d_triangle z y,z.d_comm y]

variable {a b : topS.R}

theorem drop_le (ha : scl.Mod a.val) (hb : scl.Mod b.val) (h : a ≤ b) : drop a ≤ drop b := by
  unfold drop; rtrop

theorem drop_add (ha : scl.Mod a.val) (hb : scl.Mod b.val) :
    drop (a+b) = drop a + drop b := Scale.res_add ha hb

theorem drop_sub (ha : scl.Mod a.val) (hb : scl.Mod b.val) :
    drop (a-b) = drop a - drop b := Scale.res_sub ha hb

theorem drop_mul (ha : scl.Mod a.val) (hb : scl.Mod b.val) :
    drop (a*b) = drop a * drop b := Scale.res_mul ha hb

theorem drop_pow (ha : scl.Mod a.val) (n : ℕ) :
    drop (a^n) = drop a ^n := by
  unfold drop; rw [Scale.R.val_pow]; exact Scale.res_pow ha n

theorem drop_one : drop 1 = 1 := by unfold drop; rtrop
theorem drop_two : drop 2 = 2 := by unfold drop; rtrop
theorem drop_half : drop (1/2) = 1/2 := by unfold drop; rtrop

abbrev Quiet := {x // calm z x}

theorem quiet_mod (x y : Quiet z) : scl.Mod (x.val.d y.val).val := calm_pair z x.2 y.2

def med (x y : Quiet z) : Quiet z := ⟨x.val.seg y.val (1/2), by
  have a := x.2; have b := y.2; unfold calm at *
  rtrop [d_seg x.val y.val z (by cash : (0:topS.R) ≤ 1/2) (by cash)]⟩

private theorem pool_cn (x y u w : Quiet z) (t : topS.R) (p : 0 ≤ t) (q : t ≤ 1)
    (e : u.val = x.val.seg y.val t) :
    drop (u.val.d w.val)^2 ≤
      (1-drop t)*drop (x.val.d w.val)^2 + drop t * drop (y.val.d w.val)^2 -
      drop t * (1-drop t) * drop (x.val.d y.val)^2 := by
  have := quiet_mod z x w; have := quiet_mod z y w
  have := quiet_mod z x y; have := quiet_mod z u w
  have his := d_seg_sq x.val y.val w.val p q
  rw [← e] at his
  have h := drop_le (by rtrop) (by rtrop) his
  simpa (disch := rtrop) only [drop_pow,drop_mul,drop_sub,drop_add,drop_one] using h

def pool : Disk scl where
  Pt := Quiet z
  d x y := drop (x.val.d y.val)
  nn x y := by unfold drop; rtrop [calm_pair z x.2 y.2]
  comm x y := by rw [d_comm]
  self x := by unfold drop; rw [d_self]; rtrop
  quad x y u v := by
    have := quiet_mod z x y; have := quiet_mod z u v
    have := quiet_mod z x u; have := quiet_mod z x v
    have := quiet_mod z y u; have := quiet_mod z y v
    have h := drop_le (by rtrop) (by rtrop) (d_quad x.val y.val u.val v.val)
    simpa (disch := rtrop) only [drop_add,drop_pow,drop_mul,drop_two] using h
  mid := med z
  midpoint x y w := by
    have h := pool_cn z x y (med z x y) w (1/2) (by cash) (by cash) rfl
    rw [drop_half] at h
    linarith

theorem pool_seg (x y u : {x // calm z x}) (t : ℝˢ)
    (p : 0 ≤ t) (q : t ≤ 1)
    (e : u.val = x.val.seg y.val (topS.res t)) :
    (pool z).Seg (scl.res t) x y u := by
  refine ⟨by rtrop,by rtrop,?_⟩
  intro w
  rw [show scl.res t = drop (topS.res t) by unfold drop; rtrop]
  exact pool_cn z x y u w _ (by rtrop) (by rtrop) e

def drop' (x : topS.R) (_ : scl.Mod x.val) := drop x

@[legal] theorem legal_drop' : Legal drop' := by
  legal_intro I x hx h _p
  obtain ⟨y,k⟩ := hx.asLegal.approxRes
  refine plot_iff_legal.mpr (legal_of_approx (fun i => y i) (by legal) (fun i => ?_))
  unfold drop' drop
  rtrop [h i,k i]
