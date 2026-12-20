module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Local

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
open _root_.OAI.NumberTheory.RankCircuits.Normal
namespace Heat

variable (G) (a s : ℝˢ) (m : accuracy.Mod a) (n : accuracy.Mod s)

/-- Root of expected squared hinge after Gaussian shift. -/
def hot (m : accuracy.Mod a) (n : accuracy.Mod s) : Curve G where
  run x := htail s (x+a)
  mono := by intro x y h; standardize with h; apply tail_mono; linarith
  mod := by intros; trop [m,n]
  legal := by legal

@[legal] theorem legal_hot : Legal (hot G) := by unfold hot; legal

theorem hotSoft {p : G.R}
    (k : accuracy.v ≼ₐ[p.val] 1) :
    (hot G a s m n).Gentle p 1 where
  lip := by
    intro x y lt; dsimp [hot]
    trop +ring only [lt,htail_lip s (y+a) s (x+a)]
  small := by trop
  zero := by dsimp [hot]; trop [m,n]

/-- Expected hinge (linear-order tester). -/
def slope (m : accuracy.Mod a) (n : accuracy.Mod s) : Curve G where
  run x := howe s (x+a)
  mono := by intro x y h; standardize with h; apply owe_mono; linarith
  mod := by intros; trop [m,n]
  legal := by legal

@[legal] theorem legal_slope : Legal (slope G) := by unfold slope; legal

theorem slopeSoft {p : G.R}
    (k : accuracy.v ≼ₐ[p.val] 1) :
    (slope G a s m n).Gentle p 1 where
  lip := by
    intro x y lt; dsimp [slope]
    trop +ring only [lt,howe_lip s (y+a) s (x+a)]
  small := by trop
  zero := by dsimp [slope]; trop [m,n]

theorem slopeTame : (slope G a s m n).Tame (peak G) := by
  intro x; dsimp [slope]; intros; rtrop

/-- Nonnegative-side probability (second-order tester). -/
def lamp (p : 0 < s) : Curve G where
  run x := cdf s (x+a)
  mono := by intro x y h; standardize with h p; apply curve_mono p; linarith
  mod := by intro x _; trop [cdf_unit s (x+a)]
  legal := by legal

omit [Deep G] in
theorem lampTame (p : 0 < s) : (lamp G a s p).Tame (peak G) := by
  intro x _; dsimp [lamp]; trop [cdf_unit s (x+a)]

variable {G}

omit [Deep G] in
theorem pale (p : 0 < s) (X : E.Ray) : Pale (X.bend (lamp G a s p)) := by
  intro w; rw [Ray.bend_val]; stage (X w) (X w); intros; exact cdf_unit ..

theorem hot_zero :
    ((0:E.Ray).bend (hot G a s m n)).energy = G.res' (htail s a ^2) (by trop) := by
  pilot E; intro w; stage ((E.const 1) w) ((E.const 1) w)
  intros; dsimp [hot]; rw [zero_add]; ring

theorem off (X : E.Ray) :
    (X.bend (hot G a 0 m (by trop))).energy = X.tail2 0 (G.res a) := by
  rw [show G.res a = G.res' a (by trop) from rfl]
  pilot E; intro w; stage (X w) (X w); intros
  dsimp [hot]; rw [htail_zero,sub_zero,pow_two]

/-- Can switch off tiny heat noise, in distance. -/
theorem fade (tiny : accuracy.Tiny s) (X : E.Ray) :
    X.bend (hot G a s m n) ≈ᵣ[aim G] X.bend (hot G a 0 m (by trop)) := by
  have h : (X.bend (hot G a s m n)).d2 (X.bend (hot G a 0 m (by trop))) ≤
      G.res' (s^2) (by trop) := by
    pilot E; intro w; stage (X w) (X w); intro x; intros
    dsimp [hot]; xtrop only [htail_lip s (x+a) 0 (x+a)]
  rtrop

end Heat
end OAI.NumberTheory.RankCircuits.XTR.Player
