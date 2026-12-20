module
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Parse

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {E : Lab C}

variable {p : G.R} {D : Lab C}

/-- Monotone leak isometry through p. -/
structure Glass (E D : Lab C) (p : G.R) where
  showCut : E.Cut → D.Cut
  legal : Legal showCut
  mono : Monotone showCut
  leak (a b) : (showCut a).leak (showCut b) =ₐ[p] a.leak b

attribute [legal] Glass.legal

namespace Glass
variable (g : Glass E D p)

/-- Relate to anything coarsely equal to the image. -/
def link (a : E.Cut) (u : D.Cut) := wall p (g.showCut a) = wall p u

theorem bot : g.link ⊥ ⊥ := by
  have e := g.leak ⊤ ⊥
  rw [Cut.leak_eq,Cut.leak_eq] at e
  rw [link,wall_bot,wall_eq_bot]
  simp only [sup_bot_eq,Cut.dim_top,Cut.dim_bot] at e
  trop only [e,(g.showCut ⊤ ⊔ g.showCut ⊥).unit]

theorem dim (a) : (g.showCut a).dim =ₐ[p] a.dim := by
  have e := g.leak a ⊥
  rw [Cut.leak_def,Cut.leak_def,
    inf_eq_right.mpr (g.mono bot_le),inf_bot_eq] at e
  trop only [e,wall_dim g.bot,Cut.dim_bot (E:=E),Cut.dim_bot (E:=D)]

theorem top : g.link ⊤ ⊤ := by
  rw [link,wall_top,wall_eq_top, ← Cut.dim_top (E:=E)]
  exact g.dim _

theorem match_dim {a u} (x : g.link a u) : u.dim =ₐ[p] a.dim :=
  (wall_dim x).symm.trans (g.dim _)

theorem show_inf (a b) :
    wall p (g.showCut (a ⊓ b)) = wall p (g.showCut a ⊓ g.showCut b) := by
  apply wall_eq_of_dim (wall_mono p (le_inf (g.mono inf_le_left) (g.mono inf_le_right)))
  have e := g.leak a b; rw [Cut.leak_def,Cut.leak_def] at e
  trop only [e,g.dim a,g.dim (a ⊓ b)]

theorem show_sup (a b) :
    wall p (g.showCut (a ⊔ b)) = wall p (g.showCut a ⊔ g.showCut b) := by
  symm; apply wall_eq_of_dim (wall_mono p (sup_le (g.mono le_sup_left) (g.mono le_sup_right)))
  have e := g.leak a b; rw [Cut.leak_eq,Cut.leak_eq] at e
  trop only [e,g.dim b,g.dim (a ⊔ b)]

theorem parse : Parse p p g.link where
  top := g.top
  bot := g.bot
  inf x y := (g.show_inf ..).trans (congrArg₂ (· ⊓ ·) x y)
  sup x y := (g.show_sup ..).trans (congrArg₂ (· ⊔ ·) x y)
  mono {a b _ _} x y h := by
    unfold link at x y
    rw [← x, ← y,wall_le]; trop only [wall_le.mp h,g.leak a b]

def cable : Cable E p D p 1 where
  aligned := by trop
  link := g.link
  bot := g.bot
  top := g.top
  go := g.parse.go
  budget := by trop
  len x := by rtrop only [g.match_dim x]

variable {X Y : E.Ray} {U V : D.Ray}

theorem pair (x : g.cable.Wire X U) (y : g.cable.Wire Y V) :
    U.pair V =ₐ[p] X.pair Y := by
  obtain ⟨r,n,m,a,b⟩ := x.box
  obtain ⟨s,l,k,c,d⟩ := y.box
  let R : Reel p := ⟨r,n,m⟩
  let S : Reel p := ⟨s,l,k⟩
  have sh := R.short
  have sh' := S.short
  rw [R.pair a,R.pair b]
  focus_sum; intro i
  rw [Ray.pair_comm _ V,Ray.pair_comm _ Y,S.pair c,S.pair d]
  focus_sum; intro j
  rw [Reel.spin_pair,Reel.spin_pair]
  have x := x.cut (R.mark i)
  have y := y.cut (S.mark j)
  trop only [g.match_dim x, g.match_dim y,g.match_dim (g.parse.inf y x)]

theorem energy (x : g.cable.Wire X U) : U.energy =ₐ[p] X.energy :=
  g.pair x x

variable (R : Reel p)

def click (X : E.Ray) (i : ℤˢ) : D.Cut :=
  if i ≤ -R.r then ⊤ else if R.r < i then ⊥ else g.showCut (X.cut i)

@[legal] theorem legal_click : Legal (g.click R) := by unfold click; legal

theorem steps (X : E.Ray) (w) :
    Flag.StepCuts (fun i => g.click R X i w) (-R.r) R.r where
  full := by simp [click]
  empty i h := by
    have l : ¬i ≤ -R.r := by xrtrop +cash [R.nn]
    simp [click,l,h]
  anti := by
    intro i j h
    have m := g.mono (show X.cut j ≤ X.cut i from fun _ => Flag.antitone _ (by exact_mod_cast h))
    dsimp [click]
    split_ifs <;> first | exact bot_le | exact le_top | exact m w | exfalso; xrtrop +cash

/-- Use transported cuts (with endpoints fixed to top/bottom). -/
def emit (X : E.Ray) : D.Ray where
  val w := (g.steps R X w).flag ((neg_nonpos.mpr R.nn).trans R.nn)
    (by push_cast; trop only [R.mod]) R.mod (by legal)
  legal := by legal

@[legal] theorem legal_emit : Legal (g.emit R) := by unfold emit; legal

theorem zbox (X) : (g.emit R X).ZBox R.r := by intro; dsimp [emit]; exact Flag.StepCuts.zOn _

theorem wire (x : X.ZBox R.r) : g.cable.Wire X (g.emit R X) := by
  refine ⟨x.whole R.nn R.tame,(g.zbox R X).whole R.nn R.tame, fun i => ?_⟩
  rw [show (g.emit R X).cut ↑i = g.click R X i by
    pilot D; intro; dsimp [emit]; rw [Flag.StepCuts.cut_int]]
  unfold click; split
  · rw [show X.cut ↑i = ⊤ by pilot E; exact fun w => (x w).steps.below ‹_›]
    exact g.cable.top
  split
  · rw [show X.cut ↑i = ⊥ by pilot E; exact fun w => (x w).steps.empty i ‹_›]
    exact g.cable.bot
  · rfl

end Glass
end OAI.NumberTheory.RankCircuits.XTR.Lab
