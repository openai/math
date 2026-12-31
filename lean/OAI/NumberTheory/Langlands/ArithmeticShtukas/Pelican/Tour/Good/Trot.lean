module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Tour.Spurs

/-!
# Pulsing stages yield offers
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory DG LatticeModifications Supply PIT Emission Shuttle Galley Podium

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
    {a o : Room K r} {e : Podium.Link a o} {M : Type}

variable {F G H : Face}

variable {g : SSP.Gate a.br.W o.br.W} {u : Arc e g}
    {s : ℕ → ℕ} {d : ℕ} {x y : Panel} [GeneralizedBooleanAlgebra M]

variable {c : Course M s d x y} {p : Camp c a}

open Probe DG.Brand
open scoped Fuel
variable [Db.Law]

variable [Fuel] [S.Pulls] [a.U.CI] [o.U.CI]
variable {δ : ℝ} {t : Tour c u}


namespace Tour.Good

attribute [local instance] pairStableA pairStableO raStableL raStableR

variable (h : t.Good δ) (W : u.Awake (x.F ∪ y.F) (joint r))

abbrev LegsS (t : Tour c u) (m : Marker a o g x.F y.F) :
    Hall.Leg (pairPier e x.F) ((pairPier e y.F).raise (shape ℚ (x.deg s d))) :=
  m.S t.ax.antenna t.wx t.k t.wy

abbrev LegsT (t : Tour c u) (m : Marker a o g x.F y.F) :
    Hall.Leg (pairPier e x.F) (pairPier e x.F) :=
  m.T t.wx t.k

abbrev PulseS (b : t.left.HarpS) (b' : t.right.HarpS) :=
  Pulsing W h (t.left.stageS b) (t.right.stageS b') (LegsS t) t.wy.top

abbrev PulseT (b : t.left.HarpT) (b' : t.right.HarpT) :=
  Pulsing W h (h.left.stageT b) (h.right.stageT b') (LegsT t) t.wx.top


theorem win
    {l l'} {b : t.left.HarpS} {b' : t.right.HarpS}
    {f : t.left.HarpT} {f' : t.right.HarpT}
    (rc : Receipts W t l l')
    (left : h.left.TradedS l b) (right : h.right.TradedS l' b')
    (leftT : h.left.TradedT l f) (rightT : h.right.TradedT l' f')
    (pulseS : h.PulseS W b b')
    (pulseT : h.PulseT W f f') :
    t.Goal δ := by
  obtain ⟨z,root⟩ := roster t
  refine arrival h (valid_spine h W rc root) (z.narrow h) (Roster.rent h root)
    left right leftT rightT ?_ ?_
  · obtain ⟨_,_,_,hl,_⟩ := left c.x₀
    obtain ⟨_,_,_,hr,_⟩ := right c.x₀
    refine pulseS.accord ?_ ?_ (fun m => h.sx.S_fits m h.hk h.sy) hl hr z
    · intro v w k
      simp only [Deck.addressCases]
      exact h.S_left k
    · intro v w k
      simp only [Deck.addressCases]
      exact h.S_right k
  · obtain ⟨_,_,hl,_⟩ := leftT
    obtain ⟨_,_,hr,_⟩ := rightT
    exact pulseT.accord h.T_left h.T_right (fun m => h.sx.T_fits m h.hk) hl hr z


end Tour.Good
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
