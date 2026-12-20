module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Move
public import OAI.NumberTheory.EllipticRank.XTR.Play.Band

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
variable {H : Scale} [Deep H] {μ : HX.Sig H} {B : HX H μ} {D : Lab B}
open Gain

namespace Deck.Expense
variable {L : ℝˢ} {d : Deck E} {e : Deck D}

theorem power (k : d.Expense e L) (g : Gain) (t) :
    (g.on (e.tok t)).energy.val ≤ₐ[polish.v] L * (g.on (d.tok t)).energy.val :=
  k.energy t (g:=g.curve H) rfl g.tame
private theorem both_d (d : Deck E) (g : Gain) (t u) :
    ((g.on (d.tok t)).d2 (g.on (d.tok u))).val =ₐ[polish.v]
      g.val^2 * ((d.tok t).d2 (d.tok u)).val := by
  rw [Gain.d2]
  xrtrop only [(d.duo t).fst.mild,(d.duo u).fst.mild,(d.tok t).d2_bound (d.tok u)]

theorem distance (k : d.Expense e L) (g : Gain) (t u) :
    ((g.on (e.tok t)).d2 (g.on (e.tok u))).val ≤ₐ[polish.v]
      L * ((g.on (d.tok t)).d2 (g.on (d.tok u))).val := by
  have h : g.val^2 * ((e.tok t).d2 (e.tok u)).val ≤ₐ[polish.v]
      g.val^2 * (L * ((d.tok t).d2 (d.tok u)).val) := by
    xtrop only [k.d2 t u]
  rw [mul_left_comm _ L] at h
  xtrop only [h,k.mild,both_d d g t u,both_d e g t u]

private def excessCurve (G : Scale) [Deep G] (g : Gain) (b : ℝˢ) : Curve G where
  run x := peeling G b (g.curve G x)
  mono := (peeling G b).mono.comp (g.curve G).mono
  mod _ m := (peeling G b).mod ((g.curve G).mod m)
  legal := by legal

private theorem excess_energy (X : E.Ray) (g : Gain) (b) :
    burn (g.on X) b = (X.bend (excessCurve G g b)).energy := by
  unfold burn; pilot E; intro w; stage (X w) (X w); intros; rfl

theorem excess (k : d.Expense e L) (g : Gain) (t b) :
    (burn (g.on (e.tok t)) b).val ≤ₐ[polish.v] L * (burn (g.on (d.tok t)) b).val := by
  rw [excess_energy,excess_energy]
  exact k.energy _ rfl (by
    intro x m; dsimp [excessCurve,peeling,peel,Gain.curve]; xrtrop)

private def centered (G : Scale) [Deep G] (g : Gain) (b : Fuel) : Curve G where
  run x := g.val*x - b.val
  mono := by intro x y h; dsimp; gcongr; exact g.nn
  mod := by intros; trop
  legal := by legal

private theorem centered_energy (X : E.Ray) (g : Gain) (b : Fuel) :
    (g.on X).d2 (b.constant E) = (X.bend (centered G g b)).energy := by
  unfold Fuel.constant; pilot E; intro w; stage (X w) (X w); intros
  dsimp [Gain.curve,centered]; ring

theorem center (k : d.Expense e L) (g : Gain) (t) (b : Fuel) :
    ((g.on (e.tok t)).d2 (b.constant D)).val ≤ₐ[polish.v]
      L * ((g.on (d.tok t)).d2 (b.constant E)).val := by
  rw [centered_energy,centered_energy]
  exact k.energy _ rfl (by intro x m; dsimp [centered]; rtrop)

end Deck.Expense
end OAI.NumberTheory.RankCircuits.XTR.Player
