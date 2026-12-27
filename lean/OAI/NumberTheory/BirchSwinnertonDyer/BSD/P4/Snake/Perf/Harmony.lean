module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Play
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Deck
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Perf.Player.Harmony

/-!
# Wire invariants and relations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P6 P6.Motion
open Log (Budget)

variable {C : Context} {T : Theme} {I J : Type}
variable {v : I → ℝ} {u : J → ℝ}
variable {o : Voice} {s t : Finset ℝ} {x y : ℝ} {e : Edge ℝ}


namespace Perf
variable (X : Perf C T v u) (o : Voice)
variable {σ τ : State T (o.axes T)}

lemma stroke_rod (r : Run e σ τ) : X.Stroke o r.live (X.rod o r) := by
  exact X.stroke_rod_impl o r

lemma works_sail (l : Live (o.axes T) e) :
    (X.W o).station.Works (X.gate l) (X.price o l) (X.sail o l) := by
  exact X.works_sail_impl ..

lemma has_sail (l : Live (o.axes T) e) :
    (X.W o).station.Has (X.cuts (o.axes T) [e]) (X.price o l) (X.sail o l) := by
  have h := (X.works_sail o l).has
  erw [X.gate_cuts] at h; exact h

lemma strike_eq (r : Run e σ τ) {j : X.Rod o σ τ} (h : X.Stroke o r.live j) :
    X.strike o r = (X.W o).station.eval (X.cuts (o.axes T) [e]) (X.price o r.live) j := by
  exact X.strike_eq_impl _ _ h

lemma strike_pos {hx : Note (o.axes T) T.posLists x}
    {hy : Note (o.axes T) T.posLists y}
    (r : Run (x,y) (.pos hx) (.pos hy)) :
    X.strike o r = X.ferry o r.live :=
  X.strike_eq o r ⟨X.works_sail .., X.sail_profile _ _ _ _⟩

namespace Player
variable {X o} (D : X.Player o)
variable {f g : Edge ℝ} {τ' υ : State T (o.axes T)} {F : List (Edge ℝ)}

lemma tri (t : T.Turn e f g)
    (b : Bend σ.arity τ.arity υ.arity)
    (l : Run e σ τ) (m : Run f τ υ) (n : Run g σ υ)
    (he : T.scene.Covers F [e]) (hf : T.scene.Covers F [f]) (hg : T.scene.Covers F [g]) :
    ((D.playOn l he).comp (D.playOn m hf)).Agrees (D.playOn n hg) := by
  exact D.tri_impl t b l m n he hf hg

lemma sq (p : Skew e f)
    (b : Bend σ.arity τ.arity υ.arity)
    (b' : Bend σ.arity τ'.arity υ.arity)
    (l : Run e σ τ) (m : Run f τ υ) (l' : Run f σ τ') (m' : Run e τ' υ)
    (he : T.scene.Covers F [e]) (hf : T.scene.Covers F [f]) :
    ((D.playOn l he).comp (D.playOn m hf)).Agrees
      ((D.playOn l' hf).comp (D.playOn m' he)) := by
  exact D.sq_impl p b b' l m l' m' he hf

end Player
end Perf
end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
