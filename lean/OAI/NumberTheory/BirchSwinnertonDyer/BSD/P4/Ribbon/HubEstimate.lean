module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.HubAccess
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Sys
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tints.Sharp

/-! At ordinary budget the unary hub presentations are efficient. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
open Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {I : Type} {u : I → ℝ} {C : Context}
  {X : I → Ribbon} {v : I → Place ℚ} {k l : I → ℝ}

private lemma solo {p : I → Pebble C} (h : Pebble.Solo (.basic u) p) :
    C.tame.GoodObj u (fun i => ((p i).X.hub C (p i).v (p i).k (p i).l).raw) := by
  have c := (h.shot.unary_portraits (Tints.sharp_spot _) h.unary).choose_spec
  have e : ∀ i, ((p i).X.hub C (p i).v (p i).k (p i).l).raw = (h.shot.portraits i).raw :=
    fun i => congrArg Dress.raw (p i).hubDress
  rw [funext e]
  exact c.good

theorem Ctrl.hub_solo (hx : Ctrl C u X)
    (he : ∀ i, (X i).leaves = ∅) (hu : ∀ i, (X i).axes C = {(X i).star.root})
    (mv : ExpLin u (fun i => (v i).sizeR)) (mk : ExpLin u k) (ml : ExpLin u l) :
    C.tame.GoodObj u (fun i => ((X i).hub C (v i) (k i) (l i)).raw) := by
  let p i : Pebble C := ⟨X i,hx.valid i,he i,v i,k i,l i⟩
  have g : Lin (Budget.basic u).u u := (Budget.basic u).v_lin
  exact solo (p := p) ⟨hu,.inl (Budget.light_basic _), hx.toGeo.mono g,
    mv.mono g,mk.mono g,ml.mono g⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
