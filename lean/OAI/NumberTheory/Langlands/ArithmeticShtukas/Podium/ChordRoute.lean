module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Chord
public import OAI.NumberTheory.Langlands.Stock.Exterior
import all OAI.NumberTheory.Langlands.Stock.Routed

/-!
# Exterior extension of the year pair

Extend the movement via the annual slots serial embedding and
the routed (twisted) embedding at each year. Use Stock's routing
lemma and check its pair.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium

open Galley

open Stock Fock
variable {S : Store} (r : S.Routes) {I : Type} (U : UFrame I) (κ : Type)

theorem exterior_exists :
    ∃ e : Stock.Exterior (U.store fun _ => (Slots.store κ).tandem S),
      e.pair = (stroke r).tandem U κ := by
  let T := (Slots.store κ).tandem S
  let Z := U.store fun _ => T
  let f (a : ℕ ↪ ℕ) : T.Move := (.serial a, r.route (Lane.turn a))
  let g (a : ℕ ↪ ℕ) : Z.Move := U.cls fun _ => f a
  have fm (a b : ℕ ↪ ℕ) : f (a.trans b) = f b * f a := by
    refine Prod.ext ?_ ?_
    · rfl
    · change r.route (Lane.turn _) = _
      rw [Lane.turn_trans, r.trans]
      rfl


  have gm (a b : ℕ ↪ ℕ) : g (a.trans b) = g b * g a :=
    congrArg (fun x : T.Move => U.cls fun _ => x) (fm a b)
  have gd (a b : ℕ ↪ ℕ) (d : Disjoint (Set.range a) (Set.range b)) :
      Disjoint (Z.act (g a) ⊤) (Z.act (g b) ⊤) := by
    refine (U.cls_disjoint (fun _ => T.act (f a) ⊤) (fun _ => T.act (f b) ⊤)).mpr ?_
    refine .of_forall fun _ => Store.td_disjoint.mpr ⟨?_, ?_⟩
    · apply Set.disjoint_left.mpr
      rintro _ ⟨i,-,rfl⟩ ⟨j,-,e⟩
      exact Set.disjoint_left.mp d ⟨i.2,rfl⟩ ⟨j.2, congrArg Prod.snd e⟩
    · change Disjoint (S.act (r.route (Lane.turn a)) ⊤)
          (S.act (r.route (Lane.turn b)) ⊤)
      rw [r.act_top, r.act_top]
      exact r.disjoint (Lane.turn_disjoint d)
  refine ⟨routed g gm gd, Tandem.ext ?_ ?_⟩
  · change g (Router.incl _ (Fock.Lane.both_cut 0 0).left) = g Lane.L
    apply congrArg g
    ext n
    exact Router.incl_left 0 0 n
  · change g (Router.incl _ (Fock.Lane.both_cut 0 0).right) = g Lane.R
    apply congrArg g
    ext n
    exact Router.incl_right 0 0 n

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium
