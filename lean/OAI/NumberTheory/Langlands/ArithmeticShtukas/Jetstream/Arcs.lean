module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Gimbal
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Train

/-! Arcs with spectators. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream

open LatticeModifications PIT Supply Cube Filter
open scoped Ac Topology

variable {I D ι : Type} {M : Machine I} {n : ℕ} {i : I}


-- Whisker by pure auxiliary, no grade
@[instance_reducible]
def side {N : Ac.{0}} [Tensor N] (z : N) (x : Atom N Grade) : Atom N Grade :=
  ⟨x.g,z ⊗ₒ x.aux⟩

@[instance_reducible]
def Arc.side (r : Arc M i n) (z : M.N i) : Arc M i n where
  spot v := Jetstream.side z (r.spot v)
  step v w g := (r.step v w g).whiskL z

variable (q : Hop M i n) (mask : M.Mask i)

private def recenter (g : Vtx n → Grade)
    (e : ∀ v w, q.gain w - q.gain v = g w - g v) : Arc M i n where
  spot v := ⟨g v,q.ped⟩
  step v w d := (q.walk mask d.le).regrade (e v w)

private theorem recenter_eq (b : Grade) (g : Vtx n → Grade)
    (h : ∀ v, g v = b + q.gain v) (e) :
    route q mask b = recenter q mask g e := by
  have := funext h
  subst g
  rfl

lemma route_zero : route q mask 0 = direct q mask :=
  recenter_eq q mask 0 q.gain (by simp) (fun _ _ => rfl)

private theorem spin {a b c : Grade} (h : a = b) (k : b = c)
    {X Y : M.N i} (s : Car (M.R i) (M.bench i).A a X Y) (z) :
    (((s.whiskL z).regrade h).regrade k) = (s.regrade (h.trans k)).whiskL z := by
  subst b c
  rfl

lemma route_boost (b : Grade) (x : Atom (M.N i) Grade) :
    route (boost x q) mask b = (route q mask (b + x.g)).side x.aux := by
  refine (recenter_eq _ mask b (fun v => b + x.g + q.gain v)
    (fun v => add_assoc ..) (fun v w => ?_)).trans ?_
  · change (x.g + _) - (x.g + _) = _
    simp
  · refine congrArg (Arc.mk _) ?_
    funext v w g
    exact spin _ _ _ _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream
