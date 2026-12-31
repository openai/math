module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Scalar

/-!
# Additive strings through the variable window
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale

variable {R : Type} [Ring R]
  {V : Type} [AddCommGroup V] [Module R V]
  {X : Type} [AddCommGroup X] [Module R X]
  {I : ℕ → Type}

structure Skein (B : Ball R V) (σ : Zrows I →+ V) : Prop where
  uniform (d : HZ) (z : Zrows I) :
    σ ((fun n _ => d.rep n) * z) = B.hz d (σ z)
  small {s : HR} (hs : 1 ≤ s) {z : Zrows I}
    (h : ∀ a : Selector I, QP ((a.eval z).intReal * topCut/s)) :
    σ z ∈ B.b s

namespace Skein

variable {B : Ball R V} {σ : Zrows I →+ V}
  (h : Skein B σ) (W : Window B X)
  {d e : HZ} {z w : Zrows I} {x : Aqp I} {u v : X}

include h

lemma room (r : Round d z x) : σ z ∈ B.b (d.intReal * topCut) := by
  apply h.small (r.den.raise topCut_ge)
  intro a
  rw [mul_div_mul_right _ _ (one_pos.trans_le topCut_ge).ne']
  exact r.bound a

lemma room_zero (r : Round d z 0) : σ z ∈ B.b d.intReal := by
  apply h.small r.den.one_le
  intro a
  have g := r.error a
  rw [Subring.coe_zero, map_zero, sub_zero] at g
  rw [mul_comm _ topCut, mul_div_assoc, topCut, mul_right_comm]
  exact g.mul (by growth [huge_N])

private theorem uniq_same (r : Round d z x) (s : Round d w x)
    (a : W.Rep d (σ z) u) (b : W.Rep d (σ w) v) : u = v := by
  rw [a.eq_iff b r.den, ← map_sub]
  apply h.room_zero
  simpa using r.sub s

lemma unique (r : Round d z x) (s : Round e w x)
    (a : W.Rep d (σ z) u) (b : W.Rep e (σ w) v) : u = v := by
  have r' := (Round.self s.den).mul r
  have s' := (Round.self r.den).mul s
  rw [mul_comm d e] at s'
  refine h.uniq_same W r' s' ?_ ?_
  · rw [h.uniform]
    exact a.mul_left s.den r.den
  · rw [h.uniform,mul_comm e d]
    exact b.mul_left r.den s.den

private theorem realize (x : Aqp I) :
    ∃ u, ∀ d z, Round d z x → W.Rep d (σ z) u := by
  have r := Round.floor_round x
  obtain ⟨u,a⟩ := W.rep_of_mem r.den (h.room r)
  refine ⟨u,?_⟩
  intro d z s
  obtain ⟨v,b⟩ := W.rep_of_mem s.den (h.room s)
  exact (h.unique W s r b a) ▸ b

/-- Additive promotion to quasipolynomially bounded arrays. -/
@[no_expose] def spin : Aqp I →+ X :=
  AddMonoidHom.ofMapSub (fun x => (h.realize W x).choose) (by
    intro x y
    have r := Round.floor_round x
    have s := Round.floor_round y
    have a := (h.realize W x).choose_spec _ _ r
    have b := (h.realize W y).choose_spec _ _ s
    have c := (h.realize W (x-y)).choose_spec _ _ (r.sub s)
    rw [map_sub] at c
    exact c.unique (a.sub b) den_Q)

lemma rep (r : Round d z x) : W.Rep d (σ z) (h.spin W x) :=
  (h.realize W x).choose_spec _ _ r

end Skein

end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
