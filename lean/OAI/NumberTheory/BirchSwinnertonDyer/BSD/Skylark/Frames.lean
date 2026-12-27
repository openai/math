module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Skylark.Pair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SensorAtlas.Global

/-! Appending and typing frames. -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Skylark

open _root_.CategoryTheory CategoryTheory Limits
open P2 SharedCat BSDSpec.Skylark
open SensorAtlas Frame
open scoped Classical

set_option smartUnfolding false

variable {I J K : Type} {A : SensorAtlas}

section Append

variable (m : A.Plan I) (n : A.Plan J) (p : A.Plan K) (e : (I ⊕ J) ≃ K)
  (hm : ∀ i, p.pos (e (.inl i)) = m.pos i)
  (hn : ∀ j, p.pos (e (.inr j)) = n.pos j)

include hm hn

lemma extra : p.X \ m.X = n.X := by
  ext b
  rw [Finset.mem_sdiff]
  constructor
  · rintro ⟨hp, hm'⟩
    obtain ⟨k, rfl⟩ := p.covers_block hp
    obtain ⟨i|j, rfl⟩ := e.surjective k
    · rw [hm] at hm'
      exact (hm' (m.hit _)).elim
    · rw [hn]
      exact n.hit _
  · intro h
    obtain ⟨j, rfl⟩ := n.covers_block h
    rw [← hn]
    refine ⟨p.hit _, fun hm' => ?_⟩
    obtain ⟨i, hi⟩ := m.covers hm'
    cases e.injective (p.pos.injective ((hm i).trans hi))

variable [Finite I] [Finite J] [Finite K]

public lemma append_frames (d : K → Pole) (f : Pairing A.J.C e)
    {x y} (hx : A.Sensor (lhs e d) x) (hy : A.Sensor (rhs e d) y) :
    let z : A.L d := f.pair (A.J.W.axes d) x y
    A.Sensor d z ∧ ((n.frame (rhs e d)).put y = A.O →
      (p.frame d).put z = (m.frame (lhs e d)).put x) := by
  have u : (m.frame (lhs e d)).Fits (p.frame d) := ⟨fst e, hm, le_rfl⟩
  have v : (n.frame (rhs e d)).Fits (p.frame d) := ⟨snd e, hn, le_rfl⟩
  have hs := (u.cyl_sensor hx).inf (v.cyl_sensor hy)
  have hz : (f.pair (A.J.W.axes d) x y : A.L d) = u.cyl x ⊓ v.cyl y := by
    erw [u.cyl_as (fst e) hm le_rfl, v.cyl_as (snd e) hn le_rfl,
      A.J.W.cyl_full (fst e) d x, A.J.W.cyl_full (snd e) d y] at hs ⊢
    exact pair_eq f _ (fun k => A.J.W.readout _ (A.J.j (d k))) _ _ hs
  rw [hz]
  exact ⟨hs, fun h => put_join u v (extra _ _ _ _ hm hn) hx ⟨hy, h⟩⟩

end Append

lemma widen_sensor {n} (x : A.Spec n) {d} (h : x.pole ≤ d) : A.Sensor d (x.widen h) :=
  x.eye.sensor.push_onRect A.J.standard.hasLengths A.J.restricts h

public lemma test_color {n} (x y : A.Spec n) (m : A.Plan (Fin (n+1))) :
    (m.frame x.pole).put x.eye.val = (m.frame y.pole).put y.eye.val ↔
      x.color = y.color := by
  have test {d} (h : x.pole ≤ d) (k : y.pole ≤ d) :=
    (m.frame d).put_eq (widen_sensor x h) (widen_sensor y k)
  constructor
  · intro e
    refine congrArg (Sigma.mk _) (Quotient.sound
      (show x.Like y from ⟨_, le_sup_left, le_sup_right, (test _ _).mp ?_⟩))
    unfold Spec.widen
    rwa [m.put_push _ x.eye.sensor, m.put_push _ y.eye.sensor]
  · intro e
    have h : x.Like y := Quotient.exact (eq_of_heq (Sigma.mk.inj e).2)
    obtain ⟨d, h, k, hd⟩ := h
    rw [← m.put_push h x.eye.sensor, ← m.put_push k y.eye.sensor]
    exact (test h k).mpr hd

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Skylark
