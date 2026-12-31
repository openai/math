module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Stop.Stencil
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Mill

/-! Casting stencils: comparing the mill test to a band test. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Function

namespace Mill

variable {R : Type} [Ring R] {V E : Type} {x y : E → V}
    (D : Mill R x y) (n : ℕ)
    (vt : ∀ i, (D.t i).Cart) (et : ∀ i, (D.w i).Cart)

abbrev Xstripe (j) := (D.t j).stripe n
abbrev Ystripe (i) := (D.w i).stripe n

/-- Stencil of the restored witness. -/
def imprint (j) (v : (D.A j).X n) : (D.Xstripe n j).Band :=
  (vt j).stencil n (((D.out j).w.f n).cycles 0 v)

theorem sum_range (i : E) (u : ((D.w i).outer n).Sound) (z : (D.B i).X n) :
    (∃ v, (D.sum i).f n v = z) ↔
      ∃ a b, (et i).stencil n z = (D.Ystripe n i).ink
        (((D.aw i).h.f n).cycles 0 a + ((D.bw i).h.f n).cycles 0 b) := by
  let W := D.w i
  let r := (W.hw.f n).cycles 0
  let s := (W.sw.f n).cycles 0
  let A := ((D.aw i).h.f n).cycles 0
  let B := ((D.bw i).h.f n).cycles 0

  let w : (W.W.X n).cycles 0 := z
  have eq (a b) :
      (et i).stencil n w = (D.Ystripe n i).ink (A a + B b) ↔
        ∃ k, r (A a) + r (B b) + s k = w := by
    rw [← (et i).stencil_hot, ← sub_eq_zero, ← map_sub,
      (et i).exact_stencil n u, map_add]
    exact exists_congr (fun k => eq_sub_iff_add_eq')
  constructor
  · rintro ⟨⟨a,b,k⟩,h⟩
    exact ⟨a,b,(eq a b).mpr ⟨k,h⟩⟩
  · rintro ⟨a,b,h⟩
    obtain ⟨k,hk⟩ := (eq a b).mp h
    exact ⟨⟨a,b,k⟩,hk⟩


theorem cast_band
    (X : ∀ i, (D.Xstripe n (x i)).Band →ₗ[R] (D.Ystripe n i).Band)
    (Y : ∀ i, (D.Xstripe n (y i)).Band →ₗ[R] (D.Ystripe n i).Band)
    (inner : ∀ j, (D.Xstripe n j).Sound)
    (outer : ∀ i, ((D.w i).outer n).Sound)
    (covers : ∀ j, Surjective (D.imprint n vt j))
    (left : ∀ i v, (et i).stencil n ((D.evx i).f n v) =
      X i (D.imprint n vt _ v))
    (right : ∀ i v, (et i).stencil n ((D.evy i).f n v) =
      Y i (D.imprint n vt _ v))
    (k : ∀ j, (D.T j).X n) :
    k ∈ ((D.blade vt).stage n).K ↔
      ∃ z : ∀ j, (D.Xstripe n j).Band,
        ((fun j => (D.Xstripe n j).send (z j)) : ∀ j, (D.T j).X n) = k ∧
        ∀ i, ∃ a b, Y i (z _) - X i (z _) = (D.Ystripe n i).ink
          (((D.aw i).h.f n).cycles 0 a + ((D.bw i).h.f n).cycles 0 b) := by
  let H := (D.blade vt).stage n
  let stamp := fun (f : ∀ j, (D.A j).X n) j => D.imprint n vt j (f j)
  have st : Surjective stamp := by
    intro z
    choose f h using fun j => covers j (z j)
    exact ⟨f,funext h⟩

  rw [H.mem_K, st.exists]
  refine exists_congr (fun f => ?_)
  rw [and_comm]
  refine and_congr ?_ ?_
  · have hk : ((fun j => (D.Xstripe n j).send (stamp f j)) :
        ∀ j, (D.T j).X n) = H.o f :=
      funext fun j => (vt j).send_stencil n (inner j) _
    exact ⟨hk.trans, hk.symm.trans⟩
  · let v : ∀ j, (D.A j).X n := f
    let z (i) : ((D.w i).W.X n).cycles 0 :=
      (D.evy i).f n (v _) - (D.evx i).f n (v _)
    have rack : f ∈ H.Z ↔ ∀ i, ∃ u, (D.sum i).f n u = z i := by
      constructor
      · rintro ⟨u,hu⟩ i
        let b : ∀ i, (D.F i).X n := u
        exact ⟨b i,congrFun hu i⟩
      · intro h
        choose u hu using h
        exact ⟨u,funext hu⟩
    rw [rack]
    refine forall_congr' fun i => ?_
    have hz : (et i).stencil n (z i) =
        Y i (stamp f _) - X i (stamp f _) :=
      (map_sub _ _ _).trans (congrArg₂ (· - ·) (right ..) (left ..))
    rw [D.sum_range n et i (outer i),hz]

end Mill

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
