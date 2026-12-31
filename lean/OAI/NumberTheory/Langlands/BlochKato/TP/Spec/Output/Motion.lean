module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Output
import OAI.NumberTheory.Langlands.BlochKato.TP.BandBasic
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Basic

/-!
# Prices at arbitrary pole costs via motion
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Output

variable {ι C T : Type} [AddCommGroup C] [Lattice C] [Module ℝ C] [Fintype ι]
    {F : Frame ι C} {charge : T → C} {eqs : Set (Word T)} {bits : Prop}
    {O : Output F charge eqs bits}

theorem Motion.price_le (h : O.Motion) (I : Band) {p q : C}
    (hw : ∀ i, F.width i p = F.width i q) :
    O.E.h (O.M.B.wire I p : Set O.X) {0} ≤ O.E.h (O.M.B.wire I q : Set O.X) {0} := by
  obtain ⟨x,hx,u,s,hf⟩ := h (q-p) (fun i => by rw [map_sub,hw,sub_self])
  have he : O.E.Equivar (x * ·) := fun m y => by rw [O.mul,hf]
  refine le_trans ?_ (he.h_preimage_le _ _)
  apply O.E.h_mono
  · intro y hy
    simpa using O.M.B.static_mul_mem_wire s hx hy
  · intro y hy
    exact u.mul_right_eq_zero.mp hy

theorem Motion.price (h : O.Motion) {I : Band} (hI : I.Pos) (p : C) :
    O.E.h (O.M.B.wire I p : Set O.X) {0} =
      ENNReal.ofReal (F.vol p * bandMass I (Fintype.card ι)) := by
  let q : Plain ι := fun i => (F.width i p, 0)
  have hw (i) : F.width i p = F.width i (F.j q) := by simp [F.width_j,q]
  have hv : F.vol p = F.vol (F.j q) := Finset.prod_congr rfl fun i _ => by rw [hw]
  rw [hv, ← O.price_plain I hI]
  exact le_antisymm (h.price_le I hw) (h.price_le I (fun i => (hw i).symm))

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Output
