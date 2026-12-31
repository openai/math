module

public import OAI.NumberTheory.Langlands.BlochKato.Spines.Shadow.ShadowEngine
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Window

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Lamp
import OAI.NumberTheory.Langlands.CutWindow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutDirect

/-!
# Horizontal mixing in windows: interface and lemmas

For a horizontal lattice term from depth floors and generic cuts apart
from the vertical packet, testing against a specialized vertical probe
is rank-exact. This forces a join equality as well.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Spines.Shadow

open ArithmeticIntersections Packet Arith
open scoped Pointwise

variable {R : Arith} {W : Wires R} (M : Mega W) [M.Quality]
    {v : M.S.Place} (s : Specialization v) [s.Good]

def depths (d : ℝ) (A : Cut M.space) :=
  fun h => M.floor s 0 d h A

structure Mix : Prop where
  rect (d : ℝ) {X Q : Cut M.space} (apart : Apart X Q) (bare : Q.Bare) :
    (M.window s 0 d).cut (X ⊗ᵤ Q) = (M.window s 0 d).cut X ⊗ᵤ (M.window s 0 d).cut Q
  rank {d : ℝ} {P : Pack} {A Q : Cut M.space} (apart : Apart A P.wire)
    (bare : Q.Bare) (support : Supports {P.wire} Q)
    {Y} (safe : Safe P A (M.window s 0 d) (depths M s d A) Y) :
    (Y ⊗ᵤ (M.window s 0 d).cut Q).rk = Y.rk * Q.rk

variable {M s} {d : ℝ} {A Q : Cut M.space} {P : Pack}

lemma horizontal {Y} (safe : Safe P A (M.window s 0 d) (depths M s d A) Y) :
    Y ≤ (M.window s 0 d).cut A := by
  induction safe with
  | depth => exact M.floor_le_cut ..
  | cut h _ => exact (M.window ..).cut_mono h
  | inf _ _ h _ => exact inf_le_of_left_le h
  | sup _ _ h k => exact sup_le h k

lemma Mix.join (h : Mix M s) (a : Apart A P.wire)
    (bare : Q.Bare) (support : Supports {P.wire} Q)
    {Y Y'} (hy : Safe P A (M.window s 0 d) (depths M s d A) Y)
    (hy' : Safe P A (M.window s 0 d) (depths M s d A) Y') :
    (Y ⊔ Y') ⊗ᵤ (M.window s 0 d).cut Q =
      Y ⊗ᵤ (M.window s 0 d).cut Q ⊔ Y' ⊗ᵤ (M.window s 0 d).cut Q := by
  have direct := ((apart_singleton.mpr a).of_support (.singleton _) support).directKeys bare
  let z := M.window s 0 d
  have A' := z.in_cut A.in_keys
  have Q' := z.in_cut Q.in_keys
  have meet := Cut.inf_tensor_inf_of (A'.of_le (horizontal hy)) Q'
    (A'.of_le (horizontal hy')) Q' direct
  rw [inf_idem (z.cut Q)] at meet
  refine (Cut.eq_of_le_of_rk_ge
    (sup_le (Cut.tensor_mono le_sup_left le_rfl) (Cut.tensor_mono le_sup_right le_rfl)) ?_).symm
  rw [Cut.rk_sup,← meet,h.rank a bare support (hy.sup hy'),h.rank a bare support hy,
    h.rank a bare support hy',h.rank a bare support (hy.inf hy'),Cut.rk_sup,sub_mul,add_mul]

private lemma swapLamp {S : PP Mat} {X Y Z : Cut S} {s t}
    (hx : X.In s) (hy : Y.In t) (hz : Z.In {0}) (hd : DirectKeys s t) :
    X ⊗ᵤ Z ⊗ᵤ Y = X ⊗ᵤ Y ⊗ᵤ Z := by
  rw [Cut.tensor_assoc_of hx hz hy (.singleton_right ..) (by simpa)
    (DirectKeys.singleton_right ..).symm (by simpa),
    Cut.tensor_assoc_of hx hy hz hd (.singleton_right ..) (.singleton_right ..) (by simpa),
    Cut.tensor_comm Z Y]

lemma Mix.floor_tensor (h : Mix M s) (t : ℝ) (apart : Apart A Q) (bare : Q.Bare) :
    depths M s d A t ⊗ᵤ (M.window s 0 d).cut Q = depths M s d (A ⊗ᵤ Q) t := by
  let z := M.window s 0 d
  unfold depths Mega.floor Mega.glow
  rw [h.rect d apart bare]
  exact swapLamp (z.in_cut A.in_keys) (z.in_cut Q.in_keys)
    (Cut.in_unit.of_le M.lamp_le_unit) (apart.directKeys bare)

end OAI.NumberTheory.Langlands.BlochKato.Spines.Shadow
