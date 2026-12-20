module

public import OAI.NumberTheory.BSD.C10.Stability.Steady
public import OAI.NumberTheory.BSD.C10.Seat.Match
public import OAI.NumberTheory.BSD.C11.H.Spect.Script
public import OAI.NumberTheory.BSD.C11.B.AtlasNice
import OAI.NumberTheory.BSD.C10.Seat.Rect
import OAI.NumberTheory.BSD.C11.H.Spect.Pressure
import OAI.NumberTheory.BSD.C10.Seat.Transfer
import OAI.NumberTheory.BSD.Prob.Crop.Subquot
import OAI.NumberTheory.BSD.C09.Quaternion.Schur

/-!
# Stability on seats

Transfer the vertical pressure identity from cubes to seat intervals,
and hence to words/sheets in an atlas matching the seat of the letter.
Uses the abstract interval principle.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.Carrier.Profile
open ShaFiniteness ShaFiniteness.Stage HeckeWeil.AR
open scoped RealInnerProductSpace

variable {M : Stage} [M.Tensor] [M.Full] [M.TensorFlat] [M.TensorVol]

section

variable {L : Stage} [L.Tensor] [L.Full] {P : Carrier L M} [P.Good]
  {π : P.Profile}
  {I J : Idx} [Nonempty I] [Nonempty J] {X Y : M.Obj}
  {S : P.Seat I X} {T : P.Seat J Y}
  {D : QDegree I X.Cut}
  {F : QDegree (I.sum J) (X ⊗ₒ Y).Cut}
  {U : QCol I → ℝ → Penalty X.Cut → ℝ}
  {V : QCol (I.sum J) → ℝ → Penalty (X ⊗ₒ Y).Cut → ℝ}
  (hs : π.Steady T.coeff) (v : π.Vertical)
  (h : S.Agrees π D U) (k : (S.tens T).Agrees π F V)
  (g : T.Ready π)

omit [Nonempty I] [Nonempty J] in
private theorem inner_center (A Z : QHerm I) (B : QHerm J) :
    ⟪A.block 0 B, Z.block 0 0⟫ = ⟪A, Z⟫ := by
  rw [← QHerm.inner_m, ← QHerm.inner_m A]
  simp [Matrix.frobenius_inner, Fintype.sum_sum_type]

include hs v h k g

private theorem seat_pressure (Z : QHerm I) (hz hz') (t : ℝ) (p : Penalty X.Cut)
    (hp : ∀ a ∈ p, D.reg a) :
    (F.scalar (Z.block 0 0) hz').pressure t (p.push (X.rect Y).left) =
      (D.scalar Z hz).pressure t p * total Y.Cut := by
  have push : (p.push (X.rect Y).left).push (S.tens T).sub.pull =
      (p.push S.sub.pull).push fun a => (P.blk I J S.coeff T.coeff).corner a
        (S.sub.pull ⊤) (T.sub.pull ⊥) (T.sub.pull ⊤) := by
    rw [Penalty.push_push, Penalty.push_push]
    exact p.push_congr fun a _ => S.tens_pull_left T a
  rw [(h.crops_scalar Z hz).pressure, (k.crops_scalar (Z.block 0 0) hz').pressure,
    Seat.tens_pull_bot, Seat.tens_pull_top, Seat.tens_q, inner_center, push,
    show total Y.Cut = _ from (T.sub.len_pull ⊤).symm]
  refine (v.grid_left I J S.coeff T.coeff Z hz hz').pressureBetween_corner
    (fun a => by rw [QDegree.d_scalar, inner_zero_right])
    (v.regularUSC _ _ _ _) (v.regularUSC _ _ _ _) (hs I J _ Z hz hz')
    h.bot h.top (S.sub.pull_mono bot_le) g.bot g.top (T.sub.pull_mono bot_le) _ _ ?_
  intro a ha'
  obtain ⟨a,ha,rfl⟩ := (p.mem_push ..).mp ha'
  exact ⟨(h.reg a).mp (hp a ha), S.sub.pull_mono bot_le, S.sub.pull_mono le_top⟩

private theorem seat_spect (x : QCol I) {E : Degree Y.Cut}
    (g' : (X.rect Y).Grid (D.probe x) E (F.probe (Matrix.fromRows x 0))) :
    (X.rect Y).Spect (D.probe x) (F.probe (Matrix.fromRows x 0)) := by
  refine g'.spect_of_pressure
    ((h.crops_probe x).regularUSC (v.regularUSC _ _ _ _))
    ((k.crops_probe _).regularUSC (v.regularUSC _ _ _ _)) fun t p hp => ?_
  have hx := QHerm.rankOne_nonneg x
  have e : F.probe (Matrix.fromRows x 0) =
      F.scalar ((QHerm.rankOne x).block 0 0) (QHerm.block_zero_nonneg.mpr ⟨hx, le_rfl⟩) := by
    unfold QDegree.probe
    congr 1
    simpa using (QHerm.block_rankOne x (0 : QCol J)).symm
  rw [e]
  exact seat_pressure hs v h k g _ hx _ t p hp

end

namespace Stable

variable {e : Engine} {s : Supply e} {P : Carrier e.L M} {π : P.Profile}
  {I : Idx} {X : M.Obj} {S : P.Seat I X}
  (hπ : π.Stable s)
include hπ

private theorem sheet_steady (allow : s.Allows S.coeff) (w : C11.Word X I)
    (t : Sheet w.obj) :
    π.Steady ((S.word w).sheet t).coeff :=
  hπ _ (Supply.Allows.pi fun _ => Supply.Allows.tensor fun _ => allow)

public theorem atlas [P.Good] [Nonempty I] {A : C11.Atlas X I}
    (v : π.Vertical) (m : S.Matches π A) (allow : s.Allows S.coeff)
    (hor : A.Horizontal) (warp : A.toScript.Warps) : A.Nice ∧ A.toScript.Spect := by
  constructor
  · refine ⟨hor, fun u w r Z hz t p hp => ?_⟩
    exact seat_pressure (sheet_steady hπ allow w _) v (m.sheet u r)
      (m.tens u w r (.one _)) (m.sheet w _).toReady Z hz _ t p hp
  · intro u w r t x
    exact seat_spect (sheet_steady hπ allow w t) v (m.sheet u r)
      (m.tens u w r t) (m.sheet w t).toReady x (warp.qgrid u w r t x 0)

end Stable
end OAI.NumberTheory.BSD.C10.Carrier.Profile
