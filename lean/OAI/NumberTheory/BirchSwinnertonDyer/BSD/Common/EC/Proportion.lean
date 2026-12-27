module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Columns
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Isogeny
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Tilt.Shift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Tilt.Rational

/-!
# From full row rank to proportionality

`Stands.proportion` for two cocycles vanishing on the axis.
Enough to stand on an isogenous curve.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open P6 Patch Brand
open Nat (Primes)
open scoped PowerSeries.WithPiTopology
open Function

private theorem ratio {U R : Type} [CommRing R] [IsDomain R] (D : Screen R U)
    (hd : ∃ u : Fin 2 → U, D.psi u ≠ 0) (m z w : U → R)
    (hm : D.Accepts m) (hz : D.Accepts z) (hw : D.Accepts w)
    (i : U) (hi : m i ≠ 0) (hz' : z i = 0) (hw' : w i = 0)
    (hn : w ≠ 0) :
    ∃ a b : R, a ≠ 0 ∧ a • z = b • w := by
  obtain ⟨j,hj⟩ : ∃ j, w j ≠ 0 := by contrapose! hn; exact funext hn
  have he : D.psi ![i,j] ≠ 0 := by
    intro h
    obtain ⟨u,hu⟩ := hd
    have e := D.exchange (z := ![m,w]) (by intro x; fin_cases x <;> assumption) u ![i,j]
    rw [h, zero_mul, wedge_fin_two] at e
    simp [hw', hu, hi, hj] at e
  refine ⟨w j, z j, hj, ?_⟩
  ext k
  have e := D.exchange (z := ![w,z]) (by intro x; fin_cases x <;> assumption) ![i,j] ![j,k]
  rw [wedge_fin_two, wedge_fin_two] at e
  simpa [hw', hz', he, sub_eq_zero] using e

variable {A E : EC ℚ} {p : Primes} {τ : Branch p}
local notation "R" => Λ p
open _root_.Matrix Matrix

private theorem push_inj (T : Tilt E A τ τ) :
    Injective (fun x : _ → R => T.P *ᵥ x) := by
  intro x y e
  have h := congrArg ((T.rev.castInt R).mulVec) e
  have ne : (T.n : R) ≠ 0 := by
    intro he
    exact T.pos.ne' (by simpa using congrArg PowerSeries.constantCoeff he)
  have id : T.rev.castInt R * T.P = (T.n : R) • (1 : Matrix _ _ R) := by
    rw [Tilt.P, ← castInt_mul, T.rev_mat]
    ext
    rw [castInt_apply, Matrix.smul_apply, Matrix.smul_apply]
    simp [one_apply]
  rw [mulVec_mulVec, mulVec_mulVec, id] at h
  apply smul_right_injective _ ne
  simpa [smul_mulVec] using h

theorem Stands.proportion (ha : A.Stands τ) (he : E.Isogenous A.toGS)
    {y : E.cofShape → ℤ} (hy : E.Vane (sign τ) y) {h : Γ} (hh : E.axle p h ≠ 0)
    {z w : Γ → E.cofShape → R}
    (hz : ∀ S, E.Eligible p S → Relative S (E.gear p (wind τ)) z)
    (hw : ∀ S, E.Eligible p S → Relative S (E.gear p (wind τ)) w)
    (hz' : z (axis h) = 0) (hw' : w (axis h) = 0)
    (hn : w ≠ 0) :
    ∃ a b : R, a ≠ 0 ∧ a • z = b • w := by
  obtain ⟨u,hu⟩ := he
  obtain ⟨T,_,hf⟩ := Tilt.rat τ u hu
  obtain ⟨S,D,hs,hm,hd⟩ := ha
  have hs' : E.Eligible p S :=
    ⟨hs.mem, fun q hq => (T.away q (fun e => hq (e.symm ▸ hs.mem))).1.symm.trans (hs.degree q hq)⟩
  have eq x g : T.push x g = T.P *ᵥ x g := by simp [Tilt.push, show (T.f : R → R) = id from funext hf]
  have ne : T.push (E.mast y τ) (axis h) ≠ 0 := by
    rw [eq]
    exact fun e => hy.mast_axis_ne hh (push_inj T (e.trans (T.P.mulVec_zero.symm)))
  obtain ⟨i,hi⟩ : ∃ i, T.push (E.mast y τ) (axis h) i ≠ 0 := by contrapose! ne; exact funext ne
  have hn' : uncurry (T.push w) ≠ 0 := by
    intro e
    refine hn (funext fun g => push_inj T ?_)
    change T.P *ᵥ w g = T.P *ᵥ 0
    rw [← eq, mulVec_zero]
    exact funext fun j => congrFun e (g,j)
  have hu : D.Size (Fintype.card (Fin 2)) := by simpa [A.card_shape] using hm.size
  obtain ⟨a,b,ha,he⟩ := ratio D ((D.volume_ne hu).mp hd) _ _ _
    ((hm.rel _).mpr (T.rel (hy.mast hs')))
    ((hm.rel _).mpr (T.rel (hz S hs')))
    ((hm.rel _).mpr (T.rel (hw S hs')))
    (axis h, i) hi
    (by simp [eq, hz']) (by simp [eq, hw']) hn'
  refine ⟨a,b,ha,funext fun g => push_inj T ?_⟩
  change T.P *ᵥ (a • z g) = T.P *ᵥ (b • w g)
  rw [mulVec_smul, mulVec_smul, ←eq, ←eq]
  exact funext fun j => congrFun he (g,j)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
