module

public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.UL.Test
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.LimitTheory
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Admissible

/-!
# UI criterion yields covers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Coh.Limit
open Sheet Filter Topology

universe u
variable {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
  {W V : Coh} [W.Here] [V.Here] {P : GoodSet} [W.RRegular P] [V.RRegular P]
  {L : Limit U (fun _ => W) V}

variable {X : ι → (W.R P).Ob}

theorem exists_test [RFTransport] (F : W.Strong V) [F.Here] (hx : UP.Fits U X) :
    ∃ R : V.C.RF, ∃ c, TestRF U P (fun i => W.rf (X i)) R c := by
  have h := Eventually.of_forall (f := (U : Filter ι)) fun i => (W.isRF (X i)).toWeakRF
  by_cases z : ∀ A : (W.R P).Ob, A.rk = 0
  · refine ⟨_,0,.of_weak h (V.isRF 0) le_rfl ?_ ?_⟩
    · simp [W.rho_rf,z]
    · intro B w
      rw [zero_mul]
      refine tendsto_const_nhds.congr fun i => ?_
      have e : X i = 0 := Ob.full_eq_bot.mp (Ob.rk_eq_zero.mp (z _))
      change 0 = W.d ((W.vertex P (.slot B w)).ob (X i))
      rw [e,Sheet.Map.ob_zero,W.d_zero]
  push Not at z
  obtain ⟨A,n⟩ := z
  refine ⟨_, (UP.ob U X).rk / A.rk, .of_weak h (V.isRF ((F.rf P).ob A))
    (div_nonneg (Ob.rk_nonneg _) A.rk_nonneg) ?_ ?_⟩
  · rw [V.rho_rf, (F.rf P).rk_ob (by wt),div_mul_cancel₀ _ n]
    exact (UP.ob_rk hx).congr fun i => (W.rho_rf _).symm
  · intro B w
    change Tendsto _ _ (𝓝 (_ * V.d ((V.vertex P (.slot B w)).ob ((F.rf P).ob A))))
    rw [F.ob_vertex_rf,F.d,mul_comm,← mul_div_assoc]
    refine (((UP.ob_rk hx).const_mul _).div_const _).congr fun i => ?_
    exact (div_eq_iff n).mpr (W.d_vertex (.slot B w) A (X i))

def HasCovers (L : Limit U (fun _ => W) V) (P : GoodSet)
    [W.RRegular P] [V.RRegular P] : Prop :=
  ∀ ⦃X : ι → (W.R P).Ob⦄, UP.Fits U X →
    ∃ Y : (V.R P).Ob, Nonempty (L.Cover (fun i => W.rf (X i)) (V.rf Y))

theorem hasCovers [RFUITheory.{u}] [FreeUl U] [V.Scaled] [RFTransport]
    (F : W.Strong V) [F.Here]
    (lines : ∀ p : Nat.Primes, L.Lines (fun _ => W.place p) (V.place p)) :
    L.HasCovers P := by
  intro X hx
  obtain ⟨_,_,test⟩ := exists_test F hx
  have h := RFUITheory.criterion L lines test
  obtain ⟨Y,a,_⟩ := L.exists_cover (fun i => W.rf (X i)) h.adm h.valid
    (fun j => L.g.upLink (h.adm j).fits) (fun _ => rfl)
  obtain ⟨Z,rfl⟩ := (V.rack P).exists_ob (h.rf a)
  exact ⟨Z,⟨a⟩⟩

end OAI.NumberTheory.BSD.RADCOM.Coh.Limit
