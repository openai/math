module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LowerNote
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pin.Rungs

/-! # Step down at a grid rung -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory _root_.MeasureTheory MeasureTheory

namespace BSD.P3.Raw.Cabin.Covers
open P4 Local Pin Common.Hodge SharedCat Adic

variable (A : Primary) (p : Nat.Primes) (q l : ℕ)

private lemma scale_rung
    (M : Matrix A.obj.ι A.obj.ι (AInf p))
    (back : (A.obj.localRep p).tau (rindex q) (rindex (q+1)) * M =
      (AInf.xiProd p (rindex q) (rindex (q+1))) ^ l • 1) :
    ∃ N : Matrix A.obj.ι A.obj.ι (Mist p), ∀ i j,
      (((A.obj.localRep p).phaseTau (grid p q) (grid p (q+1)) * N) i j : Mist p) =ᵐ[volume]
      (rung p q ^ l • (1 : Matrix A.obj.ι A.obj.ι (Mist p))) i j := by
  rw [show AInf.xiProd p (rindex q) (rindex (q+1)) = AInf.xi p (rindex q) by
    rw [show rindex (q+1) = rindex q + 1 by unfold rindex; omega, AInf.xiProd_one]] at back
  obtain ⟨b,eb⟩ := pow_dvd_pow_of_dvd (xi_dvd_rung p q (Classical.ofNonempty)) l
  let N := (b • M).map (SimpleFunc.const (Phase p))
  refine ⟨N, fun i j => ?_⟩
  filter_upwards [ae_time_pos p] with θ h
  suffices z :
      ((A.obj.localRep p).phaseTau (grid p q) (grid p (q+1)) * N).map
        (SimpleFunc.evalRingHom θ) =
      (rung p q ^ l • (1 : Matrix A.obj.ι A.obj.ι (Mist p))).map
        (SimpleFunc.evalRingHom θ) from
    congrArg (fun M => M i j) z
  rw [Matrix.map_mul, MatRep.phaseTau_eval, freq_rindex p _ h, freq_rindex p _ h,
    show N.map (SimpleFunc.evalRingHom θ) = b • M from rfl,
    Matrix.mul_smul, back, smul_smul, mul_comm b, ← eb,
    rung_const p q _ θ]
  ext i j
  by_cases e : i = j <;> simp [e]

variable {C : Context} {b : Cabin C} {D : Sheet C} {a : Spokes}

lemma capstan_down (h : b.Covers D a) (n : ℕ)
    (M : Matrix A.obj.ι A.obj.ι (AInf p))
    (back : (A.obj.localRep p).tau (rindex q) (rindex (q+1)) * M =
      (AInf.xiProd p (rindex q) (rindex (q+1))) ^ l • 1) :
    ∃ f : cord D a (A.pitch (grid p (q+1))) p n ⟶ cord D a (A.pitch (grid p q)) p n,
      (∀ t, f.Allows t t) ∧
      f ≫ patch D D a a A (grid p q) (grid p (q+1)) p n =
        iter ((h.capstan p n (A.pitch (grid p (q+1))) ((p : ℕ)^(q+1))).hom -
          (p : ℕ) • 𝟙 _) l := by
  obtain ⟨N,e⟩ := scale_rung A p q l M back
  exact h.lower_patch p n A ((grid_strictMono p).monotone (Nat.le_succ q)) _ l N e

end BSD.P3.Raw.Cabin.Covers

end OAI.NumberTheory.BirchSwinnertonDyer
