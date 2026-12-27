module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.InsertLamp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Eta

/-!
# Lamp via the η splice
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 P3 SharedCat

variable {R : Realization} {p : Nat.Primes} {I : Type}

namespace STw

lemma Fog.exp (p : Nat.Primes) (i : I) (x : NNReal) :
    Fog (STw.exp p i x) := by
  let t : Cut ℝ := ⟨x * Phase.period p, mul_nonneg x.coe_nonneg (Phase.period_pos p).le⟩
  refine (Fog.pin i t).smaller ?_
  rw [← STw.ofTT_cut_pinCut]
  exact STw.exp_le_ofTT p i x

lemma Fog.dur (i : I) (d : Cut (Duration p)) : Fog (STw.dur i d) := by
  obtain ⟨n,h⟩ := exists_dur_le_exp_nat i d
  exact (Fog.exp ..).smaller h

end STw

namespace Sense

lemma fog_cost (S : Sense R p I) [Finite I] (k : I → ℕ) :
    STw.Fog (S.net.cost k) := by
  let := Fintype.ofFinite I
  rw [S.cost_sum]
  exact .sum _ (fun _ _ => .exp ..)

variable [R.World] [Finite I] [LinearOrder I] (S : Sense R p I)
variable (x : Wrd I)

def lampAt (k) (h : (S.basis x).Clears k) (h' : (S.basis x)⁻¹.Clears k) :
    S.Lamp x where
  d := S.net.cost k
  fog := S.fog_cost k
  out := (S.eta x).out k h
  back := (S.eta x).back k h'
  back_out _ _ := (S.eta x).back_out ..
  out_back := (S.eta x).out_back ..

theorem exists_lampAt :
    ∃ l : S.Lamp x, ∃ k h h', S.lampAt x k h h' = l := by
  obtain ⟨a,ha⟩ := (S.basis x).clear
  obtain ⟨b,hb⟩ := (S.basis x)⁻¹.clear
  exact ⟨_,a+b,ha.mono le_self_add,hb.mono le_add_self,rfl⟩

def etaLamp : S.Lamp x :=
  (S.exists_lampAt x).choose

lemma etaLamp_spec : ∃ k h h', S.lampAt x k h h' = S.etaLamp x :=
  (S.exists_lampAt x).choose_spec

end Sense
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
