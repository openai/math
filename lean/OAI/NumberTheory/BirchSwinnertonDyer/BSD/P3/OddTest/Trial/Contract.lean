module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Rows
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Trial.Measure.Voyage

/-!
# Numerical inputs and outputs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest

open Raw Recovery P4 _root_.CategoryTheory CategoryTheory

variable {C : Context}


namespace Trial

open SharedCat CategoryTheory Limits
open scoped ENNReal

variable (T : Trial C) (M : T.Rep)

/-- Needed numerical inputs on this block. -/
structure Standing : Prop where
  h0 (M : T.Rep) (v : T.Region) : IsIso (T.atlas.laurentAlpha T.D T.J M v 0)
  h1 (M : T.Rep) (v : T.Region) : Mono (T.atlas.laurentAlpha T.D T.J M v 1)
  fin {p : Nat.Primes} (M : T.Rep) (hp : Stable.PrimaryAt p M) :
    FinLen (cokernel (T.atlas.u T.D T.J M 0)) ∧
    FinLen (kernel (T.atlas.u T.D T.J M 1))
  iso (v : T.Region) : IsIso (T.atlas.laurentAlpha T.D T.J (mu₁ T.two) v 1)
  dyad : T.atlas.T T.D T.J (mu₁ T.two) = T.S.card * Real.log 2

abbrev cash := T.atlas.T T.D T.J M

abbrev coins := ENNReal.ofReal (T.cash M * T.D.volume)

structure Success : Prop where
  arch : plen (T.ArchGroup (mu₁ T.two)) = T.coins (mu₁ T.two)
  lower (p : Nat.Primes) (hp : p ∈ T.S) (n u : ℕ) (large : u ≤ n)
    (t : T.P.Stamp p n (muPower hp n)) (eff : t.Effaces (p.val ^ u)) (R : T.Round) :
    T.coins (muPower hp n) ≤
      (Measure.size (T := T) ⟨p,n,_,t⟩ R) + T.coins (muPower hp u)

abbrev Starter := T.P.Stamp dyad 1 (mu₁ T.two)

abbrev baseCase (t : T.Starter) : T.Measure := ⟨_,_,_,t⟩

def Winning : Prop :=
  ∀ (t : T.Starter) (δ : ℝ), 0 < δ → ∃ R : T.Round,
    (T.baseCase t).size R < T.coins (mu₁ T.two) + ENNReal.ofReal δ

open Filter Real

lemma spill (st : T.Standing) (ok : T.Success) (win : T.Winning)
    (t : T.Starter) (p : Nat.Primes) (hp : p ∈ T.S) (u : ℕ)
    (stamps : ∀ n, ∃ s : T.P.Stamp p n (muPower hp n), s.Effaces (p.val ^ u))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, T.cash (muPower hp n) <
      (T.S.card + ε) * log (p.val ^ n : ℕ) := by
  let v := T.D.volume
  have vol : 0 < v := T.D.volume_pos
  let a := ε/2
  have pos : 0 < a := half_pos hε
  obtain ⟨R,r⟩ := win t (a * v * log 2) (by positivity)
  have d : T.cash (mu₁ T.two) = _ := st.dyad
  have low :
      (T.baseCase t).size R <
        ENNReal.ofReal ((T.S.card + a)*v * log (T.baseCase t).p.val) := by
    refine r.trans_eq ?_
    rw [coins,d, show ((T.baseCase t).p.val : ℝ) = 2 from Nat.cast_ofNat,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    unfold v
    congr 1
    ring
  have tr := Measure.transfer rfl low p
  let L (n : ℕ) := log (p.val ^ n : ℕ)
  have grow : Tendsto L atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
      (tendsto_pow_atTop_atTop_of_one_lt p.property.one_lt))
  filter_upwards [tr,eventually_ge_atTop u, grow.eventually (eventually_ge_atTop 0),
    (grow.const_mul_atTop pos).eventually (eventually_ge_atTop (T.cash (muPower hp u)))]
    with n hn large l b
  obtain ⟨s,eff⟩ := stamps n
  let m : T.Measure := ⟨_,_,_,s⟩
  have drop : T.coins (muPower hp u) ≤ ENNReal.ofReal (a * L n * v) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right b vol.le)
  apply lt_of_not_ge
  intro contrary
  apply not_lt_of_ge (ok.lower p hp n u large s eff R)
  calc
    _ < ENNReal.ofReal ((T.S.card + a)*v * L n) + ENNReal.ofReal (a * L n * v) :=
      (add_le_add le_rfl drop).trans_lt ((ENNReal.add_lt_add_iff_right ENNReal.ofReal_ne_top).mpr (hn m rfl rfl))
    _ = ENNReal.ofReal ((T.S.card + ε)*L n * v) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      unfold a; ring_nf
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right contrary vol.le)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Trial
