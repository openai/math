module

public import OAI.NumberTheory.Langlands.DualityAPI
public import OAI.NumberTheory.Langlands.Duality.Rational
public import OAI.NumberTheory.Langlands.Duality.Bridge
import OAI.NumberTheory.Langlands.Duality.Cohomology
import OAI.NumberTheory.Langlands.TateBasic
import OAI.NumberTheory.Langlands.WeightSum
import OAI.NumberTheory.Langlands.FinPlace.PrimeWeight

/-!
# Bloch–Kato dimensions and Greenberg–Wiles after change of coefficients

Using rational duality, cohomology base change, and period comparison interface `Steps`.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Duality

open GroupTheory.Langlands Langlands

open Module Filter

variable {p : ℕ} [Fact p.Prime] [PeriodRings] {d : ℕ}

section

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {X : FRep (QpBar p) (AbsGal K)} {Y : FRep ℚ_[p] (AbsGal K)}

theorem Bridge.hc_eq (h : Bridge d X Y) (c : X.IsContinuous) (b : BK) :
    hc p Y b = d * X.hCondition b :=
  (h.condition c b).dim

/-- Required period properties in a scalar pair. -/
structure Changes (d : ℕ) (X : FRep (QpBar p) (AbsGal K)) (Y : FRep ℚ_[p] (AbsGal K)) : Prop where
  dr : deRhamHere p Y
  dr' : deRhamHere p (Y.daggerOver p)
  tan : tangent p Y = d * X.localPosHT
  pole_eq : pole p Y = d * X.poleDim
  pole_eq' : pole p (Y.daggerOver p) = d * X.dagger.poleDim

class Steps [PeriodRings] : Prop where
  changes
    {p : ℕ} [Fact p.Prime] {d : ℕ}
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {X : FRep (QpBar p) (AbsGal K)} {Y : FRep ℚ_[p] (AbsGal K)} :
    Bridge d X Y → X.LocalGeometric → Changes d X Y

private theorem dims [Steps] [LocalRational] (g : X.LocalGeometric) :
    X.hCondition .f = X.h0 + X.localPosHT ∧
    X.hCondition .f = X.hCondition .e + X.poleDim ∧
    X.hCondition .g = X.hCondition .f + X.dagger.poleDim ∧
    finrank (QpBar p) X.H1 = X.hCondition .f + X.dagger.hCondition .f := by
  have c := g.isContinuous
  obtain ⟨d,Y,h⟩ := exists_bridge c
  have c' : X.dagger.IsContinuous := c.dual.tate _
  have cy := h.continuous c
  have hc := Steps.changes h g
  have ff := (LocalRational.facts cy hc.dr).f
  have fe := (LocalRational.facts cy hc.dr).e
  have ⟨fg,f1⟩ := dim_g_H1 cy hc.dr hc.dr'
  rw [hc.tan,h.h0] at ff
  rw [hc.pole_eq] at fe
  rw [hc.pole_eq'] at fg
  rw [(h.h1 c).dim,h.dagger.hc_eq c'] at f1
  have cancel (a b : ℕ) : d * a = d * b ↔ a = b := Nat.mul_right_inj h.pos.ne'
  simp only [h.hc_eq c, ← Nat.mul_add, cancel] at ff fe fg f1
  exact ⟨ff,fe,fg,f1⟩

omit [PeriodRings] [IsUltrametricDist K] in
theorem finite_h1 [GC.LocalPT] (c : X.IsContinuous) :
    FiniteDimensional (QpBar p) X.H1 := by
  obtain ⟨t⟩ := GC.LocalPT.exists_theory p K
  obtain ⟨d,Y,h⟩ := exists_bridge c
  exact (h.h1 c).finite (local_finite t (h.continuous c))

theorem localBK [GC.LocalPT] [Steps] [LocalRational] : LocalBK where
  finite_H1 g := finite_h1 g.isContinuous
  dim_f g := (dims g).1
  dim_e g := (dims g).2.1
  dim_g g := (dims g).2.2.1
  dim_H1 g := (dims g).2.2.2

end

variable {F : Type} [Field F] [NumberField F]
variable {V : FRep (QpBar p) (AbsGal F)} {W : FRep ℚ_[p] (AbsGal F)}

omit [PeriodRings] in
private theorem ev {T : Finset (FinPlace F)} {b : FinPlace F → BK}
    (h : ∀ v ∉ T, b v = .f) : ∀ᶠ v in cofinite, b v = .f :=
  T.finite_toSet.subset (fun v hv => by_contradiction fun hn => hv (h v hn))

theorem finiteSelmer [GC.GlobalPT] : FiniteSelmer where
  finite_selmerBy g _ b hb := by
    have c := g.isContinuous
    obtain ⟨d,Y,h⟩ := exists_bridge c
    exact (h.selmerBy c b).finite (finite_selmer b (h.continuous c)
      (h.finitelyRamified g.finitelyRamified) (ev hb))

section
open _root_.NumberField Finset
omit [PeriodRings]

private theorem p_place (v : FinPlace F) :
    (resChar v.Comp).val = p ↔ v ∈ FinPlace.placesOver F ⟨p,Fact.out⟩ := by
  erw [FinPlace.mem_placesOver, FinPlace.resChar_comp]
  exact ⟨fun h => Subtype.ext h, fun h => by rw [h]⟩

theorem balance :
    ∀ᶠ T : Finset (FinPlace F) in atTop, ∑ v ∈ Place.withInfinite T, signedDeg p v = 0 := by
  let S := FinPlace.placesOver F ⟨p,Fact.out⟩
  filter_upwards [eventually_ge_atTop S] with T hT
  rw [Place.sum_withInfinite, ← Finset.sum_subset hT
    (f := fun v => signedDeg p v.toPlace)
    (fun v _ hv => by rw [signedDeg, ite_eq_right (mt (p_place v).mp hv), Nat.cast_zero])]
  simp only [signedDeg, sum_neg_distrib, ← sub_eq_add_neg, sub_eq_zero]
  have he : ∑ v ∈ S, absDegree v.Comp = ∑ v : InfinitePlace F, absDegree v.Comp := by
    have h := (FinPlace.sum_weight_placesOver F ⟨p,Fact.out⟩).trans (Place.sum_weight_infinite F).symm
    simp only [Place.weight, ← sum_div, ← Nat.cast_sum] at h
    exact Nat.cast_injective (div_left_inj' (Nat.cast_ne_zero.mpr finrank_pos.ne') |>.mp h)
  rw [← Nat.cast_sum, ← Nat.cast_sum, ← he]
  exact congrArg _ (sum_congr rfl fun v hv => ite_eq_left ((p_place v).mpr hv))
end

variable [Steps] [GC.GlobalPT] [LocalRational]

theorem gw_alg (g : V.Geometric) (b : FinPlace F → BK)
    (hb : ∀ᶠ v in cofinite, b v = .f) :
    ∀ᶠ T in atTop, GW p b T V V.dagger := by
  have c := g.isContinuous
  have c' : V.dagger.IsContinuous := c.dual.tate _
  obtain ⟨d,W,h⟩ := exists_bridge c
  have hc v := Steps.changes (h.loc v) (g.loc v)
  have hm : Matched b W (W.daggerOver p) := by
    refine matched (h.continuous c) (h.dagger.continuous c') (fun v => (hc v).dr) ?_ b
    intro v
    rw [FRep.loc,FRep.galRes_daggerOver]
    exact (hc v).dr'
  filter_upwards [eventually_gw b (h.continuous c)
    (h.finitelyRamified g.finitelyRamified) hb hm balance] with T hg
  rw [GW,(h.selmerBy c _).dim,(h.dagger.selmerBy c' _).dim,h.h0,h.dagger.h0,h.dPlus] at hg
  have hf v := ((h.loc v).condition (g.loc v).isContinuous (b v)).dim
  have hz v := (h.loc v).h0
  simp only [hf,hz,Nat.cast_mul,← mul_sub,← Finset.mul_sum] at hg
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr h.pos.ne') hg

theorem globalBK : GlobalBK where
  toFiniteSelmer := finiteSelmer
  toLocalBK := localBK
  gw := by
    have := localBK
    intro F _ _ p _ V g T b hb
    obtain ⟨U,gw,hU,hp⟩ := ((gw_alg g b (ev hb)).and ((eventually_ge_atTop T).and
      (eventually_ge_atTop (FinPlace.placesOver F ⟨p,Fact.out⟩)))).exists
    have h v hv := hp ((p_place v).mp hv)
    rw [GW] at gw
    rw [gw, V.posHT_eq U h, Nat.cast_sum, sub_add_eq_add_sub, Finset.sum_subset hU,
      ← Finset.sum_add_distrib]
    · refine congrArg (· - _) (Finset.sum_congr rfl fun v _ => ?_)
      rw [LocalBK.dim_f (g.loc v),Nat.cast_add, ← FRep.hCondition]
      omega
    · intro v _ hv
      rw [hb v hv, sub_self]

end OAI.NumberTheory.Langlands.Duality
