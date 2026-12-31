module

public import OAI.NumberTheory.Langlands.FRep.DPlus
public import OAI.NumberTheory.Langlands.Duality.Inflation
public import OAI.NumberTheory.Langlands.Place.WithInfinite
import OAI.NumberTheory.Langlands.ArchGalois
import OAI.NumberTheory.Langlands.SelmerRestriction
import OAI.ArithmeticGeometry.Langlands.CycloRes
import OAI.NumberTheory.Langlands.PlacesBasic
import OAI.NumberTheory.Langlands.FinPlace.OverPrime

/-!
# Rational Greenberg–Wiles
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.Duality

open ArithmeticGeometry.Langlands GroupTheory.Langlands Langlands

open Filter Function Module

variable {p : ℕ} [Fact p.Prime]

section

variable {G : Type} [Group G] [TopologicalSpace G]
variable {χ : G → ℚ_[p]} {X Y : FRep ℚ_[p] G} (P : Form χ X Y)

theorem Form.match_bot : P.Match ⊥ ⊤ where
  dim := by simp
  orth x hx y _ := by
    obtain ⟨y,rfl⟩ := Y.mkH1_surjective y
    exact ⟨0,y,by rw [map_zero,show x = 0 from hx],rfl,
      (fun _ => 0),continuous_const,by simp⟩

theorem trivial_of_finite [Finite G] (X : FRep ℚ_[p] G) :
    (⊤ : Submodule ℚ_[p] X.H1) = ⊥ := by
  apply le_antisymm _ bot_le
  intro x _
  obtain ⟨x,rfl⟩ := X.mkH1_surjective x
  rw [Submodule.mem_bot,FRep.mkH1_eq_zero]
  exact coboundary_of_restrict X.ρ x x.map_mul (1 : G →* G) 0 (by simp)

end

variable {F : Type} [Field F] [NumberField F]
variable {V W : FRep ℚ_[p] (AbsGal F)}

theorem cofinite_away :
    ∀ᶠ v : FinPlace F in cofinite, (resChar v.Comp).val ≠ p :=
  (FinPlace.finite_over F ⟨p,Fact.out⟩).subset fun v hv =>
    Subtype.ext (by rw [← FinPlace.resChar_comp]; exact not_ne_iff.mp hv)

variable [PeriodRings] (b : FinPlace F → BK)

theorem finite_selmer [GC.GlobalPT] (hc : V.IsContinuous) (hr : V.FinitelyRamified)
    (hb : ∀ᶠ v in cofinite, b v = .f) :
    FiniteDimensional ℚ_[p] (V.selmerBy p b) := by
  classical
  obtain ⟨S,hS,h⟩ := ((eventually_prepared hc hr).and
    (cofinite_places ((cofinite_away (p := p)).and hb))).exists
  obtain ⟨N,⟨t⟩,χ,X,Y,_,rfl,_,P,I,inst,L,M,_,hL,_⟩ := hS
  obtain ⟨e⟩ := selmer_inflation X b L.cont h
  have := global_finite t hL
  exact FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective

/-- Local input on the BK conditions. -/
def Matched (V W : FRep ℚ_[p] (AbsGal F)) : Prop :=
  ∀ (v : FinPlace F) (P : Form (cycloQ v.Comp p) (V.loc v) (W.loc v)),
    Bijective P.b.flip →
      P.Match ((V.loc v).localCondition p (b v)) ((W.loc v).localCondition p (b v).dual)

theorem matched_place (hm : Matched b V W) (v : Place F)
    (χ : AbsGal v.Comp → ℚ_[p]) (hχ : χ = cycloQ v.Comp p)
    (P : Form χ (V.galRes v.loc) (W.galRes v.loc)) (h : Bijective P.b.flip) :
    P.Match (condition b V v) (condition (BK.dual ∘ b) W v) := by
  subst χ
  cases v with
  | finite v => exact hm v P h
  | infinite v =>
    have := AbsGal.finite_arch v.Comp
    rw [condition,trivial_of_finite]
    exact P.match_bot

section
variable {E : Type} [Field E] [TopologicalSpace E] [IsTopologicalRing E] [Algebra ℚ_[p] E]

variable (p) in
/-- Form of the numeric GW identity used during change of coefficients. -/
def GW (T : Finset (FinPlace F)) (V W : FRep E (AbsGal F)) : Prop :=
  (finrank E (V.selmerBy p b) : ℤ) - V.h0 -
    ((finrank E (W.selmerBy p (BK.dual ∘ b)) : ℤ) - W.h0) =
    ∑ v ∈ T, ((finrank E ((V.loc v).localCondition p (b v)) : ℤ) - (V.loc v).h0) - V.dPlus
end

theorem sum_condition (V : FRep ℚ_[p] (AbsGal F)) (T : Finset (FinPlace F)) :
    ∑ v : Place.withInfinite T,
        ((finrank ℚ_[p] (condition b V v.val) : ℤ) - (V.galRes v.val.loc).h0) =
      ∑ v ∈ T, ((finrank ℚ_[p] ((V.loc v).localCondition p (b v)) : ℤ) - (V.loc v).h0) - V.dPlus := by
  rw [Finset.sum_coe_sort (Place.withInfinite T)
      (fun v => ((finrank ℚ_[p] (condition b V v) : ℤ) - (V.galRes v.loc).h0)),
    Place.sum_withInfinite,FRep.dPlus,Nat.cast_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun v _ => by
    have := AbsGal.finite_arch v.Comp
    rw [condition,trivial_of_finite, finrank_bot, Nat.cast_zero, zero_sub])

theorem Prepared.gw {T : Finset (FinPlace F)}
    (ps : Prepared (Place.withInfinite T) V W)
    (hm : Matched b V W)
    (h : ∀ v : FinPlace F, v.toPlace ∉ Place.withInfinite T →
      (resChar v.Comp).val ≠ p ∧ b v = .f)
    (bal : ∑ v ∈ Place.withInfinite T, signedDeg p v = 0) :
    GW p b T V W := by
  obtain ⟨N,⟨t⟩,χ,X,Y,hχ,rfl,rfl,P,I,inst,L,M,H,hL,hM⟩ := ps
  obtain ⟨w⟩ := phase_down t.d χ hχ
  obtain ⟨e⟩ := selmer_inflation X b L.cont h
  obtain ⟨e'⟩ := selmer_inflation Y (BK.dual ∘ b) M.cont
    (fun v hv => ⟨(h v hv).1, congrArg BK.dual (h v hv).2⟩)
  rw [GW,← e.finrank_eq,← e'.finrank_eq,h0_inflate,h0_inflate,← sum_condition]
  refine H.gw_GS t w hL hM bal _ _ (fun v => ?_)
  let r := GS.loc (Place.withInfinite T) v.val
  exact matched_place b hm v.val (χ ∘ r)
    (funext fun g => (hχ _).trans (cycloQ_galMap p v.val.loc g))
    (P.restrict r) (H.restrict r).flip.bijective

theorem eventually_gw [GC.GlobalPT] (hc : V.IsContinuous) (hr : V.FinitelyRamified)
    (hb : ∀ᶠ v in cofinite, b v = .f) (hm : Matched b V (V.daggerOver p))
    (bal : ∀ᶠ T : Finset (FinPlace F) in atTop, ∑ v ∈ Place.withInfinite T, signedDeg p v = 0) :
    ∀ᶠ T in atTop, GW p b T V (V.daggerOver p) := by
  filter_upwards [Place.tendsto_withInfinite.eventually (eventually_prepared hc hr),
    Place.tendsto_withInfinite.eventually (cofinite_places ((cofinite_away (p := p)).and hb)), bal]
    with T ps h hbal
  exact ps.gw b hm h hbal

end OAI.NumberTheory.Langlands.Duality
