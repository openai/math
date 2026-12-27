module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Act
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.ReductionLocal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.Spec

/-!
# Specialization and feed on scores
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open BSD.SharedCat

namespace BSD.P2.H

attribute [-simp] End.one_def End.mul_def

universe u
variable {A : Arith.{u}} {U V W X Y Z X' Y' Z' : A.C}

open SimpleScore

variable [Bundle X] [Bundle Y] {d : Depth A}
variable {F : SimpleScore (Cut X)} {G : SimpleScore (Cut Y)}

lemma RHom.maps_red {f : RHom X Y} (hf : f.Valid d.zone)
    (hx : F.Rational) (hy : G.Rational) (h : F.Maps f.gen G) :
    (F.spec d hx).Maps (f.red d) (G.spec d hy) :=
  fun t => (spec_push_le hf (hx t)).trans (d.spec_mono ((hx t).push_r _) (hy t) (h t))

lemma RIso.spec_act {e : RIso X Y} (he : e.Valid d.zone) (hx : F.Rational) :
    (e ▶ᵣ F).spec d (hx.act e) = (F.spec d hx).move (e.red d he) :=
  SimpleScore.ext fun t => (spec_push he (hx t)).symm

variable {C : A.C} (hk : d.Kills C) (B : SimpleScore (Subobject C))

include hk in
lemma RHom.maps_feed {f : RHom X Y} (hf : f.Valid d.zone)
    (hx : F.Rational) (hy : G.Rational) (h : F.Maps f.gen G) :
    (B.box F hx).Maps (f.feed C) (B.box G hy) := by
  apply maps_box_of_spec d hx hy (p := 𝟙 C) _ (maps_red hf hx hy h) hk
  · rw [id_tensorHom,feed_π hk hf]
  · intro t; simp

namespace RIso

variable {e : RIso X Y}

lemma box_act (he : e.Valid d.zone) (hx : F.Rational) :
    B.box (e ▶ᵣ F) (hx.act e) = (B.box F hx).move (e.feed C d hk he) := by
  have h := push_box_of_spec d hx (hx.act e) (a := B) (𝟙 C) (e.red d he).hom
    (spec_act he hx).symm hk (e.feed C d hk he).hom
    (by rw [id_tensorHom]; exact RHom.feed_π hk he.hom)
  rw [push_id] at h
  exact h.symm

lemma d₁_spec_act (he : e.Valid d.zone) (hx : F.Rational) (hy : G.Rational) :
    ((F.spec d hx).move (e.red d he)).d₁ (G.spec d hy) ≤ d.cost * (e ▶ᵣ F).d₁ G := by
  rw [← spec_act]
  exact d₁_spec_le ..

lemma d₁_box_act [Torsion C] (he : e.Valid d.zone) (hx : F.Rational) (hy : G.Rational) :
    ((B.box F hx).move (e.feed C d hk he)).d₁ (B.box G hy) ≤ deg C * (e ▶ᵣ F).d₁ G := by
  rw [← box_act]
  exact d₁_box_left_le ..

lemma d₁_spec_act_act (he : e.Valid d.zone) (hx : F.Rational)
    {F' : SimpleScore (Cut X)} (hx' : F'.Rational) :
    ((e ▶ᵣ F).spec d (hx.act e)).d₁ ((e ▶ᵣ F').spec d (hx'.act e)) =
      (F.spec d hx).d₁ (F'.spec d hx') := by
  rw [spec_act he,spec_act he,d₁_move_torsion]

include hk in
lemma d₁_box_act_act [Torsion C] (he : e.Valid d.zone) (hx : F.Rational)
    (B' : SimpleScore (Subobject C)) {F' : SimpleScore (Cut X)} (hx' : F'.Rational) :
    (B.box (e ▶ᵣ F) (hx.act e)).d₁ (B'.box (e ▶ᵣ F') (hx'.act e)) =
      (B.box F hx).d₁ (B'.box F' hx') := by
  rw [box_act hk _ he, box_act hk _ he,d₁_move_torsion]

open MeasureTheory Set

lemma cutCost_push (e : RIso X Y) {S : Cut X} (hs : H.Rational S) :
    cutCost (e.push S) ≤ cutCost S + max (e.hom.pole ⊤) (e.inv.pole ⊤) := by
  have k := e.cutDeg_push hs
  rw [cutCost,cutCost,size_push]
  rcases le_or_gt (deg Y / mass Y) (deg X / mass X) with h | h
  · have i := mul_le_mul_of_nonneg_right h (size_nonneg S)
    linarith only [k,i,le_max_left (e.hom.pole ⊤) (e.inv.pole ⊤)]
  · have i := mul_le_mul_of_nonneg_left (size_cut_le S) (sub_nonneg.mpr h.le)
    rw [sub_mul,sub_mul,deg_div_mul_mass,e.mass_eq,deg_div_mul_mass] at i
    rw [e.mass_eq]
    linarith only [k,i,e.pole_balance,le_max_right (e.hom.pole ⊤) (e.inv.pole ⊤)]

lemma cost_act (e : RIso X Y) (hx : F.Rational) {s t : ℝ}
    (hst : s ≤ t) (hl : const s ≤ F) (hu : F ≤ const t) :
    (e ▶ᵣ F).cost ≤ F.cost + (t-s) * max (e.hom.pole ⊤) (e.inv.pole ⊤) := by
  rw [cost_integral_Ioc ((const_le_act ..).mpr hl) ((act_le_const ..).mpr hu),
    cost_integral_Ioc hl hu]
  have ec (c : ℝ) : (∫ _u : ℝ in Ioc s t, c) = (t-s) * c := by
    simp [Real.volume_real_Ioc_of_le hst]
  have fin : volume (Ioc s t) ≠ ⊤ := by simp
  rw [← ec, ← integral_add (integrable_cost F).integrableOn (integrableOn_const fin)]
  exact integral_mono (integrable_cost _).integrableOn
    ((integrable_cost _).integrableOn.integrable.add
      (integrableOn_const fin)) fun u => e.cutCost_push (hx u)

lemma cost_act_self (e : RIso X X) (hx : F.Rational) {s t : ℝ}
    (hst : s ≤ t) (hl : const s ≤ F) (hu : F ≤ const t) :
    (e ▶ᵣ F).cost ≤ F.cost + (t-s) * e.hom.pole ⊤ := by
  simpa [e.pole_inv] using e.cost_act hx hst hl hu

end RIso
end BSD.P2.H

end OAI.NumberTheory.BirchSwinnertonDyer
