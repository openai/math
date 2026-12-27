module

public import OAI.NumberTheory.BirchSwinnertonDyer.Fubini
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Impl.Fubini


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol
open Probe Probe.RAb

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]

namespace Impl

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

variable {X Y Z A V B : P.RAb}
    {i : X ⟶ Y} {j : Y ⟶ Z} {k : X ⟶ Z}
    {q : Y ⟶ A} {p : Z ⟶ V} {a : A ⟶ V}
    {b : V ⟶ B} {r : Z ⟶ B}

structure FlagLaw (i : X ⟶ Y) (q : Y ⟶ A) (j : Y ⟶ Z) (r : Z ⟶ B) (d : ℝ) : Prop where
  upper (S : Z.Part) :
    vol S ≤ vol (S.image r) + vol ((S.preimage j).image q) +
      vol (S.preimage (i ≫ j)) + d
  lower (S : Z.Part) (T : Y.Part) (U : X.Part) :
    vol (S.image r) + vol (T.image q) + vol U + d ≤
      vol (S + T.image j + U.image (i ≫ j))

variable [P.Saturated]

private theorem left_law (h₁ : LC.SES i q) (h₂ : LC.SES j r) :
    FlagLaw i q j r (defect i q + defect j r) where
  upper S := by
    refine (h₂.fiber S).trans ((add_le_add (add_le_add le_rfl (h₁.fiber _)) le_rfl).trans ?_)
    rw [Part.preimage_comp, EReal.coe_add]
    exact le_of_eq (by ac_rfl)
  lower S T U := by
    rw [Part.image_comp, add_assoc S, ← Part.image_add, EReal.coe_add]
    exact le_trans (le_of_eq (by ac_rfl)) ((add_le_add (add_le_add le_rfl
      (h₁.sum T U)) le_rfl).trans (h₂.sum S _))

omit [P.Saturated] in
private theorem exchange (h₂ : LC.SES j r) (h₄ : LC.SES a b)
    (ha : q ≫ a = j ≫ p) (hr : p ≫ b = r) (S : Z.Part) :
    (S.image p).preimage a = (S.preimage j).image q := by
  have := h₄.mono
  have ej := image_exact h₂.shortExact.ses.toExactPair
  have ea := image_exact h₄.shortExact.ses.toExactPair
  rw [← Part.preimage_image_of_mono ((S.image p).preimage a) a,
    ← Part.preimage_image_of_mono ((S.preimage j).image q) a]
  rw [Part.image_preimage, ← Part.image_comp, ha, Part.image_comp, Part.image_preimage,
    ← Subobject.part_image, ea, Subobject.part_kernel, inf_comm, ← Part.image_inf_preimage,
    ← Part.preimage_comp, hr, ← Subobject.part_image, ej, Subobject.part_kernel, inf_comm]

private theorem right_law (h₂ : LC.SES j r) (h₃ : LC.SES k p) (h₄ : LC.SES a b)
    (hk : i ≫ j = k) (ha : q ≫ a = j ≫ p) (hr : p ≫ b = r) :
    FlagLaw i q j r (defect k p + defect a b) where
  upper S := by
    refine (h₃.fiber S).trans ((add_le_add (add_le_add (h₄.fiber _) le_rfl) le_rfl).trans ?_)
    rw [exchange h₂ h₄ ha hr, ← Part.image_comp, hr, hk, EReal.coe_add]
    exact le_of_eq (by ac_rfl)
  lower S T U := by
    rw [hk]
    refine le_trans ?_ (h₃.sum (S + T.image j) U)
    rw [Part.image_add, ← Part.image_comp, ← ha, Part.image_comp]
    refine le_trans ?_ (add_le_add (add_le_add (h₄.sum _ _) le_rfl) le_rfl)
    rw [← Part.image_comp, hr, EReal.coe_add]
    exact le_of_eq (by ac_rfl)

private theorem law_le {d e : ℝ} (h₁ : LC.SES i q) (h₂ : LC.SES j r)
    (hd : FlagLaw i q j r d) (he : FlagLaw i q j r e) : d ≤ e := by
  let G := h₂.mid.gauge
  obtain ⟨J, R, s⟩ := compatible h₂ (B := G) h₂.mid.isLC
  obtain ⟨K, Q, t⟩ := compatible h₁ s.ker
  rw [← EReal.coe_le_coe_iff]
  refine e_le_of_pos fun ε hε => ?_
  obtain ⟨u, hu, fu⟩ := t.quot.flat 1 (half_pos hε)
  obtain ⟨v, hv, fv⟩ := t.ker.flat (u+1) (half_pos hε)
  let D := G.ball 1 + (J.ball u).image j + (K.ball v).image (i ≫ j)
  have eD : D = G.ball 1 + (J.ball u + (K.ball v).image i).image j := by
    rw [Part.image_add, ← Part.image_comp, ← add_assoc]
  have er : D.image r = R.ball 1 := by rw [eD, s.image_sum, s.image]
  have ej : D.preimage j ≤ J.ball (u+1) + (K.ball v).image i := by
    rw [eD, add_comm, Part.preimage_image_add, s.preimage, add_right_comm]
    exact add_le_add (J.add_ball hu.le zero_le_one) le_rfl
  have eq : (D.preimage j).image q ≤ Q.ball (u+1) :=
    (Part.image_mono _ ej).trans (by rw [t.image_sum, t.image])
  have ei : D.preimage (i ≫ j) ≤ K.ball (v+(u+1)) := by
    rw [Part.preimage_comp]
    refine (Part.preimage_mono _ ej).trans ?_
    rw [add_comm, Part.preimage_image_add, t.preimage]
    exact K.add_ball hv.le (by positivity)
  have h := (hd.lower ..).trans (he.upper D)
  rw [er, s.image, t.image] at h
  refine (((s.quot.finiteVol zero_lt_one).eFin.add (t.quot.finiteVol hu).eFin).add
    (t.ker.finiteVol hv).eFin).add_le.mp (h.trans ?_)
  refine (add_le_add (add_le_add (add_le_add le_rfl ((vol_mono eq).trans fu.le))
    ((vol_mono ei).trans fv.le)) le_rfl).trans ?_
  have εε : (↑(ε/2) : EReal) + ↑(ε/2) = ε := by rw [← EReal.coe_add, add_halves]
  conv_rhs => rw [← εε]
  exact le_of_eq (by ac_rfl)

theorem defect_assoc (h₁ : LC.SES i q) (h₂ : LC.SES j r)
    (h₃ : LC.SES k p) (h₄ : LC.SES a b)
    (hk : i ≫ j = k) (ha : q ≫ a = j ≫ p) (hr : p ≫ b = r) :
    defect i q + defect j r = defect k p + defect a b := by
  have h := left_law h₁ h₂
  have h' := right_law h₂ h₃ h₄ hk ha hr
  exact le_antisymm (law_le h₁ h₂ h h') (law_le h₁ h₂ h' h)

end Impl
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
