module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Walk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Act
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Box

/-!
# Producing an arc from walk data

`OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Arc.of_walk`.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open BSD.SharedCat BSD.P2 BSD.P2.H BSD.P2.SimpleScore

namespace BSD.FullSha.Arc

variable {k : Knob} {s : Stage k} {A : Arith} {v : Shift A}
variable {R : A.C} [Bundle R] {ι : Type*} [Fintype ι]
variable {C : A.C} {d : Depth A} (hk : d.Kills C)

attribute [-simp] End.one_def End.mul_def


include hk

lemma feed_eq {f g : RHom R R}
    (hf : f.Valid d.zone) (hg : g.Valid d.zone)
    (e : f.red d = g.red d) : f.feed C = g.feed C := by
  have := hk.isIso_whiskerLeft_π R
  rw [← cancel_mono (C ◁ d.π R), RHom.feed_π hk hf, RHom.feed_π hk hg, e]

lemma feed_comm {f g : RHom R R} (hf : f.Valid d.zone) (hg : g.Valid d.zone)
    (h : Commute f g) : g.feed C ≫ f.feed C = f.feed C ≫ g.feed C := by
  rw [← RHom.feed_mul hk hf hg, h.eq, RHom.feed_mul hk hg hf]

lemma swap {I : RIso R R} (hi : I.Valid d.zone)
    {p q : R ⟶ R} (h : I.hom * RHom.map p = RHom.map q * I.hom) :
    C ◁ p ≫ (I.feed C d hk hi).hom =
      (I.feed C d hk hi).hom ≫ C ◁ q := by
  simpa only [RHom.feed_mul hk hi.hom (.map ..), RHom.feed_mul hk (.map ..) hi.hom,
    RHom.feed_map, RIso.feed_hom] using congrArg (RHom.feed · C) h

lemma feed_rel {p : R ⟶ R} {P Q H : RIso R R}
    (hP : P.Valid d.zone) (hQ : Q.Valid d.zone) (hH : H.Valid d.zone)
    (e : (RHom.map p * H.hom * P.hom).red d = (RHom.map p * Q.hom * H.hom).red d) :
    P.hom.feed C ≫ H.hom.feed C ≫ C ◁ p =
      H.hom.feed C ≫ Q.hom.feed C ≫ C ◁ p := by
  have hp := RHom.Valid.map d.zone p
  simpa only [RHom.feed_mul hk (hp.mul hH.hom) hP.hom,
    RHom.feed_mul hk (hp.mul hQ.hom) hH.hom,
    RHom.feed_mul hk hp hH.hom, RHom.feed_mul hk hp hQ.hom, RHom.feed_map]
    using feed_eq hk ((hp.mul hH.hom).mul hP.hom) ((hp.mul hQ.hom).mul hH.hom) e

lemma feed_deep {p q : R ⟶ R} {h : RHom R R} (hh : h.Valid d.zone)
    {e : Depth A}
    (he : (RHom.map p * h * RHom.map q).debt d.zone 0 e = 0) :
    Walk.deep e (C ◁ q ≫ h.feed C ≫ C ◁ p) := by
  have hp := RHom.Valid.map d.zone p
  have hq := RHom.Valid.map d.zone q
  rw [← RHom.feed_map, ← RHom.feed_map, ← RHom.feed_mul hk hp hh,
    ← RHom.feed_mul hk (hp.mul hh) hq]
  exact fun S ↦ ⟨_,(RHom.feed_natural (hk.of_mono S.arrow) hk ((hp.mul hh).mul hq) _).symm,
    RHom.image_feed_le_down he le_rfl (hk.of_mono S.arrow)⟩


variable {W : SimpleScore (Cut R)} (hW : W.Rational)
variable (x : SimpleScore (Subobject C))

omit hk in
lemma box_eq {W' : SimpleScore (Cut R)} (hW' : W'.Rational) (e : W = W') :
    x.box W hW = x.box W' hW' := by subst W'; rfl

lemma stationary {I : RIso R R} (hi : I.Valid d.zone) (h : I ▶ᵣ W = W) :
    (x.box W hW).move (I.feed C d hk hi) = x.box W hW := by
  rw [← RIso.box_act]
  exact box_eq (hW.act I) x hW h

lemma proxim [Torsion C] {T P : RIso R R}
    (hT : T.Valid d.zone) (hP : P.Valid d.zone)
    {ε : ℝ} (mass_eq : deg (C ⊗ R) = deg C)
    (h : (T ▶ᵣ W).d₁ (P ▶ᵣ W) ≤ ε) :
    ((x.box W hW).move (T.feed C d hk hT)).d₁
      ((x.box W hW).move (P.feed C d hk hP)) ≤ deg (C ⊗ R) * ε := by
  rw [← RIso.box_act, ← RIso.box_act, mass_eq]
  exact (d₁_box_left_le ..).trans
    (mul_le_mul_of_nonneg_left h (Torsion.deg_nonneg inferInstance))

omit hk
variable {κ : ℝ}


include hW in
/-- Making an arc via a walk. Around a generic score W, compare static
operators T and U. Extended paths P and Q compare favorably with the
static operators on a variant with block offsets. The extended paths
are matched by translation H (on half of the blocks), accurate up to
twice the scale depth. Translation's matrix coefficients respect a
depth profile in terms of offset drops. I gives the block-half symmetry. -/
public theorem of_walk
    (mass_one : mass R = 1)
    (b : Blocks ι (End R)) (w : ι → ℝ) (L : Set ι)
    (hw : b.gen.Splits W)
    {T U P Q H I : RIso R R}
    (vT : T.Valid v.zone) (vU : U.Valid v.zone)
    (vP : P.Valid v.zone) (vQ : Q.Valid v.zone)
    (vH : H.Valid v.zone) (vI : I.Valid v.zone)
    (hT : ∀ i, Commute T.hom (RHom.map (b.p i).coeHom))
    (hU : ∀ i, Commute U.hom (RHom.map (b.p i).coeHom))
    (hI : I ▶ᵣ W = W)
    (ex : I.hom * RHom.map (b.sel L).coeHom =
      RHom.map (b.sel Lᶜ).coeHom * I.hom)
    (hIT : Commute I.hom T.hom)
    (hIU : Commute I.hom U.hom)
    (hH : H ▶ᵣ W = W)
    (hHT : Commute H.hom T.hom)
    (rel : ∀ D : ℝ, 0 < D → D ≤ 2 * κ →
      (RHom.map (b.sel L).coeHom * H.hom * P.hom).red (v D) =
        (RHom.map (b.sel L).coeHom * Q.hom * H.hom).red (v D))
    (nearT : (T ▶ᵣ (W + b.off w)).d₁ (P ▶ᵣ (W + b.off w)) ≤ s.arcErr)
    (nearU : (U ▶ᵣ (W + b.off w)).d₁ (Q ▶ᵣ (W + b.off w)) ≤ s.arcErr)
    (entries : ∀ i j, ∃ t : ℝ, 0 ≤ t ∧
      w j ≤ w i + s.arcRate * t / (8 * κ) + s.arcErr ∧
      (RHom.map (b.p i).coeHom * H.hom * RHom.map (b.p j).coeHom).debt
        v.zone 0 (v t) = 0) :
    Arc s v κ (T ▶ᵣ W) (U ▶ᵣ W) := by
  apply Walk.arc_of_budget
  intro _ _ D hD hd C _ hk x δ hδ hbudget
  replace vT := vT.zone D
  replace vU := vU.zone D
  replace vP := vP.zone D
  replace vQ := vQ.zone D
  replace vH := vH.zone D
  replace vI := vI.zone D
  have m : deg (C ⊗ R) = deg C := by
    simp [deg_tensor_right, mass_one, Torsion.mass_zero (inferInstance : Torsion C)]
  rw [RIso.box_act hk x vT hW, RIso.box_act hk x vU hW, ← m]
  refine Walk.estimate w L (hw.box x hW) _ _
    (P.feed _ _ hk vP) (Q.feed _ _ hk vQ) (H.feed _ _ hk vH) (I.feed _ _ hk vI)
    ?_ ?_ (stationary _ _ _ _ hI) ?_
    (feed_comm hk vI.hom vT.hom hIT) (feed_comm hk vI.hom vU.hom hIU)
    (feed_comm hk vH.hom vT.hom hHT) ?_
    hδ (hw.box_off x hW w) (proxim _ _ _ _ _ m nearT) (proxim _ _ _ _ _ m nearU) ?_
  · intro i
    rw [Blocks.whisker_p]
    exact swap hk vT (hT i)
  · intro i
    rw [Blocks.whisker_p]
    exact swap hk vU (hU i)
  · rw [Blocks.whisker_sel, Blocks.whisker_sel]
    exact swap hk vI ex
  · rw [Blocks.whisker_sel]
    exact feed_rel hk vP vQ vH (rel D hD hd)
  · rw [hw.box_off]
    refine Walk.depth_drop w hw ?_ ?_ hbudget
    · exact (stationary hk hW 0 vH hH).le
    · intro i j
      obtain ⟨t,ht,hij,hc⟩ := entries i j
      exact ⟨t, ht, hij, feed_deep hk vH.hom (by rwa [v.zone_eq hD])⟩

end BSD.FullSha.Arc

end OAI.NumberTheory.BirchSwinnertonDyer
