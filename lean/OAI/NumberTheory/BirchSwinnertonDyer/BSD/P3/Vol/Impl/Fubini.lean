module

public import OAI.NumberTheory.BirchSwinnertonDyer.LC


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol
open Probe Probe.RAb

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]

namespace Impl

variable {X Y Z : P.RAb} {f : X ⟶ Y} {g : Y ⟶ Z}

/-! ### Cost bounds in an exact sequence -/

private theorem part_modular (D U V : Y.Part) :
    D ⊓ (U+V) ≤ U + (V ⊓ (D-U)) := by
  intro T w h
  obtain ⟨hw, huv⟩ := h
  rw [Part.add_apply] at huv ⊢
  refine huv.mono ?_
  rintro _ a ⟨u, v, hu, hv, e⟩
  refine ⟨u, v, hu, ⟨hv, ?_⟩, e⟩
  simpa [← e] using Part.mem_sub (D.res a hw) hu

theorem cost_upper (s : ExactPair f g) (D U : Y.Part) (V : X.Part) :
    h D (U + V.image f) ≤
      h (D.image g) (U.image g) + h ((D-U).preimage f) V := by
  rw [h_image]
  refine (h_triangle_inf ..).trans (add_le_add le_rfl ?_)
  have e : Part.preimage 0 g = Part.image ⊤ f := by
    rw [← Subobject.part_image, image_exact s, Subobject.part_kernel]; rfl
  rw [Part.preimage_image, e]
  refine (h_mono_left (part_modular ..) _).trans ?_
  rw [← Part.image_preimage]
  refine (h_add_add_le ..).trans ?_
  rw [h_self, zero_add]
  exact h_image_le ..

theorem cost_lower (s : ExactPair f g) (U : Y.Part) (V : X.Part) (D : Y.Part) :
    h (U.image g) (D.image g) + h V (D.preimage f) ≤ h (U + V.image f) D := by
  let p := Y.fst X + Y.snd X ≫ f
  have e : RAb.pair 0 (𝟙 X) ≫ p = f := by simp [p, ← Category.assoc]
  have e' : p ≫ g = Y.fst X ≫ g := by simp [p, s.zero]
  have lo := h_lower U V (D.preimage p)
  rw [← Part.preimage_comp, e, ← h_image _ p] at lo
  refine le_trans ?_ (lo.trans (h_mono_left ?_ D))
  · rw [h_image]
    refine add_le_add (h_anti_right _ ?_) le_rfl
    rw [Part.image_le_iff_le_preimage, ← Part.preimage_comp, ← e', Part.preimage_comp]
    exact Part.preimage_mono _ (Part.image_le_iff_le_preimage.mp le_rfl)
  · rw [Part.image_le_iff_le_preimage]
    rintro T w ⟨hx, hy⟩
    exact Part.mem_add hx (Part.mem_image f hy)

private theorem image_sum (s : ExactPair f g) (U : Y.Part) (V : X.Part) :
    (U + V.image f).image g = U.image g := by
  rw [Part.image_add, ← Part.image_comp, s.zero]
  have h : V.image (0 : X ⟶ Z) = ⊥ :=
    bot_unique (Part.image_le_iff_le_preimage.mpr (fun _ _ _ => by simp))
  rw [h, Part.add_bot]

/-! ### Compatible gauges -/

structure Compatible (K : Gauge X) (B : Gauge Y) (Q : Gauge Z)
    (f : X ⟶ Y) (g : Y ⟶ Z) : Prop extends IsSES f g where
  ker : K.IsLC
  mid : B.IsLC
  quot : Q.IsLC
  preimage (r : ℝ) : (B.ball r).preimage f = K.ball r
  image (r : ℝ) : (B.ball r).image g = Q.ball r

theorem compatible [P.Saturated] (s : LC.SES f g) {B : Gauge Y} (h : B.IsLC) :
    ∃ K Q, Compatible K B Q f g := by
  have := s.mono
  have := s.epi
  refine ⟨B.induced f (h.closed_of_ses s), B.quotient g (h.isClosed_kernel s.right _),
    s.shortExact.ses, h.induced _ _, h, h.quotient _ _, fun _ => rfl, fun _ => rfl⟩

namespace Compatible

variable {K : Gauge X} {B : Gauge Y} {Q : Gauge Z}
variable (s : Compatible K B Q f g)
include s

theorem image_sum (U : Y.Part) (V : X.Part) :
    (U + V.image f).image g = U.image g := Impl.image_sum s.toExactPair U V

theorem image_ker_ball (r : ℝ) : (K.ball r).image f ≤ B.ball r := by
  rw [Part.image_le_iff_le_preimage, s.preimage]

theorem add_ball {a b} (ha : 0 < a) (hb : 0 < b) :
    B.ball a + (K.ball b).image f ≤ B.ball (a+b) :=
  (add_le_add le_rfl (s.image_ker_ball _)).trans (B.add_ball ha.le hb.le)

variable [P.Saturated]

theorem sum_ball_finite {a b} (ha : 0 < a) (hb : 0 < b) :
    FiniteVol (B.ball a + (K.ball b).image f) := by
  refine ⟨vol_ne_bot_mono ?_ (s.mid.finiteVol ha).1,
    vol_ne_top_mono (s.add_ball ha hb) (s.mid.ball_ne_top _)⟩
  simpa using (add_le_add (le_refl (B.ball a))
    (show 0 ≤ (K.ball b).image f from bot_le))

/-! ### Comparing two trials

Our `T'` is B(a+r) + f(K b); this slight enlargement has the
same radius control. We add rather than subtract, so most bounds
work directly even for trials having null sets.
-/

variable {a b r : ℝ}

private theorem lower {S : Y.Part} (ha : 0 < a) (hr : 0 < r) (hS : S ≤ B.ball r) :
    vol (Q.ball a) + vol (K.ball b) + vol S ≤
      vol (S.image g) + vol (S.preimage f) +
        vol (B.ball (a+r) + (K.ball b).image f) := by
  by_cases h : vol S = ⊥
  · simp [h]
  have := s.epi
  have h₁ := s.mid.lc.vol_image_ne_bot g h
  have h₂ := s.mid.lc.vol_preimage_ne_bot f h
  refine (add_le_add (add_le_add (vol_le (.inl h₁)) (vol_le (.inl h₂))) le_rfl).trans ?_
  rw [add_add_add_comm, ← EReal.coe_ennreal_add, add_assoc, add_left_comm]
  rw [← s.image]
  refine add_le_add le_rfl
    ((add_le_add (EReal.coe_ennreal_strictMono.monotone
      (cost_lower s.toExactPair ..)) le_rfl).trans ((s.mid.lc.pad_sub ..).trans (vol_mono ?_)))
  refine (Part.sub_mono le_rfl hS).trans ?_
  rw [sub_eq_add_neg, B.neg_ball, add_right_comm]
  exact add_le_add (B.add_ball ha.le hr.le) le_rfl

private theorem upper {U : Y.Part} {V : X.Part}
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hU : U ≤ B.ball r) (hV : V ≤ K.ball r) :
    vol (B.ball (a+r) + (K.ball b).image f) + (vol (U.image g) + vol V) ≤
      vol (U + V.image f) +
        (vol (Q.ball (a+r+r)) + vol (K.ball (a+r+b+r+r))) := by
  let D := B.ball (a+r) + (K.ball b).image f
  by_cases h₁ : vol (U.image g) = ⊥
  · simp [h₁]
  by_cases h₂ : vol V = ⊥
  · simp [h₂]
  have hc : h D (U + V.image f) ≤
      h (Q.ball (a+r)) (U.image g) + h (K.ball (a+r+b+r)) V := by
    refine (cost_upper s.toExactPair _ _ _).trans (add_le_add ?_ (h_mono_left ?_ _))
    · unfold D; rw [s.image_sum, s.image]
    · rw [← s.preimage]
      refine Part.preimage_mono _ ((Part.sub_mono (s.add_ball (by positivity) hb) hU).trans ?_)
      rw [sub_eq_add_neg, B.neg_ball]
      exact B.add_ball (by positivity) hr.le
  have fin := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
    ⟨s.quot.h_ball_pos h₁ _, s.ker.h_ball_pos h₂ _⟩) hc
  refine (add_le_add ((vol_le (.inr fin)).trans
    (add_le_add (EReal.coe_ennreal_strictMono.monotone hc) le_rfl)) le_rfl).trans ?_
  rw [add_assoc, add_left_comm]
  refine add_le_add le_rfl ?_
  rw [EReal.coe_ennreal_add, add_add_add_comm]
  have hu : U.image g ≤ Q.ball r := (Part.image_mono _ hU).trans_eq (s.image _)
  refine add_le_add ((s.quot.lc.pad_sub ..).trans (vol_mono ((Part.sub_mono le_rfl hu).trans ?_)))
    ((s.ker.lc.pad_sub ..).trans (vol_mono ((Part.sub_mono le_rfl hV).trans ?_)))
  · rw [sub_eq_add_neg, Q.neg_ball]; exact Q.add_ball (by positivity) hr.le
  · rw [sub_eq_add_neg, K.neg_ball]; exact K.add_ball (by positivity) hr.le

private theorem cross {S U : Y.Part} {V : X.Part}
    (hr : 0 < r) (hS : S ≤ B.ball r) (hU : U ≤ B.ball r) (hV : V ≤ K.ball r) :
    vol S + (vol (U.image g) + vol V) ≤
      vol (S.image g) + vol (S.preimage f) + vol (U + V.image f) := by
  refine e_le_of_pos fun ε hε => ?_
  obtain ⟨a, ha, qa⟩ := s.quot.flat (r+r) (half_pos hε)
  obtain ⟨b, hb, kb⟩ := s.ker.flat (a+r+r+r) (half_pos hε)
  refine ((s.quot.finiteVol ha).eFin.add (s.ker.finiteVol hb)).add_le.mp ?_
  rw [← add_assoc]
  refine (add_le_add (s.lower ha hr hS) le_rfl).trans ?_
  rw [add_assoc]
  refine (add_le_add le_rfl (s.upper ha hb hr hU hV)).trans ?_
  rw [← add_assoc]
  have h := add_le_add qa.le kb.le
  rw [add_add_add_comm (vol (Q.ball a)), ← EReal.coe_add, add_halves, ← add_assoc a,
    show b + (a+r+r+r) = a+r+b+r+r from by ring] at h
  exact (add_le_add le_rfl h).trans (le_of_eq (by ac_rfl))

private theorem cross_all (S U : Y.Part) (V : X.Part) :
    vol S + (vol (U.image g) + vol V) ≤
      vol (S.image g) + vol (S.preimage f) + vol (U + V.image f) := by
  have h : vol (U.image g) = ⨆ t, vol ((U ⊓ B.ball t).image g) := by
    rw [← vol_iSup, ← Part.image_iSup, ← inf_iSup_eq, B.exhaust, inf_top_eq]
  rw [B.vol_inf_ball S, h, K.vol_inf_ball V]
  simp only [e_iSup_add, e_add_iSup, iSup_le_iff]
  intro a b c
  refine (s.cross (r := max (max (max a b) c) 1) (by positivity) ?_ ?_ ?_).trans ?_
  · exact inf_le_right.trans (B.ball_mono (by simp))
  · exact inf_le_right.trans (B.ball_mono (by simp))
  · exact inf_le_right.trans (K.ball_mono (by simp))
  · exact add_le_add
      (add_le_add (vol_mono (Part.image_mono _ inf_le_left))
        (vol_mono (Part.preimage_mono _ inf_le_left)))
      (vol_mono (add_le_add inf_le_left (Part.image_mono _ inf_le_left)))

/-! ### The common normalization -/

theorem exists_defect : ∃ d, IsDefect f g d := by
  let L (d : EReal) := ∀ (U : Y.Part) (V : X.Part),
    vol (U.image g) + vol V + d ≤ vol (U + V.image f)
  let c := ⨆ d, ⨆ _ : L d, d
  have hc : L c := by
    intro U V
    simp only [c, e_add_iSup, iSup_le_iff]
    exact fun _ h => h U V
  have := s.epi
  have fiber_bounded {r : ℝ} {S : Y.Part} (hs : S ≤ B.ball r) :
      vol S ≤ vol (S.image g) + vol (S.preimage f) + c := by
    by_cases hS : vol S = ⊥
    · rw [hS]; exact bot_le
    have fin : EFin (vol (S.image g) + vol (S.preimage f)) := by
      refine EFin.add ⟨s.mid.lc.vol_image_ne_bot _ hS, ?_⟩
        ⟨s.mid.lc.vol_preimage_ne_bot _ hS, ?_⟩
      · exact vol_ne_top_mono ((Part.image_mono _ hs).trans_eq (s.image _))
          (s.quot.ball_ne_top _)
      · exact vol_ne_top_mono ((Part.preimage_mono _ hs).trans_eq (s.preimage _))
          (s.ker.ball_ne_top _)
    obtain ⟨d, hd⟩ := (addReal (vol (S.image g) + vol (S.preimage f)).toReal).surjective (vol S)
    change d + _ = _ at hd
    rw [fin.real, add_comm] at hd
    rw [← hd]
    refine add_le_add le_rfl (le_iSup_of_le d (le_iSup_of_le ?_ le_rfl))
    intro U V
    refine fin.add_le.mp ?_
    rw [add_comm _ d, ← add_assoc, hd]
    exact s.cross_all S U V
  have fiber (S : Y.Part) : vol S ≤ vol (S.image g) + vol (S.preimage f) + c := by
    rw [B.vol_inf_ball S]
    exact iSup_le fun _ => (fiber_bounded inf_le_right).trans
      (add_le_add (add_le_add (vol_mono (Part.image_mono _ inf_le_left))
        (vol_mono (Part.preimage_mono _ inf_le_left))) le_rfl)
  have cl : c ≠ ⊥ :=
    (EReal.add_ne_bot_iff.mp (ne_bot_of_le_ne_bot (s.mid.finiteVol zero_lt_one).1 (fiber _))).2
  have cr : c ≠ ⊤ := by
    have h := ne_top_of_le_ne_top (s.sum_ball_finite zero_lt_one zero_lt_one).2 (hc _ _)
    rw [s.image] at h
    have pos := ((s.quot.finiteVol zero_lt_one).eFin.add (s.ker.finiteVol zero_lt_one)).1
    exact ((EReal.add_ne_top_iff_ne_top₂ pos cl).mp h).2
  exact ⟨c.toReal, (fun S => by rw [EReal.coe_toReal cr cl]; exact fiber S),
    fun U V => by rw [EReal.coe_toReal cr cl]; exact hc U V⟩

private theorem defect_le {d e : ℝ} (hd : IsDefect f g d) (he : IsDefect f g e) : d ≤ e := by
  rw [← EReal.coe_le_coe_iff]
  refine e_le_of_pos fun ε hε => ?_
  obtain ⟨b, hb, kb⟩ := s.ker.flat 1 hε
  have upper : (B.ball 1 + (K.ball b).image f).preimage f ≤ K.ball (b+1) :=
    (Part.preimage_mono _ (s.add_ball zero_lt_one hb)).trans (by rw [s.preimage, add_comm])
  have h := (hd.sum (B.ball 1) (K.ball b)).trans (he.fiber _)
  rw [s.image_sum, s.image] at h
  refine (((s.quot.finiteVol zero_lt_one).eFin.add (s.ker.finiteVol hb)).add_le.mp
    (h.trans ((add_le_add (add_le_add le_rfl ((vol_mono upper).trans kb.le)) le_rfl).trans ?_)))
  exact le_of_eq (by ac_rfl)

theorem unique_defect {d e : ℝ} (hd : IsDefect f g d) (he : IsDefect f g e) : d = e :=
  le_antisymm (s.defect_le hd he) (s.defect_le he hd)

end Compatible

theorem exists_unique_defect [P.Saturated] (s : LC.SES f g) : ∃! d, IsDefect f g d := by
  obtain ⟨_, _, h⟩ := compatible s s.mid.isLC
  obtain ⟨d, hd⟩ := h.exists_defect
  exact ⟨d, hd, fun _ he => h.unique_defect he hd⟩

end Impl
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
