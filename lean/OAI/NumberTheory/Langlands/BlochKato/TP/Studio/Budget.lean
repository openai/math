module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Splash
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Taxed
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Envoy

/-!
A movement envoy pays for labeling its wall.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Pixel Filter Scale

variable {I : ℕ → Type} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]
    {S : Finset (Place ℚ)} {x y : ℕ} {E : HS I K} {f : HD I K}

private lemma swab (e : Envoy S x y E f) :
    ∃ side : Bool, ∃ c r h d,
      (if side then Studio.turn E else E).Dab c r h ∧
      HB.natScale ^ 2 * h ≤ d ∧ 0 ≤ d ∧
      f = mark (if side then y else x) (HP.stamp S d) := by
  obtain ⟨side,p⟩ : ∃ side : Bool, Eastward S (if side then y else x)
      (if side then Studio.turn E else E) f :=
    e.2.elim (fun l => ⟨false,l⟩) (fun r => ⟨true,r⟩)
  obtain ⟨c,r,h,d,dab,le,fee⟩ := p
  exact ⟨side,c,r,h,d,dab,le,(mul_nonneg (pow_nonneg HB.natScale_nonneg _) dab.thick).trans le,fee⟩

lemma Envoy.exempt (e : Envoy S x y E f) {q} (tick : Tick S q) :
    ∃ z p, (z = x ∨ z = y) ∧ f = mark z p ∧
      ∀ a, 0 ≤ a → p ⊓ HP.tagPrime q a = 0 := by
  obtain ⟨side,_,_,_,_,_,_,nn,fee⟩ := swab e
  refine ⟨_,_,by cases side <;> simp,fee,fun a ha => ?_⟩
  rw [inf_comm]
  exact HP.tag_inf_stamp _ _ tick.outside ha nn

variable [Stabilizers K] {l : LieQuotient K}

private lemma swab_budget {side : Bool} {c r h d}
    (tax : Taxed l S)
    (dab : (if side then turn E else E).Dab c r h)
    (le : HB.natScale ^ 2 * h ≤ d)
    (nn : 0 ≤ d) (ne : 0 ≤ E) (sh : E.Short) :
    Budget l E side (HP.stamp S d) := by
  refine ⟨ne,sh,?_,HP.stamp_isPin S nn,?_⟩
  · obtain ⟨t,cue⟩ : ∃ t, Cue E t := by
      cases side
      · exact ⟨_,dab.cue⟩
      · exact ⟨-c, by simpa using dab.cue.turn⟩
    exact cue.mono fun _ g i =>
      ⟨_, fun z p => (g i z p.ne').trans (by norm_num)⟩
  · have a := (((HB.draw_natScale.pow 2).mul (draw h)).le (draw d)).mp le
    have da : Draw (if side then Studio.turn E else E)
        (fun n i => if side then (reps E n i).flip else reps E n i) := by
      cases side
      · exact draw E
      · exact (draw E).turn
    filter_upwards [dab, a, da.eventually, ((draw d).stamp (K := K) S).eventually]
      with n g nh ori stamp
    intro i v
    by_cases mem : v.rational ∈ S
    · right
      intro z
      dsimp only
      rw [stamp]
      have b := (g i).le z
      rw [ori] at b
      apply le_trans _ ((HP.eval_stamp S (reps d n i) v).trans (ite_eq_left mem)).ge
      apply le_trans _ (nh i)
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      cases side <;> exact b
    · exact Or.inl (tax _ mem)

lemma Envoy.budget (e : Envoy S x y E f) (tax : Taxed l S) :
    ∃ side p, Budget l E side p ∧ f = mark (if side then y else x) p := by
  obtain ⟨side,c,r,h,d,dab,le,nn,fee⟩ := swab e
  exact ⟨side, _, swab_budget tax dab le nn e.nonneg e.short, fee⟩

lemma Postcard.east_budget {e : Seam K} (he : Postcard e) (tax : Taxed l S) :
    Budget l (HS.const I e) false (HP.stamp S (HB.natScale ^ 4)) := by
  obtain ⟨c,h,r⟩ := he
  have dab := HS.Dab.const (I := I) r
  refine swab_budget tax dab ?_ (pow_nonneg HB.natScale_nonneg _) dab.nonneg dab.short
  apply (((HB.draw_natScale.pow 2).mul (HB.draw_const h)).le (HB.draw_natScale.pow 4)).mpr
  filter_upwards [(tendsto_natCast_atTop_atTop.mono_left uf_le).eventually
    (eventually_ge_atTop (max h 1))] with n b
  change max h 1 ≤ (n : ℝ) at b
  obtain ⟨bh,bn⟩ := max_le_iff.mp b
  intro _
  rw [show 4 = 2 + 2 from rfl, pow_add]
  exact mul_le_mul_of_nonneg_left (bh.trans (by nlinarith)) (sq_nonneg _)

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
