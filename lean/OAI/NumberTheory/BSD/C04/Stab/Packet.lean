module

public import OAI.NumberTheory.BSD.C04.Stab.PacketGap
import OAI.NumberTheory.BSD.C04.Face.Append
import OAI.NumberTheory.BSD.C04.Face.Singleton
import OAI.NumberTheory.BSD.C04.Herm.RankOne
import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.More

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj OAI.NumberTheory.HeckeWeil.AR

/-!
# Proof of transverse pullback

The gap between pullback and original cut cannot decrease under
padding along the packet ray. High on this ray, quotient lengths
match single-face capacity up to the global factor `c*d`. Therefore
cover by the tested wall and an alternate (thickness approaching
the effective span of the source) forces the gap to be arbitrarily small.
-/

open Filter

namespace OAI.NumberTheory.BSD.WallAct.TransverseTest

variable {C : Stage}

private lemma cost_bound {X Y Z : C.Obj} (f : X ⟶ₒ Z) (g : Y ⟶ₒ Z)
    {U : X.Cut} {V : Y.Cut} {W : Z.Cut}
    (hf : f.map U ≤ W) (hg : g.map V ≤ W)
    (cover : f.range ⊔ g.range = ⊤) :
    gap (f.comap W) U ≤ qlen U + qlen V - qlen W := by
  have h := gap_sup_le (f.map ⊤) (g.map ⊤) W W
  rw [show f.map ⊤ ⊔ g.map ⊤ = ⊤ from cover, sup_idem,
      Hom.gap_map, Hom.gap_map, gap_top_left, gap_top_left, gap_top_left] at h
  rw [gap_of_ge ((f.gc ..).mp hf), ← qlen_sub_qlen]
  linarith only [h, qlen_anti ((g.gc ..).mp hg)]

variable {ι : Type} [Finite ι]
  {X : Herm ι ℚ → C.Obj} {D : WallAct WallPos.weight X}
  {S : Herm ι ℚ → Prop} {U : ∀ A, (X A).Cut}
  {v : Col ι} {w w' : Wall ι} {c d : ℝ}
  (H : D.TransverseTest S U v w w' c d)
  {A B : Herm ι ℚ}

private noncomputable abbrev F (v : Col ι) := (⊥ : Face ι ℚ).add (v.wall 0) 1

private lemma high (hp : (F v).PD A) :
    ∀ᶠ t : ℚ in atTop, (A + t • v.sq ℚ).PD := by
  simpa only [Face.bot_pd_iff, Wall.sq_wall] using
    (Face.bottom_free (v.wall 0)).eventually_pd one_pos hp

include H

private lemma high_vol (h : S A) (hp : (F v).PD A) :
    ∀ᶠ t : ℚ in atTop, qlen (U (A + t • v.sq ℚ)) = (c*d) * (F v).val A := by
  obtain ⟨n, hn⟩ := exists_nat_gt d
  have hp' : (F v).PD (A + (-(n:ℚ)) • v.sq ℚ) := by
    simpa only [Wall.sq_wall] using
      ((Face.bottom_free (v.wall 0)).pd_eff_add one_pos (-(n:ℚ))).mpr hp
  filter_upwards [high hp, high hp'] with t ht ht'
  have hn' : (n:ℚ) < (A + t • v.sq ℚ).span (v.vec ℚ) := by
    rw [← ht.pd_sub_outer (v.vec_ne_zero ℚ), ← Col.sq_eq,
        sub_eq_add_neg, add_right_comm, ← neg_smul]
    exact ht'
  have hs : d < (A + t • v.sq ℚ).span (v.vec ℚ) := hn.trans (by exact_mod_cast hn')
  have he : (F v).cap (A + t • v.sq ℚ) = (F v).cap A := Face.cap_congr (by
    simpa only [Wall.sq_wall] using (Face.bottom_free (v.wall 0)).eff_add one_pos A t)
  rw [H.vol (H.normal h t), min_eq_right ((div_le_one (H.d_nonneg.trans_lt hs)).mpr hs.le),
      ← hp.cap_eq_val, ← he, F, Face.cap_bot_add _ _ one_pos ht, one_mul, Rat.cast_div]
  ring

private lemma gap_pad (ha : S A) (s : Thick ℚ) (e : A + s.val • w.sq ℚ = B)
    (t : Thick ℚ) {A' B'}
    (ea : A + t.val • v.sq ℚ = A') (eb : B + t.val • v.sq ℚ = B') :
    gap (((D.single w s).run A B).comap (U B)) (U A) ≤
    gap (((D.single w s).run A' B').comap (U B')) (U A') := by
  have hb : S B := e ▸ H.ray ha s.val
  rw [← H.comap_normal ha t ea, ← H.comap_normal hb t eb,
      ← Hom.comp_comap, ← GOp.run_mul_right _ _ (by simpa [WallPos.weight_single] using e),
      D.single_commute _ _ w s, GOp.run_mul_right _ _
        (by simpa [WallPos.weight_single, Wall.sq_wall] using ea), Hom.comp_comap]
  exact Hom.gap_comap_le_comap ..

private lemma gap_cost (ha : S A) (s : Thick ℚ) (e : A + s.val • w.sq ℚ = B)
    (r : Thick ℚ) (hp : (F v).PD (A + (-r.val) • w.sq ℚ)) :
    gap (((D.single w s).run A B).comap (U B)) (U A) ≤
      (c*d) * (F v).val A +
      (c*d) * (F v).val (B + (-r.val) • w.sq ℚ) -
      (c*d) * (F v).val B := by
  have hb : S B := e ▸ H.ray ha s.val
  have hc := H.ray hb (-r.val)
  have ha' : (F v).PD A := by
    apply hp.mono
    exact add_le_of_nonpos_right
      (smul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr r.prop) (w.sq_nonneg ℚ))
  have hb' : (F v).PD B := by
    rw [← e]
    exact ha'.add_nonneg (smul_nonneg s.prop (w.sq_nonneg ℚ))
  have hc' : (F v).PD (B + (-r.val) • w.sq ℚ) := by
    rw [← e, add_right_comm]
    exact hp.add_nonneg (smul_nonneg s.prop (w.sq_nonneg ℚ))
  obtain ⟨t, ht, ht', hva, hvb, hvc⟩ :=
    ((eventually_ge_atTop 0).and ((high hp).and ((H.high_vol ha ha').and
      ((H.high_vol hb hb').and (H.high_vol hc hc'))))).exists
  rw [← hva, ← hvb, ← hvc]
  refine (H.gap_pad ha s e ⟨t,ht⟩ rfl rfl).trans ?_
  have e₁ : A + t • v.sq ℚ + s.val • w.sq ℚ = B + t • v.sq ℚ := by
    rw [add_right_comm, e]
  have e₂ : B + (-r.val) • w.sq ℚ + t • v.sq ℚ + r.val • w.sq ℚ = B + t • v.sq ℚ := by
    rw [add_right_comm, neg_smul, neg_add_cancel_right]
  refine cost_bound _ _ (H.map (H.normal ha t) s e₁) (H.map' (H.normal hc t) r e₂) ?_
  rw [← GOp.range_eq _ (by simpa [WallPos.weight_single] using e₁),
      ← GOp.range_eq _ (by simpa [WallPos.weight_single, ← H.alt.sq ℚ] using e₂)]
  refine H.cover (H.normal hb t) s r ?_
  rw [add_smul, ← e₁, ← sub_sub, add_sub_cancel_right, sub_eq_add_neg, add_right_comm,
      ← neg_smul]
  exact ht'

omit H in
private lemma slope_bound {x m : ℝ} {a : ℚ} (ha : 0 < a)
    (h : ∀ y : ℚ, 0 < y → y < a → x ≤ m * y) : x ≤ 0 := by
  by_contra! hx
  let k := max m 1
  have hk : 0 < k := one_pos.trans_le (le_max_right m 1)
  obtain ⟨y,hy,hy'⟩ := exists_rat_btwn
    (lt_min (div_pos hx hk) (Rat.cast_pos.mpr ha))
  obtain ⟨hyx,hya⟩ := lt_min_iff.mp hy'
  refine ((lt_div_iff₀' hk).mp hyx).not_ge ?_
  exact (h y (Rat.cast_pos.mp hy) (Rat.cast_lt.mp hya)).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hy.le)

private lemma gap_zero (ha : S A) (s : Thick ℚ) (e : A + s.val • w.sq ℚ = B)
    (hp : (F v).PD A) :
    gap (((D.single w s).run A B).comap (U B)) (U A) = 0 := by
  have hw : (F v).Free w := (Face.free_bot_add _ one_pos _).mpr (fun hn =>
    H.transverse ((Wall.col_parallel v 0).symm.trans hn.symm))
  let slope := ((F v).add w 1).val A
  have ha' := hp.of_le ((F v).le_add w 1)
  have hs : 0 < slope := ha'.val_pos
  apply le_antisymm _ (gap_nonneg ..)
  refine slope_bound (m := c * d) hp.val_pos ?_
  intro y hy hy'
  let r : Thick ℚ := ⟨((F v).val A - y) / slope,
    (div_pos (sub_pos.mpr hy') hs).le⟩
  have he : (F v).val A + -r.val * slope = y := by
    simp only [r, neg_mul, div_mul_cancel₀ _ hs.ne']
    ring
  have hp' : (F v).PD (A + (-r.val) • w.sq ℚ) := by
    rw [hw.pd_iff one_pos, hw.pd_eff_add one_pos, hw.val_ray_one, he]
    exact ⟨ha',hy⟩
  refine (H.gap_cost ha s e r hp').trans_eq ?_
  have hs' : ((F v).add w 1).val B = slope := by
    rw [← e]
    exact Face.val_congr (hw.eff_add one_pos A _)
  rw [hw.val_ray_one, hs', ← he]
  push_cast
  ring

private lemma result [C.Strict] : D.Pulls S U w := by
  intro A ha s B e
  refine le_antisymm ?_ (((_ : X A ⟶ₒ X B).gc ..).mp (H.map ha s e))
  by_cases hp : A.PD
  · exact gap_eq_zero.mp (H.gap_zero ha s e ((F v).pd_of_pd hp))
  · have h : qlen (U A) = 0 := by simp [H.vol ha, Herm.delta_of_not hp]
    exact (qlen_eq_zero.mp h).ge.trans' le_top

end OAI.NumberTheory.BSD.WallAct.TransverseTest

namespace OAI.NumberTheory.BSD

public theorem packetPullGap : PacketPullGap where
  pulls H := WallAct.TransverseTest.result H

end OAI.NumberTheory.BSD
