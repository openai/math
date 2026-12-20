module

public import OAI.NumberTheory.BSD.C04.B.Complete.TailRed

/-!
# Local invertibility of the other radices
-/

public section
noncomputable section

open Function hiding id_comp comp_id comp_assoc
open Filter Topology OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.C04.TailData
open AC
open Bundle.Hom (comp_assoc id_comp comp_id red_sq red_comp)

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} (H : TailData A pr)
variable {B D : Box} {a b c w t : ℝ}
variable {p q : pr}

private theorem spans (hpq : q ≠ p) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (he : a + c = b) (hab : a ≤ b) (hcb : c ≤ b) (t) (x : H.R p t (H.T.obj b)) :
    ∃ y z, H.r p t (H.T.rad q hab) y + H.r p t (H.T.rad p hcb) z = x := by
  let v := (H.v p).toBarePlace
  obtain ⟨x,rfl⟩ := v.proj_surjective t (H.T.obj b).obj x
  obtain ⟨⟨y,z⟩,rfl⟩ := (H.tail.tape.split hpq ha hc he).2 x
  refine ⟨v.proj t _ y, v.proj t _ z, ?_⟩
  change (v.red t).map (H.T.rad q hab).obj (v.proj t _ y) +
       (v.red t).map (H.T.rad p hcb).obj (v.proj t _ z) =
    v.proj t _ ((H.T.rad q hab).obj y + (H.T.rad p hcb).obj z)
  rw [v.red_map_proj, v.red_map_proj, map_add]

private theorem spans_tail (B : Box) (hpq : q ≠ p) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (he : a + c = b) (hab : a ≤ b) (hcb : c ≤ b) (t) (x : H.R p t (H.U B b)) :
    ∃ y z, H.r p t (H.rad B q hab) y + H.r p t (H.rad B p hcb) z = x := by
  have heval : Surjective (H.r p t (H.eval B b)) := H.eval_surj_red _ _ _ _
  obtain ⟨x,rfl⟩ := heval x
  obtain ⟨y,z,rfl⟩ := H.spans hpq ha hc he hab hcb t x
  refine ⟨H.r p t (H.eval B a) y, H.r p t (H.eval B c) z, ?_⟩
  rw [← Hom.comp_apply, ← Hom.comp_apply,
      H.r_sq _ _ (H.rad_eval ..), H.r_sq _ _ (H.rad_eval ..), map_add]
  rfl

theorem surj_r_iff (p : pr) {X Y : A.Bundle} (f : X ⟶ᵦ Y) (t : ℝ) :
    Surjective (H.r p t f) ↔ Surjective (((H.v p).red t).map f.obj) := Iff.rfl

private theorem surj_id (p : pr) (t : ℝ) (X : A.Bundle) : Surjective (H.r p t X.id) := by
  have e : H.r p t X.id = (H.R p t X).id := ((H.v p).redL t).map_id _
  rw [e]
  exact surjective_id

/-- At strictly higher source width than critical, `spans` directly gives surjectivity. -/
private theorem other_strict (hpq : q ≠ p) (ha : B.h * logp p < a) (hab : a ≤ b) (t) :
    Surjective (H.r p t (H.rad B q hab)) := by
  rcases hab.eq_or_lt with rfl|hlt
  · rw [rad_id]
    exact H.surj_id p t _
  have ha0 := (mul_pos B.pos (logp_pos p)).trans ha
  let c := b - a
  have hc : 0 < c := sub_pos.mpr hlt
  have hcb : c ≤ b := sub_le_self _ ha0.le
  let s := B.depthLo p (b-c)
  have he : b-c = a := sub_sub_cancel _ _
  have hs : 0 < s := mul_pos (sub_pos.mpr (he.symm ▸ ha)) B.band.lower_pos
  have hz : H.r p s (H.rad B p hcb) = 0 := (H.r_zero ..).mpr (H.lower B p hc hcb)
  have hf : Surjective (H.r p s (H.rad B q hab)) := by
    intro x
    obtain ⟨y,z,h⟩ := H.spans_tail B hpq ha0.le hc.le (by dsimp [c]; ring) hab hcb s x
    rw [hz, Hom.zero_apply, add_zero] at h
    exact ⟨y,h⟩
  rw [surj_r_iff] at hf ⊢
  exact surj_all _ _ hs hf t

/-- For the boundary case approximate by thinner boxes. -/
theorem other (hpq : q ≠ p) (ha : B.h * logp p ≤ a) (hab : a ≤ b) (t) :
    Bijective (H.r p t (H.rad B q hab)) := by
  have hm := (crit B p).trans ha
  apply bij_of_surj _ (by rw [vol_R, vol_R, H.rank_U hm, H.rank_U (hm.trans hab)])
  refine Hom.rk_eq_tgt.mp (le_antisymm (Hom.rk_le_tgt _) ?_)
  rw [vol_R, H.rank_U (hm.trans hab)]
  have lim : Tendsto (fun h => max t 0 * (H.rho * (h * B.band.ell)))
      (𝓝[<] B.h) (𝓝 (max t 0 * (H.rho * B.m))) :=
    (((show Tendsto (fun h => h) (𝓝[<] B.h) (𝓝 B.h)
        from tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _).const_mul _).const_mul _
  apply le_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds B.pos)] with h hh hpos
  let D := Box.mk B.band h hpos
  have hDB : D ≤ B := ⟨le_rfl, le_of_lt hh⟩
  have ha' : D.h * logp p < a := (mul_lt_mul_of_pos_right hh (logp_pos p)).trans_le ha
  calc
    _ = (H.r p t (H.rad D q hab)).rk := by
      rw [Hom.rk_of_surjective (H.other_strict hpq ha' hab t), vol_R,
          H.rank_U ((crit D p).trans (ha'.le.trans hab))]
      rfl
    _ ≤ _ := by
      have hs : Surjective (H.r p t (H.res hDB a)) := H.res_surj_red _ _ _ _
      rw [← Hom.rk_comp_of_surjective _ hs, ← H.r_sq _ _ (H.res_rad ..)]
      exact Hom.rk_comp_le_right ..

/-- Common threshold to ensure generic invertibility of all radices. -/
@[expose] def high (B : Box) := max (B.h * logp H.p) (B.h * logp H.q)

theorem high_p (B : Box) : B.h * logp H.p ≤ H.high B := le_max_left _ _
theorem high_q (B : Box) : B.h * logp H.q ≤ H.high B := le_max_right _ _

theorem rad_bij (ha : H.high B ≤ a) (p : pr) (hab : a ≤ b) :
    Bijective (H.rad B p hab).fiber := by
  rcases eq_or_ne p H.p with rfl|hp
  · exact H.bij_fiber H.q _ (H.other H.ne ((H.high_q B).trans ha) hab 1)
  · exact H.bij_fiber H.p _ (H.other hp ((H.high_p B).trans ha) hab 1)

end OAI.NumberTheory.BSD.C04.TailData
