module

public import OAI.NumberTheory.Langlands.EN.EmitterHeat
import OAI.NumberTheory.Langlands.ALab.Flag.FlagCombine

/-!
# Padding and heating on emitters

P7 `Wflag:prop:EN3-tag`, `Wflag:prop:EN7-split`.
We use the flag combination calculus for the sandwich underlying padding
formulas. For heating we show that the lattice-theoretic candidate has
exactly the entropy decrease along with the right distance bound from
an ordered pair estimate. The Busemann ray inequality then pins it down.
-/

public section

namespace OAI.NumberTheory.Langlands.EN

open ALab Em

theorem emPaddingProof [EmErrorTheorem] : EmPaddingTheorem where
  sandwich := by
    intro K G _ _ A L Q p q k t hq hk
    have h : Capped L (p.combine q.state k.state) := by
      obtain ⟨_, b, _, _, hb⟩ := q.bounded
      obtain ⟨a, _, _, ha, _⟩ := k.bounded
      exact (p.caps_combine (G := G) (t := t)
        ⟨le_max_right b _, hq, High.mono hb (le_max_left ..)⟩
        ⟨min_le_right a _, Low.mono ha (min_le_left ..), hk⟩).capped
    refine ⟨⟨_, h, (p.emits_combine_iff hq hq hk).mpr ⟨q.emits, k.emits⟩⟩,
      p.push_combine .., ?_, ?_⟩
    · exact fun x hx hkx => p.emits_from_combine hq hx ((Em.ker_le ..).mp hkx)
    · intro x hx hqx
      exact p.emit_combine _ (Low.all hx ..) hq hk ((Em.le_quot ..).mp hqx)
        (Low.emit_of (Low.all hx ..) hk le_rfl)

theorem emHeatProof [EmPaddingTheorem] : EmHeatTheorem where
  formula := by
    intro K G _ _ A L Q p a x hx s
    rcases le_total s 0 with h|h
    · rw [heat, Tits.ray_nonpos _ _ h, sup_eq_left.mpr]
      exact (inverse_p_le ..).mpr ⟨hx, (shift_mono le_rfl h).trans_eq (shift_zero _)⟩
    let y := x ⊔ (shift (x.quot p) s).inverse p.p a
    change heat p.piece x.state s = y.state
    have huge {Z : ALab K} (z : Em G Z) : z ≤ shift z s :=
      (shift_zero _).symm.le.trans (shift_mono le_rfl h)
    have hqa := (c_le_quot p hx).trans (huge _)
    have hq : y.quot p = shift (x.quot p) s := by
      rw [quot_sup_inverse p hx hqa, sup_eq_right.mpr (huge _)]
    have hy : y ≤ shift x s :=
      sup_le (huge _) ((inverse_p_le ..).mpr
        ⟨hx.trans (huge _), (quot_translate p x s).ge⟩)
    have hqr : rk (y.quot p) = rk (x.quot p) + rate G Q.lab * s := by
      rw [hq, rk_shift, mass_eq]
    have hr : rk y = rk x + rate G Q.lab * s := by
      rw [← y.rk_quot_add_ker p, hqr, ker_sup_inverse p hx hqa, ← x.rk_quot_add_ker p]
      ring
    have b (z : Em G L) : entropy p.piece z.state = -rk (z.quot p) := by
      rw [rk_eq, state_quot, p.lon_quot, neg_neg]
    have hk := dist_heat_sq_le p.piece x.state y.state h
    rw [dist_state, b, b, hqr] at hk
    have hd := ordered_sq h (show x ≤ y from le_sup_left) hy
    rw [hr] at hd
    by_contra hn
    linarith [sq_pos_of_pos (dist_pos.mpr hn)]

end OAI.NumberTheory.Langlands.EN
