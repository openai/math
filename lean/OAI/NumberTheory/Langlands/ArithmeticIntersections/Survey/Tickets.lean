module

import OAI.NumberTheory.Langlands.RankHomGrid
import OAI.Probability.Langlands.Call
import OAI.NumberTheory.Langlands.AR.Basic

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Survey.Climate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Fare
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Survey.Credit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Bench.Marker
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine.AlbumHeight

/-! # Fares of the surveyed tests -/

set_option autoImplicit false
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Survey

open Probability.Langlands
open First Pave Bench Search _root_.Filter
variable {o : OrdFrame} {T : PlaceTower} {M : Machine o T} {F : GField}
    {m : o.Axes} {W : o.Width} {g : ℕ} (P : Survey M F m W g)

local notation "w" => W.w * (F.d : ℝ)
local notation "D" => fuel g

variable {S : (fuel g).Ω → Type} [∀ i, CompleteLattice (S i)] [∀ i, Ranked (S i)]
    (H : ∀ i : (fuel g).Ω, Score (P i.2).L → Score (S i))
    (h : ∀ i, S i → EReal)

/-- Fare certificate on a first score with finite costs at strict levels. -/
public structure Ticket (f : Score (M.Slab F m W)) : Prop where
  fare : Fare (X := fun n => (P n).L) D H h P.rack (fun n => (P n).up) f
  clear (t) : M.d _ (f.gt t) ≠ ⊥

variable {H h}

private lemma priced {Y} {f : Score (Sb (M.gen Y))} (hp : ∃ z, M.Priced f z)
    (t : ℝ) : M.d Y (f.gt t) ≠ ⊥ := by
  obtain ⟨z,hz⟩ := hp
  let a := rk (⊤ : Sb (M.gen Y)) * max 0 z
  have b (r) : M.h (f.ge r) ≤ a :=
    (hz.mono (le_max_right 0 z) r).trans (EReal.coe_le_coe
      (mul_le_mul_of_nonneg_right (rk_mono le_top) (le_max_left ..)))
  have ht := IsClosed.mem_of_tendsto
      (((M.ar 0).degree Y).upperSemicontinuous.isClosed_preimage (- (a:EReal)))
      (f.tendsto_ge_right t)
      (.of_forall fun r => EReal.neg_le.mp (b r))
  exact ((show ⊥ < -(a:EReal) by rw [← EReal.coe_neg]; exact EReal.bot_lt_coe _).trans_le ht).ne'

public lemma up_scale (n) : (P n).up.scale = Nat.card (P n).album.I :=
  Series.scale ..

public lemma up_pos (n) : 0 < (P n).up.scale := by
  rw [up_scale]
  exact_mod_cast (P n).album.card_pos

public lemma up_den (n) : den (P n).L = (P n).up.scale * den (M.Slab F m W) := by
  simpa using (P n).up.rk_apply ⊤

public lemma up_d (n y) : M.d _ ((P n).up y) = ↑((P n).up.scale) * M.d _ y :=
  (Series.d_up (M.ar 0) ((P n).album.copy m W) y).trans (by
    rw [up_scale,EReal.nsmul_eq_mul,EReal.coe_natCast];rfl)

variable {P}

public lemma Climate.mass (t : P.Climate H h) : 0 < den (M.Slab F m W) := by
  obtain ⟨i,hi⟩ := t.motor.exists
  have hd : 0 < den (P i.2).L := hi.rank
  rw [up_den] at hd
  exact pos_of_mul_pos_right hd (P.up_pos _).le

public theorem Climate.tickets [Theory] [PNT.Chebotarev]
    (t : P.Climate H h) {f} (ht : P.Tested f) : Ticket P H h f := by
  obtain ⟨c,d,r,hd,hr,hs⟩ := ht
  obtain ⟨n,hp,s,he⟩ := (t.valid.plot.and hs).exists
  have hi : ((P n).up.mapScore f).InRange 0 1 := he ▸ (P n).range ..
  have hlow : 0 ≤ f := ((P n).up.mapScore_le_mapScore_iff _ _ (P.up_pos n)).mp (by
    simpa [Score.zero_def] using hi.1)
  have hhi : f ≤ .constant 1 :=
    ((P n).up.mapScore_le_mapScore_iff _ _ (P.up_pos n)).mp (by simpa using hi.2)
  refine ⟨⟨⟨_,_,hlow,hhi⟩,hlow,?_,?_⟩,?_⟩
  · filter_upwards [t.valid.plot, hs] with j hj hs
    obtain ⟨s',he'⟩ := hs
    rw [he']
    exact split_of_complements ((hj.bench c).results.complement hd.weak s' r)
  · intro a ha b hb
    apply t.credit ha hd hr (c := c) hs
    have hc : callPayoff ((P n).up.mapScore f).law a =
        den (P n).L / (w) * d.ℓ * d.h * tail 1 r a / 2 := by
      rw [he]
      exact (hp.bench c).results.call hd.weak s hr ha
    rw [RankHom.law_mapScore,callPayoff_smul_measure, ENNReal.toReal_ofReal (P.up_pos n).le,
      up_den] at hc
    refine hb.trans_eq ((div_eq_iff t.mass.ne').mpr ((mul_right_inj' (P.up_pos n).ne').mp ?_))
    rw [hc]
    ring
  · intro z hz
    have h := priced (hp.priced c d hd s r hr) z
    rw [← he,RankHom.gt_mapScore,up_d,hz,EReal.coe_mul_bot_of_pos (P.up_pos n)] at h
    exact h rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Survey
