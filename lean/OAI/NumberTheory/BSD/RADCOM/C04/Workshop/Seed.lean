module
public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.DigitAPI
public import OAI.NumberTheory.BSD.RADCOM.C04.Workshop.Kit
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Seed
import OAI.NumberTheory.BSD.RADCOM.C02.Tape.BetaLower

/-!
# Secretary: packet data and Seed
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.First.Workshop

open OAI.NumberTheory.BSD.RADCOM Tape First OAI.NumberTheory.HeckeWeil AR Ent OAI.NumberTheory.RankCircuits NumberField Filter
open scoped Classical

variable [IntegralAPI] [RecognitionAPI.{1}] [Enhanced]
variable {F K L : NF} {M : WeightPlan} {d e f : Dim M}
variable (S : Sys M.scale (weight F)) [S.FullEA]
variable {N N' N'' : Modulus}

namespace Env
open OAI.NumberTheory.BSD.RADCOM.Witt hiding len

variable {S} {C : ℝ} (E : Env S C K) [BoxAPI]

lemma finite_slot (d w B g) : (E.T.arith d w).ht (E.T.slot d w B g) ≠ ⊤ :=
  E.t.ht_ne_top (E.req d B g) _

lemma finite_slot' (d w B g) : (E.T.arith d w).eht (E.T.slot d w B g) ≠ ⊤ :=
  (Arith.eht_ne_top ..).mpr (E.finite_slot d w B g)

lemma len_slot_le (d w B g) : len (E.T.slot d w B g) ≤ d.ratio * B.mass :=
  E.t.len_cut (E.req d B g) _

lemma drop_slot (d) {w u} (hw : u ≤ w) (B g) :
    (E.T.drop d w u).map (E.T.slot d w B g) = E.T.slot d u B g := by
  rw [E.drop]
  exact E.t.pull_id (E.req d B g) (by rw [ws, ws]; gcongr)

omit [IntegralAPI] [RecognitionAPI.{1}] [Enhanced] [BoxAPI] in
lemma wrad {u s w : ℝ} (hu : 0 ≤ u) (hw : u+s ≤ w) :
    (standard u).width + s ≤ (standard w).width := by
  rw [ws_pos hu, ws]
  exact hw.trans (le_max_left ..)

lemma rad_slot (d) (p : Nat.Primes) {w u s}
    (hu : 0 ≤ u) (hs : 0 ≤ s) (hw : u+s ≤ w) (B g) :
    (E.T.rad d p s w u).map (E.T.slot d w B g) = E.T.slot d u B g := by
  rw [E.rad]
  exact E.t.pull_radix (E.req d B g) p hs (wrad hu hw)

lemma charged : E.T.Charged C := by
  intro d w hw B g h V t ht
  have he := E.t.ht_loss (E.req d B g) (standard w) h V t ht
  rw [ws_pos hw] at he
  refine le_trans (add_le_add le_rfl (WithTop.coe_le_coe.mpr (le_of_eq ?_))) he
  refine Finset.sum_congr rfl (fun v hv => ?_)
  rw [←Win.len_val, E.beta _ _ _ _ _ (ht v hv)]
  rfl

lemma pcut_fill [CutAPI.{1}] (d : Dim M) {p q : Nat.Primes} (hpq : p ≠ q)
    {w s t} (hs : 0 ≤ s) (ht : 0 ≤ t) (hw : s+t = w) :
    E.T.pcut d p s w ⊔ E.T.pcut d q t w = ⊤ := by
  have hp : s ≤ w := hw ▸ le_add_of_nonneg_right ht
  have hq : t ≤ w := hw ▸ le_add_of_nonneg_left hs
  rw [pcut, pcut, ite_eq_left hp, ite_eq_left hq, E.rad, E.rad]
  exact arr_crt S hpq hs ht (by rw [ws_pos (hs.trans hp), hw])
    (wrad (sub_nonneg.mpr hp) (by rw [sub_add_cancel]))
    (wrad (sub_nonneg.mpr hq) (by rw [sub_add_cancel]))

lemma beta_mono (d w v) {A B : Box} (h : A ≤ B) (g t) :
    E.T.beta d w A g v t ≤ E.T.beta d w B g v t := by
  let := E.ok.gal
  exact (E.t.model v).beta_mono _ _ _ h (le_max_right ..) le_rfl

lemma drop_beta (d v) {u w} (hw : u ≤ w) (B g t) :
    ((E.T.drop d w u).loc v t).map (E.T.beta d w B g v t) = E.T.beta d u B g v t := by
  rw [E.drop]
  apply Win.ext
  exact (E.t.model v).pull_id_beta (E.color v g) d
    (N := standard u) (N' := standard w) (by rw [ws, ws]; gcongr) _ _

lemma cross (d) (v : FinPlace F) (hp : Unram K v.1)
    (w) (k : ℤ) {A B : Box}
    (hb : A.band.translate (-(k:ℝ) * lg v.1) ≤ B.band)
    (hh : A.h < B.h) (g) {t}
    (hlt : t < (B.h - A.h) * lg v.1 * min A.nuLo (A.nuLo / (v.1.val : ℝ)^k)) :
    E.T.beta d w A g v t ≤ E.T.beta d w B (E.T.frob v ^ k * g) v t := by
  let := E.ok.gal
  rcases le_total t 0 with ht | ht
  · exact le_of_eq ((Win.subsingleton _ ht).allEq ..)
  obtain ⟨b, ha, hb'⟩ : ∃ b, Precise v.1 b A t ∧ Precise v.1 b B t := by
    simp only [Precise, ← max_lt_iff]; exact exists_gt _
  rw [← Win.val_le_val, E.beta_precise _ _ _ _ ht ha, E.beta_precise _ _ _ _ ht hb']
  exact E.monotone_project _ _ _ _ _ (BoxAPI.box_cross hp (E.place v) g d b k hb hh ht hlt)

lemma beta_le [AngleAPI.{1,0}] (d w B g v t) :
    E.T.beta d w B g v t ≤ (E.T.arith d w).red v t (E.T.slot d w B g) := by
  rcases le_total t 0 with ht | ht
  · exact le_of_eq ((Win.subsingleton _ ht).allEq ..)
  rw [← Win.val_le_val, E.beta _ _ _ _ _ ht]
  exact E.t.spec (E.req d B g) _ _ ht

variable [DigitAPI]

lemma len_beta (d) (v : FinPlace F) {B : Box} {w}
    (hw : B.h * lg v.1 ≤ w) (g) {t} (ht : 0 ≤ t) :
    len (E.T.beta d w B g v t) = t * (d.ratio * B.mass) := by
  let := E.ok.gal
  rw [← Win.len_val, E.beta _ _ _ _ _ ht]
  exact Model.len_beta _ _ _ (hw.trans (by rw [ws]; exact le_max_left ..)) ht

lemma red_slot [AngleAPI.{1,0}] (d) (v : FinPlace F) {B : Box} {w}
    (hw : B.h * lg v.1 ≤ w) (g t) :
    (E.T.arith d w).red v t (E.T.slot d w B g) = E.T.beta d w B g v t := by
  rcases le_total t 0 with ht | ht
  · exact (Win.subsingleton _ ht).allEq ..
  symm
  apply eq_of_len (E.beta_le ..)
  rw [E.len_beta d v hw g ht, Arith.len_red _ _ _ ht]
  exact mul_le_mul_of_nonneg_left (E.len_slot_le ..) ht

lemma kill [AngleAPI.{1,0}] (d) (v : FinPlace F)
    {w u s} {B : Box} (hw : B.h * lg v.1 ≤ w) (hu : 0 ≤ u) (hs : 0 ≤ s) (hs' : u+s ≤ w) (g)
    {t} (hle : t ≤ (s - B.h * lg v.1) * B.nuLo) :
    ((E.T.rad d v.1 s w u).loc v t).map ((E.T.arith d w).red v t (E.T.slot d w B g)) = ⊥ := by
  let := E.ok.gal
  apply bot_unique
  rw [← (E.T.arith d u).red_bot v t]
  apply Arrow.loc_red_le_endpoint
  intro r hr hrt
  obtain ⟨b,hb⟩ : ∃ b, Precise v.1 b B r := exists_gt _
  rw [E.red_slot _ _ hw, Arith.red_bot, E.rad, ← Win.val_le_val,
    E.arr_beta (Op.radix_bound _ hs) (wrad hu hs') _ _ hr.le hb, Win.val_bot,
    ← E.project_bot v K d u b]
  exact E.monotone_project _ _ _ _ _
    (BoxAPI.pull_box_early (E.color v g) _ _ hs hr.le (hrt.trans_le hle))

lemma period (d) (v : FinPlace F) (hp : Unram K v.1)
    {w} (hw : 0 ≤ w) {x} {ι : Type} [Finite ι] {f : ι → Band}
    (hf : Band.Partition x (x + lg v.1) f) (t) :
    (⨆ i, ⨆ g, E.T.beta d w ((f i).box (w / lg v.1)) g v t) = ⊤ := by
  let := E.ok.gal
  rcases le_total t 0 with ht | ht
  · exact (Win.subsingleton _ ht).allEq ..
  set z := ⨆ i, ⨆ g, E.T.beta d w ((f i).box (w / lg v.1)) g v t
  have he : w / lg v.1 * lg v.1 = (standard w).width := by
    rw [ws_pos hw, div_mul_cancel₀ _ (lg_pos _).ne']
  apply eq_of_len le_top
  rw [← Win.len_val, Win.val_top, max_eq_left ht]
  change len (anchor t : Em (S.L v) (label K d (standard w))) ≤ len z.val
  rw [len_anchor, Em.rate_eq, rate_label, ← he, mul_comm]
  refine (E.t.model v).len_beta_period hp (E.place v)
    (div_nonneg hw (lg_pos _).le) he.le hf ht z.nonneg ?_
  intro g i
  change (E.t.model v).beta (E.color v g) _ _ _ _ ≤ _
  rw [← E.beta _ _ _ _ _ ht, Win.val_le_val]
  exact le_iSup₂_of_le i g le_rfl

lemma betaData : E.T.BetaData where
  beta_le := fun d _ _ B g v _ => E.beta_le d _ B g v
  red_slot := fun d v _ => E.red_slot d v
  beta_period := E.period
  map_beta_drop := fun d v _ _ _ _ => E.drop_beta d v
  beta_cross := fun d v hp _ _ => E.cross d v hp _
  red_slot_kill := fun d v _ => E.kill d v
  radial_congr := radial_congr S
  radial_one := radial_one S K
  radial_zero := radial_zero S K
  radial_mul := radial_mul S
  radial_add := radial_add S
  radial_beta := fun v _ _ _ _ hw _ _ => E.radial_beta v hw _
  radial_beta_deep := fun v _ => E.radial_beta_deep v
  radial_mat := fun v _ _ _ _ _ hu _ => E.radial_mat v hu

lemma seed [CutAPI.{1}] (hc : 0 < C) : E.T.Seed where
  toAct := E.act
  toBetaData := E.betaData
  charged := ⟨C, hc, E.charged⟩
  ht_slot_ne_top := fun d _ _ => E.finite_slot d _
  len_slot_le := fun d _ _ => E.len_slot_le d _
  len_beta := fun d v _ => E.len_beta d v
  beta_mono := fun d v _ _ _ => E.beta_mono d _ v
  drop_slot := fun d _ _ _ => E.drop_slot d
  rad_slot := E.rad_slot
  radial_loss := radial_loss S
  pcut_fill := E.pcut_fill

end Env
end OAI.NumberTheory.BSD.RADCOM.First.Workshop
