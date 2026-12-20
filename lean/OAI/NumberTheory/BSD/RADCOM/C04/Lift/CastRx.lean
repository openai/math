module

public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.ReceiveComponent
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Spec
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Service
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Calibrate
public import OAI.NumberTheory.BSD.RADCOM.C02.Graph.CastGoal
public import OAI.NumberTheory.BSD.RADCOM.C02.Book.Cast
public import OAI.NumberTheory.BSD.RADCOM.C02.SepCasting
import OAI.NumberTheory.BSD.RADCOM.C04.Lift.DeltaAPI
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Grouping
import OAI.NumberTheory.BSD.RADCOM.C02.Window.Scale
import OAI.NumberTheory.BSD.RADCOM.C02.Graph.Scale
import OAI.NumberTheory.BSD.RADCOM.C02.SepRev
import OAI.NumberTheory.BSD.RADCOM.C02.SepStable
import OAI.NumberTheory.BSD.RADCOM.C04.Lift.ECost
import OAI.NumberTheory.HeckeWeil.AR.Angle

/-!
# Casting component receivers

Reversal, scaling, casting, calibration to literal coordinates and grouping.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Lift.CastRx
open OAI.NumberTheory.HeckeWeil AR G Sheet C03.Casting

/-! ## Join charge -/

section
variable [SpecTheory] {P : Type} {ν : P → ℝ} {S : Stage ν}
  {W : Coh} [W.Strict] {A : S.F} {B : W.C.Ob} {v : P → W.Place}
  (d : Item S (fun i => (v i).shift) A B) (p : P) (wt : (v p).weight = ν p)
  {t : ℝ} (ht : 0 ≤ t)
  {x y : S.X A} (hx : IsInd x) (hy : IsInd y)
  (fx : S.h x ≠ ⊤) (fy : S.h y ≠ ⊤)
include wt ht hx hy fx fy

lemma inter :
    W.charge ((v p).spec t B (d.cut x) ⊓ (v p).spec t B (d.cut y)) =
      ν p * W.r B * len (S.R p (dil t x) ⊓ S.R p (dil t y)) := by
  have cap : InCap 0 t (S.R p (dil t y)) := by
    apply (S.arith.ordered p).inCap
    simpa using (show InCap 0 1 y from ⟨by simpa using hy.1, hy.2.1⟩).dil ht
  rw [d.spec_inter p (v p) rfl wt ht hx hy fx fy,
    (S.arith.ordered p).charge_len_of_square hx.1 hx.2.1 hx.2.2 ht cap, inf_comm]

lemma union :
    W.charge ((v p).spec t B (d.cut x) ⊔ (v p).spec t B (d.cut y)) =
      ν p * W.r B * len (S.R p (dil t x) ⊔ S.R p (dil t y)) := by
  have x1 := inter d p wt ht hx hx fx fx
  have y1 := inter d p wt ht hy hy fy fy
  simp only [inf_idem] at x1 y1
  apply add_left_cancel (a := W.charge ((v p).spec t B (d.cut x) ⊓ (v p).spec t B (d.cut y)))
  rw [W.charge.val, inter d p wt ht hx hy fx fy, ← mul_add, len_val, mul_add, x1, y1]

end

/-! ## Reversed cut -/

variable [RecognitionAPI.{1}] [RescaleAPI.{1}]
  {K : NF} {T : Stage (Tape.weight K)} {Λ : ℝ}
  (w : (T.scaled Λ⁻¹).Windows) {A : T.F}

abbrev dualStage := (T.scaled Λ⁻¹).rev w

def dual (x : (T.arch A).L) : (dualStage w).X A :=
  revPt (scalePt _ (shift (dil Λ (ind x)) (-Λ)))

lemma dual_inf (x y : (T.arch A).L) :
    dual w (x ⊓ y) = dual w x ⊔ dual w y := by
  unfold dual
  rw [ind_meet, dil_inf, shift_inf]
  rfl

lemma dual_sup (x y : (T.arch A).L) :
    dual w (x ⊔ y) = dual w x ⊓ dual w y := by
  unfold dual
  rw [ind_join, dil_sup, shift_sup]
  rfl

variable (hΛ : 0 < Λ)
include hΛ

lemma dual_bot : dual w (⊥ : (T.arch A).L) = anchor 1 := by
  unfold dual
  rw [ind_bot, dil_zero]
  apply Rev.ext
  apply Rescale.ext
  change anchor (-Λ) = (anchor (-1 / Rescale.factor Λ⁻¹) : T.X A)
  rw [Rescale.factor_eq (inv_pos.mpr hΛ), div_inv_eq_mul, neg_one_mul]

lemma dual_top : dual w (⊤ : (T.arch A).L) = 0 := by
  unfold dual
  rw [ind_top, dil_anchor hΛ.le, mul_one, shift_anchor, add_neg_cancel, anchor_zero]
  rfl

lemma len_dual (x : (T.arch A).L) : len (dual w x) = 1 - len x := by
  change -(Rescale.factor Λ⁻¹ * len (shift (dil Λ (ind x)) (-Λ))) = _
  have r : rate (T.arch A).X = 1 := Lat.rate_one (W := T.X) A
  rw [Rescale.factor_eq (inv_pos.mpr hΛ), len_shift, len_dil hΛ.le, ind_len, r]
  field_simp
  ring

lemma isInd_dual (x : (T.arch A).L) : IsInd (dual w x) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← dual_top w hΛ, ← inf_eq_left, ← dual_sup, top_sup_eq]
  · rw [← dual_bot w hΛ, ← inf_eq_left, ← dual_sup, sup_bot_eq]
  rw [len_dual w hΛ]
  change (Rescale.factor Λ⁻¹ * size (shift (dil Λ (ind x)) (-Λ)))^2 = _
  have r : rate (T.arch A).X = 1 := Lat.rate_one (W := T.X) A
  rw [Rescale.factor_eq (inv_pos.mpr hΛ), mul_pow, size_sq_shift, size_dil hΛ.le,
    mul_pow, ind_size_sq, len_dil hΛ.le, ind_len, r]
  field_simp
  ring

lemma height_dual {x : (T.arch A).L} (hx : rxCost (T.arch A) Λ x ≠ ⊤) :
    (dualStage w).h (dual w x) = ↑(rxCost (T.arch A) Λ x).toReal := by
  have p := inv_pos.mpr hΛ
  have xf : (T.arch A).eht x ≠ ⊤ := by
    intro e
    exact hx (by rw [rxCost, e, ENNReal.mul_top (ENNReal.ofReal_pos.mpr p).ne'])
  have xh : T.h (ind x) = ↑((T.arch A).eht x).toReal := ((T.arch A).coe_toReal_eht xf).symm
  change ↑(Rescale.factor Λ⁻¹ ^ 2 : ℝ) * T.h (shift (dil Λ (ind x)) (-Λ)) = _
  rw [Rescale.factor_eq p, T.arith.toGoodHeight.shift_eq, T.arith.homog hΛ.le, xh,
    ← WithTop.coe_mul, ← WithTop.coe_mul, rxCost, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal p.le]
  congr 1
  field_simp

lemma finite {x : (T.arch A).L} (hx : rxCost (T.arch A) Λ x ≠ ⊤) :
    (dualStage w).h (dual w x) ≠ ⊤ := by
  rw [height_dual w hΛ hx]
  exact WithTop.coe_ne_top

open OAI.NumberTheory.RankCircuits

lemma len_union (x y : (T.arch A).L) (p : FinPlace K) {t : ℝ} (ht : 0 ≤ t) :
    len ((dualStage w).R p (dil t (dual w x)) ⊔ (dualStage w).R p (dil t (dual w y))) =
      t - len ((T.arch A).spec p x (Λ * t) ⊓ (T.arch A).spec p y (Λ * t)) / Λ := by
  let f (z : (T.arch A).L) := T.R p (dil t (shift (dil Λ (ind z)) (-Λ)))
  have e (z) : f z = shift ((T.arch A).spec p z (Λ * t)) (-(Λ * t)) := by
    rw [mul_comm Λ t, ← mul_neg]
    unfold f
    rw [dil_shift ht, dil_dil ht hΛ.le, T.R_shift]
    rfl
  change -(Rescale.factor Λ⁻¹ * len (f x ⊓ f y)) = _
  rw [Rescale.factor_eq (inv_pos.mpr hΛ), e, e, ← shift_inf, len_shift, Lat.rate_one]
  field_simp
  ring

omit hΛ [RescaleAPI.{1}] in
lemma total_arch : total (T.arch A).L = 1 :=
  obj_total.trans (Lat.rate_one (W := T.X) A)

/-! ## Receiver -/

variable {W : Coh} {v : FinPlace K → W.Place}
  {B : W.C.Ob}

theorem exists_receiver [W.Strict] [SpecTheory]
    (rk : W.r B = 1)
    (wt : ∀ i, (v i).weight = Tape.weight K i)
    (d : Item ((T.scaled Λ⁻¹).rev w) (fun i => (v i).shift) A B) :
    ∃ r : Receiver W (rxCost (T.arch A) Λ),
      ∀ i, r.Matches (v i) (fun t x y =>
        len ((T.arch A).spec i x (Λ * t) ⊓ (T.arch A).spec i y (Λ * t)) / Λ) := by
  have n : W.Neutral B :=
    ⟨d.bundle, by rw [zero_mul, d.total], fun a => by rw [zero_mul]; exact d.nonpos a⟩
  have ind := fun x : (T.arch A).L => isInd_dual w hΛ x
  refine ⟨⟨B, n, rk.trans total_arch.symm, (fun x => d.cut (dual w x)),
    fun hx => d.reg (ind _) (finite w hΛ hx), ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    have := d.le_deg (ind x) (finite w hΛ hx)
    rw [height_dual w hΛ hx, WithTop.untopD_coe, rk, one_mul] at this
    exact neg_le.mp this
  · intro x _
    rw [d.len_cut (ind x), len_dual w hΛ, rk, total_arch, one_mul]
  · intro x y _ _
    rw [dual_sup, d.cut_inf (ind x) (ind y)]
  · intro x y _ _
    rw [dual_inf, d.cut_sup (ind x) (ind y)]
  · rw [dual_bot w hΛ, d.cut_one]
  · rw [dual_top w hΛ, d.cut_zero]
  · intro i t x y ht hx hy
    dsimp only
    rw [union d i (wt i) ht.le (ind x) (ind y) (finite w hΛ hx) (finite w hΛ hy),
      len_union w hΛ x y i ht.le, total_arch, rk, mul_one, mul_one,
      ← wt, mul_div_cancel_left₀ _ (v i).pos.ne', sub_sub_cancel]

end OAI.NumberTheory.BSD.RADCOM.C04.Lift.CastRx

namespace OAI.NumberTheory.BSD.RADCOM.C04.Lift.CastRx
open Coh Sheet OAI.NumberTheory.RankCircuits

/-! ## Grouping and calibration -/

variable {K : NF} {W : Coh} [W.Strict]
  {v : FinPlace K → W.Place} (wt : ∀ i, (v i).weight = Tape.weight K i)
  (cop : Pairwise (fun i j => (v i).Coprime (v j)))

section

variable (P : W.Prim K)
  (reads : ∀ (a : FinPlace K) (p : Nat.Primes) (w : Abs (some p)),
    (∀ x : K, w.abs x = ‖a.2 x‖) → P.ScaleReads w (v a))

include wt reads

lemma calibrated {p : Nat.Primes} (s : Sector K (some p)) (q : W.Place)
    (g : q.Groups (s.fiber K) v) :
    P.Calibrated s.lift q where
  weight := by simp_rw [g.weight, wt, s.weight_fiber le_rfl, s.restr_lift]
  reads := by
    intro t t' z ht ht' hm h
    have a : W.Reg (1 ⊞ 1) (P.map (Mold.num z)).graph := by
      simpa only [P.obj_one] using (P.rational hm).graph
    have b : W.Reg (1 ⊞ 1) ((1 : W.G.Ob).inl 1).im := by
      simpa only [W.η.arr_inlT, W.η.ob_one] using
        (W.bundle_one.plus W.bundle_one).reg_im (Ob.tgt_inl 1 1)
    have e (i) (hi : i ∈ s.fiber K) :
        (v i).spec t (1 ⊞ 1) (P.map (Mold.num z)).graph =
          (v i).spec t (1 ⊞ 1) ((1 : W.G.Ob).inl 1).im := by
      obtain ⟨p', σ⟩ := i
      have ep : p' = p := (Tape.mem_over K _).mp (s.fiber_subset K hi)
      subst p'
      refine reads ⟨p, σ⟩ p s.lift (fun x => ?_) ht ht' hm h
      rw [s.abs_lift, ← (s.mem_fiber le_rfl σ).mp hi]
      rfl
    exact le_antisymm ((g.spec_le_iff ht.le a b).mpr fun i hi => (e i hi).le)
      ((g.spec_le_iff ht.le b a).mpr fun i hi => (e i hi).ge)

include cop

lemma lit [CalibrateLit] :
    ∃ L : W.Lit K, ∀ (p : Nat.Primes) (F : NF) (s : Sector F (some p)), F ≤ K →
      (L.sectorPlace s).Groups (s.fiber K) v := by
  have ex {p : Nat.Primes} (s : Sector K (some p)) :=
    Place.exists_groups v (s.fiber_nonempty le_rfl) (cop.set_pairwise _)
  have ready : P.Ready := by
    obtain ⟨p⟩ := (inferInstance : Nonempty Nat.Primes)
    obtain ⟨s⟩ := (inferInstance : Nonempty (Sector K (some p)))
    obtain ⟨q, g⟩ := ex s
    exact ⟨p, s.lift, q, calibrated wt P reads s q g⟩
  obtain ⟨L, hL⟩ := CalibrateLit.run P ready
  refine ⟨L, ?_⟩
  intro p F s hf
  have hf' : (F : Ground) ≤ K := WithTop.coe_le_coe.mpr hf
  refine ⟨cop.set_pairwise _, ?_, ?_⟩
  · intro i hi h hh
    obtain ⟨p', σ₀⟩ := i
    have ep : p' = p := (Tape.mem_over K _).mp (s.fiber_subset K hi)
    subst p'
    let σ : Emb K (some p) := σ₀
    have ez : σ.av.zone ≤ s.zone := by
      intro a ha
      change a.restr K = σ.av at ha
      change a.restr F = s
      rw [← a.down_restr hf, ha]
      exact (s.mem_fiber hf σ).mp hi
    obtain ⟨q, g⟩ := ex σ.av
    have mem : (⟨p, σ⟩ : FinPlace K) ∈ σ.av.fiber K :=
      (σ.av.mem_fiber le_rfl _).mpr (AV.ext fun _ => rfl)
    apply Below.trans _ (g.below mem hh)
    rw [L.sectorPlace_line s hf', ← hL _ _ (calibrated wt P reads _ _ g), AV.restr_lift]
    exact L.monotone ((s.over_zone.mono hf').bill.smul _) (σ.av.over_zone.bill.smul _)
      (smul_le_smul_of_nonpos_left (Zone.bill_mono ez) (neg_nonpos.mpr hh))
  · simp_rw [wt, L.sectorPlace_weight s hf', s.weight_fiber hf]

end

open OAI.NumberTheory.HeckeWeil.AR

include wt in
lemma group {B : Arith.{1} (Tape.weight K)} {Λ : ℝ} {r : Receiver W (rxCost B Λ)}
    (m : ∀ i, r.Matches (v i) (fun t x y =>
      len (B.spec i x (Λ * t) ⊓ B.spec i y (Λ * t)) / Λ))
    {p : Nat.Primes} {F : NF} (s : Sector F (some p)) (hf : F ≤ K)
    {q : W.Place} (g : q.Groups (s.fiber K) v) :
    r.Matches q (fun t x y => B.delta p F s (Λ * t) x y / Λ) := by
  intro t x y ht hx hy
  have sw : q.weight = s.weight := by simp_rw [g.weight, wt, s.weight_fiber hf]
  apply mul_left_cancel₀ q.pos.ne'
  rw [g.charge_spec_sup ht.le (r.reg hx) (r.reg hy), mul_sub,
      mul_div_cancel₀ _ q.pos.ne']
  conv_rhs => rw [g.weight, Finset.sum_mul, ← Finset.sum_sub_distrib]
  rw [sw, ← mul_div_assoc, Arith.delta, s.weight_mul_expect_fiber hf, Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have e := m i ht hx hy
  dsimp only at e
  rw [← wt i, mul_div_assoc, e, mul_sub, mul_div_cancel₀ _ (v i).pos.ne']

end OAI.NumberTheory.BSD.RADCOM.C04.Lift.CastRx

namespace OAI.NumberTheory.BSD.RADCOM.C04.Lift
open OAI.NumberTheory.HeckeWeil AR G Coh C03.Casting OAI.NumberTheory.RankCircuits

public theorem receiveComponent_service
    [Theory] [SpecTheory] [Graph.CastGoal] [CalibrateLit] [BookData.Casting]
    [Sep.Casting] [RescaleAPI.{1}] : ReceiveComponent where
  receive D₀ K T href hprod hpaged Λ hΛ := by
    have ref := href.scaled Λ⁻¹
    have w := ref.windows
    obtain ⟨W, core, lin, v, _, _, scale, wt, cop, supply⟩ := Theory.cast _ ref.rev
    obtain ⟨P, reads⟩ := Graph.CastGoal.get (F := K) ref (hprod.graph.scaled _) v wt supply
    obtain ⟨L, groups⟩ := CastRx.lit wt cop P (fun a => reads a trivial)
    refine ⟨W, core, inferInstance, L, scale, ?_, ?_, fun A => ?_⟩
    · have pages := BookData.Casting.rev (BookData.Casting.scaled hpaged Λ⁻¹) w
      exact BookData.Casting.cast pages supply
    · exact Sep.Casting.catSep ((hprod.sep.scaled Λ⁻¹).rev w) supply
    · obtain ⟨B, rk, ⟨d⟩⟩ := supply.deck A
      obtain ⟨r, m⟩ := CastRx.exists_receiver w (A := A) hΛ rk wt d.raw
      exact ⟨r, fun p F s hf => CastRx.group wt m s hf (groups p F s hf)⟩

end OAI.NumberTheory.BSD.RADCOM.C04.Lift
