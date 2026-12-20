module

public import OAI.NumberTheory.BSD.RADCOM.C05.EI.TwoBasic
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.EIOpt
import OAI.NumberTheory.BSD.RADCOM.C05.EI.Basic

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Energy.Two

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable {β : Beta} {R S : Type} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
  {L : Type*} [RankLat L]
  {d : Deg L (β.Form R)} {g : Deg L ((1 : Beta).Form S)}

local notation "J" => Form (dims β R S)
local notation "L₁" => β.Form R
local notation "L₂" => Beta.Form 1 S

variable {ι : Type} [Fintype ι]
  {e : β.Euler R} {r : (1 : Beta).Euler S} {m : Mix β R S}
  {w : ι → F L} {a : ι → ℝ}

/-- Forward bound at the optimizer. Charges need only be admissible on `g`. -/
@[expose] public def Forward (d : Deg L L₁) (g : Deg L L₂) (m : Mix β R S) : Prop :=
  ∀ {ι : Type} [Fintype ι] {w : ι → F L}, (∀ i, g.Adm (w i)) →
    ∀ {X : L₁}, 0 ≤ X → ∀ {a : ι → ℝ}, 0 ≤ a →
      g.Adm (d.side w (X,a)).opt ∧
      ∀ Y : L₂, 0 ≤ Y → m X Y + ∑ i, a i * Y.dot (g.fd (w i)) ≤
        Y.dot (g.fd (d.side w (X,a)).opt)

open Deg

private lemma penalty_of_pair {u : Deg L ℝ} (hu : u.EFin)
    {t c : ℝ} (ht : 0 < t) {Q : F L}
    (hp : c + t * size Q ^ 2 ≤ pair Q (u.charge Q t).opt) :
    c ≤ u.penalty Q t := by
  rw [penalty, le_div_iff₀ ht]
  have hi := mul_le_mul_of_nonneg_right (hp.trans (pair_le ..)) ht.le
  linarith only [hi, (hu.charge Q ht.le).size_sq_opt,
    sq_nonneg (t * size Q - size (u.charge Q t).opt)]

namespace Forward

variable (h : Forward d g m) (hd : d.EIGood e) (hg : g.EIGood r)
include h hd hg

/-- Reverse bound, through a pair of mutually charged optimizers. -/
public theorem reverse
    (dw : ∀ i, d.Adm (w i)) (gw : ∀ i, g.Adm (w i))
    {Y : L₂} (hy : 0 ≤ Y) (ha : 0 ≤ a) :
    d.Adm (g.side w (Y,a)).opt ∧
    ∀ X : L₁, 0 ≤ X → m X Y + ∑ i, a i * X.dot (d.fd (w i)) ≤
      X.dot (d.fd (g.side w (Y,a)).opt) := by
  let Q := (g.side w (Y,a)).opt
  have hz := hg.side w (a := (Y,a)) ⟨hy,ha⟩
  have hQ : g.Adm Q := hg.adm_opt gw (a := (Y,a)) ⟨hy,ha⟩
  have val : size Q ^ 2 = Y.dot (g.fd Q) + ∑ i, pair (w i) Q * a i :=
    hz.size_sq_opt.trans ((hg.fd_opt gw (a := (Y,a)) ⟨hy,ha⟩).symm.trans (hQ.fd_side _ _))

  -- Test a charge centered at Q; its optimizer P is in the domain
  -- of g by Forward, even though Q isn't yet admissible for d.
  have main (X : L₁) (hx : 0 ≤ X) (t : ℝ) (ht : 0 < t) :
      m X Y + ∑ i, a i * X.dot (d.fd (w i)) ≤ (d.test X).penalty Q t := by
    let P := ((d.test X).charge Q t).opt
    have fwd : g.Adm P ∧ m X Y + t * Y.dot (g.fd Q) ≤ Y.dot (g.fd P) := by
      unfold P
      rw [charge_eq_charges]
      obtain ⟨hp,hxy⟩ := h (w := fun _ : Unit => Q) (a := fun _ => t)
        (fun _ => hQ) hx (fun _ => ht.le)
      exact ⟨hp, by simpa [side] using hxy Y hy⟩
    have hz' := (hd.test hx).charge Q ht.le
    apply penalty_of_pair (hd.test hx) ht
    refine le_trans ?_ (hz.support (fwd.1.side ..))
    rw [fwd.1.fd_side, val, mul_add, Finset.mul_sum, add_add_add_comm, ← Finset.sum_add_distrib]
    refine add_le_add fwd.2 (Finset.sum_le_sum fun i _ => ?_)
    have hu := hz'.support (((dw i).test X).charge Q t)
    rw [((dw i).test X).fd_charge, (dw i).fd_test, pair_comm Q, smul_eq_mul] at hu
    rw [pair_comm (w i) P]
    convert mul_le_mul_of_nonneg_right hu (ha i) using 1
    ring

  -- Penalty inversion at interior gives admissibility, which then
  -- allows penalty inversion on boundary as well.
  have dd : d.Adm Q := (hd.adm_testPD Form.pd_one).mp
    ((hd.testPD Form.pd_one).iff_penalty.mpr (main 1 zero_le_one)).1
  refine ⟨dd, fun X hx => ?_⟩
  have ht := hd.penalty_limit dw (a := (X,0)) ⟨hx,le_rfl⟩ dd
  rw [side_test, dd.fd_test] at ht
  exact ge_of_tendsto ht ((Filter.eventually_gt_atTop 0).mono (main X hx))

public lemma opt_left
    (hw : ∀ i, (degree d g).Adm (w i)) {X : L₁} (hx : 0 ≤ X) (ha : 0 ≤ a) :
    (degree d g).Adm (d.side w (X,a)).opt ∧
      ((degree d g).side w (inl S X,a)).IsOpt (d.side w (X,a)).opt ∧
      ((degree d g).side w (inl S X,a)).energy = (d.side w (X,a)).energy := by
  have dw := fun i => (adm.mp (hw i)).1
  have gw := fun i => (adm.mp (hw i)).2
  have hq := hd.isOpt dw (a := (X,a)) ⟨hx,ha⟩
  have hp := adm.mpr ⟨hd.adm_opt dw (a := (X,a)) ⟨hx,ha⟩, (h gw hx ha).1⟩
  have hb := ((eGrowth hd.toEGrowth hg.toEGrowth).side w
    (a := (inl S X,a)) ⟨by simp [nonneg_iff, hx], ha⟩).toEBase
  have hs := (sub_test_inl d g X).charges w a
  exact ⟨hp, hs.isOpt hb (hp.side w (inl S X,a)) hq,
    hs.energy_eq_of_opt hb (hp.side w (inl S X,a)) hq⟩

public lemma opt_right
    (hw : ∀ i, (degree d g).Adm (w i)) {Y : L₂} (hy : 0 ≤ Y) (ha : 0 ≤ a) :
    (degree d g).Adm (g.side w (Y,a)).opt ∧
      ((degree d g).side w (inr β R Y,a)).IsOpt (g.side w (Y,a)).opt ∧
      ((degree d g).side w (inr β R Y,a)).energy = (g.side w (Y,a)).energy := by
  have dw := fun i => (adm.mp (hw i)).1
  have gw := fun i => (adm.mp (hw i)).2
  have hq := hg.isOpt gw (a := (Y,a)) ⟨hy,ha⟩
  have hp := adm.mpr ⟨(h.reverse hd hg dw gw hy ha).1, hg.adm_opt gw (a := (Y,a)) ⟨hy,ha⟩⟩
  have hb := ((eGrowth hd.toEGrowth hg.toEGrowth).side w
    (a := (inr β R Y,a)) ⟨by simp [nonneg_iff, hy], ha⟩).toEBase
  have hs := (sub_test_inr d g Y).charges w a
  exact ⟨hp, hs.isOpt hb (hp.side w (inr β R Y,a)) hq,
    hs.energy_eq_of_opt hb (hp.side w (inr β R Y,a)) hq⟩

end Forward

private theorem mixed_fee {B : Blocks} {v : Dims B} {D : Deg L (Form v)} {E : Euler v}
    (hd : D.EGrowth) (hw : ∀ i, D.Adm (w i))
    {X Y : Form v} {b : ι → ℝ} {z : Side v ι} {P : F L}
    (hx : 0 ≤ X) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : D.Adm P) (ho : (D.side w (X,a)).IsOpt P)
    (hl : E X Y + ∑ i, a i * Y.dot (D.fd (w i)) ≤ Y.dot (D.fd P)) :
    D.adjust E w (X,a) (Y,b) z 0 ≤ (D.side w (Y,b)).fd P := by
  have hg := hd.side w (a := (X,a)) ⟨hx,ha⟩
  rw [adjust, zero_mul, sub_zero, cross_fd_right _ _ _ _ _ hw, cross_test_right, hp.fd_side]
  refine add_le_add hl (Finset.sum_le_sum fun i _ => ?_)
  rw [← hg.opt_eq ho, pair_comm, mul_comm]
  exact mul_le_mul_of_nonneg_right (hg.support ((hw i).side ..)) (hb i)

section
variable (hw : ∀ i, (degree d g).Adm (w i)) {b z : ι → ℝ} {t : ℝ}
include hw

private theorem adjust_ll {X Y Z : L₁} :
    (degree d g).adjust (euler e r m) w (inl S X,a) (inl S Y,b) (inl S Z,z) t =
      d.adjust e w (X,a) (Y,b) (Z,z) t := by
  simp [adjust, cross_apply, fd (hw _)]

private theorem adjust_rr {X Y Z : L₂} :
    (degree d g).adjust (euler e r m) w (inr β R X,a) (inr β R Y,b) (inr β R Z,z) t =
      g.adjust r w (X,a) (Y,b) (Z,z) t := by
  simp [adjust, cross_apply, fd (hw _)]

end

public theorem Forward.ei (h : Forward d g m) (hd : d.EIGood e) (hg : g.EIGood r) :
    (degree d g).EIGood (euler e r m) := by
  have hs := eSystem hd.toESystem hg.toESystem
  refine hs.of_probeOpt (euler_symm _ _ _ hd.symm hg.symm) ?_
  intro ι _ w hw' p q a b z hz
  have hw := fun i => hs.adm (hw' i)
  have dw := fun i => (adm.mp (hw i)).1
  have gw := fun i => (adm.mp (hw i)).2
  rcases p with ⟨_|_,x⟩
  · rw [Probe.mk_sq, sq_false]
    have hx := β.sq_nonneg x
    obtain ⟨hp,ho,-⟩ := h.opt_left hd hg hw hx hz.left
    refine ⟨_,hp,ho,?_⟩
    rcases q with ⟨_|_,y⟩
    · rw [Probe.mk_sq, Probe.mk_xy, Probe.mk_k, sq_false, xy_false, adjust_ll hw,
        hp.fd_side, fd hp]
      have k := hd.adjust_le dw (.mixed (β.probe x) (β.probe y) hz)
      rw [Beta.probe_sq, Beta.probe_sq, Beta.probe_xy, Beta.probe_k, (adm.mp hp).1.fd_side] at k
      simpa only [inl_dot, fst_both] using k
    · rw [Probe.mk_sq, sq_true, Probe.k_zero (by intro h; cases h)]
      refine mixed_fee hs.toEGrowth hw (by simp [nonneg_iff,hx]) hz.left hz.right hp ho ?_
      simpa only [euler_lr, fd (hw _), fd hp, inr_dot, snd_both] using
        (h gw hx hz.left).2 _ ((1 : Beta).sq_nonneg y)
  · rw [Probe.mk_sq, sq_true]
    have hx := (1 : Beta).sq_nonneg x
    obtain ⟨hp,ho,-⟩ := h.opt_right hd hg hw hx hz.left
    refine ⟨_,hp,ho,?_⟩
    rcases q with ⟨_|_,y⟩
    · rw [Probe.mk_sq, sq_false, Probe.k_zero (by intro h; cases h)]
      refine mixed_fee hs.toEGrowth hw (by simp [nonneg_iff,hx]) hz.left hz.right hp ho ?_
      simpa only [euler_rl, fd (hw _), fd hp, inl_dot, fst_both] using
        (h.reverse hd hg dw gw hx hz.left).2 _ (β.sq_nonneg y)
    · rw [Probe.mk_sq, Probe.mk_xy, Probe.mk_k, sq_true, xy_true, adjust_rr hw,
        hp.fd_side, fd hp]
      have k := hg.adjust_le gw (.mixed ((1 : Beta).probe x) ((1 : Beta).probe y) hz)
      rw [Beta.probe_sq, Beta.probe_sq, Beta.probe_xy, Beta.probe_k, (adm.mp hp).2.fd_side] at k
      simpa only [inr_dot, snd_both] using! k

end OAI.NumberTheory.BSD.RADCOM.Energy.Two
