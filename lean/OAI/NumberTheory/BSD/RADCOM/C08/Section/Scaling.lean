module
public import OAI.NumberTheory.BSD.RADCOM.C08.Section.ScalingDefs
import OAI.NumberTheory.BSD.RADCOM.C08.Core.ActionBundle
import OAI.NumberTheory.BSD.RADCOM.Pressure.Clamped
import OAI.NumberTheory.BSD.RADCOM.Pressure.Reindex
import OAI.NumberTheory.BSD.RADCOM.Pressure.Cap
import OAI.NumberTheory.BSD.RADCOM.Pressure.Slice

/-!
# Covariance API

* Degree scaling from `CapScaling`.
* On code intervals, assuming `PScaling`, pressure scales. See
  `OAI.NumberTheory.BSD.RADCOM.C08.Section.Optimal` for the assumption supplied by `Optimal`.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR Set Filter
open scoped Topology

variable {W : Coh} {G : QGroup} {Φ : CoreAction W G}
  {A : W.C.Ob} {a b x : W.G.Cut}
  {ι κ : Type*} {p : Pens ι W.G.Cut}

namespace CoreAction

section Penalties
variable (Φ A)

lemma w_trPens (p : Pens ι W.G.Cut) (z : Z G) (i : ι) :
    (Φ.trPens A p z).w i = z.R * p.w i := rfl

lemma tgt_trPens (p : Pens ι W.G.Cut) (z : Z G) (i : ι) :
    (Φ.trPens A p z).tgt i = Φ.tr A (p.tgt i) z := rfl

lemma trPens_reindex (p : Pens ι W.G.Cut) (f : κ → ι) (z : Z G) :
    Φ.trPens A (p.reindex f) z = (Φ.trPens A p z).reindex f := rfl


lemma trPens_empty (z : Z G) : Φ.trPens A .empty z = .empty := by
  rw [trPens, Pens.map_empty, Pens.scale_empty]

lemma trPens_single (w : ℝ) (x : W.G.Cut) (z : Z G) :
    Φ.trPens A (.single w x) z = .single (z.R * w) (Φ.tr A x z) := rfl

lemma trPens_append (p : Pens ι W.G.Cut) (q : Pens κ W.G.Cut) (z : Z G) :
    Φ.trPens A (p.append q) z = (Φ.trPens A p z).append (Φ.trPens A q z) := by
  rw [trPens, Pens.map_append, Pens.scale_append]
  rfl

lemma trPens_push (p : Pens ι W.G.Cut) (w : ℝ) (x : W.G.Cut) (z : Z G) :
    Φ.trPens A (p.push w x) z = (Φ.trPens A p z).push (z.R * w) (Φ.tr A x z) :=
  Φ.trPens_append A p (.single w x) z

lemma mass_trPens [Fintype ι] (p : Pens ι W.G.Cut) (z : Z G) :
    (Φ.trPens A p z).mass = z.R * p.mass := by
  simp [Pens.mass,w_trPens,Finset.mul_sum]

lemma _root_.OAI.NumberTheory.BSD.RADCOM.Pens.Nonneg.tr (hp : p.Nonneg) (z : Z G) : (Φ.trPens A p z).Nonneg :=
  (hp.map _).scale z.R_pos.le

variable {A}

lemma trPens_one (hc : ∀ i, Φ.Core A (p.tgt i)) : Φ.trPens A p 1 = p :=
  Pens.ext (funext fun _ => by rw [w_trPens,Z.R_one,one_mul])
    (funext fun i => (hc i).tr_one)


lemma trPens_eq_scale (hc : ∀ i, W.Clear A (p.tgt i)) [Φ.Basic] (z : Z G) :
    Φ.trPens A p z = p.scale z.R :=
  Pens.ext rfl (funext fun i => (hc i).tr Φ z)

variable [Φ.Basic]

lemma trPens_trPens (hc : ∀ i, Φ.Core A (p.tgt i)) (z y : Z G) :
    Φ.trPens A (Φ.trPens A p z) y = Φ.trPens A p (z * y) :=
  Pens.ext
    (funext fun _ => by rw [w_trPens,w_trPens,w_trPens,Z.R_mul]; ring)
    (funext fun i => (hc i).tr_tr z y)

lemma trPens_trPens_inv (hc : ∀ i, Φ.Core A (p.tgt i)) (z : Z G) :
    Φ.trPens A (Φ.trPens A p z) z⁻¹ = p := by
  rw [Φ.trPens_trPens hc, mul_inv_cancel, Φ.trPens_one hc]

variable {Φ} [Fintype ι]

lemma Core.loss_tr (hx : Φ.Core A x) (hc : ∀ i, Φ.Core A (p.tgt i)) (z : Z G) :
    (Φ.trPens A p z).loss (Φ.tr A x z) = z.R * p.loss x := by
  simp_rw [Pens.loss_eq,w_trPens,tgt_trPens,hx.gap_tr (hc _),
    mul_assoc,Finset.mul_sum]

variable [Φ.Scaling]

lemma Code.pObj_tr (hx : Φ.Code A x) (hc : ∀ i, Φ.Core A (p.tgt i)) (z : Z G) (t : ℝ) :
    (W.D A).pObj (Φ.trPens A p z) (z.R * t) (Φ.tr A x z) =
      z.R * (W.D A).pObj p t x := by
  simp [Deg.pObj,hx.deg_tr,hx.core.len_tr,hx.core.loss_tr hc]
  ring

lemma Code.score_tr (hx : Φ.Code A x) (z : Z G) (t : ℝ) :
    (W.D A).score (z.R * t) (Φ.tr A x z) = z.R * (W.D A).score t x := by
  simp [Deg.score,hx.deg_tr,hx.core.len_tr,mul_sub,mul_assoc]

end Penalties

lemma scaling_of_capScaling [W.Metric] (Φ : CoreAction W G) [Φ.Basic] [Φ.CapScaling] :
    Φ.Scaling := by
  have H {A x} (h : Φ.Code A x) (z : Z G) :
      W.Reg A (Φ.tr A x z) ∧ W.deg A (Φ.tr A x z) = z.R * W.deg A x := by
    have t : Tendsto (fun u => z.R⁻¹ * u) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos (inv_pos.mpr z.R_pos)).mpr tendsto_id
    apply h.bundle.tendsto_cap_sub_iff.mp
    have e := h.bundle.tendsto_cap_sub_iff.mpr ⟨h.reg,rfl⟩
    refine ((e.comp t).const_mul z.R).congr fun u => ?_
    dsimp only [Function.comp_apply]
    rw [mul_sub, ← h.core.cap_tr, mul_inv_cancel_left₀ z.R_pos.ne',
      ← mul_assoc, mul_inv_cancel_left₀ z.R_pos.ne', h.core.len_tr]
  exact ⟨fun h z => (H h z).1, fun h z => (H h z).2⟩

end CoreAction

variable [Fintype ι]

lemma Coh.Neutral.P_tr (Φ : CoreAction W G) [Φ.PScaling] (h : W.Neutral A)
    (hp : p.Nonneg) (hc : ∀ i, Φ.Code A (p.tgt i)) (z : Z G) (t : ℝ) :
    (W.D A).P (Φ.trPens A p z) (z.R * t) = z.R * (W.D A).P p t := by
  have := CoreAction.PScaling.P_tr h (hp.reindex (Fintype.equivFin ι).symm)
    (fun _ => hc _) z t
  rwa [Φ.trPens_reindex, Deg.P_reindex_equiv, Deg.P_reindex_equiv] at this

namespace CoreAction.Code
variable [Φ.PScaling]


lemma clamped_tr (ha : Φ.Code A a) (hb : Φ.Code A b)
    (hp : p.Nonneg) (hc : ∀ i, Φ.Code A (p.tgt i))
    (z : Z G) (t : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (W.D A).clamped (Φ.trPens A p z) (z.R * t)
        (Φ.tr A a z) (Φ.tr A b z) (z.R * r) =
      z.R * (W.D A).clamped p t a b r := by
  rw [Deg.clamped, Deg.clamped, ← Φ.trPens_push, ← Φ.trPens_push,
    ← mul_add, ha.neutral.P_tr Φ ((hp.push hr a).push hr b) ?_,
    ha.core.len_tr, mul_sub, mul_assoc]
  rintro ((i|_)|_)
  · exact hc i
  · exact ha
  · exact hb

variable [W.Metric]

lemma P_tr_Icc (ha : Φ.Code A a) (hb : Φ.Code A b) (hab : a ≤ b)
    (hp : p.Nonneg) (hc : ∀ i, Φ.Code A (p.tgt i))
    (z : Z G) (t : ℝ) :
    ((W.D A).restrict (· ∈ Icc (Φ.tr A a z) (Φ.tr A b z))).P
        (Φ.trPens A p z) (z.R * t) =
      z.R * ((W.D A).restrict (· ∈ Icc a b)).P p t := by
  have hz := ha.bundle.good.tendsto_clamped (ha.tr z).reg (hb.tr z).reg
    ((ha.core.tr_le_tr hb.core z).mpr hab) (hp.tr Φ A z) (z.R * t)
  refine tendsto_nhds_unique
    (hz.comp ((tendsto_const_mul_atTop_of_pos z.R_pos).mpr tendsto_id)) ?_
  refine ((ha.bundle.good.tendsto_clamped ha.reg hb.reg hab hp t).const_mul _).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with r hr
  exact (ha.clamped_tr hb hp hc z t hr).symm

lemma P_tr_le (hb : Φ.Code A b) (hp : p.Nonneg) (hc : ∀ i, Φ.Code A (p.tgt i))
    (z : Z G) (t : ℝ) :
    ((W.D A).restrict (· ≤ Φ.tr A b z)).P (Φ.trPens A p z) (z.R * t) =
      z.R * ((W.D A).restrict (· ≤ b)).P p t := by
  simpa [hb.neutral.tr_bot Φ] using
    (hb.neutral.code_bot Φ).P_tr_Icc hb bot_le hp hc z t

lemma P_tr_ge (ha : Φ.Code A a) (hp : p.Nonneg) (hc : ∀ i, Φ.Code A (p.tgt i))
    (z : Z G) (t : ℝ) :
    ((W.D A).restrict (Φ.tr A a z ≤ ·)).P (Φ.trPens A p z) (z.R * t) =
      z.R * ((W.D A).restrict (a ≤ ·)).P p t := by
  have := ha.P_tr_Icc (ha.neutral.code_full Φ) ha.le hp hc z t
  rwa [ha.neutral.tr_full Φ, Coh.restrict_Icc_full, Coh.restrict_Icc_full] at this


lemma cap_tr (hx : Φ.Code A x) (z : Z G) (t : ℝ) :
    W.cap A (Φ.tr A x z) (z.R * t) = z.R * W.cap A x t := by
  simpa only [Coh.cap,Deg.cap_eq_P,Φ.trPens_empty] using
    hx.P_tr_le Pens.empty_nonneg (by simp) z t

lemma H_tr_Icc (ha : Φ.Code A a) (hb : Φ.Code A b) (hab : a ≤ b)
    (z : Z G) (t : ℝ) :
    ((W.D A).restrict (· ∈ Icc (Φ.tr A a z) (Φ.tr A b z))).H (z.R * t) =
      z.R * ((W.D A).restrict (· ∈ Icc a b)).H t := by
  simpa [Φ.trPens_empty] using
    ha.P_tr_Icc hb hab Pens.empty_nonneg (by simp) z (-t)

lemma H_tr_le (hb : Φ.Code A b) (z : Z G) (t : ℝ) :
    ((W.D A).restrict (· ≤ Φ.tr A b z)).H (z.R * t) =
      z.R * ((W.D A).restrict (· ≤ b)).H t := by
  simpa [Φ.trPens_empty] using hb.P_tr_le Pens.empty_nonneg (by simp) z (-t)

lemma H_tr_ge (ha : Φ.Code A a) (z : Z G) (t : ℝ) :
    ((W.D A).restrict (Φ.tr A a z ≤ ·)).H (z.R * t) =
      z.R * ((W.D A).restrict (a ≤ ·)).H t := by
  simpa [Φ.trPens_empty] using ha.P_tr_ge Pens.empty_nonneg (by simp) z (-t)


lemma popt_tr_Icc (ha : Φ.Code A a) (hb : Φ.Code A b) (hab : a ≤ b)
    (hp : p.Nonneg) (hc : ∀ i, Φ.Code A (p.tgt i)) (hx : Φ.Code A x)
    (z : Z G) (t : ℝ) :
    ((W.D A).restrict (· ∈ Icc (Φ.tr A a z) (Φ.tr A b z))).POpt
        (Φ.trPens A p z) (z.R * t) (Φ.tr A x z) ↔
      ((W.D A).restrict (· ∈ Icc a b)).POpt p t x := by
  rw [Deg.POpt, Deg.POpt, ha.P_tr_Icc hb hab hp hc]
  simp only [Deg.reg_restrict, Coh.D_Reg, mem_Icc,
    hx.reg, (hx.tr z).reg, ha.core.tr_le_tr hx.core, hx.core.tr_le_tr hb.core,
    Deg.pObj_restrict, hx.pObj_tr (fun i => (hc i).core),
    mul_right_inj' z.R_pos.ne']

lemma popt_tr_le (hb : Φ.Code A b)
    (hp : p.Nonneg) (hc : ∀ i, Φ.Code A (p.tgt i)) (hx : Φ.Code A x)
    (z : Z G) (t : ℝ) :
    ((W.D A).restrict (· ≤ Φ.tr A b z)).POpt (Φ.trPens A p z) (z.R * t) (Φ.tr A x z) ↔
      ((W.D A).restrict (· ≤ b)).POpt p t x := by
  simpa [hb.neutral.tr_bot Φ] using
    (hb.neutral.code_bot Φ).popt_tr_Icc hb bot_le hp hc hx z t

end CoreAction.Code
end OAI.NumberTheory.BSD.RADCOM
