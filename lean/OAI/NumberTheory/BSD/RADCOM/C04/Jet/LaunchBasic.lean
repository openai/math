module
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Launch
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.GeometryBasic
import OAI.NumberTheory.HeckeWeil.AR.Cut

/-!
# Basic properties of an initial page and its generators
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

open Set Find OAI.NumberTheory.HeckeWeil.AR

variable {T : First} {E : Curve} {g : ℕ} {p : Page T E (Fin g)}
    {W R : ℝ} {k : ℕ} {s : Sim E g} {c : Color E}

namespace Page.Initial

variable (h : p.Initial W R k)
include h

lemma span_eq : p.span = fun _ => R := funext h.span

lemma rational {P : E.Point KB} (hP : P ∈ E.rational (E.packetField k)) :
    P ∈ E.rational T.K :=
  h.field.symm ▸ hP

lemma named {P : Fin g → E.Point KB} (hP : ∀ i, P i ∈ E.rational (E.packetField k)) :
    Named T (horiz T P) :=
  named_horiz fun i => h.rational (hP i)

lemma unram {q} (hq : E.PGood q) : OAI.NumberTheory.RankCircuits.Unram T.K q :=
  h.field.symm ▸ hq.2 k

lemma field_le {m} (hm : m ≤ k) : E.packetField m ≤ T.K :=
  (E.packetField_mono hm).trans h.field.symm.le

lemma scale (hc : c.depth ≤ k) :
    p.scale (colorsOf T c) = (W * c.degree)⁻¹ := by
  cases c with
  | all =>
    change p.scale univ = (W * 1)⁻¹
    rw [p.scale_univ, h.rho, mul_one]
  | single m σ =>
    change p.scale (colorsOver T σ) = _
    change m ≤ k at hc
    rw [p.scale_colorsOver (h.field_le hc), h.rho, div_eq_mul_inv, mul_inv]
    rfl

lemma slopes_nonneg (hs : s.Valid W k) : 0 ≤ slopes R s :=
  fun i => div_nonneg (mul_nonneg (hs.coeff i) hs.pos.le) h.pos.le

variable [GeometryAPI] [T.Valid]

lemma cut_sim (hs : s.Valid W k) {t : ℝ} (ht : 0 < t) :
    cut ((p.tuner W R).sim s) t =
      p.level W s.box (colorsOf T s.color) (horiz T s.P) (slopes R s) ((1-t)*s.box.h) := by
  dsimp only [tuner]
  rw [cut_dil (inv_pos.mpr hs.pos), div_inv_eq_mul,
    h.valid.geo.cut_simplex hs.mass _ (h.named hs.rational) (h.slopes_nonneg hs)
      (mul_pos ht hs.pos), sub_mul, one_mul]

lemma split_sim (hs : s.Valid W k) (t : ℝ) :
    IsComplemented (cut ((p.tuner W R).sim s) t) := by
  rcases lt_or_ge 0 t with ht|ht
  · rw [h.cut_sim hs ht]
    exact h.valid.geo.complemented_event hs.mass _ (h.named hs.rational)
      (lower_levelTest (h.slopes_nonneg hs) _)
  · rw [(p.tuner_sim_cap s).cut_top ht]
    exact isComplemented_top

lemma color_mono (hs : s.Valid W k) (hc : s.color.colors ⊆ c.colors) :
    (p.tuner W R).sim s ≤ (p.tuner W R).sim {s with color := c} :=
  dil_mono s.box.h⁻¹ (h.valid.geo.simplex_mono hs.mass le_rfl
    (preimage_mono hc) (h.named hs.rational) (h.slopes_nonneg hs))

end Page.Initial

end OAI.NumberTheory.BSD.RADCOM.Jet
