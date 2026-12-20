module
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.LaunchBasic
import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Packet
import OAI.NumberTheory.BSD.RADCOM.C04.FA.Labels
import OAI.NumberTheory.BSD.RADCOM.C04.Age.Score

/-!
# Search charts on an initial page
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

open Set Find OAI.NumberTheory.HeckeWeil.AR

variable {T : First} {E : Curve} {g : ℕ} {p : Page T E (Fin g)}
    {W R : ℝ} {k : ℕ} {s : Sim E g} {c : Color E}

lemma score_eq (s : Sim E g) (hh : 0 < s.box.h) (R : ℝ) (r) :
    s.score R r =
      s.box.h⁻¹ * (Age.rectangle s.box (fun _ => R)).indicator
        (Age.score s.box.h (slopes R s)) r := by
  rw [Sim.score]
  by_cases hr : r ∈ Age.rectangle s.box (fun _ => R)
  · rw [indicator_of_mem hr, indicator_of_mem hr, Age.score, Age.normScore,
      mul_max_of_nonneg _ _ (inv_nonneg.mpr hh.le), mul_zero, mul_sub, mul_sub,
      inv_mul_cancel₀ hh.ne', div_eq_inv_mul r.u, Finset.mul_sum]
    congr 2
    exact Finset.sum_congr rfl fun i _ => by
      unfold slopes
      rw [← mul_assoc, div_eq_mul_inv, div_eq_mul_inv,
        ← mul_assoc s.box.h⁻¹, mul_left_comm s.box.h⁻¹ (s.c i),
        inv_mul_cancel₀ hh.ne', mul_one]
      ring
  · rw [indicator_of_notMem hr, indicator_of_notMem hr, mul_zero]

namespace Page

def controls (p : Page T E (Fin g)) (W : ℝ) : Controls E g (p.L W) where
  frame c B := p.packet W B (colorsOf T c)
  front c B i P := p.front W B (colorsOf T c) i (fun σ => E.gal (NF.liftGal σ)⁻¹ P)

lemma controls_front (p : Page T E (Fin g)) (W : ℝ) (c B i P t) :
    (p.controls W).front c B i P t =
      p.front W B (colorsOf T c) i (fun σ => E.gal (NF.liftGal σ)⁻¹ P) t := rfl

lemma controls_front_horiz (p : Page T E (Fin g)) (W : ℝ) (c B i)
    (P : Fin g → E.Point KB) (t) :
    (p.controls W).front c B i (P i) t =
      p.front W B (colorsOf T c) i (fun σ => horiz T P σ i) t := by
  simp only [controls_front, horiz]

private lemma adaptChart {X : Type*} [Flags X] {S : Tuner E g X} {U : Controls E g (Obj X)}
    {B : Box} {P Q : Fin g → E.Point KB} {a : Fin g → ℝ}
    (ha : a = fun _ => R) (D : EventChart (Obj X) (Age.law B a))
    (lo : D.lo = ⊥) (scale : D.scale = (W * c.degree)⁻¹)
    (frame : ∀ b ≤ B, D.Has (Age.rectangle b a) (U.frame c b))
    (front : ∀ i, ∀ t ∈ Icc 0 (a i), D.Has {r | r.y i ≤ t} (U.front c B i (P i) t))
    (rear : ∀ i, Q i ≠ P i → ∀ t ∈ Icc 0 (a i),
      D.Has {r | a i - t < r.y i} (U.front c B i (Q i) t))
    (score : ∀ s : Sim E g, s.Valid W k → s.color = c → s.box ≤ B →
      (∀ i, 0 < s.c i → s.P i = P i) → D.Score (s.score R) (S.sim s)) :
    ∃ D, Find.ChartSpec S U R W k B c P Q D := by
  subst a
  exact ⟨D, lo, scale, frame, front, rear, score⟩

namespace Initial
variable [GeometryAPI] [T.Valid] (h : p.Initial W R k)
include h

lemma chart_score {B : Box} (hw : B.mass ≤ W) {P Q : Fin g → E.Point KB}
    (hp : ∀ i, P i ∈ E.rational (E.packetField k)) {D}
    (hs : p.ChartSpec W B (colorsOf T c) (horiz T P) (horiz T Q) D)
    (vs : s.Valid W k) (he : s.color = c) (hb : s.box ≤ B)
    (hP : ∀ i, 0 < s.c i → s.P i = P i) :
    D.Score (s.score R) ((p.tuner W R).sim s) := by
  dsimp only [tuner]
  rw [he, h.valid.geo.simplex_congr W s.box (slopes R s) (Q := horiz T P)]
  · apply ((hs.score h.valid.geo hw hb (h.named hp) (h.slopes_nonneg vs)).dil
      (inv_nonneg.mpr vs.pos.le)).congr
    rw [h.span_eq]
    exact Filter.Eventually.of_forall fun r => (score_eq s vs.pos R r).symm
  · intro σ _ i ne
    have pos : 0 < s.c i :=
      (vs.coeff i).lt_of_ne' (fun e => ne (by simp [slopes, e]))
    exact congrArg (E.gal _) (hP i pos)

lemma chart {B : Box} (hw : B.mass ≤ W) (hc : c.depth ≤ k) {P Q : Fin g → E.Point KB}
    (hp : ∀ i, P i ∈ E.rational (E.packetField k))
    (hq : ∀ i, Q i ∈ E.rational (E.packetField k)) :
    ∃ D, Find.ChartSpec (p.tuner W R) (p.controls W) R W k B c P Q D := by
  obtain ⟨D, hs⟩ := h.valid.charts hw (colorsOf T c) (h.named hp) (h.named hq)
  refine adaptChart h.span_eq D hs.lo (hs.scale.trans (h.scale hc))
    (fun _ hb => hs.packet h.valid.geo hw hb) ?_ ?_
    (fun _ => h.chart_score hw hp hs)
  · intro i t _
    rw [p.controls_front_horiz W _ _ _ P]
    exact hs.front h.valid.geo i t
  · intro i ne t ht
    rw [p.controls_front_horiz W _ _ _ Q]
    exact hs.rear (fun _ _ => ((E.gal _).injective.ne ne)) ht

theorem charts : Charts (p.tuner W R) (p.controls W) R W k where
  chart _ hw _ _ hc _ _ hp hq := h.chart hw hc hp hq
  color_mono _ hs _ _ hc := h.color_mono hs hc
  frame_free B c hm hc hd small := by
    dsimp only [controls]
    apply iSupIndep.len_iSup
    apply p.packet_indep h.width.le hm hd
    rw [h.rho, inv_mul_cancel₀ h.width.ne']
    simpa only [h.scale (hc _), div_eq_inv_mul] using small
  front_free B hw _ c _ i _ _ P hp inj d hd full := by
    dsimp only [controls]
    exact h.valid.geo.front_free hw (colorsOf T c) i (fun j g => E.gal (NF.liftGal g)⁻¹ (P j))
      (fun j _ => E.gal_rational_normal _ (h.rational (hp j)))
      (fun _ _ => (E.gal _).injective.comp inj) d (fun j => (hd j).1) (by rw [full, h.span])

end Initial
end Page

end OAI.NumberTheory.BSD.RADCOM.Jet
