module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.ZoomDefs
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Glass.GlassActive
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Glass.GlassIncrement

/-!
# Validity under zoom
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith

variable {c : ℝ}

private lemma pos : 0 < zoomFactor c := Real.exp_pos _

private lemma nonneg {x} (hx : 0 ≤ x) : 0 ≤ zoomFactor c * x := mul_nonneg pos.le hx

private lemma nn {i : Ix} (hi : 0 ≤ i) : 0 ≤ zoomFactor c • i :=
  fun p => nonneg (hi p)

private lemma smul_sup (i j : Ix) :
    zoomFactor c • (i ⊔ j) = zoomFactor c • i ⊔ zoomFactor c • j := by
  ext p
  exact mul_max_of_nonneg (i p) (j p) pos.le

private lemma degree (i : Ix) :
    (zoomFactor c • i).degree = zoomFactor c * i.degree := by
  induction i using Finsupp.induction with
  | zero => simp
  | single_add p a i _ _ ih =>
    rw [smul_add, Finsupp.smul_single, map_add, Finsupp.degree_single, ih,
        map_add, Finsupp.degree_single, mul_add]
    rfl

theorem Hop.dilate {w v i} (h : Hop w v i) (c) :
    Hop (zoomFactor c * w) (zoomFactor c * v) (zoomFactor c • i) :=
  ⟨Mixed.nn h.nn, nonneg h.tgt, by rw [degree, ← mul_sub, h.sub_degree]⟩

variable {R : Arith} {A : Palettes R} {K : Set GField} {r w : ℝ} {x : Hub R}

theorem Hub.works_dilate (h : x.Works A K r (zoomFactor c * w)) :
    (x.dilate c).Works A K (r * zoomFactor c) w :=
  have hw := nonneg_of_mul_nonneg_right h.width_nonneg pos
  have hr := mul_nonneg h.mult_nonneg (pos (c := c)).le
  have hx := h.rank.trans (mul_assoc ..).symm
  have hm y : r * min (zoomFactor c*w) (zoomFactor c*y) = r*zoomFactor c*min w y := by
    rw [mul_assoc r (zoomFactor c), mul_min_of_nonneg _ _ pos.le]
  { width_nonneg := hw
    mult_nonneg := hr
    neutral := h.neutral
    rank := hx
    clear hi := h.clear (nn hi)
    rank_L hi := (h.rank_L (nn hi)).trans (by rw [degree]; exact hm _)
    sup {i j} hi hj := by
      change x.L (zoomFactor c • _) = _
      rw [smul_sup]; exact h.sup (nn hi) (nn hj)
    active {F} hF := (Glass.zoom c).active (h.active hF)
      { neutral := h.neutral
        width_nonneg := hw
        mult_nonneg := hr
        rank := hx
        slot_rank f := ((h.active hF).slot_rank ((Glass.zoom c).read f)).trans (by
          rw [Glass.mass_read]; exact hm _)
        slot_sup f k := by
          change x.slot F ((Glass.zoom c).read _) = _
          rw [Glass.read_sup]; exact (h.active hF).slot_sup .. }
      (fun _ _ _ _ => by rw [show (Glass.zoom c).d = 1 by rfl, one_mul, one_mul]; rfl)
      (fun _ _ => by rw [show (Glass.zoom c).d = 1 by rfl, one_mul]; exact id)
    refine hF hK hle f := by
      change x.slot _ ((Glass.zoom c).read _) = _
      rw [Glass.read_refine]; exact h.refine hF hK hle _
    increment h₁ h₂ h₃ h₄ := by
      have e := (Glass.zoom c).increment h h₁ h₂ h₃ h₄
      rw [show (Glass.zoom c).d = 1 by rfl, one_mul, one_mul] at e
      change _ ≤ A.P.sp _ _ _ x.X (x.L (zoomFactor c • _))
      rw [Finsupp.smul_single]
      exact e }

variable {s : Spindle R}

theorem Spindle.Valid.dilate (h : s.Valid A K r) (c : ℝ) :
    (s.dilate c).Valid A K (r * zoomFactor c) :=
  have hh w (hw : 0 ≤ w) := Hub.works_dilate (c := c) (x := s.hub _) (h.holds (nonneg hw))
  { pos := mul_pos h.pos Mixed.pos
    holds hw := hh _ hw
    push a hF f := h.push (a.dilate c) hF ((Glass.zoom c).read f)
    shaft :=
      { node hw := (hh _ hw).toValid
        link a :=
          have l := h.shaft.link (a.dilate c)
          { epic := l.epic
            ker := l.ker
            push hj := by
              have e := l.push (nn (c := c) hj)
              rw [← smul_add] at e
              exact e }
        id hw := by
          change s.rad _ _ (zoomFactor c • 0) = _
          rw [smul_zero]; exact h.shaft.id (nonneg hw)
        comp a b := by
          have e := h.shaft.comp (a.dilate c) (b.dilate c)
          rw [← smul_add] at e
          exact e } }

variable [Avg.HubAPI] [NeutralTensor R] {Z : R.Bundle}

omit [Avg.HubAPI] [NeutralTensor R] in
private theorem rz (hp : Z.rank = Real.exp c) (r : ℝ) : Z.rank * (r * zoomFactor c) = r := by
  rw [hp, mul_left_comm, zoomFactor, ← Real.exp_add]
  simp

theorem Hub.works_zoom (h : x.Works A K r (zoomFactor c * w)) (ha : A.Ready K)
    (hz : Z.Neutral) (hp : Z.rank = Real.exp c) :
    (x.zoom c Z).Works A K r w :=
  rz hp r ▸ Avg.HubAPI.amp ha (works_dilate h) hz

theorem Spindle.Valid.zoom (h : s.Valid A K r) (ha : A.Ready K)
    (hz : Z.Neutral) (hp : Z.rank = Real.exp c) :
    (s.zoom c Z).Valid A K r :=
  rz hp r ▸ (h.dilate c).amp ha hz ((Real.exp_pos c).trans_eq hp.symm)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
