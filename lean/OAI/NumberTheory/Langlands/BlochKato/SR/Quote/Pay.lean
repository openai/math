module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Single
public import OAI.NumberTheory.Langlands.BlochKato.SR.Station.Miss
import OAI.Analysis.Langlands.Age.Score.Kernel
import OAI.NumberTheory.Langlands.Concave.MoreauLimit
import OAI.NumberTheory.Langlands.PairBasic
import Mathlib.Tactic.LinearCombination

/-!
# Midpoint concavity after the §41 correction

We derive it by testing the budget at a station shrinking into the
domain point; the rate tends to infinity here.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Analysis.Langlands

open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Spectrum ι}
variable {D : Deck} {L : Layer R D} {w : D.X → R.M.Space}

variable {s : Slot L} {a b C : ℝ} {f : Age R.G}

/-- Sufficient bounds on tile data; `a,b` are scale and reciprocal scale. -/
structure Quote (R : Spectrum ι) (f : Age R.G) (a b C : ℝ) : Prop where
  tile : R.Tile f
  ha : 0 < a
  hb : 0 < b
  ab : a * b = 1
  nn : 0 ≤ C
  h : Age.H f ≤ C * b
  v : Age.V f ≤ C * a
  u (z) : f z ≠ 0 → a + b * Age.u z ≤ C * a
  tax (z) : f z ≠ 0 → -R.M.r f z ≤ C * a
  col (z) : f z ≠ 0 →
    (a * Age.H f + b * Age.V f) * (a + b * Age.u z) ≤ C * a

namespace Quote

lemma pos (Q : Quote R f a b C) : 0 ≤ C * a := mul_nonneg Q.nn Q.ha.le

variable (Q : Quote R s.f a b C) (j : Station D) {t : ℝ} (ht : 0 < t)
  (ha : j.a = t * a) (hb : j.b = t * b)
include Q ht ha hb


private lemma test (v : Ticket s) (i : s.Place) :
    Ticket.test j false v i ≤
      t * (C * a) * ((v.st i).η j.z * dist j.x j.z) := by
  let u := Age.u i.z
  let k := (v.st i).η j.z * dist j.x j.z
  have hu : 0 ≤ u := (Age.u_pos _).le
  simp only [Ticket.test, Bool.false_eq_true, ↓reduceIte]
  calc
    _ ≤ j.a * k + j.b * u * k := by
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ j.ha.le)
        (mul_le_mul_of_nonneg_left ?_ (mul_nonneg j.hb.le hu))
      · exact ((v.st i).excess ..).trans
          (mul_le_mul_of_nonneg_left j.pz_le ((v.st i).nonneg _))
      · exact ((v.st i).excess ..).trans
          (mul_le_mul_of_nonneg_left j.qz_le ((v.st i).nonneg _))
    _ = t * (a + b * u) * k := by rw [ha, hb]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Q.u _ i.pos.ne') ht.le)
      (mul_nonneg ((v.st i).nonneg _) dist_nonneg)

omit Q ht ha hb in
private lemma young (g : Stamp D) (x z) :
    g.η z * dist x z + g.γ z + (-4 * g.γ x + g.γ z) ≤ 7 * dist x z ^ 2 := by
  have := g.cost z x
  rw [dist_comm] at this
  linear_combination 4 * this + 2 * g.discrepancy z +
    sq_nonneg (g.η z - 5 * dist x z / 2) + 3/4 * sq_nonneg (dist x z)


private lemma fee (v : Ticket s) (i : s.Place)
    (hv : v.toll i = -(t⁻¹ * (4 * (C * a))) * (v.st i).γ j.x) :
    v.fee j j false (t⁻¹ • s.f) t⁻¹ i ≤ t * (C * a) * (7 * dist j.x j.z ^ 2) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (young (v.st i) j.x j.z) (mul_nonneg ht.le Q.pos))
  rw [Ticket.one_fee, mul_add (t * (C * a)), mul_add _ (_ * dist _ _) ((v.st i).γ j.z)]
  apply add_le_add
  · refine add_le_add (test Q j ht ha hb v i) ?_
    apply mul_le_mul _ ((v.st i).discrepancy _) (by positivity) (mul_nonneg ht.le Q.pos)
    apply le_trans _ (mul_le_mul_of_nonneg_left (Q.col _ i.pos.ne') ht.le)
    rw [ha, hb]
    apply le_of_eq
    field_simp
  · rw [hv, ha, hb, mul_mul_mul_comm t a t b, Q.ab, mul_one]
    calc
      _ = t * (C * a) * (-4 * (v.st i).γ j.x) +
          t * (-R.M.r s.f i.z) * (v.st i).γ j.z := by field_simp; ring
      _ ≤ _ := by
        rw [mul_add]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Q.tax _ i.pos.ne') ht.le) ((v.st i).γ_nonneg _))


private lemma fare (hw : HS.Trace D.d w 0) (hx : j.x ∈ D.d.dom) :
    t * (R.fare w s.f j.z - R.fare w s.f j.x) ≤
      (2 * C + 3 * ‖R.M.vec s.f‖) * j.miss j.x := by
  have hab : j.a * j.b = t^2 := by
    rw [ha, hb, mul_mul_mul_comm, Q.ab, mul_one, sq]
  have dst : t * dist (w j.x) (w j.z) ≤ 3 * j.miss j.x := by
    linear_combination j.stable hw hx ht hab + j.S_le_miss hx
  unfold Spectrum.fare
  calc
    _ = t * Age.V s.f * (D.d.h j.z - D.d.h j.x) +
          t * Age.H s.f * (D.d.v j.z - D.d.v j.x) +
          t * ⟪R.M.vec s.f, w j.x - w j.z⟫ := by rw [inner_sub_right]; ring
    _ ≤ C * (j.val j.z - j.val j.x) + ‖R.M.vec s.f‖ * (t * dist (w j.x) (w j.z)) := by
      apply add_le_add
      · rw [j.val_eq, j.val_eq, ha, hb]
        have h₁ := sub_nonneg.mpr ((j.le_h hx).trans j.h_le)
        have h₂ := sub_nonneg.mpr ((j.le_v hx).trans j.v_le)
        linear_combination
          t * (D.d.h j.z - D.d.h j.x) * Q.v + t * (D.d.v j.z - D.d.v j.x) * Q.h
      · rw [dist_eq_norm, mul_left_comm ‖_‖]
        exact mul_le_mul_of_nonneg_left (real_inner_le_norm ..) ht.le

    _ ≤ _ := by
      have gain : j.val j.z - j.val j.x ≤ 2 * j.miss j.x := by
        have := j.half_le_miss hx
        rw [halfDist_comm] at this
        rw [j.val_z, Station.miss, halfDist_self]
        rw [Station.miss, halfDist_self] at this
        linarith
      have := Q.nn
      linear_combination C * gain + ‖R.M.vec s.f‖ * dst

private lemma earn (h : L.Responds w) (hx : j.x ∈ D.d.dom) (g : ℝ)
    (hg : ∃ v : Ticket s, h.2.some.valid t⁻¹ v ∧ v.prize = t⁻¹ * g ∧
      ∀ i, v.toll i = -(t⁻¹ * (4 * (C * a))) * (v.st i).γ j.x) :
    t * (g - R.fare w s.f j.x) ≤
      (2 * C + 3 * ‖R.M.vec s.f‖ + 1 + 14 * (C * a) * Age.H s.f) * j.miss j.x := by
  obtain ⟨v, hv, hv₁, hv₂⟩ := hg
  have bnd := h.2.some.single j (C := 0) (inv_pos.mpr ht) hv fun i => by
    simpa using fee Q j ht ha hb v i (hv₂ i)
  rw [hv₁, ← mul_sub, ← mul_assoc, zero_mul, add_zero] at bnd
  have hab : j.a * j.b * t⁻¹ = t := by
    rw [ha, hb, mul_mul_mul_comm t a t b, Q.ab]
    field_simp
  rw [hab, show t * (C * a) * (7 * dist j.x j.z ^ 2) * (t⁻¹ * Age.H s.f) =
    (C * a) * (7 * dist j.x j.z ^ 2) * Age.H s.f by field_simp] at bnd
  have := Q.pos
  have := s.tile.H
  linear_combination
    fare Q j ht ha hb h.1 hx + bnd + j.S_le_miss hx +
      7 * (C * a) * Age.H s.f * j.sq_le_miss hx

open scoped Topology
open Filter

omit ht ha hb in
private lemma into (h : L.Responds w) {x : D.X} (hx : x ∈ D.d.dom) (g : ℝ)
    (hg : ∀ r : ℝ, 0 < r →
      ∃ v : Ticket s, h.2.some.valid r v ∧ v.prize = r * g ∧
        ∀ i, v.toll i = -(r * (4 * (C * a))) * (v.st i).γ x) :
    g ≤ R.fare w s.f x := by
  let d := D.d.mix a b
  let K := 2 * C + 3 * ‖R.M.vec s.f‖ + 1 + 14 * (C * a) * Age.H s.f
  have lim : Tendsto (fun t => K * (d.M t x - d x)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((d.tendsto_M_zero hx).sub_const (d x)).const_mul K
  apply sub_nonpos.mp
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  let j : Station D := ⟨t * a, t * b, x, mul_pos ht Q.ha, mul_pos ht Q.hb⟩
  apply le_of_mul_le_mul_left _ ht
  apply (earn Q j ht rfl rfl h hx g (hg _ (inv_pos.mpr ht))).trans
  change K * ((D.d.mix (t*a) (t*b)).M 1 x - D.d.mix (t*a) (t*b) x + halfDist x x) ≤
    t * (K * ((D.d.mix a b).M t x - D.d.mix a b x))
  rw [D.d.M_mix_scale ht Q.ha Q.hb, D.d.mix_apply (mul_pos ht Q.ha) (mul_pos ht Q.hb),
    D.d.mix_apply Q.ha Q.hb, halfDist_self]
  exact le_of_eq (by ring)


end Quote

theorem Quote.midpoint (Q : Quote R f a b C) (h : L.Responds w) {x y : D.X}
    (hx : x ∈ D.d.dom) (hy : y ∈ D.d.dom) :
    let z := interp x y (1/2)
    (R.fare w f x + R.fare w f y)/2 -
      4 * (C * a) * (D.d.h z - (D.d.h x + D.d.h y)/2) ≤ R.fare w f z := by
  let E := h.2.some
  let s : Slot L := ⟨f, Q.tile, (E.full Q.tile).some⟩
  have hz : interp x y (1/2) ∈ D.d.dom :=
    (D.d.mix a b).concave.1 hx hy (by norm_num) (by norm_num)
  apply Quote.into (s := s) Q h hz
  intro r hr
  have := Q.pos
  obtain ⟨v, hv, e, e'⟩ := E.pay s (B := r * (4 * (C * a))) hr hx hy (by positivity)
    (fun z hz => by
      rw [s.tile.test.r_smul R.valid.toSound, Pi.smul_apply, smul_eq_mul, ← mul_neg]
      exact mul_le_mul_of_nonneg_left (show -(4 * (C * a)) ≤ R.M.r f z by
        linarith only [Q.tax z hz, Q.pos]) hr.le)
  refine ⟨_, hv, ?_, e'⟩
  rw [e, Spectrum.fare_smul, Spectrum.fare_smul]
  dsimp [s]
  ring

end OAI.NumberTheory.Langlands.BlochKato.SR
