module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Flex
import OAI.NumberTheory.Langlands.CAT0FourPointComparison
import OAI.NumberTheory.Langlands.Concave.MoreauEnvelope

/-!
# Secant estimate for spectral responses

Paper 9 SR §53, §55. We only test the dc control on the actual
domain, by interpolating the joint outputs themselves. The
difference in response at the intermediate point is controlled by
the trace stability estimate in terms of its proximal miss, which along
with the defect cost is paid for by concavity gain in M.

To apply the estimate with translated profile (rotation of the test
in Hilbert space) we test against a station of shifted aspect and both
times at most halved; we pay in addition a cost in terms of joint
displacements. This avoids dc envelopes.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Analysis.Langlands

open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Spectrum ι}
variable {D : Deck} {L : Layer R D} {w : D.X → R.M.Space}

variable {f : Age R.G} {K : ℝ}

/-- Stations in which the input of j interpolates between
those of l and r. -/
structure Spans (l r j : Station D) (t : ℝ) : Prop where
  ht : 0 ≤ t
  ht' : t ≤ 1
  eq : interp l.x r.x t = j.x

namespace Station

/-- Joint displacement (half-square). -/
def δ (j : Station D) := halfDist j.x j.z

lemma M_le (i j : Station D) (e : i.x = j.x)
    (ha : 2 * i.a ≤ j.a) (hb : 2 * i.b ≤ j.b) :
    i.M ≤ i.a * j.h + i.b * j.v := by
  have a := i.ha
  have b := i.hb
  have a' : 0 < 2 * i.a := by positivity
  have b' : 0 < 2 * i.b := by positivity
  unfold h v
  rw [← e]
  have g := i.val_z
  rw [i.val_eq] at g
  linear_combination
    half_test D.d.h a' i.x i.z_mem.1 / 2 +
    half_test D.d.v b' i.x i.z_mem.2 / 2 - g +
    i.a * D.d.h.M_mono a' ha i.x + i.b * D.d.v.M_mono b' hb i.x

lemma val_le (i j : Station D) : i.a * j.h + i.b * j.v ≤ i.val j.z := by
  rw [i.val_eq]
  exact add_le_add (mul_le_mul_of_nonneg_left j.h_le i.ha.le)
    (mul_le_mul_of_nonneg_left j.v_le i.hb.le)

lemma S_le (i : Station D) {y} (hy : y ∈ D.d.dom) :
    i.a * i.b * i.S ≤ i.miss y + halfDist i.x y := by
  rw [miss, val_eq, M_eq, h, v]
  linear_combination half_test D.d.h i.ha i.x hy.1 + half_test D.d.v i.hb i.x hy.2

/-- Same times. -/
def peer (i j : Station D) : Prop := i.a = j.a ∧ i.b = j.b

lemma val_peer {i j : Station D} (h : i.peer j) :
    i.val j.z - j.δ = j.M := by
  rw [i.val_eq, h.1, h.2, ← j.val_eq, j.val_z, δ]
  ring

end Station

/-- Scalar secant of joint pairings. -/
def chord (R : Spectrum ι) (w : D.X → R.M.Space)
    (f : Age R.G) (l r j : Station D) (t : ℝ) :=
  ⟪R.M.vec f, w j.z⟫ -
    ((1-t) * ⟪R.M.vec f, w l.z⟫ + t * ⟪R.M.vec f, w r.z⟫)

namespace Spans
variable {l r j : Station D} {t : ℝ} (p : Spans l r j t)
include p

def arc : Arc D := ⟨l.z, r.z, t, l.z_mem, r.z_mem, p.ht, p.ht'⟩

lemma half :
    halfDist j.x p.arc.z ≤ (1-t) * l.δ + t * r.δ := by
  have e := dist_interp_interp_sq_le' l.x r.x l.z r.z p.ht p.ht'
  rw [p.eq] at e
  change dist j.x p.arc.z ^ 2 ≤ _ at e
  have := p.ht
  have := sub_nonneg.mpr p.ht'
  unfold Station.δ halfDist
  linear_combination e / 2 +
    t * (1-t) / 2 * sq_nonneg (dist l.x r.x - dist l.z r.z)

lemma gain (i : Station D) (e : i.x = j.x) :
    i.miss p.arc.z + p.arc.bend i.a i.b ≤
      i.M - ((1-t) * (i.val l.z - l.δ) + t * (i.val r.z - r.δ)) := by
  rw [Station.miss, e, Arc.bend_eq, Arc.gain]
  change _ + (i.val p.arc.z - ((1-t) * i.val l.z + t * i.val r.z)) ≤ _
  linear_combination p.half

lemma peer_gain (hl : j.peer l) (hr : j.peer r) :
    j.miss p.arc.z + p.arc.bend j.a j.b ≤ j.M - ((1-t) * l.M + t * r.M) := by
  simpa only [Station.val_peer hl, Station.val_peer hr] using p.gain j rfl

lemma concave (hl : j.peer l) (hr : j.peer r) :
    (1-t) * l.M + t * r.M ≤ j.M :=
  sub_nonneg.mp ((add_nonneg (j.miss_nonneg p.arc.hz)
    (p.arc.bend_nonneg j.ha.le j.hb.le)).trans (p.peer_gain hl hr))

lemma rough (F : Flex R f K) (h : L.Responds w) (x : ℝ) :
    |chord R w (f.slide x) l r j t| ≤
      K * (dist (w j.z) (w p.arc.z) + p.arc.bend (vol x) (vol x)⁻¹) := by
  rw [mul_add]
  have e : chord R w (f.slide x) l r j t =
      ⟪R.M.vec (f.slide x), w j.z - w p.arc.z⟫ +
      ⟪R.M.vec (f.slide x), p.arc.defect w⟫ := by
    rw [inner_sub_right, Arc.inner_defect, Arc.gain, ← add_sub_assoc, sub_add_cancel]
    rfl
  rw [e, dist_eq_norm]
  apply (abs_add_le ..).trans
  refine add_le_add ((abs_real_inner_le_norm ..).trans ?_) (F.bend h _ _)
  rw [slide_norm]
  exact mul_le_mul_of_nonneg_right F.norm (norm_nonneg _)

lemma affine (F : Flex R f K) (h : L.Responds w) (hl : j.peer l) (hr : j.peer r)
    (e : (1-t) * l.M + t * r.M = j.M) :
    chord R w f l r j t = 0 := by
  have m := p.peer_gain hl hr
  rw [e, sub_self] at m
  obtain ⟨m₁,m₂⟩ := (add_eq_zero_iff_of_nonneg (j.miss_nonneg p.arc.hz)
    (p.arc.bend_nonneg j.ha.le j.hb.le)).mp (le_antisymm m
      (add_nonneg (j.miss_nonneg p.arc.hz) (p.arc.bend_nonneg j.ha.le j.hb.le)))
  obtain ⟨h₁,h₂⟩ := (add_eq_zero_iff_of_nonneg
    (mul_nonneg j.ha.le p.arc.gain_h) (mul_nonneg j.hb.le p.arc.gain_v)).mp m₂
  have d := j.half_le_miss p.arc.hz
  rw [m₁, halfDist] at d
  have eq : j.z = p.arc.z := dist_eq_zero.mp (by nlinarith only [d])
  have := p.rough F h 0
  rw [slide_zero, eq, Arc.bend, (mul_eq_zero.mp h₁).resolve_left j.ha.ne',
    (mul_eq_zero.mp h₂).resolve_left j.hb.ne'] at this
  simpa using this

lemma equal_time (F : Flex R f K) (h : L.Responds w) (hl : j.peer l) (hr : j.peer r)
    (e : j.a = j.b) :
    j.a * |chord R w f l r j t| ≤ K *
      (2 * (j.M - ((1-t) * l.M + t * r.M)) + j.a * j.b * j.S) := by
  have rgh := p.rough F h 0
  rw [slide_zero, vol_zero, inv_one] at rgh
  apply (mul_le_mul_of_nonneg_left rgh j.ha.le).trans
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ F.nn
  rw [dist_comm, mul_add, show j.a * p.arc.bend 1 1 = p.arc.bend j.a j.b by
    rw [e, Arc.bend, Arc.bend]; ring]
  linear_combination j.stable h.1 p.arc.hz j.ha (by rw [sq, e]) +
    2 * p.peer_gain hl hr + p.arc.bend_nonneg j.ha.le j.hb.le

lemma shifted (F : Flex R f K) (h : L.Responds w) (x : ℝ) {s : ℝ}
    (hs : 0 < s) (ha : 2 * (s * vol x) ≤ j.a) (hb : 2 * (s * (vol x)⁻¹) ≤ j.b) :
    s * |chord R w (f.slide x) l r j t| ≤ K *
      (2 * (s * vol x * (j.h - ((1-t) * l.h + t * r.h)) +
        s * (vol x)⁻¹ * (j.v - ((1-t) * l.v + t * r.v)) +
        ((1-t) * l.δ + t * r.δ)) + 6 * j.δ) := by

  let i : Station D :=
    ⟨_, _, j.x, mul_pos hs (vol_pos x), mul_pos hs (inv_pos.mpr (vol_pos x))⟩
  have hab : i.a * i.b = s^2 := by
    dsimp only [i]; rw [mul_mul_mul_comm, mul_inv_cancel₀ (vol_pos x).ne', mul_one, sq]
  have hM := i.M_le j rfl ha hb
  have hm : i.miss j.z ≤ j.δ := by
    change i.M - _ + j.δ ≤ _
    linear_combination hM + i.val_le j
  have hS : i.a * i.b * i.S ≤ 2 * j.δ := by
    have := i.S_le j.z_mem
    change _ ≤ i.miss j.z + j.δ at this
    linarith only [hm, this]
  have d : s * dist (w j.z) (w p.arc.z) ≤ 2 * i.miss p.arc.z + 6 * j.δ := by
    apply (mul_le_mul_of_nonneg_left (dist_triangle _ (w i.z) _) hs.le).trans
    rw [dist_comm (w i.z)]
    linear_combination i.stable h.1 j.z_mem hs hab +
      i.stable h.1 p.arc.hz hs hab + 2 * hm + 2 * hS
  apply (mul_le_mul_of_nonneg_left (p.rough F h x) hs.le).trans
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ F.nn
  rw [mul_add, show s * p.arc.bend (vol x) (vol x)⁻¹ = p.arc.bend i.a i.b by
    dsimp only [i, Arc.bend]; ring]
  change _ ≤ 2 * (i.a * _ + i.b * _ + _) + _
  have := p.ht
  have := sub_nonneg.mpr p.ht'
  linear_combination d + p.arc.bend_nonneg i.ha.le i.hb.le +
    2 * (p.gain i rfl + hM + (1-t)*i.val_le l + t*i.val_le r)

end Spans
end OAI.NumberTheory.Langlands.BlochKato.SR
