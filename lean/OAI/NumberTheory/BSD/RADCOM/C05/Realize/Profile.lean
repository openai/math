module
public import OAI.NumberTheory.BSD.RADCOM.C05.Realize.Lab

/-!
# Profile and asymptotes

For a border on axes s, a patch and probe q,
`profile` is the normalized tentative curve length at tangent width t.
It has an affine asymptote.

This becomes actual normalized length (`E.raw`) for an experiment
with probe q on a tree stage.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Realize
open Post Energy Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {T : Tower} {C : Sheet} [C.Tensor] [C.Length] {W : World T C}
  {v : Dims kindBlocks} {G : Grove C v}
  {P : Patch W} {A B : HMat ℕ} {i j : G.Tree W}

namespace Patch

variable (P : Patch W) (s : Finset ℕ) (M : Border)

def profile (q : QCol ℕ) (t : ℝ) : ℝ :=
  M.μ * (M.ratio s P.hi q t - M.ratio s P.lo q t)

def slope : ℝ :=
  M.mass s P.hi - M.mass s P.lo

def asym (q : QCol ℕ) (t : ℝ) : ℝ :=
  t * P.slope s M + (M.degree s P.hi q.cov - M.degree s P.lo q.cov)

def survey (A : HMat ℕ) : ℝ :=
  len (P.hi s ∅ A) - len (P.lo s ∅ A)

section
omit [C.Tensor]

lemma slope_eq :
    P.slope s M = M.μ * P.survey s M.A := (mul_sub ..).symm

lemma profile_eq (q t) :
    P.profile s M q t =
      max (t + M.D.quad q) 0 *
        (M.μ * P.survey s (M.A - (t + M.D.quad q)⁻¹ • (M.C * q).cov)) := by
  rw [profile, Border.ratio, Border.ratio, ← mul_sub, mul_left_comm, survey]

lemma profile_clear {q : QCol ℕ} (h : M.C * q = 0) (t) :
    P.profile s M q t = max (t + M.D.quad q) 0 * P.slope s M := by
  simp [profile_eq, h, slope_eq]

lemma survey_term (c : Carrier C) (u : Ev C.Cut) (A) :
    (term W c u).survey s A = len (u s ∅ A) := by
  simp [survey,term]

lemma asym_add (q t b) :
    P.asym s M q (t+b) = t * P.slope s M + P.asym s M q b := by
  unfold asym
  rw [add_mul, add_assoc]

end

variable {P s M} {r : Finset ℕ} {b} {q : QCol ℕ}
variable [T.Laws] [C.Ranked] [C.Ab] [C.Rectangle] [C.ProductLength] [C.Biexact]
  [C.Linear KB] [C.Compatible KB] [hW : W.Good] [Appending]
include hW

lemma Valid.profile_inf (h : P.Valid s) (m : M.Valid W.k s r)
    (x : W.k.Pin r b q) :
    Tendsto (fun t => P.profile s M q t - P.asym s M q t) atTop (𝓝 0) := by
  have hh := ((h.upper.tendsto_ratio m x).sub (h.lower.tendsto_ratio m x)).sub_const
    (M.degree s P.hi q.cov - M.degree s P.lo q.cov)
  rw [sub_self] at hh
  refine hh.congr (fun t => ?_)
  unfold profile asym slope
  ring

lemma Valid.profile_shift (h : P.Valid s) (m : M.Valid W.k s r)
    (x : W.k.Pin r b q) (a) :
    Tendsto (fun t => P.profile s M q (t+a) - t * P.slope s M)
      atTop (𝓝 (P.asym s M q a)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  simpa [Function.comp_def, asym_add, ← sub_sub] using
    (h.profile_inf m x).comp (tendsto_atTop_add_const_right _ a tendsto_id)

lemma Valid.asym_clear (h : P.Valid s) (m : M.Valid W.k s r)
    (x : W.k.Pin r b q) (e : M.C * q = 0) (a) :
    P.asym s M q a = (a + M.D.quad q) * P.slope s M := by
  refine tendsto_nhds_unique (h.profile_shift m x a) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop (-(a + M.D.quad q))] with t ht
  rw [profile_clear _ _ _ e, max_eq_left (by linarith)]
  ring

lemma asym_bound_term [Variation] {c u} (h : Term W s c u)
    (m : M.Valid W.k s r) (pos : 0 < M.μ)
    (x : W.k.Pin r b q) (a) :
    (term W c u).asym s M q a ≤ (a + M.D.quad q) * (term W c u).slope s M := by
  refine le_of_tendsto ((term_valid h).profile_shift m x a) ?_
  filter_upwards [eventually_ge_atTop (-(a + M.D.quad q))] with t ht
  have ok : 0 ≤ t + a + M.D.quad q := by linarith
  rw [profile_eq, max_eq_left ok, sub_le_iff_le_add', ← add_mul, ← add_assoc,
    slope_eq, survey_term, survey_term]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left
      (h.len_mono (m.A.sub ((m.C.mul_pin x).cov.smul trivial)) m.A
        (sub_le_self _ (smul_nonneg (inv_nonneg.mpr ok) (QMat.cov_nonneg _)))) pos.le)
    ok

omit [Appending] in
lemma Valid.continuous_survey [Variation] (p : P.Valid s) :
    ContinuousOn (P.survey s) {A | W.Valid s A} :=
  p.upper.continuous_len.sub p.lower.continuous_len

end Patch

namespace Experiment

variable (E : Experiment W G)

def q := E.Z * E.x

lemma pin_q : W.k.Pin G.coords.axes E.color E.q := E.cross.mul_pin E.pin

def price (i : G.Tree W) (P : Patch W) (A : HMat ℕ) : ℝ :=
  P.asym i.axes i.border E.q (A.quad E.x)

lemma price_add (i : G.Tree W) (P : Patch W) (A B : HMat ℕ) :
    E.price i P (B + A) = B.quad E.x * mass i P + E.price i P A := by
  rw [price, HMat.add_quad, Patch.asym_add]; rfl

/-- Taking the affine intercept. -/
lemma intercept (p : P.Valid i.axes) (a : W.Valid E.r A) {r t : ℝ}
    (h : Tendsto (fun n => E.raw i P (E.bump A n) - E.grow n * r) atTop (𝓝 t)) :
    Tendsto (E.eu i P A) atTop (𝓝 t) := by
  have k : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id
  have l := (h.const_mul 2).sub (h.comp k)
  rw [show 2 * t - t = t by ring] at l
  refine l.congr ?_
  intro n
  rw [Function.comp_apply, E.grow_double, E.eu_eq p a]
  ring


variable [T.Laws] [C.Ranked] [C.Ab] [C.Rectangle] [C.ProductLength] [C.Biexact]
  [C.Linear KB] [C.Compatible KB] [hW : W.Good] [Appending] [HMat.RegionTheory]
include hW

/-- Profile from appending to an arbitrary border on stage axes. -/
lemma append_profile (p : P.Valid i.axes) (a : W.Valid E.r A) {M : Border}
    (m : M.Valid W.k i.axes G.coords.axes) :
    M.μ / E.factor E.F *
      P.wt (.single ⟨E.axes i, E.F, M.appendWidth E.Z A⟩) =
      P.profile i.axes M E.q (A.quad E.x) := by
  have card := E.curve.card.trans (Kinds.dim_coord ..)
  have hi := p.upper.append_curve m (E.disj i) E.cross (E.at_face E.curve.face a)
    card E.ker E.unit
  have lo := p.lower.append_curve m (E.disj i) E.cross (E.at_face E.curve.face a)
    card E.ker E.unit
  dsimp [Patch.wt, Patch.seg, Seg.w, Shot.cut, Loc.read, Patch.profile]
  rw [hi, lo, ← mul_sub, ← mul_assoc]
  change _ * E.factor E.F * _ = _
  rw [div_mul_cancel₀ _ (E.fac_pos E.curve.face).ne']
  rfl

lemma raw_eq (p : P.Valid i.axes) (a : W.Valid E.r A) :
    E.raw i P A = P.profile i.axes i.border E.q (A.quad E.x) := by
  rw [raw, start, Lab.loc, E.center_add]
  exact E.append_profile p a (E.stage i).border

lemma raw_inf (p : P.Valid i.axes) (a : W.Valid E.r A) :
    Tendsto (fun n => E.raw i P (E.bump A n) - E.grow n * mass i P)
      atTop (𝓝 (E.price i P A)) := by
  refine ((p.profile_shift (E.stage i).border E.pin_q (A.quad E.x)).comp E.grow_inf).congr ?_
  intro n
  rw [E.raw_eq p (E.valid_bump a n), bump_quad]
  rfl

lemma eu_inf (p : P.Valid i.axes) (a : W.Valid E.r A) :
    Tendsto (E.eu i P A) atTop (𝓝 (E.price i P A)) :=
  E.intercept p a (E.raw_inf p a)

lemma raw_zero (p : P.Valid i.axes) (a : W.Valid E.r A) (hz : E.q = 0) :
    E.raw i P A = max (A.quad E.x) 0 * mass i P := by
  rw [E.raw_eq p a, hz, Patch.profile_clear _ _ _ (by simp), HMat.quad_zero, add_zero]
  rfl

end Experiment
end OAI.NumberTheory.BSD.RADCOM.C05.Realize
