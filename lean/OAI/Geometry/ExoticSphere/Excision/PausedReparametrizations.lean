import OAI.Geometry.ExoticSphere.Excision.FlatteningCollars

/-!
A smooth reparametrization can be held constant near the seam and interpolated with other admissible
choices.
-/

/-! We interpolate coordinates. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.SeamIsotopy
open Manifold.Gluing Manifold.Cutting
open Function Set Filter _root_.Topology

open Skein.EnhancedSewing hiding chargeDifference
open Skein.FramedFamily hiding derivAt
open Skein.BallGerm Skein.CylinderMovie Skein.PhasedTangle Skein Skein.TangleCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Skein.BoundaryAction
open Skein.PrismEvaluation (SmoothProbe PointedManifold)

variable {W : Manifold.Collars.CompactPiece 3} {h : PhaseMode} {K : BallOperations}
  {s : Manifold.Collars.CornerCut W}

open scoped ContDiff
open Real (smoothTransition)

variable {d : OpenUnit}

lemma smoothAt_to_band {k : ℕ} {P : OpenManifold k} {z : P.X} {f : P.X → Band}
    (h : SmoothAt P R (fun x => (f x).val) z) :
    SmoothAt P Manifold.Gluing.openBand f z := by
  have hv : LocalDiffeoAt Manifold.Gluing.openBand R Subtype.val (f z) :=
    Manifold.Orientation.positive_band_val.regular _
  refine (hv.localDiffeoAt_inv.smoothAt.comp h).congr ?_
  exact (h.continuous.eventually hv.right).mono fun _ e => Subtype.ext e

structure SmoothMonotoneMap where
  toFun : ℝ → ℝ
  smooth : ContDiff ℝ ∞ toFun
  mono : Monotone toFun

namespace SmoothMonotoneMap

lemma diff (p : SmoothMonotoneMap) : Differentiable ℝ p.toFun :=
  p.smooth.differentiable (by simp)

lemma nn (p : SmoothMonotoneMap) (x : ℝ) : 0 ≤ deriv p.toFun x := p.mono.deriv_nonneg

def const (t : ℝ) : SmoothMonotoneMap :=
  ⟨fun _ => t, contDiff_const, monotone_const⟩

def add (p q : SmoothMonotoneMap) : SmoothMonotoneMap :=
  ⟨p.toFun + q.toFun, p.smooth.add q.smooth, p.mono.add q.mono⟩

def reflect (p : SmoothMonotoneMap) : SmoothMonotoneMap :=
  ⟨fun x => -p.toFun (-x), (p.smooth.comp contDiff_id.neg).neg,
    fun _ _ h => neg_le_neg (p.mono (neg_le_neg h))⟩

lemma deriv_add (p q : SmoothMonotoneMap) (x) :
    deriv (p.add q).toFun x = deriv p.toFun x + deriv q.toFun x :=
  ((p.diff x).hasDerivAt.add (q.diff x).hasDerivAt).deriv

lemma deriv_reflect (p : SmoothMonotoneMap) (x) : deriv p.reflect.toFun x = deriv p.toFun (-x) := by
  change deriv (fun x => -p.toFun (-x)) x = _
  refine (((p.diff (-x)).hasDerivAt.comp x (hasDerivAt_id' x).neg).neg).deriv.trans ?_
  ring

lemma left_arm {a y t : ℝ} (hy : a < y) (ht : a < t) :
    ∃ p : SmoothMonotoneMap,
      (∀ x ≤ a, p.toFun x = x-t) ∧
      (∀ x ≥ y, p.toFun x = 0) ∧
      ∀ x < y, 0 < deriv p.toFun x := by
  obtain ⟨r, ha, h⟩ :=
    Manifold.Collars.IncreasingDiffeo.refl.splice' (Manifold.Collars.IncreasingDiffeo.translate
        (t-y)) hy
    (show a < y + (t-y) from by linarith)
  have hr : r y = t := (h y le_rfl).trans (show y + (t-y) = t from by ring)
  let u (x : ℝ) := smoothTransition ((y-x)/(y-a))
  have hs : ContDiff ℝ ∞ u := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hd := hs.differentiable (by simp)
  have hu : Antitone u := fun _ _ h =>
    Real.smoothTransition.monotone
      (div_le_div_of_nonneg_right (by linarith) (by linarith))
  have hz (x) (hx : y ≤ x) : u x = 0 :=
    Real.smoothTransition.zero_of_nonpos ((div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
  let f (x) := u x * (r x - t)
  have hf : ContDiff ℝ ∞ f := hs.mul (r.smooth.sub contDiff_const)
  have he (x) (hx : y ≤ x) : f x = 0 := by unfold f; rw [hz _ hx,zero_mul]
  have hd' (x) : deriv f x = deriv u x * (r x - t) + u x * deriv r x :=
    ((hd x).hasDerivAt.mul ((r.diff x).hasDerivAt.sub_const t)).deriv
  have hp (x) (hx : x < y) : 0 < deriv f x := by
    rw [hd']
    have ux : 0 < u x := Real.smoothTransition.pos_of_pos (div_pos (by linarith) (by linarith))
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg_of_nonpos_of_nonpos hu.deriv_nonpos (sub_nonpos.mpr ((r.strict hx).trans_eq hr).le))
      (mul_pos ux (r.speed x))
  have hn (x) : 0 ≤ deriv f x := by
    rcases lt_trichotomy x y with h|rfl|h
    · exact (hp x h).le
    · rw [hd', hr, hz _ le_rfl]; simp
    · have e : f =ᶠ[𝓝 x] fun _ => 0 :=
        (eventually_ge_nhds h).mono he
      rw [e.deriv_eq]; simp
  refine ⟨⟨f, hf, monotone_of_deriv_nonneg (hf.differentiable (by simp)) hn⟩, ?_, he, hp⟩
  intro x hx
  have ux : u x = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr hy)).mpr (by linarith))
  change u x * _ = _
  rw [ux, ha x hx, one_mul]
  rfl

lemma right_arm {b y t : ℝ} (hy : y < b) (ht : t < b) :
    ∃ p : SmoothMonotoneMap,
      (∀ x ≥ b, p.toFun x = x-t) ∧
      (∀ x ≤ y, p.toFun x = 0) ∧
      ∀ x > y, 0 < deriv p.toFun x := by
  obtain ⟨p, l, r, h⟩ := left_arm (neg_lt_neg hy) (neg_lt_neg ht)
  refine ⟨p.reflect, ?_, ?_, ?_⟩
  · intro x hx
    change -p.toFun (-x) = _
    rw [l _ (neg_le_neg hx)]
    ring
  · intro x hx
    change -p.toFun (-x) = _
    rw [r _ (neg_le_neg hx), neg_zero]
  · intro x hx
    rw [deriv_reflect]
    exact h _ (neg_lt_neg hx)

end SmoothMonotoneMap

/-- Nondecreasing profile for speed, represented on the entire real line, with exterior bounds
extending to fixed ends. -/
structure CollarPause (d : OpenUnit) extends SmoothMonotoneMap where
  left : ∀ x ≤ -d.val, toFun x = x
  right : ∀ x ≥ d.val, toFun x = x

namespace CollarPause

variable (p q : CollarPause d)

def run (x : Band) : Band :=
  ⟨p.toFun x.val, by
    constructor
    · rcases le_total x.val (-d.val) with h|h
      · rw [p.left _ h]; exact x.2.1
      · refine lt_of_lt_of_le ?_ (p.mono h)
        rw [p.left _ le_rfl]
        exact neg_lt_neg d.2.2
    · rcases le_total d.val x.val with h|h
      · rw [p.right _ h]; exact x.2.2
      · refine lt_of_le_of_lt (p.mono h) ?_
        rw [p.right _ le_rfl]; exact d.2.2⟩

lemma smoothAt (x) : SmoothAt R R p.toFun x :=
  smoothAt_of_global p.smooth.contMDiff _

lemma collarReparam : CollarReparam d p.run where
  mono _ _ h := p.mono h
  smoothAt t := smoothAt_to_band ((p.smoothAt _).comp (smoothAt_band t))
  fixes := by
    intro x hx
    change x ∉ Ioo (depth false d) (depth true d) at hx
    rcases not_and_or.mp hx with l|r
    · exact Subtype.ext (p.left _ (le_of_not_gt l))
    · exact Subtype.ext (p.right _ (le_of_not_gt r))

abbrev PositiveDerivative (x : Band) := 0 < deriv p.toFun x.val

lemma positive (x : Band) (hx : p.PositiveDerivative x) :
    Manifold.Orientation.PreservesOrientationAt Manifold.Orientation.bandOrientation
      Manifold.Orientation.bandOrientation p.run x :=
  (Manifold.Orientation.positive_band_val.pointwise (p.run x)).of_comp_left Subtype.val_injective
    ((Manifold.Orientation.positive_band_val.pointwise x).comp
      (Manifold.Orientation.positiveAt_real (.of_forall fun _ => p.smooth.contDiffAt) hx))

lemma admissibleReparam (s : Manifold.Collars.CornerCut W) (a : UnrestrictedSheet K W)
    (h : ∀ x, p.PositiveDerivative x ∨ RegularSlice s a (p.run x)) :
    AdmissibleReparam s d a p.run :=
  ⟨p.collarReparam, fun t => (h t).imp_left (p.positive t)⟩

def idMap (d : OpenUnit) : CollarPause d where
  toFun := id
  smooth := contDiff_id
  mono := monotone_id
  left _ _ := rfl
  right _ _ := rfl

lemma idMap_run (d : OpenUnit) : (idMap d).run = id := rfl

lemma positiveDerivative_idMap (d : OpenUnit) (t) : (idMap d).PositiveDerivative t := by
  change 0 < deriv id _
  simp

def interpolate (r : ℝ) : CollarPause d where
  toFun x := (1-smoothTransition r) * p.toFun x + smoothTransition r * q.toFun x
  smooth := (contDiff_const.mul p.smooth).add (contDiff_const.mul q.smooth)
  mono _ _ h := add_le_add
    (mul_le_mul_of_nonneg_left (p.mono h) (sub_nonneg.mpr (Real.smoothTransition.le_one r)))
    (mul_le_mul_of_nonneg_left (q.mono h) (Real.smoothTransition.nonneg r))
  left x hx := by
    rw [p.left x hx, q.left x hx]; ring
  right x hx := by
    rw [p.right x hx, q.right x hx]; ring

lemma interpolate_start {r : ℝ} (h : smoothTransition r = 0) :
    (p.interpolate q r).run = p.run := by
  funext x
  apply Subtype.ext
  change (1-smoothTransition r) * p.toFun x.val + _ * q.toFun x.val = p.toFun x.val
  rw [h]; ring

lemma interpolate_zero : (p.interpolate q 0).run = p.run :=
  interpolate_start p q Real.smoothTransition.zero

lemma interpolate_one : (p.interpolate q 1).run = q.run := by
  funext x
  apply Subtype.ext
  change (1-smoothTransition 1) * p.toFun x.val + _ * q.toFun x.val = q.toFun x.val
  rw [Real.smoothTransition.one]; ring

lemma interpolate_same {x t} (hp : p.run x = t) (hq : q.run x = t) (r) :
    (p.interpolate q r).run x = t := by
  apply Subtype.ext
  change (1-smoothTransition r) * (p.run x).val + smoothTransition r * (q.run x).val = _
  rw [hp, hq]
  ring

lemma interpolate_closedBand {e} {x} (hp : p.run x ∈ closedBand e) (hq : q.run x ∈ closedBand e)
    (r) :
    (p.interpolate q r).run x ∈ closedBand e :=
  convex_Icc (-(e.val)) e.val (x := (p.run x).val) (y := (q.run x).val)
    hp hq (sub_nonneg.mpr (Real.smoothTransition.le_one r)) (Real.smoothTransition.nonneg r)
    (sub_add_cancel (1 : ℝ) _)

lemma interpolate_admissibleReparam (s : Manifold.Collars.CornerCut W) (a : UnrestrictedSheet K W)
    (hp : AdmissibleReparam s d a p.run)
    (hq : ∀ x, q.PositiveDerivative x ∨ (RegularSlice s a (q.run x) ∧ p.run x = q.run x))
    (r) :
    AdmissibleReparam s d a (p.interpolate q r).run := by
  rcases (Real.smoothTransition.nonneg r).eq_or_lt with h|h
  · rw [interpolate_start p q h.symm]; exact hp
  apply admissibleReparam
  intro x
  rcases hq x with hv|⟨hv,e⟩
  · left
    have hd : deriv (p.interpolate q r).toFun x.val =
        (1-smoothTransition r)*deriv p.toFun x.val + smoothTransition r * deriv q.toFun x.val :=
      (((p.toSmoothMonotoneMap.diff x.val).hasDerivAt.const_mul _).add
        ((q.toSmoothMonotoneMap.diff x.val).hasDerivAt.const_mul _)).deriv
    unfold PositiveDerivative
    rw [hd]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one r)) (p.toSmoothMonotoneMap.nn _))
      (mul_pos h hv)
  · right
    rw [interpolate_same p q e rfl]
    exact hv

lemma interpolate_smoothReparamFamily (I : Set ℝ) :
    SmoothReparamFamily R I (fun r => (p.interpolate q r).run) := by
  intro z hz
  have ht : SmoothAt (R.prod Manifold.Gluing.openBand) R (smoothTransition ∘ Prod.fst) z :=
    (smoothAt_of_global (A := R) (B := R) (f := smoothTransition)
      Real.smoothTransition.contDiff.contMDiff z.1).comp smoothAt_fst
  have hv : SmoothAt (R.prod Manifold.Gluing.openBand) R ((Subtype.val : Band → ℝ) ∘ Prod.snd) z :=
    (smoothAt_band z.2).comp smoothAt_snd
  apply SmoothAt.smoothGermWithin
  apply smoothAt_to_band
  exact (((smoothAt_const (B := R) (1 : ℝ)).sub ht).mul ((p.smoothAt _).comp hv)).add
    (ht.mul ((q.smoothAt _).comp hv))

end CollarPause

/-- The arm contributions. Outside the center they have positive derivative. -/
structure CollarOffset (d e : OpenUnit) (t u : Band) extends SmoothMonotoneMap where
  lt : e < d
  left (x) : x ≤ -d.val → toFun x = x - t.val
  right (x) : d.val ≤ x → toFun x = x - u.val
  zero (x : Band) : x ∈ closedBand e → toFun x.val = 0
  positiveDerivative (x : Band) : x ∉ closedBand e → 0 < deriv toFun x.val

variable {e : OpenUnit} {t u : Band}

lemma collarOffset (h : e < d) (ht : t ∈ SeamIsotopy.openBand d) (hu : u ∈ SeamIsotopy.openBand d) :
    Nonempty (CollarOffset d e t u) := by
  change e.val < d.val at h
  obtain ⟨p, pl, pr, pf⟩ := SmoothMonotoneMap.left_arm (t := t.val) (neg_lt_neg h) ht.1
  obtain ⟨q, qr, ql, qf⟩ := SmoothMonotoneMap.right_arm (t := u.val) h hu.2
  refine ⟨⟨p.add q, h, ?_, ?_, ?_, ?_⟩⟩
  · intro x hx; change p.toFun x + _ = _
    rw [pl x hx, ql x (by linarith [e.2.1]), add_zero]
  · intro x hx; change p.toFun x + q.toFun x = _
    rw [qr x hx, pr x (by linarith [e.2.1]), zero_add]
  · intro x hx; change p.toFun x.val + q.toFun x.val = _
    rw [pr x.val hx.1, ql x.val hx.2, add_zero]
  · intro x hx; rw [SmoothMonotoneMap.deriv_add]
    change ¬ (-e.val ≤ x.val ∧ x.val ≤ e.val) at hx
    rcases not_and_or.mp hx with h|h
    · exact add_pos_of_pos_of_nonneg (pf x.val (lt_of_not_ge h)) (q.nn _)
    · exact add_pos_of_nonneg_of_pos (p.nn _) (qf x.val (lt_of_not_ge h))

structure HeightTransition (d : OpenUnit) (t u : Band) extends SmoothMonotoneMap where
  left (x) : x ≤ -d.val → toFun x = t.val
  right (x) : d.val ≤ x → toFun x = u.val

def HeightTransition.const (d : OpenUnit) (t) : HeightTransition d t t :=
  ⟨.const t.val, fun _ _ => rfl, fun _ _ => rfl⟩

namespace CollarOffset

variable (p : CollarOffset d e t u) (q : HeightTransition d t u)

def pause : CollarPause d where
  toSmoothMonotoneMap := p.toSmoothMonotoneMap.add q.toSmoothMonotoneMap
  left x hx := show p.toFun x + q.toFun x = x by rw [p.left x hx,q.left x hx, sub_add_cancel]
  right x hx := show p.toFun x + q.toFun x = x by rw [p.right x hx,q.right x hx, sub_add_cancel]

lemma center {x} (hx : x ∈ closedBand e) :
    ((p.pause q).run x).val = q.toFun x.val :=
  show p.toFun x.val + q.toFun x.val = q.toFun x.val by rw [p.zero x hx,zero_add]

lemma pause_positiveDerivative (x : Band) (h : x ∉ closedBand e ∨ 0 < deriv q.toFun x.val) :
    (p.pause q).PositiveDerivative x := by
  change 0 < deriv (p.toSmoothMonotoneMap.add q.toSmoothMonotoneMap).toFun _
  rw [SmoothMonotoneMap.deriv_add]
  rcases h with h|h
  · exact add_pos_of_pos_of_nonneg (p.positiveDerivative x h) (q.toSmoothMonotoneMap.nn _)
  · exact add_pos_of_nonneg_of_pos (p.toSmoothMonotoneMap.nn _) h

end CollarOffset

abbrev LocallyConstantAtZero (f : Band → Band) (t : Band) :=
  f =ᶠ[𝓝 0] fun _ => t

structure Pause (d e : OpenUnit) (t : Band) extends CollarPause d where
  center : ∀ x ∈ closedBand e, toCollarPause.run x = t
  positiveOffPlateau : ∀ x ∉ closedBand e, toCollarPause.PositiveDerivative x

theorem pause (h : e < d) (ht : t ∈ SeamIsotopy.openBand d) : Nonempty (Pause d e t) :=
  let ⟨p⟩ := collarOffset h ht ht
  let q := HeightTransition.const d t
  ⟨⟨p.pause q, fun _ hx => Subtype.ext (p.center q hx), fun x hx =>
    p.pause_positiveDerivative q x (.inl hx)⟩⟩

namespace Pause

variable (q : Pause d e t)

lemma holds : LocallyConstantAtZero q.run t :=
  Eventually.mono (openBand_nhds e) (fun _ h => q.center _ (openBand_closedBand h))

lemma admissibleReparam {a : UnrestrictedSheet K W} (hr : RegularSlice s a t) :
    AdmissibleReparam s d a q.run := by
  refine q.toCollarPause.admissibleReparam s a (fun x => ?_)
  by_cases h : x ∈ closedBand e
  · right; rw [q.center x h]; exact hr
  · exact .inl (q.positiveOffPlateau x h)

lemma mix_admissibleReparam {a : UnrestrictedSheet K W} (hr : RegularSlice s a t)
    (p : CollarPause d)
    (hp : AdmissibleReparam s d a p.run)
    (hz : ∀ x ∈ closedBand e, p.run x = t) (r) :
    AdmissibleReparam s d a (p.interpolate q.toCollarPause r).run := by
  refine p.interpolate_admissibleReparam q.toCollarPause s a hp (fun x => ?_) r
  by_cases h : x ∈ closedBand e
  · right; rw [q.center x h]; exact ⟨hr, hz x h⟩
  · exact .inl (q.positiveOffPlateau x h)

end Pause
end Excision.SeamIsotopy

end

end OAI.Geometry.ExoticSphere
