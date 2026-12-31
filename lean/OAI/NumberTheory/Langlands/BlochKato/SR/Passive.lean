module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Station.Speed
public import OAI.NumberTheory.Langlands.BlochKato.SR.Finance
import OAI.NumberTheory.Langlands.Concave.MoreauEnvelope
import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# Passive insertion

Our Book uses less insertion compatibility than the manuscript.
In particular the spectral response could *move* when a dummy
parameter varies. But its tile readings are affine along that
variable; and their increments are independent of the rest of the
configuration. This allows us to transport any cost of varying the
dummy to where we can control it, namely the destination station.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Spectrum ι}
variable {D : Deck} {L : Layer R D} {w : D.X → R.M.Space}

/-- Constant envelopes force constant displacement. -/
lemma constant_length {X : Type*} [PseudoMetricSpace X] [CAT0 X] [CompleteSpace X]
    (f : Concave X) {t : ℝ} (ht : 0 < t) (x y : X)
    (e : f.M t (interp x y (1/2)) ≤ (f.M t x + f.M t y)/2) :
    dist x (f.prox t x) = dist y (f.prox t y) := by
  let u := interp x y (1/2)
  let p := f.prox t x
  let q := f.prox t y
  let v := interp p q (1/2)
  have hp : p ∈ f.dom := f.prox_mem ht _
  have hq : q ∈ f.dom := f.prox_mem ht _
  have h₀ : (0:ℝ) ≤ 1/2 := by norm_num
  have h₁ : (1:ℝ)/2 ≤ 1 := by norm_num
  have hv : v ∈ f.dom := f.concave.1 hp hq h₀ h₁
  have c := f.concave.2 hp hq h₀ h₁
  have d : halfDist u v ≤ ((1-1/2) * dist x p + 1/2 * dist y q)^2 / 2 := by

    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact pow_le_pow_left₀ dist_nonneg (dist_interp_interp_le x y p q h₀ h₁) _
  have eq₁ := half_prox_eq f ht x
  have eq₂ := half_prox_eq f ht y
  rw [halfDist] at eq₁ eq₂
  have sq : (dist x p - dist y q)^2 ≤ 0 := by
    linear_combination 8 * (t * c + half_test f ht u hv + t * e + d + (eq₁ + eq₂)/2)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm sq (sq_nonneg _)))

variable {I : Type*}

/-- Family of stations along a passive parameter. -/
structure Passive (line : I → I → ℝ → I) (p : I → Station D) : Prop where
  peer (i j) : (p i).peer (p j)
  h (i j) : (p i).h = (p j).h
  v (i j) : (p i).v = (p j).v
  s (i j) : (p i).S = (p j).S
  seg (i j) {t : ℝ} : 0 ≤ t → t ≤ 1 →
    (p (line i j t)).x = interp (p i).x (p j).x t

namespace Passive

open Analysis.Langlands

variable {line : I → I → ℝ → I} {p q : I → Station D} (hp : Passive line p)

include hp

lemma M (i j) : (p i).M = (p j).M := by
  rw [Station.M_eq, Station.M_eq, (hp.peer i j).1, (hp.peer i j).2,
    hp.h i j, hp.v i j, hp.s i j]

private lemma length (f : Concave D.X) {t : ℝ} (ht : 0 < t) (i j : I)
    (e : ∀ k, f.M t (p k).x = f.M t (p i).x) :
    dist (p i).x (f.prox t (p i).x) = dist (p j).x (f.prox t (p j).x) := by
  apply constant_length f ht
  rw [← hp.seg i j (by norm_num) (by norm_num), e (line i j (1/2)), e j]
  linarith

lemma length_p (i j) : dist (p i).x (p i).p = dist (p j).x (p j).p := by
  unfold Station.p
  rw [← (hp.peer i j).1]
  refine hp.length _ (p i).ha i j ?_
  intro k
  simpa only [Station.h, (hp.peer k i).1] using hp.h k i

lemma length_q (i j) : dist (p i).x (p i).q = dist (p j).x (p j).q := by
  unfold Station.q
  rw [← (hp.peer i j).2]
  refine hp.length _ (p i).hb i j ?_
  intro k
  simpa only [Station.v, (hp.peer k i).2] using hp.v k i

lemma length_z (i j) : dist (p i).x (p i).z = dist (p j).x (p j).z := by
  unfold Station.z
  rw [← (hp.peer i j).1, ← (hp.peer i j).2]
  refine hp.length _ one_pos i j ?_
  intro k
  simpa only [Station.M, (hp.peer k i).1, (hp.peer k i).2] using hp.M k i

omit hp in
private lemma peer_ext {j k : Station D} (h : j.peer k) (e : j.x = k.x) : j = k := by
  cases j; cases k
  simp only [Station.peer] at h
  obtain ⟨rfl,rfl⟩ := h
  cases e
  rfl

lemma speed (hw : HS.Trace D.d w 0) (i j : I) :
    dist (w (p i).z) (w (p j).z) ≤
      dist (p i).x (p j).x * Real.sqrt (2 * (p i).S) := by
  let P t := p (line i j t)
  have e t h h' : (P t).x = interp (p i).x (p j).x t := hp.seg i j h h'
  have e₁ : P 0 = p i := peer_ext (hp.peer ..) (by rw [e _ le_rfl zero_le_one]; simp)
  have e₂ : P 1 = p j := peer_ext (hp.peer ..) (by rw [e _ zero_le_one le_rfl]; simp)
  have lip : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
      dist (P x).x (P y).x ≤ |x-y| * dist (p i).x (p j).x := by
    intro x hx y hy
    rw [e _ hx.1 hx.2, e _ hy.1 hy.2,
      dist_interp_interp _ _ hx.1 hx.2 hy.1 hy.2]
  have := Station.length_const hw P (fun _ _ => hp.peer ..) dist_nonneg lip
    (C := (p i).S) (fun _ _ => (hp.s ..).le)
  rwa [e₁, e₂, dist_comm] at this

lemma rate_midpoint (h : L.Responds w) {f} (hf : R.Tile f) (i j : I) :
    R.rate w f (p (line i j (1/2))) =
      (R.rate w f (p i) + R.rate w f (p j))/2 := by
  obtain ⟨K,F⟩ := hf.flex
  let k := line i j (1/2)
  have sp : Spans (p i) (p j) (p k) (1/2) :=
    ⟨by norm_num, by norm_num, (hp.seg i j (by norm_num) (by norm_num)).symm⟩
  have := sp.affine F h (hp.peer ..) (hp.peer ..) (by rw [hp.M i k, hp.M j k]; ring)
  unfold chord at this
  change R.rate w f (p k) = _
  unfold Spectrum.rate
  rw [hp.h i k, hp.h j k, hp.v i k, hp.v j k]
  linear_combination -this

lemma uniform (hw : HS.Trace D.d w 0) (hq : Passive line q)
    (i : I) (e : ∀ j, dist (p j).x (q j).x = dist (p i).x (q i).x) :
    ∃ C, ∀ j, dist (w (p j).z) (w (q j).z) ≤ C := by
  let K := (p i).M - ((p i).a * (q i).h + (p i).b * (q i).v) +
    (dist (p i).x (q i).x + dist (q i).x (q i).z)^2 / 2
  let t := Real.sqrt ((p i).a * (p i).b)
  use (2*K + (p i).a*(p i).b*(p i).S) / t

  intro j
  have hm : (p j).miss (q j).z ≤ K := by
    unfold Station.miss K
    rw [hp.M j i]
    refine add_le_add (sub_le_sub le_rfl ?_) ?_
    · rw [hq.h i j, hq.v i j, (hp.peer i j).1, (hp.peer i j).2]
      exact (p j).val_le _
    · rw [← e j, hq.length_z i j]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ dist_nonneg (dist_triangle ..) _)
        (by norm_num)
  have ht : 0 < t := Real.sqrt_pos.mpr (p i).ab_pos
  rw [dist_comm, le_div_iff₀' ht]
  apply ((p j).stable hw (q j).z_mem ht (by
    rw [(hp.peer j i).1, (hp.peer j i).2, Real.sq_sqrt (p i).ab_pos.le])).trans
  rw [(hp.peer j i).1, (hp.peer j i).2, hp.s j i]
  linarith

omit hp in
private lemma flat (extend : ∀ x y : I, ∃ z, line x z (1/2) = y)
    (F : I → ℝ) (aff : ∀ x y, F (line x y (1/2)) = (F x + F y)/2)
    (B : ℝ) (bd : ∀ x, F x ≤ B) (i j) : F i = F j := by
  have bb : BddAbove (Set.range F) := ⟨B, by rintro _ ⟨x, rfl⟩; exact bd x⟩
  have eq (x) : F x = ⨆ y, F y := by
    refine le_antisymm (le_ciSup bb x) ?_
    have : (⨆ y, F y) ≤ (F x + (⨆ y, F y))/2 := by
      let : Nonempty I := ⟨x⟩
      apply ciSup_le
      intro y
      obtain ⟨z, rfl⟩ := extend x y
      rw [aff]
      linarith [le_ciSup bb z]
    linarith
  rw [eq i, eq j]

theorem cross (h : L.Responds w) {f} (hf : R.Tile f) (hq : Passive line q)
    (extend : ∀ x y : I, ∃ z, line x z (1/2) = y)
    (e : ∀ j i, dist (p j).x (q j).x = dist (p i).x (q i).x)
    (i j : I) :
    R.rate w f (p i) - R.rate w f (q i) = R.rate w f (p j) - R.rate w f (q j) := by
  obtain ⟨C, bd⟩ := hp.uniform h.1 hq i (fun j => e j i)

  refine flat extend (fun x => R.rate w f (p x) - R.rate w f (q x)) ?_
    (Age.V f * ((p i).h - (q i).h) + Age.H f * ((p i).v - (q i).v) + ‖R.M.vec f‖ * C) ?_ i j
  · intro x y
    rw [hp.rate_midpoint h hf, hq.rate_midpoint h hf]
    ring
  · intro x
    have b := real_inner_le_norm (R.M.vec f) (w (q x).z - w (p x).z)
    rw [inner_sub_right, ← dist_eq_norm, dist_comm] at b
    unfold Spectrum.rate
    rw [hp.h i x, hp.v i x, hq.h i x, hq.v i x]
    linear_combination b + ‖R.M.vec f‖ * bd x

lemma rate_le (hw : HS.Trace D.d w 0) (f : Age R.G) (i j : I) :
    R.rate w f (p i) - R.rate w f (p j) ≤
      ‖R.M.vec f‖ * (dist (p i).x (p j).x * Real.sqrt (2 * (p i).S)) := by
  unfold Spectrum.rate
  have b := real_inner_le_norm (R.M.vec f) (w (p j).z - w (p i).z)
  rw [inner_sub_right, ← dist_eq_norm, dist_comm] at b
  rw [hp.h i j, hp.v i j]
  linear_combination b + ‖R.M.vec f‖ * hp.speed hw i j

end Passive
end OAI.NumberTheory.Langlands.BlochKato.SR
