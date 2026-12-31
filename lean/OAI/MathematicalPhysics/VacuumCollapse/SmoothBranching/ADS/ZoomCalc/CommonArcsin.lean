module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.CommonArctan
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveChi
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Principal arcsine

On `K`, including widths of holomorphy on the interior. The latter
use the product of endpoint distances, so fit at either end.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false
public section
noncomputable section

open Ultra Set

variable [Zoom]

namespace K

/-- Principal arcsine, clamped outside the domain. -/
@[expose] def arcsin (x : K) : K :=
  of (Real.arcsin (rep x))

lemma strictMonoOn_sin : StrictMonoOn sin (Icc (-(pi/2)) (pi/2)) := by
  intro x hx y hy h
  change -(pi/2) ≤ x ∧ _ at hx
  change _ ∧ y ≤ pi/2 at hy
  let c := (y+x)/2
  let d := (y-x)/2
  have hc : |c| < pi/2 := abs_lt.mpr ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
  have hd : 0 < sin d :=
    sin_pos_of_pos_of_lt_pi (half_pos (sub_pos.mpr h)) (by dsimp [d]; linarith)
  rw [show x=c-d by dsimp [c,d]; ring, show y=c+d by dsimp [c,d]; ring,
    sin_sub, sin_add]
  have := mul_pos (cos_pos_of_abs_lt_pi_div_two hc) hd
  linarith

end K

private lemma moderate_arcsin (x : Hy ℝ) : Moderate (Real.arcsin x) :=
  (Moderate.const (Real.pi / 2)).of_bound (.of_abs_le
    (.of_forall ((abs_le.mpr (Real.arcsin_mem_Icc _)).trans (le_abs_self _))))

omit [Zoom] in
private lemma real_sin_arcsin (x : ℝ) :
    Real.sin (Real.arcsin x) = max (-1) (min 1 x) := by
  let u := projIcc (-1) 1 (neg_le_self zero_le_one) x
  rw [← Real.arcsin_projIcc]
  exact Real.sin_arcsin' u.property

private lemma desc_arcsin {x y : K} {r : Hy ℝ} (hx : Reads x r)
    (hy : Reads y (Real.arcsin r)) :
    y ∈ Icc (-(K.pi/2)) (K.pi/2) ∧ K.sin y = max (-1) (min 1 x) :=
  ⟨abs_le.mp <| hy.abs.le (.div .pi_const (.ofNat 2) two_ne_zero)
    (.of_forall (abs_le.mpr (Real.arcsin_mem_Icc _))),
  hy.sin.eq (.max (.neg .one) (.min .one hx)) (.of_forall (real_sin_arcsin _))⟩

lemma K.arcsin_spec (x : K) :
    arcsin x ∈ Icc (-(K.pi/2)) (K.pi/2) ∧ K.sin (arcsin x) = max (-1) (min 1 x) :=
  desc_arcsin (.rep x) (moderate_arcsin _).reads

lemma Reads.arcsin {x : K} {r : Hy ℝ} (hx : Reads x r) :
    Reads x.arcsin (Real.arcsin r) := by
  obtain ⟨y,hy⟩ := (moderate_arcsin r).exists_value
  obtain ⟨a,b⟩ := desc_arcsin hx hy
  have h := x.arcsin_spec
  rw [K.strictMonoOn_sin.injOn h.1 a (h.2.trans b.symm)]
  exact hy

lemma models_arcsin : Models K.arcsin Real.arcsin :=
  fun _ _ _ hx => hx.arcsin

lemma LiftsOn.arcsin {A R : Type} [Reps A R] {U : Set A} {f : A → K} (h : LiftsOn f U) :
    LiftsOn (fun x => (f x).arcsin) U :=
  ⟨fun x => Real.arcsin (h.model x), fun _ ha _ hx => (h.models ha hx).arcsin⟩

namespace K

@[simp] lemma arcsin_real (x : ℝ) : arcsin (real x) = real (Real.arcsin x) :=
  (Reads.real x).arcsin.uniq (.real _)

@[simp] lemma arcsin_zero : arcsin 0 = 0 := by simpa using arcsin_real 0

@[simp] lemma arcsin_neg (x : K) : arcsin (-x) = -arcsin x :=
  let h := Reads.rep x
  h.neg.arcsin.eq h.arcsin.neg (.of_forall (Real.arcsin_neg _))

lemma abs_arcsin_le (x : K) : |arcsin x| ≤ pi/2 := abs_le.mpr x.arcsin_spec.1

lemma sin_arcsin {x : K} (hx : |x| ≤ 1) : sin (arcsin x) = x := by
  obtain ⟨a,b⟩ := abs_le.mp hx
  rw [x.arcsin_spec.2, min_eq_right b, max_eq_right a]

lemma arcsin_sin {x : K} (hx : |x| ≤ pi/2) : arcsin (sin x) = x :=
  strictMonoOn_sin.injOn (arcsin_spec _).1 (abs_le.mp hx) (sin_arcsin (abs_sin_le_one _))

lemma cos_arcsin (x : K) : cos (arcsin x) = sqrt (1-x^2) :=
  let h := Reads.rep x
  h.arcsin.cos.eq (.sqrt (.sub .one (h.pow _))) (.of_forall (Real.cos_arcsin _))

end K

private lemma arcsin_disc {x y : K} {p : ℝ} (hx : |x| < 1)
    (h : Low p (1-x^2)) (hy : y ∈ disc p x) :
    |y| < 1 ∧ Low p (1-y^2) ∧ High p ((1-y^2) - (1-x^2)) := by
  have dx := mem_disc.mp hy
  have xp : Price 0 x := Price.one.of_abs_le (by simpa using hx.le)
  have hp : 0 ≤ p := (Price.one.sub (by zprice [xp])).le h
  have hg : High p ((1-y^2) - (1-x^2)) := by
    rw [show (1-y^2) - (1-x^2) = (y-x)*(-(x+y)) by ring]
    zprice [xp, dx, hp]
  refine ⟨?_, by zprice [h, hg], hg⟩
  have xpos : 0 < 1-x^2 := sub_pos.mpr (by simpa using sq_lt_sq' (abs_lt.mp hx).1 (abs_lt.mp hx).2)
  have ypos : 0 < 1-y^2 := by
    by_contra! hn
    have hd : |1-x^2| ≤ |(1-y^2) - (1-x^2)| := by
      rw [abs_of_pos xpos, abs_of_neg (sub_neg.mpr (lt_of_le_of_lt hn xpos))]
      linarith
    exact lt_irrefl _ ((hg.of_abs_le hd).lt h)
  have t : y^2 < 1^2 := by simpa using sub_pos.mp ypos
  simpa using sq_lt_sq.mp t

variable [ArcTheory] [ElemTheory]

lemma hol_arcsin {p : ℝ} {x : K} (hx : |x| < 1) (h : Low p (1-x^2)) :
    Hol K.arcsin (disc p x) := by
  intro g hg hw
  have i := arcsin_disc hx h (hw zero_mem_delta)
  apply arc_of_sin_cos
  · exact hg.congr (fun _ ht => (K.sin_arcsin (arcsin_disc hx h (hw ht)).1.le).symm)
  · simp only [K.cos_arcsin]
    exact ((Arc.const _).sub (hg.pow _)).sqrt i.2.1 (fun _ ht =>
      (((arcsin_disc hx h (hw ht)).2.2).sub_trans i.2.2.sub_symm).price)
  · intro t _
    exact (abs_sub ..).trans ((add_le_add (K.abs_arcsin_le _)
      (K.abs_arcsin_le _)).trans (add_halves _).le)

lemma holAt_arcsin {x : K} (hx : |x| < 1) : HolAt K.arcsin x := by
  have h : 0 < 1-x^2 := sub_pos.mpr (by simpa using sq_lt_sq.mpr (lt_of_lt_of_eq hx (abs_one).symm))
  obtain ⟨p,h⟩ := exists_exact h.ne'
  exact ⟨_, hol_arcsin hx h.low⟩

lemma difZ_arcsin {x : K} (hx : |x| < 1) (v : K) :
    difZ K.arcsin x v = v / K.sqrt (1-x^2) := by
  have h : 0 < 1-x^2 := sub_pos.mpr (by simpa using sq_lt_sq.mpr (lt_of_lt_of_eq hx (abs_one).symm))
  obtain ⟨p,hp⟩ := exists_exact h.ne'
  have hi : HasDifZ (fun x => x) x v v := .id
  have e := ((holAt_arcsin hx).hasDifZ v).sin.uniq (hi.congr
    (Filter.eventually_of_mem (disc_mem_nhdsZ p)
      (fun _ hz => (K.sin_arcsin (arcsin_disc hx hp.low hz).1.le).symm)))
  rw [K.cos_arcsin] at e
  exact (eq_div_iff (K.sqrt_pos.mpr h).ne').mpr ((mul_comm ..).trans e)

lemma HasDifZ.arcsin {X : Type} [Add X] [SMul K X] {g : X → K} {x v : X} {a : K}
    (h : HasDifZ g x v a) (hx : |g x| < 1) :
    HasDifZ (fun t => K.arcsin (g t)) x v (a / K.sqrt (1-(g x)^2)) := by
  rw [← difZ_arcsin hx]
  exact (holAt_arcsin hx).hasDifZ_comp h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
