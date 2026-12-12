import OAI.Geometry.ExoticSphere.PageCuts.NormalizedBelts

/-!
Strip coordinates give a smooth parametrization of a slit rectangle.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace PageCuts
open Manifold.Gluing Set Function Filter
open Skein.FramedFamily
open scoped _root_.Topology

open scoped ContDiff

namespace SlitCoordinates

abbrev strip : Set (ℝ × ℝ) := extendedInterval ×ˢ Band

def slit : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Ioo 0 2 ∧ z.2 ∈ Band ∧ (1 < z.1 ∨ z.2 ≠ 0)}

lemma open_slit : IsOpen slit :=
  (isOpen_Ioo.preimage continuous_fst).inter
    ((isOpen_Ioo.preimage continuous_snd).inter
      ((isOpen_lt continuous_const continuous_fst).union
        (isOpen_ne_fun continuous_snd continuous_const)))

private abbrev parabolicRegion :=
  {z : ℝ × ℝ | z.1 ∈ Ioo ((z.2/2)^2) 1}

abbrev rad (r : ℝ) := (r+1)/2

lemma rad_bound {r} (h : r ∈ Band) : rad r ∈ Ioo 0 1 := by
  constructor <;> unfold rad <;> linarith [h.1, h.2]

private abbrev P := R.prod R

private abbrev orientation :=
  Manifold.Orientation.rightFirst Manifold.Orientation.realOrientation
    Manifold.Orientation.realOrientation

private lemma smooth_global {f : ℝ × ℝ → ℝ}
    (h : ContDiff ℝ ∞ f) (z) : SmoothAt P R f z :=
  (smoothAt_fst.prodVec smoothAt_snd).post _ h _

private def parabolicMap : ℝ × ℝ → ℝ × ℝ :=
  fun z => ((rad z.2)^2, rad z.2 * z.1)

private lemma parabolicMap_bij : BijOn parabolicMap strip parabolicRegion := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨t, r⟩ ⟨ht, hr⟩
    obtain ⟨p, q⟩ := rad_bound hr
    change (rad r)^2 ∈ Ioo ((rad r * t / 2)^2) _
    constructor
    · rw [sq_lt_sq, abs_of_pos p, abs_lt]
      constructor <;> nlinarith [ht.1, ht.2]
    · nlinarith
  · rintro ⟨t, r⟩ ⟨-, hr⟩ ⟨s, u⟩ ⟨-, hu⟩ e
    obtain ⟨g, h⟩ := Prod.mk.inj e
    have f := (sq_eq_sq₀ (rad_bound hr).1.le (rad_bound hu).1.le).mp g
    have : r = u := by unfold rad at f; linarith
    subst u
    exact Prod.ext (mul_left_cancel₀ (rad_bound hr).1.ne' h) rfl

  · rintro ⟨a, p⟩ ⟨h, k⟩
    change (p/2)^2 < a at h
    change a < 1 at k
    have pos := (sq_nonneg _).trans_lt h
    let r := Real.sqrt a
    have s : 0 < r := Real.sqrt_pos.mpr pos
    have q : r^2 = a := Real.sq_sqrt pos.le
    rw [← q, sq_lt_sq, abs_of_pos s, abs_lt] at h
    refine ⟨(p/r, 2*r-1), ⟨⟨(lt_div_iff₀ s).mpr (by linarith),
      (div_lt_iff₀ s).mpr (by linarith)⟩,⟨by linarith,by nlinarith⟩⟩, ?_⟩
    unfold parabolicMap; dsimp only
    rw [show rad (2*r-1) = r by unfold rad; ring, q, mul_div_cancel₀ _ s.ne']

private lemma parabolicMap_here {z} (h : z ∈ strip) : LocalDiffeoAt P P parabolicMap z := by
  obtain ⟨t, r⟩ := z
  have p := (rad_bound h.2).1
  have u :
      Manifold.Orientation.PreservesOrientationAt Manifold.Orientation.realOrientation
        Manifold.Orientation.realOrientation (fun x => (rad x)^2) r := by
    apply Manifold.Orientation.positiveAt_real (Eventually.of_forall (fun _ => by unfold rad; fun_prop))
    erw [((((hasDerivAt_id' r).add_const 1).div_const 2).pow 2).deriv]
    change 0 < (r+1)/2 at p
    positivity
  have v :
      Manifold.Orientation.PreservesOrientationAt Manifold.Orientation.realOrientation
        Manifold.Orientation.realOrientation (fun x => rad r * x) t :=
    Manifold.Orientation.positiveAt_real (Eventually.of_forall (fun _ => by fun_prop))
      (by simpa using p)

  have m :
      Manifold.Orientation.PreservesOrientationAt orientation orientation
        (fun z => ((rad z.1)^2, rad z.1 * z.2)) (r, t) :=
    Manifold.Orientation.positiveAt_skew_right (smooth_global (by unfold rad; fun_prop) _) u v
  have swap : LocalDiffeoAt P P Prod.swap (t, r) :=
    (Manifold.Orientation.positive_swap Manifold.Orientation.realOrientation
        Manifold.Orientation.realOrientation).regular _
  exact LocalDiffeoAt.comp (A := P) (B := P) (C := P) (f := Prod.swap) (x := (t, r)) m.regular swap

open Classical in
private def low (p : ℝ) := if p = 0 then (1 : ℝ) else 0

private abbrev span (p) := Ioo (low p) (2-|p|)

private abbrev taperedRegion := {z : ℝ × ℝ | z.1 ∈ span z.2}

private lemma depth {p d} (h : d ∈ span p) : d ∈ Ioo 0 2 ∧ |p| < 2 :=
  have l : 0 ≤ low p := by unfold low; split <;> norm_num
  ⟨⟨l.trans_lt h.1, by linarith [h.2, abs_nonneg p]⟩,
    by linarith [h.1,h.2]⟩

private lemma y_ok {p d} (h : d ∈ span p) :
    (d, p/(2-d)) ∈ slit := by
  have s := sub_pos.mpr (depth h).1.2
  refine ⟨(depth h).1, abs_lt.mp ?_, ?_⟩
  · rw [abs_div, abs_of_pos s, div_lt_one s]
    linarith [h.2]
  · by_cases q : p = 0
    · left
      simpa only [low, ite_eq_left q] using h.1
    · exact .inr (div_ne_zero q s.ne')

private def rescaleHeight : ℝ × ℝ → ℝ × ℝ :=
  fun z => (z.1, (2-z.1)*z.2)

private lemma rescaleHeight_bij : BijOn rescaleHeight slit taperedRegion := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨d, y⟩ ⟨hd, hy, h⟩
    have s : 0 < 2-d := sub_pos.mpr hd.2
    change d ∈ Ioo (low ((2-d)*y)) _
    constructor
    · unfold low
      split
      · rename_i e
        exact h.resolve_right (not_not.mpr ((mul_eq_zero.mp e).resolve_left s.ne'))
      · exact hd.1
    · change d < 2 - |(2-d)*y|
      rw [abs_mul, abs_of_pos s]
      linarith [mul_lt_of_lt_one_right s (abs_lt.mpr hy)]
  · rintro ⟨d, y⟩ h ⟨d', y'⟩ _ e
    obtain ⟨e, g⟩ := Prod.mk.inj e
    dsimp only at e
    subst d'
    exact Prod.ext rfl (mul_left_cancel₀ (sub_pos.mpr h.1.2).ne' g)
  · rintro ⟨d, p⟩ h
    exact ⟨_, y_ok h, Prod.ext rfl (mul_div_cancel₀ p
      (sub_pos.mpr (depth h).1.2).ne')⟩

private lemma rescaleHeight_pos {z} (h : z ∈ slit) :
    Manifold.Orientation.PreservesOrientationAt orientation orientation rescaleHeight z :=
  Manifold.Orientation.positiveAt_skew_right (smooth_global (by fun_prop) _)
    ((Manifold.Orientation.PreservesOrientation.identity _).pointwise _)
    (Manifold.Orientation.positiveAt_real (Eventually.of_forall (fun _ => by fun_prop))
      (by
        erw [((hasDerivAt_id' z.2).const_mul (2-z.1)).deriv, mul_one]
        exact sub_pos.mpr h.1.2))

def β (d : ℝ) := (d-1) * Real.smoothTransition (d-1)

lemma β_smooth : ContDiff ℝ ∞ β := by unfold β; fun_prop

lemma β_start {d} (h : d ≤ 1) : β d = 0 := by
  rw [β, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

lemma β_under {d} (h : d < 2) : β d < 1 := by
  by_cases l : d ≤ 1
  · rw [β_start l]; norm_num
  · exact (mul_le_of_le_one_right (by linarith : 0 ≤ d-1)
      (Real.smoothTransition.le_one _)).trans_lt (by linarith)

lemma β_mono : Monotone β := by
  intro d e h
  by_cases l : e ≤ 1
  · rw [β_start l, β_start (h.trans l)]
  · exact mul_le_mul (sub_le_sub_right h _)
      (Real.smoothTransition.monotone (sub_le_sub_right h _))
      (Real.smoothTransition.nonneg _) (by linarith)

lemma β_deriv {d} (h : 1 < d) : 0 < deriv β d := by
  have s := (hasDerivAt_id' d).sub_const 1
  have t := (Real.smoothTransition.contDiff (n:=⊤)).differentiable (by simp)
  have f := s.mul ((t _).hasDerivAt.comp d s)
  erw [f.deriv]
  simp only [Function.comp_apply, mul_one, one_mul]
  exact add_pos_of_pos_of_nonneg (Real.smoothTransition.pos_of_pos (by linarith))
    (mul_nonneg (by linarith) Real.smoothTransition.monotone.deriv_nonneg)

private def slitAbscissa (p d : ℝ) :=
  1 - (1 - (p/(2-d))^2)*(1 - β d)

private lemma slitAbscissa_smooth {z : ℝ × ℝ} (h : z.1 < 2) :
    SmoothAt P R (fun w => slitAbscissa w.2 w.1) z := by
  let f (w : ℝ × ℝ) := slitAbscissa w.2 w.1
  have u : SmoothAt (OpenManifold.self (ℝ × ℝ) (by simp : Module.finrank ℝ (ℝ × ℝ) = 2)) R f z := by
    apply (smoothAt_self_iff ..).mpr
    filter_upwards [continuous_fst.continuousAt.eventually (eventually_lt_nhds h)]
      with x hx
    have := β_smooth
    unfold f slitAbscissa
    fun_prop (disch := exact (sub_pos.mpr hx).ne')
  exact u.comp (smoothAt_fst.prodVec smoothAt_snd)

private lemma slitAbscissa_deriv {p d} (h : d ∈ span p) :
    0 < deriv (slitAbscissa p) d := by
  let y := p/(2-d)
  have s := sub_pos.mpr (depth h).1.2
  have rail : HasDerivAt (fun t => (p/(2-t))^2) (2*y^2/(2-d)) d := by
    have k := ((hasDerivAt_const d p).div
      ((hasDerivAt_id' d).const_sub 2) s.ne').pow 2
    convert k using 1; first | rfl | (dsimp [y]; simp only [div_eq_mul_inv, ← inv_pow]; ring)
  have cost : HasDerivAt (slitAbscissa p)
      (2*y^2/(2-d)*(1-β d)+(1-y^2)*deriv β d) d := by
    have k := ((rail.const_sub 1).mul
      (((β_smooth.differentiable (by simp) d).hasDerivAt).const_sub 1)).const_sub 1
    convert k using 1 <;> first | rfl | (dsimp [y]; ring)
  rw [cost.deriv]
  obtain ⟨_, hy, h'⟩ := y_ok h
  have tiny : 0 < 1-y^2 := by
    have m : -1 < y ∧ y < 1 := hy
    nlinarith
  have q := sub_pos.mpr (β_under (depth h).1.2)
  rcases h' with h'|h'
  · exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos tiny (β_deriv h'))
  · change y ≠ 0 at h'
    exact add_pos_of_pos_of_nonneg (by positivity)
      (mul_nonneg tiny.le β_mono.deriv_nonneg)

private lemma slitAbscissa_cont (p) :
    ContinuousOn (slitAbscissa p) (Icc (low p) (2-|p|)) := by
  by_cases h : p = 0
  · subst p
    simp [show slitAbscissa 0 = β from funext fun _ => by simp [slitAbscissa]]
    exact β_smooth.continuous.continuousOn
  intro d hd
  exact ((slitAbscissa_smooth (z := (d, p)) (show d <
          2 by linarith [hd.2, abs_pos.mpr h])).continuous.comp (f := fun u => (u, p))
    (continuousAt_id.prodMk_nhds continuousAt_const)).continuousWithinAt

private lemma arcChart_bij {p : ℝ} (h : |p| < 2) :
    BijOn (slitAbscissa p) (span p) (Ioo ((p/2)^2) 1) := by
  have h₀ : low p < 2 - |p| := by unfold low; split; subst p; norm_num; linarith
  have f := strictMonoOn_of_deriv_pos (convex_Icc ..) (slitAbscissa_cont p)
    (by rw [interior_Icc]; exact fun _ => slitAbscissa_deriv)
  have bot : slitAbscissa p (low p) = (p/2)^2 := by
    by_cases q : p = 0
    · subst p; simp [slitAbscissa, low, β_start (le_refl 1)]
    · rw [slitAbscissa, low, ite_eq_right q, β_start (by norm_num)]
      ring
  have top : slitAbscissa p (2-|p|) = 1 := by
    by_cases q : p = 0
    · subst p
      norm_num [slitAbscissa, β]
    · rw [slitAbscissa, sub_sub_cancel, div_pow, sq_abs,
        div_self (pow_ne_zero _ q)]
      ring

  rw [← top, ← bot]
  exact ⟨fun _ m => ⟨f ⟨le_rfl, h₀.le⟩ (Ioo_subset_Icc_self m) m.1,
    f (Ioo_subset_Icc_self m) ⟨h₀.le, le_rfl⟩ m.2⟩,
    f.injOn.mono Ioo_subset_Icc_self, intermediate_value_Ioo h₀.le (slitAbscissa_cont p)⟩

private def slitMap : ℝ × ℝ → ℝ × ℝ :=
  fun z => (slitAbscissa z.2 z.1, z.2)

private lemma arcChart_on : BijOn slitMap taperedRegion parabolicRegion := by
  refine ⟨fun _ h => (arcChart_bij (depth h).2).mapsTo h, ?_, ?_⟩
  · rintro ⟨d, p⟩ h ⟨e, q⟩ k eqv
    obtain ⟨u, v⟩ := Prod.mk.inj eqv
    dsimp only at v; subst q
    exact Prod.ext ((arcChart_bij (depth h).2).injOn h k u) rfl
  · rintro ⟨a, p⟩ h
    have lt : |p| < 2 := by
      have : (p/2)^2 < 1 := h.1.trans h.2
      rw [abs_lt]; constructor <;> nlinarith
    obtain ⟨d, r, e⟩ := (arcChart_bij lt).surjOn h
    exact ⟨(d, p), r, Prod.ext e rfl⟩

private lemma arcChart_pos {z} (h : z ∈ taperedRegion) :
    Manifold.Orientation.PreservesOrientationAt orientation orientation slitMap z :=
  have s := slitAbscissa_smooth (z := z) (depth h).1.2
  have t : SmoothAt R R (slitAbscissa z.2) z.1 :=
    s.comp (smoothAt_id.pair (smoothAt_const _))
  Manifold.Orientation.positiveAt_skew_left s (Manifold.Orientation.positiveAt_real
      ((smoothAt_self_iff ..).mp t) (slitAbscissa_deriv h))
    ((Manifold.Orientation.PreservesOrientation.identity _).pointwise _)

private abbrev rescaledSlitMap := slitMap ∘ rescaleHeight

private lemma rescaledSlitMap_bij : BijOn rescaledSlitMap slit parabolicRegion :=
  arcChart_on.comp rescaleHeight_bij

private lemma rescaledSlitMap_here {z} (h : z ∈ slit) : LocalDiffeoAt P P rescaledSlitMap z :=
  ((rescaleHeight_pos h).comp (arcChart_pos (rescaleHeight_bij.mapsTo h))).regular

def turn := invFunOn rescaledSlitMap slit ∘ parabolicMap

lemma bij : BijOn turn strip slit :=
  (rescaledSlitMap_bij.symm rescaledSlitMap_bij.invOn_invFunOn.symm).comp parabolicMap_bij

lemma localDiffeomorph {z} (h : z ∈ strip) : LocalDiffeoAt (R.prod R) (R.prod R) turn z := by
  have : Nonempty P.X := ⟨(0, 0)⟩
  suffices LocalDiffeoAt P P (invFunOn rescaledSlitMap slit) (parabolicMap z) from this.comp
      (parabolicMap_here h)
  obtain ⟨x, m, e⟩ := rescaledSlitMap_bij.surjOn (parabolicMap_bij.mapsTo h)
  rw [← e]
  exact (rescaledSlitMap_here m).of_left
    ((open_slit.eventually_mem m).mono fun _ w => rescaledSlitMap_bij.invOn_invFunOn.1 w)

/-- Collar ends. -/
lemma cuff {r d} (u : d ∈ Ioc 0 1) (v : r ∈ Band) (b) :
    turn (orientHeight b (2-d), r) = (d, orientHeight b (rad r)) := by
  obtain ⟨p, q⟩ := rad_bound v
  have abs : |orientHeight b (rad r)| = rad r := by rw [orientHeight_abs,abs_of_pos p]
  have m : (d, orientHeight b (rad r)) ∈ slit :=
    ⟨⟨u.1, u.2.trans_lt (by norm_num)⟩, abs_lt.mp (abs.trans_lt q),
      .inr (abs_pos.mp (p.trans_eq abs.symm))⟩
  have e :
      parabolicMap (orientHeight b (2-d), r) = rescaledSlitMap (d, orientHeight b (rad r)) := by
    have s : 2-d ≠ 0 := (sub_pos.mpr m.1.2).ne'
    unfold rescaledSlitMap parabolicMap
    rw [comp_apply]
    unfold slitMap rescaleHeight slitAbscissa
    dsimp only
    rw [mul_div_cancel_left₀ _ s, β_start u.2]
    cases b <;> simp [orientHeight] <;> ring
  unfold turn
  rw [comp_apply, e]
  exact rescaledSlitMap_bij.invOn_invFunOn.1 m

end SlitCoordinates

end PageCuts

end

end OAI.Geometry.ExoticSphere
