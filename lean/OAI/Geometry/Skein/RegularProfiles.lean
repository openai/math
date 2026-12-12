import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
Regular scalar profiles on rectangles encode framed diagrams by their zero sets. Deformations
control the sign on rays away from the zeros.
-/

/-! Basic plane scalar motion language. -/

namespace OAI.Geometry.Skein.PrismEvaluation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter Function
open scoped ContDiff _root_.Topology

abbrev Plane := ℝ × ℝ

abbrev active := Set.Ioo (-1 : ℝ) 1

abbrev closed := Set.Icc (-1 : ℝ) 1

structure RegularProfile (f : Plane → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  range (p) : f p ∈ closed
  reg (p) : f p ∈ active → fderiv ℝ f p ≠ 0

/-- A support-controlled motion. -/
def ProfileDeformation (s : Set Plane) (f g : Plane → ℝ) : Prop :=
  ∃ h : ℝ → Plane → ℝ,
    ContDiff ℝ ∞ (uncurry h) ∧
    (∀ t, RegularProfile (h t)) ∧
    (∀ t, EqOn (h t) f sᶜ) ∧
    h 0 = f ∧ h 1 = g

variable {s : Set Plane} {f g i : Plane → ℝ}

lemma ProfileDeformation.eqOn (m : ProfileDeformation s f g) : EqOn g f sᶜ :=
  let ⟨_, _, _, r, _, e⟩ := m; e ▸ r 1

lemma ProfileDeformation.mono {s' : Set Plane} (m : ProfileDeformation s f g) (sub : s ⊆ s') :
    ProfileDeformation s' f g :=
  let ⟨h, d, v, a, l, r⟩ := m
  ⟨h, d, v, fun t => (a t).mono (compl_subset_compl.mpr sub), l, r⟩

lemma ProfileDeformation.symm (m : ProfileDeformation s f g) : ProfileDeformation s g f := by
  have endp := m.eqOn
  obtain ⟨h, d, v, a, l, r⟩ := m
  exact ⟨fun t => h (1 - t), d.comp (f := fun p : ℝ × Plane => (1-p.1, p.2)) (by fun_prop),
    fun _ => v _, fun _ => (a _).trans endp.symm, by simpa, by simpa⟩

lemma ProfileDeformation.trans (m : ProfileDeformation s f g) (n : ProfileDeformation s g i) :
    ProfileDeformation s f i := by
  obtain ⟨h, d, v, a, l, r⟩ := m
  obtain ⟨k, e, w, b, y, z⟩ := n
  let u t := Real.smoothTransition (2*t)
  let x t := Real.smoothTransition (2*t-1)
  let p t q := h (u t) q - g q + k (x t) q
  have vg : RegularProfile g := r ▸ v 1
  refine ⟨p, ((d.comp (f := fun p : ℝ × Plane => (u p.1, p.2)) ?_).sub
        (vg.smooth.comp contDiff_snd)).add
    (e.comp (f := fun p : ℝ × Plane => (x p.1, p.2)) ?_), ?_, ?_, ?_, ?_⟩
  · dsimp [u]; fun_prop
  · dsimp [x]; fun_prop
  · intro t
    rcases le_total (2*t) 1 with hi|hi
    · have aux : x t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      simpa [p, aux, y] using v (u t)

    · have aux : u t = 1 := Real.smoothTransition.one_of_one_le hi
      simpa [p, aux, r] using w (x t)
  · intro t q hq
    unfold p
    rw [a (u t) hq, b (x t) hq, sub_add_cancel]
  · have aux : x 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    ext; simp [p, aux, y, u, l]
  · have aux : u 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    ext; norm_num [p, aux, r, x, z]

/-- Motion supported in a compact subset of s. -/
def CompactDeformation (s : Set Plane) (f g : Plane → ℝ) : Prop :=
  ∃ c, IsCompact c ∧ c ⊆ s ∧ ProfileDeformation c f g

lemma CompactDeformation.symm (m : CompactDeformation s f g) : CompactDeformation s g f :=
  let ⟨_, c, d, q⟩ := m; ⟨_, c, d, q.symm⟩

lemma CompactDeformation.trans (m : CompactDeformation s f g) (n : CompactDeformation s g i) :
    CompactDeformation s f i :=
  let ⟨_, c, d, q⟩ := m
  let ⟨_, b, a, h⟩ := n
  ⟨_, c.union b, union_subset d a, (q.mono subset_union_left).trans (h.mono subset_union_right)⟩

lemma RegularProfile.neg (hf : RegularProfile f) : RegularProfile (-f) := by
  refine ⟨hf.smooth.neg, fun p => ?_, fun p h => ?_⟩
  · simpa [closed] using And.intro (neg_le_neg (hf.range p).2) (neg_le_neg (hf.range p).1)
  rw [fderiv_neg]
  apply neg_ne_zero.mpr
  apply hf.reg
  exact ⟨by simpa using neg_lt_neg h.2, by simpa using neg_lt_neg h.1⟩

/-- The affine tail profile has strictly positive derivative on its active interval. -/
lemma step_d {x : ℝ} (h : x ∈ Ioo 0 1) : 0 < deriv Real.smoothTransition x := by
  have d (y : ℝ) :
      HasDerivAt expNegInvGlue (y⁻¹^2 * expNegInvGlue y) y := by

    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 y
  let g := expNegInvGlue
  have h₁ : 0 < g x := expNegInvGlue.pos_of_pos h.1
  have h₂ : 0 < g (1-x) := expNegInvGlue.pos_of_pos (sub_pos.mpr h.2)
  have b := (d (1-x)).comp x (show HasDerivAt (fun x : ℝ => 1-x) (-1) x from
      (hasDerivAt_id' x).const_sub _)
  rw [show deriv Real.smoothTransition x = _ from
    ((d x).div ((d x).add b) (Real.smoothTransition.pos_denom x).ne').deriv]
  change 0 < (x⁻¹^2*g x*(g x + g (1-x)) - g x*
    (x⁻¹^2*g x + (1-x)⁻¹^2*g (1-x)* -1)) / (g x + g (1-x))^2
  apply div_pos _ (by positivity)
  have u : 0 < x⁻¹^2 := by have := h.1; positivity
  have v : 0 < (1-x)⁻¹^2 := by have := sub_pos.mpr h.2; positivity
  nlinarith [mul_pos (mul_pos u h₁) h₂, mul_pos (mul_pos v h₂) h₁]

/-- A bounded open rectangle. -/
structure Rectangle where
  left : ℝ
  right : ℝ
  bottom : ℝ
  top : ℝ
  left_lt_right : left < right
  bottom_lt_top : bottom < top

abbrev Rectangle.inner (w : Rectangle) := (Ioo w.left w.right) ×ˢ (Ioo w.bottom w.top)

abbrev Rectangle.box (w : Rectangle) := (Icc w.left w.right) ×ˢ (Icc w.bottom w.top)

def ZeroLocus (w : Rectangle) (f : Plane → ℝ) := w.box ∩ f ⁻¹' {0}

variable {w : Rectangle}

lemma Rectangle.compact (w : Rectangle) : IsCompact w.box := isCompact_Icc.prod isCompact_Icc

lemma RegularProfile.compact_zeroLocus (hf : RegularProfile f) : IsCompact (ZeroLocus w f) :=
  w.compact.inter_right (isClosed_singleton.preimage hf.smooth.continuous)

lemma zero_mem_active : (0 : ℝ) ∈ active := ⟨by norm_num, by norm_num⟩

lemma isPreconnected_of_fibers {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {p : X → Y} {s : Set X} (cs : IsCompact s) (pc : ContinuousOn p s)
    (h : IsPreconnected (p '' s))
    (fib : ∀ y ∈ p '' s, IsPreconnected (s ∩ p ⁻¹' {y})) :
    IsPreconnected s := by
  rw [isPreconnected_closed_iff]
  rintro a b ca cb cover ⟨x, hx⟩ ⟨z, hz⟩
  have inc : p '' s ⊆ (p '' (s ∩ a)) ∪ (p '' (s ∩ b)) := by
    rw [← image_union, ← inter_union_distrib_left]
    exact image_mono (subset_inter Subset.rfl cover)
  obtain ⟨y, hy, ⟨x, ⟨hx, xa⟩, ex⟩, z, ⟨hz, zb⟩, ez⟩ := isPreconnected_closed_iff.mp h _ _
    ((cs.inter_right ca).image_of_continuousOn (pc.mono inter_subset_left)).isClosed
    ((cs.inter_right cb).image_of_continuousOn (pc.mono inter_subset_left)).isClosed
    inc
    ⟨_, ⟨x, hx.1, rfl⟩, x, hx, rfl⟩
    ⟨_, ⟨z, hz.1, rfl⟩, z, hz, rfl⟩

  obtain ⟨m, ⟨hm, _⟩, u⟩ := isPreconnected_closed_iff.mp (fib y hy) a b ca cb
      (inter_subset_left.trans cover) ⟨x, ⟨hx, ex⟩, xa⟩ ⟨z, ⟨hz, ez⟩, zb⟩
  exact ⟨m, hm, u⟩

end

end OAI.Geometry.Skein.PrismEvaluation

namespace OAI.Geometry.Skein.PrismEvaluation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter Function
open scoped ContDiff _root_.Topology

/-! The scalar isotopy after matching zero stripes. -/

variable {f g : Plane → ℝ}

/-! ## Common signs -/
private lemma mono_ray (hf : RegularProfile f) {p v : Plane} (hp : f p = 0)
    (d : 0 < fderiv ℝ f p v) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ q in 𝓝 p,
       f (q + -δ • v) < 0 ∧ 0 < f (q + δ • v) ∧
       StrictMonoOn (fun t => f (q + t • v)) (Icc (-δ) δ) := by

  have C : Continuous (fun x : Plane × ℝ => fderiv ℝ f (x.1+x.2 • v) v) :=
    ((hf.smooth.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply continuous_const
  have pos : ∀ᶠ x : Plane × ℝ in 𝓝 (p, 0), 0 < fderiv ℝ f (x.1+x.2 • v) v :=
    C.continuousAt.eventually (eventually_gt_nhds (by simpa))
  obtain ⟨u, U, w, W, D⟩ := mem_nhds_prod_iff.mp pos
  obtain ⟨a, b, _, m, S⟩ := exists_Icc_mem_subset_of_mem_nhds W
  have m' : ∀ᶠ δ in 𝓝 (0 : ℝ), -δ ∈ Icc a b :=
    continuousAt_neg (by simpa using m)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds m,
    mem_nhdsWithin_of_mem_nhds m'] with δ hδ h h'
  change 0 < δ at hδ
  have mono q (hq : q ∈ u) :
      StrictMonoOn (fun t => f (q+t • v)) (Icc (-δ) δ) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc ..)
      (hf.smooth.continuous.comp (by fun_prop)).continuousOn ?_
    intro t ht
    have l : HasDerivAt (fun z : ℝ => q+z • v) v t := by
      simpa using (((hasDerivAt_id' t).smul_const v).const_add q)
    have d := (hf.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t l
    exact d.deriv.symm ▸ D (a := (q, t))
      ⟨hq, S (Icc_subset_Icc h'.1 h.2 (interior_subset ht))⟩

  have M := mono p (mem_of_mem_nhds U)
  have N : 0 ∈ Icc (-δ) δ := by constructor <;> linarith
  have lo : f (p + -δ • v) < 0 := by
    simpa [hp] using M (left_mem_Icc.mpr (by linarith)) N (by linarith)
  have hi : 0 < f (p + δ • v) := by
    simpa [hp] using M N (right_mem_Icc.mpr (by linarith)) hδ
  have ct (x : Plane) : ContinuousAt (fun q => f (q+x)) p :=
    hf.smooth.continuous.continuousAt.comp (by fun_prop)
  exact ((ct _).eventually (eventually_lt_nhds lo)).and
    (((ct _).eventually (eventually_gt_nhds hi)).and (eventually_mem_set.mpr U |>.mono mono))

private lemma positive_germ (hf : RegularProfile f) (hg : RegularProfile g)
    (z : ∀ p, f p = 0 ↔ g p = 0)
    {p v : Plane} (hp : f p = 0)
    (d : 0 < fderiv ℝ f p v) (e : 0 < fderiv ℝ g p v) :
    ∀ᶠ q in 𝓝 p, 0 ≤ f q * g q := by
  obtain ⟨δ,hδ,m,n⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and <|
    (mono_ray hf hp d).and (mono_ray hg ((z p).mp hp) e)).exists
  change 0 < δ at hδ
  filter_upwards [m, n] with q ⟨l, r, M⟩ ⟨_, _, N⟩
  obtain ⟨t, ht, a⟩ := intermediate_value_Icc (show -δ ≤ δ by linarith)
    (f := fun t => f (q+t • v)) (hf.smooth.continuous.comp (by fun_prop)).continuousOn
    (show 0 ∈ Icc _ _ from ⟨l.le, r.le⟩)
  have b := (z _).mp a
  have k : 0 ∈ Icc (-δ) δ := by constructor <;> linarith
  rcases le_total 0 t with h|h
  · exact mul_nonneg_of_nonpos_of_nonpos
      (by simpa [a] using M.monotoneOn k ht h)
      (by simpa [b] using N.monotoneOn k ht h)
  · exact mul_nonneg
      (by simpa [a] using M.monotoneOn ht k h)
      (by simpa [b] using N.monotoneOn ht k h)

private lemma direction (hf : RegularProfile f) (hg : RegularProfile g) {p : Plane} (a : f p = 0)
    (b : g p = 0) :
    ∃ v, 0 < fderiv ℝ f p v ∧ fderiv ℝ g p v ≠ 0 := by
  obtain ⟨x, n⟩ := not_forall.mp (ContinuousLinearMap.ext_iff.not.mp
    (hf.reg p (a.symm ▸ zero_mem_active)))
  obtain ⟨y, m⟩ := not_forall.mp (ContinuousLinearMap.ext_iff.not.mp
    (hg.reg p (b.symm ▸ zero_mem_active)))
  obtain ⟨v, h, k⟩ : ∃ v, fderiv ℝ f p v ≠ 0 ∧ fderiv ℝ g p v ≠ 0 := by
    by_cases i : fderiv ℝ g p x = 0
    · by_cases j : fderiv ℝ f p y = 0
      · exact ⟨x+y, by simpa [j] using n, by simpa [i] using m⟩
      · exact ⟨y, j, m⟩
    · exact ⟨x, n, i⟩
  rcases h.lt_or_gt with h|h
  · exact ⟨-v, by simpa, by simpa⟩
  · exact ⟨v, h, k⟩

/-- After matching zero sets, pointed agreement extends to sign agreement everywhere. -/
lemma same_sign_of_same_zeros (hf : RegularProfile f) (hg : RegularProfile g)
    (z : ∀ p, f p = 0 ↔ g p = 0)
    (pos : ∃ p, 0 < f p * g p) :
    (∀ p, 0 ≤ f p * g p) ∧
    ∀ p, f p = 0 → ∃ v, 0 < fderiv ℝ f p v ∧ 0 < fderiv ℝ g p v := by

  let P := interior {p | 0 ≤ f p * g p}
  let N := interior {p | f p * g p ≤ 0}
  have plus {p} (h : 0 < f p * g p) : p ∈ P :=
    mem_interior_iff_mem_nhds.mpr <| (hf.smooth.continuous.mul hg.smooth.continuous).continuousAt.eventually
      (eventually_ge_nhds h)
  have exc {p} (h : p ∈ P) : p ∉ N := by
    intro i
    have e : f =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [mem_interior_iff_mem_nhds.mp h, mem_interior_iff_mem_nhds.mp i] with q a b
      exact (mul_eq_zero.mp (le_antisymm b a)).elim id (z q).mpr
    have ep : f p = 0 := e.self_of_nhds
    exact hf.reg p (ep.symm ▸ zero_mem_active) (e.fderiv_eq.trans (fderiv_const_apply _))
  have minus {p v} (hp : f p = 0) (a : 0 < fderiv ℝ f p v) (b : fderiv ℝ g p v < 0) : p ∈ N :=
    mem_interior_iff_mem_nhds.mpr <|
      (positive_germ hf hg.neg (by simpa using z) hp a (by simpa [fderiv_neg])).mono fun _ h => by
        simpa using h
  have allp : P = univ := by
    apply IsClopen.eq_univ ⟨?_, isOpen_interior⟩ ⟨_, plus pos.choose_spec⟩
    · have eq : Pᶜ = N := by
        ext p
        refine ⟨fun h => ?_, fun i j => exc j i⟩

        rcases lt_trichotomy 0 (f p * g p) with l|l|l
        · exact (h (plus l)).elim
        · have hp := (mul_eq_zero.mp l.symm).elim id (z p).mpr
          obtain ⟨v, a, b⟩ := direction hf hg hp ((z p).mp hp)
          rcases b.lt_or_gt with b|b
          · exact minus hp a b
          · exact (h (mem_interior_iff_mem_nhds.mpr (positive_germ hf hg z hp a b))).elim
        · exact mem_interior_iff_mem_nhds.mpr <|
            (hf.smooth.continuous.mul hg.smooth.continuous).continuousAt.eventually
              (eventually_le_nhds l)
      rw [← isOpen_compl_iff, eq]
      exact isOpen_interior
  have hp (p) : p ∈ P := allp ▸ mem_univ p
  refine ⟨fun p => interior_subset (s := {q | 0 ≤ f q * g q}) (hp p),?_⟩
  intro p e
  obtain ⟨v, a, b⟩ := direction hf hg e ((z p).mp e)
  rcases b.lt_or_gt with b|b
  · exact (exc (hp p) (minus e a b)).elim
  · exact ⟨v, a, b⟩

abbrev I := Icc (0 : ℝ) 1

private def mix (f g : Plane → ℝ) (t : ℝ) : Plane → ℝ :=
  (fun p => (1-t)*f p) + (fun p => t*g p)

private lemma regular (hf : RegularProfile f) (hg : RegularProfile g) (z : ∀ p, f p = 0 ↔ g p = 0)
    (pos : ∃ p, 0 < f p * g p)
    (s : Set Plane) (c : IsCompact s) :
    ∃ δ ∈ Ioo (0:ℝ) 1, ∀ t ∈ I, ∀ p ∈ s, |mix f g t p| < δ →
      fderiv ℝ (mix f g t) p ≠ 0 := by
  obtain ⟨sign, jac⟩ := same_sign_of_same_zeros hf hg z pos
  have form (t p) : fderiv ℝ (mix f g t) p =
      (1-t) • fderiv ℝ f p + t • fderiv ℝ g p := by
    have d := hf.smooth.differentiable (by simp) p
    have e := hg.smooth.differentiable (by simp) p
    unfold mix
    rw [fderiv_add (d.const_mul _) (e.const_mul _), fderiv_const_mul d, fderiv_const_mul e]
  have dc : Continuous (fun q : ℝ × Plane => fderiv ℝ (mix f g q.1) q.2) := by
    simp_rw [form]
    have a := hf.smooth.continuous_fderiv (by simp)
    have b := hg.smooth.continuous_fderiv (by simp)
    fun_prop
  have ct : Continuous (fun q : ℝ × Plane => |mix f g q.1 q.2|) := by

    have a := hf.smooth.continuous
    have b := hg.smooth.continuous
    simp only [mix, Pi.add_apply]
    fun_prop
  have strict (t : ℝ) (ht : t ∈ I) (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
      0 < (1-t)*x+t*y := by
    rcases ht.1.eq_or_lt with h|h
    · simpa [← h]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hx.le) (mul_pos h hy)
  let bad := (I ×ˢ s) ∩ {q | fderiv ℝ (mix f g q.1) q.2 = 0}
  have bc : IsCompact bad := (isCompact_Icc.prod c).inter_right (isClosed_eq dc continuous_const)
  by_cases ne : bad.Nonempty
  swap
  · exact ⟨1/2, by constructor <;> norm_num,
      fun t ht p hp _ e => ne ⟨(t, p), ⟨ht, hp⟩, e⟩⟩
  obtain ⟨⟨t, p⟩, ⟨⟨ht, _⟩, d⟩, l⟩ := bc.exists_isMinOn ne ct.continuousOn
  have n (h : f p = 0) : False := by
    obtain ⟨v, a, b⟩ := jac p h
    change fderiv ℝ (mix f g t) p = 0 at d
    rw [form, ContinuousLinearMap.ext_iff] at d
    exact (strict t ht _ _ a b).ne' (by simpa using d v)

  have m : 0 < |mix f g t p| := by
    rcases mul_pos_iff.mp ((sign p).lt_of_ne
      (mul_ne_zero n ((z p).not.mp n)).symm) with ⟨a,b⟩|⟨a,b⟩
    · exact (strict t ht _ _ a b).trans_le (le_abs_self _)
    · have k := strict t ht _ _ (neg_pos.mpr a) (neg_pos.mpr b)
      rw [mul_neg, mul_neg, ← neg_add] at k
      exact k.trans_le (neg_le_abs _)
  obtain ⟨δ, j, k⟩ := exists_between (lt_min zero_lt_one m)
  exact ⟨δ, ⟨j, (lt_min_iff.mp k).1⟩, fun t ht p hp h e =>
    (h.trans (lt_min_iff.mp k).2).not_ge (l (a := (t, p)) ⟨⟨ht, hp⟩, e⟩)⟩

open Real

private def clip (δ u x : ℝ) :=
  (1-u)*x + u*(2*smoothTransition ((x+δ)/(2*δ))-1)

private lemma blend {u x y} (h : u ∈ I) (a : x ∈ closed) (b : y ∈ closed) :
    (1-u)*x + u*y ∈ closed := by
  constructor
  · linarith [mul_le_mul_of_nonneg_left a.1 (sub_nonneg.mpr h.2),
      mul_le_mul_of_nonneg_left b.1 h.1]
  · linarith [mul_le_mul_of_nonneg_left a.2 (sub_nonneg.mpr h.2),
      mul_le_mul_of_nonneg_left b.2 h.1]

private lemma clip_closed (δ : ℝ) {u x : ℝ} (h : u ∈ I) (a : x ∈ closed) :
    clip δ u x ∈ closed := by
  apply blend h a
  constructor
  · linarith [smoothTransition.nonneg ((x+δ)/(2*δ))]
  · linarith [smoothTransition.le_one ((x+δ)/(2*δ))]

private lemma clip_edge {δ x : ℝ} (hδ : δ ∈ Ioo 0 1) (u : ℝ)
    (a : x = -1 ∨ x = 1) : clip δ u x = x := by
  obtain ⟨h, k⟩ := hδ
  unfold clip
  rcases a with rfl|rfl
  · rw [smoothTransition.zero_of_nonpos ((div_le_iff₀ (by positivity)).mpr (by linarith))]
    ring
  · rw [smoothTransition.one_of_one_le ((le_div_iff₀ (by positivity)).mpr (by linarith))]
    ring

private lemma clip_info {δ u x : ℝ} (hδ : δ ∈ Ioo 0 1) (h : u ∈ I) (a : x ∈ closed)
    (k : clip δ u x ∈ active) :
    x ∈ active ∧ 0 < deriv (clip δ u) x ∧ (u = 1 → |x| < δ) := by
  constructor
  · exact ⟨a.1.lt_of_ne (fun e => k.1.ne <| e.trans (clip_edge hδ u (.inl e.symm)).symm),
      a.2.lt_of_ne (fun e => k.2.ne <| (clip_edge hδ u (.inr e)).trans e)⟩
  obtain ⟨d, _⟩ := hδ
  have d₂ : 0 < 2*δ := by positivity
  let t := (x+δ)/(2*δ)
  have inside (hu : u = 1) : t ∈ Ioo 0 1 := by
    subst u
    unfold clip at k
    constructor
    · by_contra! n
      rw [smoothTransition.zero_of_nonpos n] at k
      linarith [k.1]
    · by_contra! n
      rw [smoothTransition.one_of_one_le n] at k
      linarith [k.2]
  constructor
  · have dct : HasDerivAt smoothTransition (deriv smoothTransition t) t :=
      ((smoothTransition.contDiff (n := ⊤)).differentiable (by simp) t).hasDerivAt
    have dt := dct.comp x (((hasDerivAt_id' x).add_const δ).div_const (2*δ))
    rw [show deriv (clip δ u) x = _ from
      (((hasDerivAt_id' x).const_mul (1-u)).add
        (((dt.const_mul 2).sub_const 1).const_mul u)).deriv]

    rcases h.2.eq_or_lt with e|e
    · have m := step_d (inside e)
      rw [e, sub_self, zero_mul, zero_add]
      positivity
    · have i := h.1
      have m : 0 ≤ deriv smoothTransition t := smoothTransition.monotone.deriv_nonneg
      have j := sub_pos.mpr e
      positivity
  · intro e
    obtain ⟨l, r⟩ := inside e
    rw [abs_lt]
    constructor <;> linarith [(lt_div_iff₀ d₂).mp l, (div_lt_iff₀ d₂).mp r]

private lemma clip_regularProfile {u : ℝ → ℝ} {δ : ℝ} (d : δ ∈ Ioo 0 1)
    (cf : ContDiff ℝ ∞ f) (range : ∀ p, f p ∈ closed)
    (cu : ContDiff ℝ ∞ u) (bound : ∀ x, u x ∈ I)
    (ok : ∀ p, f p ∈ active → (u p.2 = 1 → |f p| < δ) →
      fderiv ℝ f p ≠ 0 ∧
      ((∀ᶠ z in 𝓝 p.2, u z = u p.2) ∨
       (∀ᶠ q in 𝓝 p, f (q.1, p.2) = f q))) :
    RegularProfile (fun p => clip δ (u p.2) (f p)) := by
  let g p := clip δ (u p.2) (f p)
  have cg : ContDiff ℝ ∞ g := by dsimp [g,clip]; fun_prop
  refine ⟨cg, fun p => clip_closed δ (bound _) (range p), ?_⟩
  intro p act dg
  obtain ⟨a, pos, s⟩ := clip_info d (bound p.2) (range p) act
  obtain ⟨n, loc⟩ := ok p a s
  have nz : fderiv ℝ (clip δ (u p.2) ∘ f) p ≠ 0 := by
    have c : ContDiff ℝ ∞ (clip δ (u p.2)) := by unfold clip; fun_prop
    rw [((c.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt p
      (cf.differentiable (by simp) p).hasFDerivAt).fderiv]
    exact smul_ne_zero pos.ne' n

  apply nz
  rcases loc with h|h
  · have e : g =ᶠ[𝓝 p] clip δ (u p.2) ∘ f := by
      filter_upwards [continuous_snd.continuousAt.eventually h] with q e
      simp only [g, comp_apply, e]
    exact e.fderiv_eq.symm.trans dg
  · let k : Plane → Plane := fun q => (q.1, p.2)
    have e : g ∘ k =ᶠ[𝓝 p] clip δ (u p.2) ∘ f := by
      filter_upwards [h] with q hq
      simp only [g, k, comp_apply, hq]
    change fderiv ℝ g (k p) = 0 at dg
    rw [← e.fderiv_eq, fderiv_comp p
      (cg.differentiable (by simp) _) (show DifferentiableAt ℝ k p by dsimp [k]; fun_prop),
      dg]
    simp

private lemma bump (a b : ℝ) (h : a < b) (s : Set ℝ) (c : IsCompact s)
    (sub : s ⊆ Ioo a b) :
    ∃ t : Set ℝ, IsCompact t ∧ t ⊆ Ioo a b ∧ s ⊆ t ∧
      ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ (∀ x, u x ∈ I) ∧
        (∀ x ∈ s, ∀ᶠ z in 𝓝 x, u z = 1) ∧
        (∀ x ∉ t, u x = 0) := by

  let q x := ((b-a)/2)^2 - (x-(a+b)/2)^2
  have mem (x) : 0 < q x ↔ x ∈ Ioo a b := by
    unfold q
    rw [sub_pos, sq_lt_sq, abs_of_pos (show 0 < (b-a)/2 by linarith), abs_lt]
    constructor
    · rintro ⟨l, r⟩; constructor <;> linarith
    · rintro ⟨l, r⟩; constructor <;> linarith
  have qc : Continuous q := by unfold q; fun_prop
  by_cases ne : s.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp ne]
    exact ⟨∅, isCompact_empty, empty_subset _, Subset.rfl, fun _ => 0, contDiff_const,
      fun _ => ⟨le_rfl, zero_le_one⟩, fun _ i => i.elim, fun _ _ => rfl⟩
  obtain ⟨x, hx, m⟩ := c.exists_isMinOn ne qc.continuousOn
  let d := q x/3
  have p := (mem x).mpr (sub hx)
  have D : 0 < d := by unfold d; positivity
  let t := Icc a b ∩ {y | d ≤ q y}
  have sub' : t ⊆ Ioo a b := fun y hy => (mem y).mp (D.trans_le hy.2)
  have mt (y) (l : d ≤ q y) : y ∈ t :=
    ⟨Ioo_subset_Icc_self ((mem y).mp (D.trans_le l)), l⟩

  refine ⟨t, isCompact_Icc.inter_right (isClosed_le continuous_const qc), sub',
    fun y hy => mt y ((show d ≤ q x by unfold d; linarith).trans (m hy)),
    fun y => smoothTransition ((q y - d)/d),by unfold q; fun_prop,
    fun y => ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩, ?_, ?_⟩
  · intro y hy
    have k : 2*d < q y := (show 2*d < q x by unfold d; linarith).trans_le (m hy)
    filter_upwards [qc.continuousAt.eventually (eventually_gt_nhds k)] with z hz
    exact smoothTransition.one_of_one_le ((le_div_iff₀ D).mpr (by linarith))
  · intro y hy
    have k := lt_of_not_ge (mt y |>.mt hy)
    exact smoothTransition.zero_of_nonpos ((div_le_iff₀ D).mpr (by linarith))

/-- Compression in the interior turns the interpolation into an actual motion. `k` bounds the
entire active picture in x, `s` bounds the non-product part in y. -/
lemma mark {w : Rectangle} (hf : RegularProfile f) (hg : RegularProfile g)
    (z : ∀ p, f p = 0 ↔ g p = 0)
    (k s : Set ℝ)
    (kc : IsCompact k) (ks : k ⊆ Ioo w.left w.right)
    (edge : ∀ p : Plane, p.1 ∉ k → f p = g p ∧ (f p = -1 ∨ f p = 1))
    (sc : IsCompact s) (ss : s ⊆ Ioo w.bottom w.top)
    (tail : ∀ p : Plane, p.2 ∉ s → f p = g p ∧
       (∀ᶠ q in 𝓝 p, f (q.1, p.2) = f q)) :
    CompactDeformation w.inner f g := by
  have pos : ∃ p, 0 < f p * g p := by
    obtain ⟨e, m⟩ := edge (w.left, 0) (fun a => (ks a).1.false)
    exact ⟨(w.left,0),by rw [← e]; rcases m with m|m <;> rw [m] <;> norm_num⟩
  obtain ⟨d, D, R⟩ := regular hf hg z pos _ (kc.prod sc)
  obtain ⟨t, tc, ts, st, u, U, B, one, zero⟩ := bump _ _ w.bottom_lt_top s sc ss
  let a v := smoothTransition (3*v-1)
  let b v := smoothTransition (3*v) * smoothTransition (3-3*v)
  let h v p := clip d (b v * u p.2) (mix f g (a v) p)

  have blend_eq (p : Plane) t (e : f p = g p) : mix f g t p = f p := by
    simp only [mix, Pi.add_apply, ← e]
    ring
  refine ⟨_, kc.prod tc, prod_mono ks ts, h, ?_, ?_, ?_, ?_, ?_⟩
  · have cf := hf.smooth
    have cg := hg.smooth
    simp only [h, a, b, mix, Pi.add_apply, clip]
    fun_prop
  · intro v
    have A : a v ∈ I := ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
    have inI (r) : smoothTransition r ∈ I :=
      ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
    have mul {x y} (i : x ∈ I) (j : y ∈ I) : x*y ∈ I :=
      ⟨mul_nonneg i.1 j.1, (mul_le_of_le_one_left j.1 i.2).trans j.2⟩
    unfold h
    apply clip_regularProfile (u := fun y => b v * u y) D
    · exact (contDiff_const.mul hf.smooth).add (contDiff_const.mul hg.smooth)
    · exact fun p => blend A (hf.range p) (hg.range p)
    · exact contDiff_const.mul U
    · exact fun y => mul (mul (inI _) (inI _)) (B y)
    intro p act reg
    by_cases m : p.2 ∈ s
    · have x : p.1 ∈ k := by
        by_contra n
        obtain ⟨e, r⟩ := edge p n
        rw [blend_eq p _ e] at act
        exact r.elim act.1.ne' act.2.ne
      have up := (one _ m).self_of_nhds

      refine ⟨?_, .inl ((one _ m).mono fun _ hz => by rw [up, hz])⟩
      rcases le_total (3*v) 1 with l|l
      · have e : mix f g (a v) = f := by
          ext; simp [mix, a, smoothTransition.zero_of_nonpos (sub_nonpos.mpr l)]
        rw [e] at act ⊢
        exact hf.reg p act
      rcases le_total 2 (3*v) with r|r
      · have e : mix f g (a v) = g := by
          ext; simp [mix, a, smoothTransition.one_of_one_le (show 1 ≤ 3*v-1 by linarith)]
        rw [e] at act ⊢
        exact hg.reg p act
      exact R _ A p ⟨x, m⟩ (reg (by
        simp [up, b, smoothTransition.one_of_one_le l,
          smoothTransition.one_of_one_le (show 1 ≤ 3-3*v by linarith)]))
    · have tail_eq : mix f g (a v) =ᶠ[𝓝 p] f :=
        (continuous_snd.continuousAt.eventually (sc.isClosed.isOpen_compl.eventually_mem m)).mono
          fun q hq => blend_eq q _ (tail q hq).1
      refine ⟨?_, .inr ?_⟩
      · rw [tail_eq.fderiv_eq]
        rw [tail_eq.self_of_nhds] at act
        exact hf.reg p act
      · filter_upwards [tail_eq, (tail p m).2] with q e l
        rw [e, blend_eq _ _ (tail (q.1, p.2) m).1, l]
  · intro v p hp
    unfold h
    by_cases m : p.1 ∈ k
    · have n : p.2 ∉ t := fun i => hp ⟨m, i⟩

      rw [blend_eq p _ (tail p (mt (@st _) n)).1, zero _ n]
      simp [clip]
    · rw [blend_eq p _ (edge p m).1]
      exact clip_edge D _ (edge p m).2
  · have e : smoothTransition (-1) = 0 := smoothTransition.zero_of_nonpos (by norm_num)
    ext; simp [h, mix, a, b, e, clip]
  · have e : smoothTransition 2 = 1 := smoothTransition.one_of_one_le (by norm_num)
    ext; norm_num [h, mix, a, b, e, clip]

end

end OAI.Geometry.Skein.PrismEvaluation
