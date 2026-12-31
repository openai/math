module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Pair.BlocksShooterPair
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Basic lemmas on pairs

Consequences of `Pair.Valid`, `Pair.SmoothAt` etc. In particular, on
`Pair.flank` (through the first horizon), negative potential `-q`
is a coordinate; see `Pair.yOf` for the inverse.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Pair

set_option autoImplicit false

public section

noncomputable section

open Set Filter Topology
open scoped ContDiff FastInstances

open scoped RealArith

open Sphere

/-! ### Interior half -/

section

variable (p : Pair) (i : Bool) {y : ℝ}

theorem half_c : (p.half i).c = p.c i := rfl

theorem half_ehi : (p.half i).ehi = p.ehi i := rfl

theorem half_q (h : y ≤ p.c i) : (p.half i).rad.q y = (p.rad i).q y :=
  ite_eq_left h

theorem half_k (h : y ≤ p.c i) : (p.half i).rad.k y = (p.rad i).k y :=
  ite_eq_left h

theorem half_R (h : y ≤ p.c i) : (p.half i).rad.R y = (p.rad i).R y :=
  ite_eq_left h

theorem half_l (h : y ≤ p.c i) : (p.half i).rad.l y = (p.rad i).l y :=
  ite_eq_left h

theorem half_f (h : y ≤ p.c i) : (p.half i).rad.f y = (p.rad i).f y :=
  ite_eq_left h

end

/-! ### Geometry -/

variable {p : Pair} {i : Bool} {x y z : ℝ}

theorem Y_eq (p : Pair) (i : Bool) : p.Y = p.m i + p.m (!i) := by
  cases i
  · rfl
  · exact add_comm _ _

theorem Y_sub_m (p : Pair) (i : Bool) : p.Y - p.m i = p.m (!i) := by
  rw [p.Y_eq i, add_sub_cancel_left]

theorem Small.mono {n m : ℕ} (hp : p.Small i m) (h : n ≤ m) : p.Small i n := by
  unfold Small at *
  rarith [hp, (show (n:ℝ) ≤ m by exact_mod_cast h)]

namespace Valid

variable (hp : p.Valid)
include hp

theorem c_lt_m (i : Bool) : p.c i < p.m i := by
  rarith [show (0.5 : ℝ)=1/2 by norm_num, hp.m_lower i]

theorem m_lt (i : Bool) : p.m i < p.Y - p.c (!i) := by
  rarith [p.Y_eq i, hp.c_lt_m (!i)]

theorem c_lt (i : Bool) : p.c i < p.Y - p.c (!i) :=
  (hp.c_lt_m i).trans (hp.m_lt i)

theorem c_one_lt (i : Bool) : p.c i + 1 < p.Y - p.c (!i) := by
  rarith [p.Y_eq i, show (0.5 : ℝ)=1/2 by norm_num, hp.m_lower i, hp.m_lower (!i)]

theorem matching_m (i : Bool) : p.Match i (p.m i) :=
  hp.matching _ _ (hp.c_lt_m i) (hp.m_lt i)

theorem one_le_b (i : Bool) : 1 ≤ p.b i :=
  (one_le_inv₀ (hp.κ_pos i)).mpr (hp.κ_le i)

theorem live_iff_b (i : Bool) : p.Live ↔ 1 < p.b i := by
  rw [b, one_lt_inv₀ (hp.κ_pos i), hp.live i]

theorem q_ne (hy : y < p.Y - p.c (!i)) (hne : y ≠ p.c i) :
    (p.rad i).q y ≠ 0 :=
  (lt_or_gt_of_ne hne).elim (fun h => (hp.q_neg _ _ h).ne) (fun h => (hp.q_pos _ _ h hy).ne')

end Valid

/-! ### The potential coordinate -/

theorem flank_lower (p : Pair) (i : Bool) : IsLowerSet (p.flank i) :=
  fun _ _ h hy => ⟨h.trans_lt hy.1, fun _ hz => hy.2 _ (hz.trans h)⟩

theorem k_neg_flank (h : y ∈ p.flank i) : (p.rad i).k y < 0 :=
  h.2 y le_rfl

namespace Valid

variable (hp : p.Valid)
include hp

theorem mem_flank (hy : y ≤ p.c i) : y ∈ p.flank i :=
  ⟨hy.trans_lt (hp.c_lt i), fun _ hz => hp.k_neg _ _ (hz.trans hy)⟩

theorem strictMonoOn_q (i : Bool) : StrictMonoOn (p.rad i).q (p.flank i) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun y => -(p.rad i).k y)
    (p.flank_lower i).ordConnected.convex ?_ ?_ ?_
  · exact fun y hy => (hp.frozen i y hy.1).dq.continuousAt.continuousWithinAt
  · exact fun y hy => (hp.frozen i y (interior_subset hy).1).dq.hasDerivWithinAt
  · exact fun y hy => neg_pos.mpr (k_neg_flank (interior_subset hy))

theorem yOf_neg_q (hy : y ∈ p.flank i) : p.yOf i (-(p.rad i).q y) = y :=
  (hp.strictMonoOn_q i).neg.injOn.leftInvOn_invFunOn hy

theorem yOf_inv (hz : z ∈ p.flank i) (hx : -(p.rad i).q z ≤ x) :
    (p.rad i).q (p.yOf i x) = -x ∧ p.yOf i x ≤ z := by
  obtain ⟨a, ha, hax⟩ : ∃ a ≤ z, (p.rad i).q a ≤ -x := by
    let a := min z (min (-4) (-x-4))
    have h₁ : a ≤ -4 := min_le_of_right_le (min_le_left ..)
    have h₂ : a ≤ -x-4 := min_le_of_right_le (min_le_right ..)
    refine ⟨a, min_le_left .., ?_⟩
    rw [(hp.core i a (h₁.trans (by norm_num))).q]
    rarith [h₁, h₁ * h₁, h₂]
  have hc : ContinuousOn (p.rad i).q (Icc a z) := fun y hy =>
    (hp.frozen i y (hy.2.trans_lt hz.1)).dq.continuousAt.continuousWithinAt
  obtain ⟨y,hy,h⟩ := intermediate_value_Icc ha hc ⟨hax, by rarith [hx]⟩
  have he := hp.yOf_neg_q (p.flank_lower i hy.2 hz)
  rw [h, neg_neg] at he
  rw [he]
  exact ⟨h,hy.2⟩

theorem yOf_zero (i : Bool) : p.yOf i 0 = p.c i := by
  simpa only [hp.q_c, neg_zero] using hp.yOf_neg_q (hp.mem_flank (le_refl (p.c i)))

theorem q_yOf (i : Bool) (hx : 0 ≤ x) : (p.rad i).q (p.yOf i x) = -x :=
  (hp.yOf_inv (hp.mem_flank le_rfl) (by rw [hp.q_c,neg_zero]; exact hx)).1

theorem yOf_le (i : Bool) (hx : 0 ≤ x) : p.yOf i x ≤ p.c i :=
  (hp.yOf_inv (hp.mem_flank le_rfl) (by rw [hp.q_c,neg_zero]; exact hx)).2

theorem yOf_lt (i : Bool) (hx : 0 < x) : p.yOf i x < p.c i := by
  refine (hp.yOf_le i hx.le).lt_of_ne ?_
  intro e
  have h := hp.q_yOf i hx.le
  rw [e, hp.q_c] at h
  rarith [h, hx]

end Valid

variable {G : ℝ → Pair} {s : ℝ}

theorem SmoothAt.Y (h : SmoothAt G s) : ContDiffAt ℝ ∞ (fun t => (G t).Y) s :=
  (h.m _).add (h.m _)

theorem SmoothAt.b (h : SmoothAt G s) (hv : (G s).Valid) (i : Bool) :
    ContDiffAt ℝ ∞ (fun t => (G t).b i) s :=
  (h.κ i).inv (hv.κ_pos i).ne'

namespace SmoothAt

variable (h : SmoothAt G s) (hv : ∀ᶠ t in 𝓝 s, (G t).Valid)

include h hv

theorem flank_extend (hy : y ∈ (G s).flank i) :
    ∃ z > y, ∀ᶠ t in 𝓝 s, z ∈ (G t).flank i := by
  let a := min y (-3.5)
  let S := {r : ℝ × ℝ | r.2 < (G r.1).Y - (G r.1).c (!i) ∧ ((G r.1).rad i).k r.2 < 0}
  have sub : {s} ×ˢ Icc a y ⊆ interior S := by
    rintro ⟨_,u⟩ ⟨rfl',hu⟩
    obtain rfl := mem_singleton_iff.mp rfl'
    have hd := hu.2.trans_lt hy.1
    apply mem_interior_iff_mem_nhds.mpr
    apply Eventually.and
    · exact continuousAt_snd.eventually_lt
        (((h.Y.sub (h.c (!i))).continuousAt).comp continuousAt_fst) hd
    · exact (h.low 0 i u hd).k.eventually (gt_mem_nhds (hy.2 _ hu.2))
  obtain ⟨U,V,hU,hV,hs,hY,hsub⟩ := generalized_tube_lemma
    isCompact_singleton isCompact_Icc isOpen_interior sub
  have hay : a ≤ y := min_le_left ..
  obtain ⟨z,hz,hzV⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (mem_nhdsWithin_of_mem_nhds <| hV.mem_nhds (hY ⟨hay,le_rfl⟩))
  refine ⟨z,hz,?_⟩
  filter_upwards [hv, hU.mem_nhds (hs rfl)] with t ht htU
  have hs' : ∀ w ∈ V, (t,w) ∈ S :=
    fun w hw => interior_subset (hsub ⟨htU,hw⟩)
  refine ⟨(hs' _ (hzV ⟨hz.le,le_rfl⟩)).1, fun w hw => ?_⟩
  rcases le_total w a with ha|ha
  · exact ht.k_neg _ _ (ha.trans ((min_le_right ..).trans (ht.c_lower _).le))
  refine (hs' _ ?_).2
  rcases le_total w y with hy|hy
  · exact hY ⟨ha,hy⟩
  · exact hzV ⟨hy,hw⟩

theorem eventually_flank (hy : y ∈ (G s).flank i) :
    ∀ᶠ r : ℝ × ℝ in 𝓝 (s,y), r.2 ∈ (G r.1).flank i := by
  obtain ⟨z,hz,hz'⟩ := h.flank_extend hv hy
  filter_upwards [continuousAt_snd.eventually (gt_mem_nhds hz),
    continuousAt_fst.eventually hz'] with r hr hr'
  exact (G r.1).flank_lower i hr.le hr'

theorem tendsto_yOf (hy : y ∈ (G s).flank i) (he : ((G s).rad i).q y = -x) :
    Tendsto (fun r : ℝ × ℝ => (G r.1).yOf i r.2) (𝓝 (s,x)) (𝓝 y) ∧
    ∀ᶠ r : ℝ × ℝ in 𝓝 (s,x), ((G r.1).rad i).q ((G r.1).yOf i r.2) = -r.2 := by
  obtain ⟨z,hz,hz'⟩ := h.flank_extend hv hy
  suffices ∀ S ∈ 𝓝 y, ∀ᶠ r : ℝ × ℝ in 𝓝 (s,x),
      (G r.1).yOf i r.2 ∈ S ∧ ((G r.1).rad i).q ((G r.1).yOf i r.2) = -r.2 from
    ⟨fun S hS => (this S hS).mono fun _ hr => hr.1, (this _ univ_mem).mono fun _ hr => hr.2⟩
  intro S hS
  obtain ⟨a,b,_,hab,hsub⟩ :=
    exists_Icc_mem_subset_of_mem_nhds (inter_mem hS (Iic_mem_nhds hz))
  rw [← mem_interior_iff_mem_nhds, interior_Icc] at hab
  obtain ⟨ha,hb⟩ := hab
  have hbz : b ≤ z := (hsub ⟨(ha.trans hb).le,le_rfl⟩).2
  have lb := (G s).flank_lower i hbz hz'.self_of_nhds
  have la := (G s).flank_lower i ha.le hy
  have mono := hv.self_of_nhds.strictMonoOn_q i
  have c (u : ℝ) (hu : u ∈ (G s).flank i) :
      ContinuousAt (fun r : ℝ × ℝ => ((G r.1).rad i).q u) (s,x) :=
    (h.low 0 i _ hu.1).q.comp (x := (s,x)) (f := fun r : ℝ × ℝ => (r.1,u))
      (continuousAt_fst.prodMk continuousAt_const)
  filter_upwards [(c _ la).eventually_lt continuousAt_snd.neg ((mono la hy ha).trans_eq he),
    continuousAt_snd.neg.eventually_lt (c _ lb) (he.symm.trans_lt (mono hy lb hb)),
    continuousAt_fst.eventually (hv.and hz')] with r ha' hb' hr
  have lb' := (G r.1).flank_lower i hbz hr.2
  obtain ⟨he',hle⟩ := hr.1.yOf_inv lb' (neg_le.mp hb'.le)
  have ha'' : a < (G r.1).yOf i r.2 :=
    (hr.1.strictMonoOn_q i).lt_iff_lt
      ((G r.1).flank_lower i (ha.trans hb).le lb')
      ((G r.1).flank_lower i hle lb') |>.mp (ha'.trans_eq he'.symm)
  exact ⟨(hsub ⟨ha''.le,hle⟩).1,he'⟩

end SmoothAt

namespace Valid

variable (hp : p.Valid)
include hp

theorem isOpen_flank (i : Bool) : IsOpen (p.flank i) := by
  refine isOpen_iff_mem_nhds.mpr fun y hy => ?_
  obtain ⟨z,hz,hz'⟩ := hp.smooth.flank_extend (Eventually.of_forall fun _ => hp) hy
  filter_upwards [Iic_mem_nhds hz] with y' hy'
  exact p.flank_lower i hy' hz'.self_of_nhds

theorem deriv_yOf_flank (hy : y ∈ p.flank i) (he : (p.rad i).q y = -x) :
    HasDerivAt (p.yOf i) ((p.rad i).k y)⁻¹ x := by
  have e := hp.yOf_neg_q hy
  rw [he, neg_neg] at e
  obtain ⟨hc,hq⟩ := hp.smooth.tendsto_yOf (Eventually.of_forall fun _ => hp) hy he
  have ht : Tendsto (fun z => ((0 : ℝ),z)) (𝓝 x) (𝓝 (0,x)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  apply HasDerivAt.of_local_left_inverse (f := fun y => - (p.rad i).q y)
  · rw [ContinuousAt, e]; exact hc.comp ht
  · rw [e]; simpa only [neg_neg] using! (hp.frozen _ _ hy.1).dq.neg
  · exact (k_neg_flank hy).ne
  · exact (ht.eventually hq).mono fun z hz => neg_eq_iff_eq_neg.mpr hz

theorem deriv_yOf (i : Bool) (hx : 0 ≤ x) :
    HasDerivAt (p.yOf i) ((p.rad i).k (p.yOf i x))⁻¹ x :=
  hp.deriv_yOf_flank (hp.mem_flank (hp.yOf_le i hx)) (hp.q_yOf i hx)

end Valid

/-- Scalar implicit function theorem (cf. `Sphere.Shooting.implicit_scalar`),
also allowing infinite regularity. -/
theorem implicitScalar {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {f : P × ℝ → ℝ} {u : P} {d : ℝ} {n : ℕ∞ω}
    (hn : n ≠ 0) (cf : ContDiffAt ℝ n f (u,x))
    (df : HasDerivAt (fun y => f (u,y)) d x) (hd : d ≠ 0) :
    ∃ g : P → ℝ, g u = x ∧ ContDiffAt ℝ n g u ∧
      (∀ᶠ v in 𝓝 u, f (v, g v) = f (u,x)) ∧
      (∀ᶠ w in 𝓝 (u,x), f w = f (u,x) ↔ g w.1 = w.2) := by
  have dh : HasFDerivAt (fun y => (u,y)) (.inr ℝ P ℝ) x :=
    (hasFDerivAt_const u x).prodMk (hasFDerivAt_id x)
  have he := ((cf.differentiableAt hn).hasFDerivAt.comp x dh).unique df.hasFDerivAt
  have hi : (fderiv ℝ f (u,x) ∘L .inr ℝ P ℝ).IsInvertible := by
    rw [he]
    exact ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 d hd), rfl⟩
  exact ⟨_, cf.implicitFunction_apply_self hn hi, cf.contDiffAt_implicitFunction hn hi,
    cf.eventually_apply_implicitFunction hn hi,
    cf.eventually_apply_eq_iff_implicitFunction hn hi⟩

namespace SmoothAt

variable (h : SmoothAt G s) (hv : ∀ᶠ t in 𝓝 s, (G t).Valid)
include h hv

theorem yOf_flank (hy : y ∈ (G s).flank i) (he : ((G s).rad i).q y = -x)
    {n : ℕ∞ω} (hn : n ≠ 0)
    (hc : ContDiffAt ℝ n (fun r : ℝ × ℝ => ((G r.1).rad i).q r.2) (s,y)) :
    ContDiffAt ℝ n (fun r : ℝ × ℝ => (G r.1).yOf i r.2) (s,x) := by
  let F := fun r : (ℝ × ℝ) × ℝ => ((G r.1.1).rad i).q r.2 + r.1.2
  have c : ContDiffAt ℝ n F ((s,x),y) :=
    (hc.comp (f := fun r : (ℝ × ℝ) × ℝ => (r.1.1,r.2)) ((s,x),y)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)).add contDiffAt_fst.snd
  obtain ⟨g,_,cg,_,hg⟩ := implicitScalar hn c
    ((hv.self_of_nhds.frozen i y hy.1).dq.add_const x)
    (neg_ne_zero.mpr (k_neg_flank hy).ne)
  obtain ⟨ht,hq⟩ := h.tendsto_yOf hv hy he
  apply cg.congr_of_eventuallyEq
  filter_upwards [hq, (tendsto_id.prodMk_nhds ht).eventually hg] with r hr hr'
  symm; apply hr'.mp
  simp only [F,id_eq,he,hr,neg_add_cancel]

theorem yOf (i : Bool) (hx : 0 < x) :
    ContDiffAt ℝ ∞ (fun r : ℝ × ℝ => (G r.1).yOf i r.2) (s,x) := by
  have vp := hv.self_of_nhds
  have hy := vp.mem_flank (vp.yOf_le i hx.le)
  have he := vp.q_yOf i hx.le
  apply h.yOf_flank hv hy he (by decide)
  exact contDiffAt_infty.mpr fun n =>
    ((h.low n _ _ hy.1).regular (by rw [he]; exact neg_ne_zero.mpr hx.ne')).q

theorem yOf_high (hx : 0 ≤ x) {n : ℕ} (hn : n ≠ 0) (hs : (G s).Small i n) :
    ContDiffAt ℝ n (fun r : ℝ × ℝ => (G r.1).yOf i r.2) (s,x) := by
  have vp := hv.self_of_nhds
  have hy := vp.mem_flank (vp.yOf_le i hx)
  exact h.yOf_flank hv hy (vp.q_yOf _ hx) (by exact_mod_cast hn) (h.high _ _ _ hs hy.1).q

end SmoothAt

/-! ### Reparametrization -/

section

variable {X U : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {f : X → U} {a : X}

section

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ∞ω}

private theorem cd_prod (h : ContDiffAt ℝ k f a) (v : V) :
    ContDiffAt ℝ k (fun r : X × V => (f r.1,r.2)) (a,v) :=
  (h.comp (f := Prod.fst) _ contDiffAt_fst).prodMk contDiffAt_snd

variable {A : Type} {g : U → A} {g' : X → A} {v : V}

private theorem cd_fam (hf : ContDiffAt ℝ k f a) (he : ∀ᶠ t in 𝓝 a, g' t = g (f t))
    (F : A → V → ℝ) (h : ContDiffAt ℝ k (fun r : U × V => F (g r.1) r.2) (f a,v)) :
    ContDiffAt ℝ k (fun r : X × V => F (g' r.1) r.2) (a,v) :=
  (h.comp (f := fun r : X × V => (f r.1,r.2)) (a,v) (cd_prod hf v)).congr_of_eventuallyEq
    ((continuousAt_fst.eventually he).mono fun r hr => congrArg (F · r.2) hr)

private theorem c_fam (hf : ContDiffAt ℝ k f a) (he : ∀ᶠ t in 𝓝 a, g' t = g (f t))
    (F : A → V → ℝ) (h : ContinuousAt (fun r : U × V => F (g r.1) r.2) (f a,v)) :
    ContinuousAt (fun r : X × V => F (g' r.1) r.2) (a,v) :=
  (h.comp (f := fun r : X × V => (f r.1,r.2)) (x := (a,v)) (cd_prod hf v).continuousAt).congr
    ((continuousAt_fst.eventually he).mono fun r hr => congrArg (F · r.2) hr.symm)

end

variable {g : U → Radial} {g' : X → Radial} {n : ℕ}

theorem regularAt_comp (hf : ContDiffAt ℝ n f a) (he : ∀ᶠ t in 𝓝 a, g' t = g (f t))
    (h : Radial.RegularAt n g (f a) y) : Radial.RegularAt n g' a y where
  q := cd_fam hf he Radial.q h.q
  k := cd_fam hf he Radial.k h.k
  R := cd_fam hf he Radial.R h.R
  l := cd_fam hf he Radial.l h.l
  f z := cd_fam hf he (fun r (s : ℝ × ℝ) => r.f s.1 s.2) (h.f z)
  rad i hi u := cd_fam hf he (fun r (s : ℝ × ℝ) => r.f s.1 (√s.2) / (√s.2)^i) (h.rad i hi u)

theorem lowAt_comp (hf : ContDiffAt ℝ n f a) (he : ∀ᶠ t in 𝓝 a, g' t = g (f t))
    (h : Radial.LowAt n g (f a) y) : Radial.LowAt n g' a y where
  q := c_fam hf he Radial.q h.q
  k := c_fam hf he Radial.k h.k
  R := c_fam hf he Radial.R h.R
  l := c_fam hf he Radial.l h.l
  C := c_fam hf he Radial.C h.C
  U := c_fam hf he Radial.U h.U
  f z := c_fam hf he (fun r (s : ℝ × ℝ) => r.f s.1 s.2) (h.f z)
  f_bound := by
    obtain ⟨B,hB⟩ := h.f_bound
    refine ⟨B,?_⟩
    filter_upwards [continuousAt_fst.eventually he, (cd_prod hf y).continuousAt.eventually hB]
      with r er hr
    rw [er]; exact hr
  D := by
    obtain ⟨B,hB⟩ := h.D
    refine ⟨B,?_⟩
    filter_upwards [continuousAt_fst.eventually he, (cd_prod hf y).continuousAt.eventually hB]
      with r er hr
    rw [er]; exact hr
  regular := by
    rw [he.self_of_nhds]
    exact fun hy => regularAt_comp hf he (h.regular hy)

end

namespace SmoothAt

variable {G' : ℝ → Pair} {f : ℝ → ℝ}

theorem congr_comp (h : SmoothAt G (f s)) (hf : ContDiffAt ℝ ∞ f s)
    (he : ∀ᶠ t in 𝓝 s, G' t = G (f t)) : SmoothAt G' s := by
  have ev i : ∀ᶠ t in 𝓝 s, (G' t).rad i = (G (f t)).rad i :=
    he.mono fun _ ht => congrArg (Pair.rad · i) ht
  have cp (F : Pair → ℝ) (hF : ContDiffAt ℝ ∞ (F ∘ G) (f s)) :
      ContDiffAt ℝ ∞ (F ∘ G') s :=
    (hF.comp s hf).congr_of_eventuallyEq (he.mono fun _ ht => congrArg F ht)
  constructor
  · exact fun i => cp (Pair.c · i) (h.c i)
  · exact fun i => cp (Pair.κ · i) (h.κ i)
  · exact fun i => cp (Pair.m · i) (h.m i)
  · exact fun i => cp (Pair.ehi · i) (h.ehi i)
  all_goals rw [he.self_of_nhds]
  · exact fun i y hy hy' => cd_fam hf he (Pair.w · i) (h.w i y hy hy')
  · exact fun n i y hy =>
      lowAt_comp (g := fun t => (G t).rad i) (contDiffAt_infty.mp hf n) (ev i) (h.low n i y hy)
  · exact fun i y hy => c_fam hf he (fun p => (p.rad i).D) (h.D i y hy)
  · exact fun n i y hs hy =>
      regularAt_comp (g := fun t => (G t).rad i) (contDiffAt_infty.mp hf n) (ev i)
        (h.high n i y hs hy)

theorem comp (h : SmoothAt G (f s)) (hf : ContDiffAt ℝ ∞ f s) : SmoothAt (G ∘ f) s :=
  h.congr_comp hf (Eventually.of_forall fun _ => rfl)

theorem congr (h : SmoothAt G s) (he : G' =ᶠ[𝓝 s] G) : SmoothAt G' s :=
  congr_comp (f := id) h contDiffAt_id he

end SmoothAt

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Pair
