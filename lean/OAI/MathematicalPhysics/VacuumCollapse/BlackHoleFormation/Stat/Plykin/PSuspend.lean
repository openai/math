module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Plykin.PCover
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# From plane to disk; isotopy and suspension

From a seed in the plane (quotient dynamics) we make a suspension,
providing the smooth data on the disk. The result is `suspend`.
A key trick is the "ghost": installing a miniature inverse copy away from
the trap and sources to make the isotopy straightforward.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Plykin

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function
open scoped ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open Plane

section Route
/-!
## Smooth families of diffeomorphisms, routes, linear transport

A route K to G means a smooth path of diffeomorphisms from id to
a prescribed scalar multiple of G, stationary for times near 0 and 1.
We impose support conditions separately.
-/

variable {E E' E'' : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup E''] [NormedSpace ℝ E'']

structure Family (f : ℝ → E → E') : Prop where
  good : ∀ t, Good (f t)
  smooth : ContDiff ℝ ∞ (uncurry f)
  back : ContDiff ℝ ∞ (fun p : ℝ × E' ↦ invFun (f p.1) p.2)

namespace Family

variable {f : ℝ → E → E'}

lemma make (good : ∀ t, Good (f t)) (smooth : ContDiff ℝ ∞ (uncurry f))
    (g : ℝ × E' → E) (back : ContDiff ℝ ∞ g) (right : ∀ t y, f t (g (t, y)) = y) :
    Family f := by
  have e : (fun p : ℝ × E' ↦ invFun (f p.1) p.2) = g := by
    funext p
    apply (good _).inj
    rw [(good _).right, right]
  exact ⟨good, smooth, by rw [e]; exact back⟩

lemma const [CompleteSpace E] {h : E → E'} (hh : Good h) : Family (fun _ ↦ h) :=
  ⟨fun _ ↦ hh, hh.smooth.comp contDiff_snd, hh.inverse.smooth.comp contDiff_snd⟩

lemma comp {g : ℝ → E' → E''} (hg : Family g) (hf : Family f) :
    Family (fun t ↦ g t ∘ f t) :=
  make (fun t ↦ (hg.good t).comp (hf.good t))
    (hg.smooth.comp (contDiff_fst.prodMk hf.smooth))
    _ (hf.back.comp (contDiff_fst.prodMk hg.back))
    (fun t y ↦ by
      change g t (f t (invFun (f t) (invFun (g t) y))) = y
      rw [(hf.good t).right, (hg.good t).right])

lemma inverse [CompleteSpace E] (hf : Family f) :
    Family (fun t ↦ invFun (f t)) :=
  make (fun t ↦ (hf.good t).inverse) hf.back _ hf.smooth (fun t ↦ (hf.good t).left)

lemma scale {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hn : ∀ t, a t ≠ 0) :
    Family (fun t (x : E) ↦ a t • x) :=
  make (fun t ↦ Good.scale (hn t))
    ((ha.comp contDiff_fst).smul contDiff_snd)
    _ (((ha.inv hn).comp contDiff_fst).smul contDiff_snd)
    (fun t y ↦ smul_inv_smul₀ (hn t) y)

lemma shift {b : ℝ → E} (hb : ContDiff ℝ ∞ b) : Family (fun t x ↦ x + b t) :=
  make (fun t ↦ Good.shift (b t))
    (contDiff_snd.add (hb.comp contDiff_fst))
    _ (contDiff_snd.sub (hb.comp contDiff_fst))
    (fun t y ↦ sub_add_cancel y (b t))

end Family

structure Span where
  a : ℝ
  b : ℝ
  left : 0 < a
  gap : a < b
  right : b < 1

def middle : Span := ⟨1/4, 3/4, by norm_num, by norm_num, by norm_num⟩

variable {d : Span}

structure Route (d : Span) (G : E → E) (K : ℝ → E → E) : Prop extends Family K where
  start : ∀ t, t ≤ d.a → ∀ x, K t x = x
  finish : ∀ t, d.b ≤ t → ∀ x, shrink • K t x = G x

lemma Route.final {G : E → E} {K : ℝ → E → E} (h : Route d G K)
    (t : ℝ) (ht : d.b ≤ t) : K t = K 1 := by
  funext x
  exact smul_right_injective E shrink_pos.ne'
    ((h.finish t ht x).trans (h.finish 1 d.right.le x).symm)

def step (t : ℝ) := Real.smoothTransition (2*t - 1/2)

lemma step_sm : ContDiff ℝ ∞ step := Real.smoothTransition.contDiff.comp
  ((contDiff_const.mul contDiff_id).sub contDiff_const)

lemma step_mem (t : ℝ) : step t ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma step_zero {t : ℝ} (ht : t ≤ 1/4) : step t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith only [ht])

lemma step_one {t : ℝ} (ht : 3/4 ≤ t) : step t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith only [ht])

def transport (L : E ≃L[ℝ] E') (g : E → E) : E' → E' := L ∘ g ∘ L.symm

lemma via_transport (L : E ≃L[ℝ] E') (g : E → E) (x : E) :
    transport L g (L x) = L (g x) :=
  congrArg (L ∘ g) (L.symm_apply_apply x)

lemma Expands.transport_at {g : E → E} {x : E} (h : Expands g x) (L : E ≃L[ℝ] E') :
    Expands (transport L g) (L x) := by
  obtain ⟨fix, a, ha, d⟩ := h
  refine ⟨by rw [via_transport, fix], a, ha, ?_⟩
  have d' := (L.symm_apply_apply x).symm ▸ d

  apply (L.hasFDerivAt.comp _ (d'.comp _ L.symm.hasFDerivAt)).congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  change L (a • L.symm v) = a • v
  rw [map_smul, L.apply_symm_apply]

variable {S : Set Pt} {F : Pt → Pt} {Q : Pt → E} {G : E → E}

lemma Seed.via (h : Seed S F Q G) (L : E ≃L[ℝ] E') : Seed S F (L ∘ Q) (transport L G) := by
  have sub : nonentrants (transport L G) ((L ∘ Q) '' S) ⊆ L '' nonentrants G (Q '' S) := by
    intro z hz
    obtain ⟨x, rfl⟩ := L.surjective z
    have semi : Semiconj L G (transport L G) := fun x ↦ (via_transport L G x).symm
    refine ⟨x, fun n hn ↦ hz n ?_, rfl⟩
    rw [← semi.iterate_right n x, image_comp]
    exact mem_image_of_mem L hn
  exact {
    toPlant := h.toPlant
    repeated := fun p l hl ↦ congrArg L (h.repeated p l hl)
    regularQ := fun p hp ↦ ((Good.cle L).regular _).comp (h.regularQ p hp)
    distinct := fun p hp v hv he ↦ h.distinct p hp v hv (L.injective he)
    goodG := (Good.cle L).comp (h.goodG.comp (Good.cle L.symm))
    semiconj := fun p hp ↦ (via_transport ..).trans (congrArg L (h.semiconj p hp))
    finite := (h.finite.image L).subset sub
    expands := fun z hz ↦ by
      obtain ⟨x, hx, rfl⟩ := sub hz
      exact (h.expands x hx).transport_at L
  }

lemma Route.via [CompleteSpace E] [CompleteSpace E'] {K : ℝ → E → E}
    (h : Route d G K) (L : E ≃L[ℝ] E') :
    Route d (transport L G) (fun t ↦ transport L (K t)) where
  toFamily := (Family.const (Good.cle L)).comp (h.toFamily.comp
    (Family.const (Good.cle L.symm)))
  start t ht x := by
    change L (K t (L.symm x)) = x
    rw [h.start t ht, L.apply_symm_apply]
  finish t ht x := by
    change shrink • L (K t (L.symm x)) = L (G (L.symm x))
    rw [← map_smul, h.finish t ht]

end Route

section Ghost
/-!
## A compactly supported route via ghost cancellation

We need a compactly supported isotopy, after extracting the exterior
scalar contraction from G. To avoid any isotopy classification theorem,
we insert a compressed inverse ('ghost') into a complementary gap the
dynamics will immediately transport to safety. This changes neither
the trapping dynamics nor non-entrants. Moving/compressing the ghost
from the full inverse yields the required isotopy.
-/

variable {S : Set Pt} {F : Pt → Pt} {Q : Pt → ℂ} {G : ℂ → ℂ}

/-- A closed foothold for the ghost. -/
def Gap (S : Set Pt) (Q : Pt → ℂ) (G : ℂ → ℂ) (C : Set ℂ) : Prop :=
  IsClosed C ∧ C ⊆ G ⁻¹' (Q '' S) \ (Q '' closure S)

lemma foothold (h : Seed S F Q G) : ∃ a C, Gap S Q G C ∧ C ∈ 𝓝 a := by
  let A := G ⁻¹' (Q '' S)
  let B := Q '' closure S
  have ho : IsOpen A := (h.image_open h.opened Subset.rfl).preimage h.goodG.smooth.continuous
  have hb : IsCompact B := h.image_compact
  have ne : B.Nonempty := h.nonempty.closure.image Q
  have sub : ¬ A ⊆ B := by
    intro sub
    have ob : IsOpen B := (Subset.antisymm sub h.maps) ▸ ho
    have he := IsClopen.eq_univ ⟨hb.isClosed, ob⟩ ne
    exact NoncompactSpace.noncompact_univ (X := ℂ) (he ▸ hb)

  obtain ⟨a, ha, hn⟩ := Set.not_subset.mp sub
  obtain ⟨C, hC, hc, hsub⟩ :=
    exists_mem_nhds_isClosed_subset ((ho.sdiff hb.isClosed).mem_nhds ⟨ha, hn⟩)
  exact ⟨a, C, ⟨hc, hsub⟩, hC⟩

lemma insert_seed (h : Seed S F Q G) {C : Set ℂ} (hc : Gap S Q G C)
    {g : ℂ → ℂ} (hg : Good g) (supp : ∀ x, x ∉ C → g x = x) :
    Seed S F Q (G ∘ g) := by
  have sub : nonentrants (G ∘ g) (Q '' S) ⊆ nonentrants G (Q '' S) := by
    intro x hx n
    have he : G^[n] x = (G ∘ g)^[n] x := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [iterate_succ_apply', iterate_succ_apply', ih, Function.comp_apply]
        let y := (G ∘ g)^[n] x
        have bad : G (g y) ∉ Q '' S := by
          have b := hx (n+1); rw [iterate_succ_apply'] at b; exact b
        have hn : g y ∉ C := fun h ↦ bad (hc.2 h).1
        exact congrArg G (hg.inj (supp _ hn)).symm
    exact he.symm ▸ hx n

  exact { h with
    goodG := h.goodG.comp hg
    semiconj := fun p hp ↦ by
      rw [Function.comp_apply, supp, h.semiconj p hp]
      exact fun hc' ↦ (hc.2 hc').2 ⟨p, hp, rfl⟩
    finite := h.finite.subset sub
    expands := fun z hz ↦ by
      have hn : z ∉ C := fun h ↦ (sub hz 1) (hc.2 h).1
      have he : G ∘ g =ᶠ[𝓝 z] G :=
        eventually_of_mem (hc.1.isOpen_compl.mem_nhds hn) fun _ hy ↦ congrArg G (supp _ hy)
      obtain ⟨fix, b, hb, hd⟩ := h.expands z (sub hz)
      exact ⟨he.eq_of_nhds.trans fix, b, hb, hd.congr_of_eventuallyEq he⟩ }

lemma compress {a : ℂ} {C B : Set ℂ} (hc : C ∈ 𝓝 a) (hb : IsCompact B) :
    ∃ L : ℝ → ℂ → ℂ, Family L ∧
      (∀ t, t ≤ 1/4 → L t = id) ∧
      (∀ t, 3/4 ≤ t → L t = L 1) ∧ MapsTo (L 1) B C := by
  have ev : ∀ᶠ r in 𝓝 (0:ℝ), ∀ x ∈ B, r • x + a ∈ C := by
    refine tube hb fun x _ ↦ ?_
    have ct : ContinuousAt (fun p : ℝ × ℂ ↦ p.1 • p.2 + a) (0, x) :=
      (continuousAt_id.fst.smul continuousAt_id.snd).add continuousAt_const
    exact ct.tendsto (by simpa only [zero_smul, zero_add] using hc)
  obtain ⟨r, hr, hsmall⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and
    (ev.filter_mono nhdsWithin_le_nhds)).exists

  let u (t : ℝ) := 1 - step t + step t * r
  have up (t) : u t ≠ 0 := by
    apply ne_of_gt
    rcases (step_mem t).1.eq_or_lt with hz|hp
    · simp [u, ← hz]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr (step_mem t).2) (mul_pos hp hr)
  have us : ContDiff ℝ ∞ u :=
    (contDiff_const.sub step_sm).add (step_sm.mul contDiff_const)
  let L (t : ℝ) (x : ℂ) := u t • x + step t • a
  have hL : Family L :=
    (Family.shift (step_sm.smul (contDiff_const (c := a)))).comp (Family.scale us up)
  have s1 : step 1 = 1 := step_one (by norm_num)
  refine ⟨L, hL, ?_, ?_, ?_⟩
  · intro t ht; funext x; simp [L, u, step_zero ht]
  · intro t ht; funext x; simp only [L, u, step_one ht, s1]
  · intro x hx; simpa [L, u, s1] using hsmall x hx

def copyVia (H M : ℂ → ℂ) := M ∘ invFun H ∘ invFun M

lemma copy_supp {H M : ℂ → ℂ} {B : Set ℂ} (hH : Good H) (hM : Good M)
    (supp : ∀ x, x ∉ B → H x = x) {x} (hx : x ∉ M '' B) : copyVia H M x = x := by
  have hy : invFun M x ∉ B := fun h ↦ hx ⟨_, h, hM.right x⟩
  have he : invFun H (invFun M x) = invFun M x :=
    hH.inj ((hH.right _).trans (supp _ hy).symm)
  change M (invFun H _) = x
  rw [he, hM.right]

lemma ghost (h : Seed S F Q G) {R : ℝ}
    (ext : ∀ z, R < ‖z‖ → G z = shrink • z) :
    ∃ G' K, Seed S F Q G' ∧ Route middle G' K ∧
      ∃ D, IsCompact D ∧ ∀ t x, x ∉ D → K t x = x := by
  let H (x) := shrink⁻¹ • G x
  have hH : Good H := (Good.scale (inv_ne_zero shrink_pos.ne')).comp h.goodG
  let B := Metric.closedBall (0:ℂ) R
  have hb : IsCompact B := isCompact_closedBall ..
  have supp (x) (hx : x ∉ B) : H x = x := by
    have hl : R < ‖x‖ := lt_of_not_ge (fun hm ↦ hx (Metric.mem_closedBall.mpr
      ((dist_zero_right x).trans_le hm)))
    unfold H
    rw [ext x hl, inv_smul_smul₀ shrink_pos.ne']
  obtain ⟨a, C, hc, hca⟩ := foothold h
  obtain ⟨L, hL, left, right, maps⟩ := compress hca hb
  let g (t) := copyVia H (L t)
  have hg : Family g := hL.comp ((Family.const hH.inverse).comp hL.inverse)
  let K (t) := H ∘ g t
  have new : Seed S F Q (G ∘ g 1) :=
    insert_seed h hc (hg.good 1)
      (fun _ hx ↦ copy_supp hH (hL.good 1) supp (fun hm ↦ hx (maps.image_subset hm)))
  have route : Route middle (G ∘ g 1) K := by
    refine ⟨(Family.const hH).comp hg, ?_, ?_⟩
    · intro t ht x
      change H (copyVia H (L t) x) = x
      rw [left t ht]
      change H (invFun H (invFun id x)) = x
      rw [hH.right]
      exact Good.identity.left x
    · intro t ht x
      change shrink • shrink⁻¹ • G (copyVia H (L t) x) = _
      rw [smul_inv_smul₀ shrink_pos.ne', right t ht]
      rfl
  let D := B ∪ uncurry L '' (Icc 0 1 ×ˢ B)
  refine ⟨_, _, new, route, D, hb.union ((isCompact_Icc.prod hb).image hL.smooth.continuous),
    fun t x hx ↦ ?_⟩
  have fix (s) (hs : s ∈ Icc (0:ℝ) 1) : K s x = x := by
    have hn : x ∉ L s '' B := by
      rintro ⟨y, hy, hxy⟩
      exact hx (.inr ⟨(s, y), ⟨hs, hy⟩, hxy⟩)
    exact (congrArg H (copy_supp hH (hL.good s) supp hn)).trans
      (supp x (fun hm ↦ hx (.inl hm)))
  rcases le_total t 0 with ht|ht
  · exact route.start t (ht.trans middle.left.le) x
  rcases le_total t 1 with ht'|ht'
  · exact fix t ⟨ht, ht'⟩
  · rw [route.final t (le_trans middle.right.le ht')]
    exact fix 1 ⟨zero_le_one, le_rfl⟩

end Ghost

section Suspend
open SmoothBranching
/-!
## Installation on the disk and suspension

After the ghost trick and a linear change of coordinates, we have a
route supported in a very small disk, and the trapping region is there too.
Supply the missing scalar contraction along an exponential path. Take
the generating vector field along this path; it's standard near
the endpoints, so extends periodically. Then design an autonomous
cost density, adjusting timing along the route.
-/

lemma squeeze (D : Set ℂ) (hD : IsCompact D) :
    ∃ L : ℂ ≃L[ℝ] DiskPt, ∀ z ∈ D, rad (L z) < 1/20 := by
  have eq : Module.finrank ℝ ℂ = Module.finrank ℝ DiskPt := by
    rw [← cx.toLinearEquiv.finrank_eq]
    simp [Pt, DiskPt, V, Module.finrank_prod]

  obtain ⟨E⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq eq
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z ∈ D, rad (t • E z) < 1/20 := by
    refine tube hD fun z _ ↦ ?_
    have hc : ContinuousAt (fun p : ℝ × ℂ ↦ rad (p.1 • E p.2)) (0, z) :=
      (continuous_rad.comp (continuous_fst.smul (E.continuous.comp continuous_snd))).continuousAt
    exact hc.eventually_lt_const (by dsimp only; rw [zero_smul, rad_zero]; norm_num)
  obtain ⟨t, ht, hh⟩ := ((show ∀ᶠ t in 𝓝[≠] (0:ℝ), t ≠ 0 from self_mem_nhdsWithin).and
    (he.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨Units.mk0 _ ht • E, hh⟩

variable {S : Set Pt} {F : Pt → Pt}

structure Small (d : Span) (S : Set Pt) (F : Pt → Pt) (Q : Pt → DiskPt) (G : DiskPt → DiskPt)
    (K : ℝ → DiskPt → DiskPt) : Prop where
  seed : Seed S F Q G
  route : Route d G K
  tiny : ∀ p ∈ closure S, rad (Q p) < 1/20
  supp : ∀ t x, 1/10 ≤ rad x → K t x = x

lemma small {q : Pt → ℂ} {g : ℂ → ℂ} (h : Seed S F q g) {R : ℝ}
    (ext : ∀ z, R < ‖z‖ → g z = shrink • z) : ∃ Q G K, Small middle S F Q G K := by
  obtain ⟨g', k, h', hk, D, hD, supp⟩ := ghost h ext
  obtain ⟨L, hL⟩ := squeeze _ (hD.union h.image_compact)
  refine ⟨_, _, _, h'.via L, hk.via L, (fun p hp ↦ hL _ (.inr ⟨p, hp, rfl⟩)), ?_⟩
  intro t x hx
  obtain ⟨z, rfl⟩ := L.surjective x
  have hn : z ∉ D := fun hd ↦ hx.not_gt ((hL z (.inl hd)).trans (by norm_num))
  exact (via_transport ..).trans (congrArg L (supp t z hn))

lemma separate_smooth {B U : Set DiskPt} (hb : IsClosed B) (hu : IsOpen U) (hs : B ⊆ U) :
    ∃ f : DiskPt → ℝ, ContDiff ℝ ∞ f ∧ (∀ x ∈ B, f x = 1) ∧ ∀ x, x ∉ U → f x = 0 := by
  obtain ⟨u, su, cu, pu⟩ := hu.exists_contDiff_support_eq (n := ⊤)
  obtain ⟨v, sv, cv, pv⟩ := hb.isOpen_compl.exists_contDiff_support_eq (n := ⊤)
  have nz (x) : u x + v x ≠ 0 := by
    apply ne_of_gt
    have u₀ := (pu (mem_range_self x)).1
    have v₀ := (pv (mem_range_self x)).1
    by_cases h : x ∈ B
    · exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne' u₀
        (show x ∈ support u from su.symm ▸ hs h)) v₀
    · exact add_pos_of_nonneg_of_pos u₀ (lt_of_le_of_ne' v₀
        (show x ∈ support v from sv.symm ▸ (show x ∈ Bᶜ from h)))

  refine ⟨fun x ↦ u x / (u x + v x), cu.div (cu.add cv) nz, ?_, ?_⟩
  · intro x hx
    have vz : v x = 0 := notMem_support.mp (by rwa [sv, notMem_compl_iff])
    exact (div_eq_one_iff_eq (nz x)).mpr (by rw [vz, add_zero])
  · intro x hx
    have uz : u x = 0 := notMem_support.mp (by rwa [su])
    simp only [uz, zero_div]

variable {d : Span} {Q : Pt → DiskPt} {G : DiskPt → DiskPt} {K : ℝ → DiskPt → DiskPt}

lemma marker_cost (h : Small d S F Q G K) :
    ∃ m : DiskPt → ℝ, ContDiff ℝ ∞ m ∧
      ∀ p ∈ marker 50, ∀ v ∈ marker 150, 8 ≤ m (Q v) - m (Q p) := by
  have mc (d : ℝ) (hs : marker d ⊆ S) : IsClosed (Q '' marker d) :=
    ((marker_compact d).image_of_continuousOn
      (h.seed.continuousOn.mono (hs.trans subset_closure))).isClosed
  let U := (Q '' marker 50)ᶜ
  have hu : IsOpen U := (mc 50 h.seed.marker₁).isOpen_compl
  have sub : Q '' marker 150 ⊆ U := by
    rintro _ ⟨v, hv, rfl⟩
    rintro ⟨p, hp, he⟩
    exact h.seed.distinct p hp v hv he
  obtain ⟨m, sm, one, z⟩ := separate_smooth (mc 150 h.seed.marker₂) hu sub
  exact ⟨_, (contDiff_const (c := (8:ℝ))).mul sm, fun p hp v hv ↦ by
    change 8 ≤ 8 * m (Q v) - 8 * m (Q p)
    rw [one _ ⟨v, hv, rfl⟩, z _ (fun hc ↦ hc ⟨p, hp, rfl⟩), mul_one, mul_zero, sub_zero]⟩

section Period

variable {E : Type}

def edge (d : Span) : Set ℝ := {t | t < d.a ∨ d.b < t}
def repeatTime (f : ℝ → DiskPt → E) := fun t ↦ f (Int.fract t)

lemma repeat_period (f : ℝ → DiskPt → E) : Periodic (repeatTime f) 1 :=
  fun t ↦ congrArg f (Int.fract_add_one t)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma repeat_smooth {f : ℝ → DiskPt → E} (sm : ContDiff ℝ ∞ (uncurry f))
    (g : DiskPt → E) (bd : ∀ t ∈ edge d, f t = g) :
    ContDiff ℝ ∞ (uncurry (repeatTime f)) ∧ ∀ t ∈ Icc 0 1, repeatTime f t = f t := by
  have wide {t : ℝ} (h : t ∈ Icc 0 1) : t ∈ Ioo (d.b-1) (1+d.a) :=
    ⟨lt_of_lt_of_le (sub_neg.mpr d.right) h.1, h.2.trans_lt (lt_add_of_pos_right _ d.left)⟩
  have he (t : ℝ) (h : t ∈ Ioo (d.b-1) (1+d.a)) : f (Int.fract t) = f t := by
    rcases lt_or_ge t 0 with ht|ht
    · have h₁ : d.b < t+1 := sub_lt_iff_lt_add.mp h.1
      have hs : Int.fract (t+1) = t+1 := Int.fract_eq_self.mpr
        ⟨(d.left.trans (d.gap.trans h₁)).le, add_lt_of_neg_left _ ht⟩
      rw [← Int.fract_add_one t, hs, bd _ (.inr h₁), bd t (.inl (ht.trans d.left))]
    rcases lt_or_ge t 1 with hl|hl
    · exact congrArg f (Int.fract_eq_self.mpr ⟨ht, hl⟩)
    · have h₂ : t-1 < d.a := sub_lt_iff_lt_add'.mpr h.2
      have hs : Int.fract (t-1) = t-1 := Int.fract_eq_self.mpr
        ⟨sub_nonneg.mpr hl, h₂.trans (d.gap.trans d.right)⟩
      rw [← Int.fract_sub_one t, hs, bd _ (.inl h₂), bd t (.inr (d.right.trans_le hl))]

  refine ⟨contDiff_iff_contDiffAt.mpr (fun x ↦ ?_), fun t ht ↦ he t (wide ht)⟩
  let n := ⌊x.1⌋
  have hx : x.1 - n ∈ Ioo (d.b-1) (1+d.a) :=
    wide (t := Int.fract x.1) ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have sd : ContDiff ℝ ∞ (fun y : ℝ × DiskPt ↦ y.1 - n) := contDiff_fst.sub contDiff_const
  apply (sm.comp (sd.prodMk contDiff_snd)).contDiffAt.congr_of_eventuallyEq
  have ev : ∀ᶠ y : ℝ × DiskPt in 𝓝 x, y.1 - n ∈ Ioo (d.b-1) (1+d.a) :=
    sd.continuous.continuousAt (isOpen_Ioo.mem_nhds hx)
  exact ev.mono fun y hy ↦ by
    change f (Int.fract y.1) y.2 = f (y.1 - n) y.2
    rw [← Int.fract_sub_intCast y.1 n, he _ hy]

end Period

def rate := -Real.log shrink

lemma rate_pos : 0 < rate :=
  neg_pos.mpr (Real.log_neg shrink_pos (shrink_lt.trans (by norm_num)))

def factor (t : ℝ) := Real.exp (-rate*t)

lemma factor_pos (t) : 0 < factor t := Real.exp_pos _

lemma factor_le {t} (ht : 0 ≤ t) : factor t ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr rate_pos.le) ht)

lemma factor_zero : factor 0 = 1 := by rw [factor, mul_zero, Real.exp_zero]

lemma factor_one : factor 1 = shrink := by
  rw [factor, mul_one, rate, neg_neg, Real.exp_log shrink_pos]

lemma factor_strand (t) (x : DiskPt) :
    HasDerivAt (fun s ↦ factor s • x) (-rate • factor t • x) t := by
  rw [smul_smul, mul_comm]
  have h : HasDerivAt (fun s ↦ -rate*s) (-rate) t := by
    simpa only [mul_one, id_eq] using (hasDerivAt_id t).const_mul (-rate)
  exact h.exp.smul_const x

def path (K : ℝ → DiskPt → DiskPt) (t : ℝ) (x : DiskPt) := factor t • K t x

def velocity (K : ℝ → DiskPt → DiskPt) (t : ℝ) (y : DiskPt) :=
  fderiv ℝ (uncurry (path K)) (t, invFun (path K t) y) (1, 0)

namespace Small

variable (h : Small d S F Q G K)
include h

lemma family : Family (path K) :=
  let sm : ContDiff ℝ ∞ factor := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  (Family.scale sm (fun t ↦ (factor_pos t).ne')).comp h.route.toFamily

lemma vel_sm : ContDiff ℝ ∞ (uncurry (velocity K)) :=
  ((h.family.smooth.fderiv_right (by simp : (∞:ℕ∞ω) + 1 ≤ ∞)).comp
    (contDiff_fst.prodMk h.family.back)).clm_apply contDiff_const

lemma vel (t) (x) :
    HasDerivAt (fun s ↦ path K s x) (velocity K t (path K t x)) t := by
  rw [velocity, (h.family.good t).left]
  have hf := (h.family.smooth.contDiffAt (x := (t, x))).differentiableAt (by simp)
  exact hf.hasFDerivAt.comp_hasDerivAt (f := fun s ↦ (s, x)) t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

lemma vel_fixed (t x) (he : ∀ᶠ s in 𝓝 t, K s x = K t x) :
    velocity K t (path K t x) = -rate • path K t x := by
  apply (h.vel t x).unique
  exact (factor_strand t (K t x)).congr_of_eventuallyEq (he.mono fun s hs ↦ congrArg _ hs)

lemma vel_bd (t) (ht : t ∈ edge d) : velocity K t = (-rate • ·) := by
  funext y
  obtain ⟨x, rfl⟩ := (h.family.good t).surj y
  apply h.vel_fixed
  rcases ht with ht|ht
  · exact eventually_of_mem (gt_mem_nhds ht) fun s hs ↦
      (h.route.start s (le_of_lt hs) x).trans (h.route.start t ht.le x).symm
  · exact eventually_of_mem (lt_mem_nhds ht) fun s hs ↦
      congrFun ((h.route.final s (le_of_lt hs)).trans (h.route.final t ht.le).symm) x

lemma fixed (t x) (hx : 1/10 ≤ rad (K t x)) : K t x = x :=
  (h.route.good t).inj (h.supp t _ hx)

lemma outer (t : ℝ) (ht : 0 ≤ t) (x) (hx : 1/10 ≤ rad (path K t x)) :
    1/10 ≤ rad x := by
  rw [path, rad_smul, abs_of_pos (factor_pos t)] at hx
  have hu := hx.trans (mul_le_of_le_one_left (rad_nonneg _) (factor_le ht))
  rwa [← h.fixed t x hu]

lemma inward (x) (hx : x ∈ disk) : rad (G x) ≤ 1/4 := by
  have hk : rad (K 1 x) ≤ 1 := by
    rcases le_total (1/10) (rad (K 1 x)) with hh|hh
    · rw [h.fixed _ _ hh]; exact hx
    · exact hh.trans (by norm_num)
  rw [← h.route.finish 1 d.right.le, rad_smul, abs_of_pos shrink_pos]
  exact ((mul_le_of_le_one_right shrink_pos.le hk).trans shrink_lt.le).trans (by norm_num)

end Small

/-!
### Autonomous cost density

To prescribe a desired turn cost on the trap up to an additive
constant and small error, we schedule the compact isotopy very late,
so that the cost mainly sees the exponential contraction path.
On such paths we can approximately solve for an autonomous density
by a telescoping sum and the fundamental theorem of calculus.
-/

lemma potential {m : DiskPt → ℝ} (hm : ContDiff ℝ ∞ m) :
    ∃ u : DiskPt → ℝ, ContDiff ℝ ∞ u ∧ ∀ x, rad x ≤ 1/20 →
      |(u (shrink • x) - u x) - (m x - m 0)| ≤ 1 := by
  have ev : ∀ᶠ r in 𝓝 (0:ℝ), ∀ x ∈ {x : DiskPt | rad x ≤ 1/20}, |m 0 - m (r • x)| < 1 := by
    refine tube (isCompact_rad_le _) fun x _ ↦ ?_
    have hc : Continuous (fun p : ℝ × DiskPt ↦ |m 0 - m (p.1 • p.2)|) :=
      (continuous_const.sub (hm.continuous.comp (continuous_fst.smul continuous_snd))).abs
    exact hc.continuousAt.eventually_lt_const (by simp)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one shrink_pos.le (shrink_lt.trans (by norm_num))
  obtain ⟨N, hN⟩ := (ht.eventually ev).exists

  let u (x) := -(∑ i ∈ Finset.range N, m (shrink^i • x))
  refine ⟨u, ?_, fun x hx ↦ ?_⟩
  · unfold u
    apply ContDiff.neg
    exact ContDiff.sum fun i _ ↦ hm.comp ((contDiff_const (c := shrink^i)).smul contDiff_id)
  have tel : u (shrink • x) - u x = m x - m (shrink^N • x) := by
    unfold u
    rw [neg_sub_neg, ← Finset.sum_sub_distrib]
    simpa only [pow_succ, mul_smul, pow_zero, one_smul] using
      Finset.sum_range_sub' (fun i ↦ m (shrink^i • x)) N
  rw [tel, sub_sub_sub_cancel_left]
  exact (hN x hx).le

open intervalIntegral

lemma density {m : DiskPt → ℝ} (hm : ContDiff ℝ ∞ m) :
    ∃ q : DiskPt → ℝ, ContDiff ℝ ∞ q ∧ (∀ x, 1/10 ≤ rad x → q x = 0) ∧
      ∀ x, rad x ≤ 1/20 →
        |(∫ t in (0:ℝ)..1, q (factor t • x)) - (m x - m 0)| ≤ 1 := by
  obtain ⟨u, hu, err⟩ := potential hm
  obtain ⟨b, hb, inner, outer⟩ := separate_smooth
    (isCompact_rad_le (1/20)).isClosed (isOpen_lt continuous_rad continuous_const)
    (fun x hx ↦ (show rad x ≤ 1/20 from hx).trans_lt (by norm_num : (1:ℝ)/20 < 1/10))
  let q x := b x * fderiv ℝ u x (-rate • x)
  have hq : ContDiff ℝ ∞ q :=
    hb.mul ((hu.fderiv_right (by simp : (∞:ℕ∞ω) + 1 ≤ ∞)).clm_apply
      ((contDiff_const (c := -rate)).smul contDiff_id))
  refine ⟨q, hq, fun x hx ↦ by unfold q; rw [outer x hx.not_gt, zero_mul], fun x hx ↦ ?_⟩
  have hd (t) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun s ↦ u (factor s • x)) (q (factor t • x)) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have hr : rad (factor t • x) ≤ 1/20 := by
      rw [rad_smul, abs_of_pos (factor_pos t)]
      exact (mul_le_of_le_one_left (rad_nonneg _) (factor_le ht.1)).trans hx
    unfold q
    rw [inner _ hr, one_mul]
    exact ((hu.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t (factor_strand t x)
  have hc : Continuous (fun t ↦ q (factor t • x)) :=
    hq.continuous.comp (continuous_iff_continuousAt.mpr fun t ↦
      (factor_strand t x).continuousAt)
  rw [integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable ..), factor_zero, factor_one,
    one_smul]
  exact err x hx

lemma Small.delay (h : Small d S F Q G K) (c : Span) : ∃ k, Small c S F Q G k := by
  let θ (t : ℝ) := (t - c.a) / (c.b - c.a)
  have hp := sub_pos.mpr c.gap
  have sm : ContDiff ℝ ∞ θ := (contDiff_id.sub contDiff_const).div_const _
  let k t := K (θ t)
  have hf : Family k :=
    ⟨fun _ ↦ h.route.good _, h.route.smooth.comp ((sm.comp contDiff_fst).prodMk contDiff_snd),
      h.route.back.comp ((sm.comp contDiff_fst).prodMk contDiff_snd)⟩
  refine ⟨k, h.seed, ⟨hf, ?_, ?_⟩, h.tiny, fun t ↦ h.supp (θ t)⟩
  · intro t ht
    have hθ : θ t ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hp.le
    exact h.route.start _ (hθ.trans d.left.le)
  · intro t ht
    have hθ : 1 ≤ θ t :=
      (one_le_div hp).mpr (sub_le_sub_right ht _)
    exact h.route.finish _ (d.right.le.trans hθ)

lemma late (C : ℝ) :
    ∃ c : Span, ∀ f g : ℝ → ℝ, Continuous f → Continuous g →
      (∀ t, t ≤ c.a → f t = g t) → (∀ t, ‖f t - g t‖ ≤ C) →
      |(∫ t in (0:ℝ)..1, f t) - (∫ t in (0:ℝ)..1, g t)| ≤ 1 := by
  have hc : Continuous (fun a ↦ C * |1 - a|) :=
    continuous_const.mul (continuous_const.sub continuous_id).abs
  have he : ∀ᶠ a in 𝓝[<] (1:ℝ), C * |1 - a| < 1 :=
    (hc.continuousAt.eventually_lt_const (by simp)).filter_mono nhdsWithin_le_nhds
  have hi : ∀ᶠ a in 𝓝[<] (1:ℝ), a ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨a, ⟨ha, ha'⟩, hs⟩ := (hi.and he).exists
  obtain ⟨b, hb, hb'⟩ := exists_between ha'
  refine ⟨⟨a, b, ha, hb, hb'⟩, fun f g hf hg eq bound ↦ ?_⟩
  have z : (∫ t in (0:ℝ)..a, f t - g t) = 0 := by
    rw [integral_congr (g := fun _ ↦ 0), integral_zero]
    rw [uIcc_of_le ha.le]
    exact fun t ht ↦ sub_eq_zero.mpr (eq t ht.2)
  have cg : Continuous (fun t ↦ f t - g t) := hf.sub hg
  rw [← integral_sub (hf.intervalIntegrable ..) (hg.intervalIntegrable ..),
    ← integral_add_adjacent_intervals (cg.intervalIntegrable 0 a)
      (cg.intervalIntegrable a 1), z, zero_add]
  exact (norm_integral_le_of_norm_le_const fun t _ ↦ bound t).trans hs.le

lemma make_target (h₀ : Small d S F Q G K) : ∃ T : Target, Ready S F Q T.turn := by
  obtain ⟨m, sm, mgap⟩ := marker_cost h₀
  obtain ⟨q, hq, outer, err⟩ := density sm
  obtain ⟨C, bound⟩ := (isCompact_rad_le (1/10)).exists_bound_of_continuousOn
    hq.continuous.continuousOn
  have bd (x) : ‖q x‖ ≤ max C 0 := by
    rcases le_total (rad x) (1/10) with hx|hx
    · exact (bound x hx).trans (le_max_left ..)
    · rw [outer x hx, norm_zero]; exact le_max_right ..
  obtain ⟨c, tail⟩ := late (max C 0 + max C 0)
  obtain ⟨k, h⟩ := h₀.delay c
  let cost x := ∫ t in (0:ℝ)..1, q (path k t x)
  have close (x) (hx : rad x ≤ 1/20) : |cost x - (m x - m 0)| ≤ 1 + 1 := by
    refine (abs_sub_le _ _ _).trans (add_le_add ?_ (err x hx))
    apply tail
    · exact hq.continuous.comp (h.family.smooth.continuous.comp
        (continuous_id.prodMk continuous_const))
    · exact hq.continuous.comp (continuous_iff_continuousAt.mpr fun t ↦
        (factor_strand t x).continuousAt)
    · intro t ht
      dsimp only [path]
      rw [h.route.start t ht]
    · exact fun t ↦ (norm_sub_le ..).trans (add_le_add (bd _) (bd _))

  obtain ⟨vsm, veq⟩ := repeat_smooth h.vel_sm _ h.vel_bd
  have out (t y) (ht : 0 ≤ t) (hy : 1/10 ≤ rad y) :
      velocity k t y = (-rate) • y := by
    obtain ⟨x, rfl⟩ := (h.family.good t).surj y
    have hx := h.outer t ht x hy
    exact h.vel_fixed _ _ (Eventually.of_forall fun s ↦
      (h.supp s x hx).trans (h.supp t x hx).symm)
  let T : Target := {
    X := repeatTime (velocity k)
    q := q
    smoothX := vsm
    smoothq := hq
    periodicX := repeat_period _
    rate := rate
    rate_pos := rate_pos
    outside := fun t y hy ↦ ⟨out _ y (Int.fract_nonneg t) hy, outer y hy⟩
    path := path k
    smooth := h.family.smooth
    start := fun x ↦ by rw [path, factor_zero, one_smul, h.route.start 0 c.left.le]
    evolves := fun t ht x ↦ by rw [veq t ht]; exact h.vel t x
    turn := ⟨G, cost⟩
    endpoint := by
      funext x
      rw [path, factor_one]
      exact h.route.finish 1 c.right.le x
    integrated := fun _ ↦ rfl
    tol := 1
    tol_pos := one_pos
  }
  refine ⟨T, h.seed, (fun p hp ↦ (h.tiny p hp).le.trans (by norm_num)), h.inward, ?_⟩
  intro p hp v hv
  change 1 ≤ cost (Q v) - cost (Q p)
  have cp := abs_le.mp (close _ (h.tiny p (subset_closure (h.seed.marker₁ hp))).le)
  have cv := abs_le.mp (close _ (h.tiny v (subset_closure (h.seed.marker₂ hv))).le)
  linarith only [cp.2, cv.1, mgap p hp v hv]

public lemma suspend {q : Pt → ℂ} {g : ℂ → ℂ} (h : Seed S F q g) {R : ℝ}
    (ext : ∀ z, R < ‖z‖ → g z = shrink • z) :
    ∃ Q, ∃ T : Target, Ready S F Q T.turn :=
  let ⟨Q, _, _, hs⟩ := small h ext
  ⟨Q, make_target hs⟩

end Suspend

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Plykin
