module

public import OAI.MathematicalPhysics.NewtonianGravity.RegCharts
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Criteria for regularized passage

In addition to basic lemmas on arcs and passage, criteria by reparametrization
and by exhibiting a regularized chart solution.
See `RegFlow` for existence, uniqueness, and the group property.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

open Set Filter Symp
open scoped RealInnerProductSpace Topology

variable {ι Z : Type} {d : ℕ}

namespace RegSys

variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {R : RegSys ι d Z} {h : ℝ}
variable {i j : ι} {c : Option ι} {x y : RegPoint ι Z} {z : Z}
variable [Fintype ι]
variable {I J : Set ℝ} {f g : ℝ → RegPoint ι Z} {a b s t : ℝ}

/-! ## Calculus across isolated exceptions -/

section exceptions

variable {good : ℝ → Prop}

private theorem finite_exceptions (hI : IsCompact I)
    (hi : ∀ t ∈ I, ∀ᶠ u in 𝓝[I] t, u ≠ t → good u) :
    {t ∈ I | ¬good t}.Finite := by
  by_contra hh
  obtain ⟨t, ht, ha⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hh hI (fun _ h => h.1)
  exact (accPt_iff_frequently.mp ha) ((eventually_nhdsWithin_iff.mp (hi t ht)).mono
    fun _ hu h => h.2.2 (hu h.2.1 h.1))

private theorem split_at_exceptions (hI : I.OrdConnected)
    (hi : ∀ t ∈ I, ∀ᶠ u in 𝓝[I] t, u ≠ t → good u)
    (P : ℝ → ℝ → Prop)
    (base : ∀ a b, Icc a b ⊆ I → a < b → (∀ t ∈ Ioo a b, good t) → P a b)
    (trans : ∀ a b c, P a b → P b c → P a c)
    (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) :
    P a b := by
  have hsub := hI.out ha hb
  have hf : {t ∈ Icc a b | ¬good t}.Finite := finite_exceptions isCompact_Icc
    (fun t ht => (hi t (hsub ht)).filter_mono (nhdsWithin_mono _ hsub))
  suffices ∀ S : Set ℝ, S.Finite → ∀ a b, Icc a b ⊆ I → a < b →
      (∀ t ∈ Ioo a b, ¬good t → t ∈ S) → P a b from
    this _ hf a b hsub hab fun t ht hbad => ⟨Ioo_subset_Icc_self ht, hbad⟩
  intro S hS
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    intro x y hxy hlt hbad
    exact base x y hxy hlt fun t ht => by_contra (hbad t ht)
  | @insert c S _ _ ih =>
    intro x y hxy hlt hbad
    by_cases hc : c ∈ Ioo x y
    · refine trans x c y ?_ ?_
      · exact ih x c ((Icc_subset_Icc_right hc.2.le).trans hxy) hc.1 fun t ht hg =>
          (hbad t ⟨ht.1, ht.2.trans hc.2⟩ hg).resolve_left ht.2.ne
      · exact ih c y ((Icc_subset_Icc_left hc.1.le).trans hxy) hc.2 fun t ht hg =>
          (hbad t ⟨hc.1.trans ht.1, ht.2⟩ hg).resolve_left ht.1.ne'
    exact ih x y hxy hlt fun t ht hg => (hbad t ht hg).resolve_left fun htc => hc (htc ▸ ht)

variable {k : ℝ → ℝ}

/-- Strict clock criterion: a continuous function on an interval is strictly
increasing if it has positive derivative apart from isolated exceptions. -/
theorem strictMonoOn_of_isolated (hI : I.OrdConnected)
    (hi : ∀ t ∈ I, ∀ᶠ u in 𝓝[I] t, u ≠ t → good u)
    (hc : ContinuousOn k I)
    (hd : ∀ t ∈ I, good t → ∃ v, 0 < v ∧ HasDerivWithinAt k v I t) :
    StrictMonoOn k I := by
  intro x hx y hy hxy
  refine split_at_exceptions hI hi (fun a b => k a < k b) ?_
    (fun _ _ _ => lt_trans) hx hy hxy
  intro a b hsub hab hgood
  refine strictMonoOn_of_deriv_pos (convex_Icc a b) (hc.mono hsub) ?_
    (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  rw [interior_Icc]
  intro t ht
  have mem : I ∈ 𝓝 t := mem_of_superset (Icc_mem_nhds ht.1 ht.2) hsub
  obtain ⟨_, hv, hd⟩ := hd t (mem_of_mem_nhds mem) (hgood t ht)
  exact (hd.hasDerivAt mem).deriv.symm ▸ hv

private theorem weak_of_isolated (hI : I.OrdConnected)
    (hi : ∀ t ∈ I, ∀ᶠ u in 𝓝[I] t, u ≠ t → good u)
    (hc : ContinuousOn k I)
    (hd : ∀ t ∈ I, good t → ∃ v, 0 ≤ v ∧ HasDerivWithinAt k v I t) :
    MonotoneOn k I := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hxy
  · exact le_rfl
  refine split_at_exceptions hI hi (fun a b => k a ≤ k b) ?_
    (fun _ _ _ => le_trans) hx hy hxy
  intro a b hsub hab hgood
  have hd' : ∀ t ∈ interior (Icc a b), ∃ v, 0 ≤ v ∧ HasDerivAt k v t := by
    rw [interior_Icc]
    intro t ht
    have mem : I ∈ 𝓝 t := mem_of_superset (Icc_mem_nhds ht.1 ht.2) hsub
    obtain ⟨_, hv, hd⟩ := hd t (mem_of_mem_nhds mem) (hgood t ht)
    exact ⟨_, hv, hd.hasDerivAt mem⟩
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b) (hc.mono hsub) ?_ ?_
    (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le
  · intro t ht
    obtain ⟨_, _, hd⟩ := hd' t ht
    exact hd.differentiableAt.differentiableWithinAt
  · intro t ht
    obtain ⟨_, hv, hd⟩ := hd' t ht
    exact hd.deriv.symm ▸ hv

private theorem const_of_isolated (hI : I.OrdConnected)
    (hi : ∀ t ∈ I, ∀ᶠ u in 𝓝[I] t, u ≠ t → good u)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hc : ContinuousOn f I)
    (hd : ∀ t ∈ I, good t → HasDerivWithinAt f 0 I t)
    (ha : a ∈ I) (hb : b ∈ I) :
    f a = f b := by
  suffices ∀ x y, x ∈ I → y ∈ I → x ≤ y → f x = f y by
    rcases le_total a b with h|h
    · exact this _ _ ha hb h
    · exact (this _ _ hb ha h).symm
  intro x y hx hy hxy
  obtain ⟨ℓ, _, hℓ⟩ := exists_dual_vector'' ℝ (f x - f y)
  have hm : MonotoneOn (ℓ ∘ f) I := by
    refine weak_of_isolated hI hi (ℓ.continuous.comp_continuousOn hc) fun t ht hg => ?_
    have he := ℓ.hasFDerivAt.comp_hasDerivWithinAt t (hd t ht hg)
    rw [map_zero] at he
    exact ⟨_, le_rfl, he⟩
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  change ℓ (f x - f y) = ‖f x - f y‖ at hℓ
  rw [← hℓ, map_sub]
  exact sub_nonpos.mpr (hm hx hy hxy)

theorem const_of_deriv_zero (hI : I.OrdConnected)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hd : ∀ t ∈ I, HasDerivWithinAt f 0 I t) (ha : a ∈ I) (hb : b ∈ I) :
    f a = f b :=
  const_of_isolated (good := fun _ => True) hI
    (fun _ _ => Eventually.of_forall fun _ _ => trivial)
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht _ => hd t ht) ha hb

end exceptions

/-! ## Arc API -/

namespace Arc

theorem mono (hf : R.Arc h f I) (hJI : J ⊆ I) : R.Arc h f J :=
  ⟨fun _ ht => hf.good (hJI ht),
    hf.continuous.mono hJI,
    fun _ ht => (hf.isolated (hJI ht)).filter_mono (nhdsWithin_mono _ hJI),
    fun _ ht ho => (hf.deriv (hJI ht) ho).mono hJI⟩

theorem congr (hf : R.Arc h f I) (he : EqOn g f I) : R.Arc h g I := by
  refine ⟨fun _ ht => (he ht).symm ▸ hf.good ht, hf.continuous.congr he, ?_, ?_⟩
  · intro t ht
    filter_upwards [hf.isolated ht, self_mem_nhdsWithin] with u hu huI
    rwa [he huI]
  · intro t ht ho
    rw [he ht] at ho ⊢
    exact (hf.deriv ht ho).congr (fun _ hu => by rw [he hu]) (by rw [he ht])

theorem shift (hf : R.Arc h f I) (a : ℝ) (he : MapsTo (fun t => t + a) J I) :
    R.Arc h (fun t => f (t + a)) J := by
  have hc : Continuous fun t => t + a := continuous_id'.add continuous_const
  refine ⟨fun _ ht => hf.good (he ht), hf.continuous.comp hc.continuousOn he, ?_, ?_⟩
  · intro t ht
    have htend := (hc.continuousWithinAt (x := t)).tendsto_nhdsWithin he
    exact (htend.eventually (hf.isolated (he ht))).mono fun u hu hut =>
      hu (fun hua => hut (add_right_cancel hua))
  · intro t ht ho
    have hd := ((hasDerivAt_id' t).add_const a).hasDerivWithinAt (s := J)
    simpa only [one_smul] using! (hf.deriv (he ht) ho).scomp (h := fun u => u + a) t hd he

theorem union (hf : R.Arc h f I) (hg : R.Arc h f J)
    (hI : IsClosed I) (hJ : IsClosed J) : R.Arc h f (I ∪ J) := by
  refine ⟨fun _ hx => hx.elim (fun ha => hf.good ha) (fun hb => hg.good hb),
    hf.continuous.union_of_isClosed hg.continuous hI hJ, ?_, ?_⟩
  · intro t _
    have aux {I : Set ℝ} (hf : R.Arc h f I) (hI : IsClosed I) :
        ∀ᶠ u in 𝓝[I] t, u ≠ t → (f u).Ordinary := by
      by_cases ht : t ∈ closure I
      · exact hf.isolated (hI.closure_subset ht)
      rw [notMem_closure_iff_nhdsWithin_eq_bot.mp ht]
      exact eventually_bot
    rw [nhdsWithin_union, eventually_sup]
    exact ⟨aux hf hI, aux hg hJ⟩
  · intro t _ ho
    have aux {I : Set ℝ} (hf : R.Arc h f I) (hI : IsClosed I) :
        HasDerivWithinAt (fun u => (f u).read none) (R.vec ((f t).read none)) I t := by
      by_cases ht : t ∈ closure I
      · exact hf.deriv (hI.closure_subset ht) ho
      exact HasFDerivWithinAt.of_notMem_closure ht
    exact (aux hf hI).union (aux hg hJ)

theorem pass (hf : R.Arc h f I) (hI : I.OrdConnected)
    (ha : a ∈ I) (hb : b ∈ I) :
    R.Pass h (f a) (f b) (b - a) := by
  have hmap : MapsTo (fun t => t + a) (uIcc 0 (b - a)) (uIcc a b) := by
    rw [mapsTo_iff_subset_preimage, preimage_add_const_uIcc, sub_self]
  exact ⟨_, hf.shift a (hmap.mono_right (hI.uIcc_subset ha hb)),
    congrArg f (zero_add _), congrArg f (sub_add_cancel _ _)⟩

theorem finite (hf : R.Arc h f I) (hI : IsCompact I) :
    {t ∈ I | ¬(f t).Ordinary}.Finite := by
  exact finite_exceptions hI fun _ ht => hf.isolated ht

/-- Useful for conservation laws along regularized trajectories. -/
theorem eq_of_deriv_zero (hf : R.Arc h f I) (hI : I.OrdConnected)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℝ → E}
    (hc : ContinuousOn k I)
    (hd : ∀ t ∈ I, (f t).Ordinary → HasDerivWithinAt k 0 I t)
    (ha : a ∈ I) (hb : b ∈ I) :
    k a = k b :=
  const_of_isolated hI (fun _ ht => hf.isolated ht) hc hd ha hb

theorem monotoneOn (hf : R.Arc h f I) (hI : I.OrdConnected)
    {k : ℝ → ℝ} (hc : ContinuousOn k I)
    (hd : ∀ t ∈ I, (f t).Ordinary → ∃ v, 0 ≤ v ∧ HasDerivWithinAt k v I t) :
    MonotoneOn k I :=
  weak_of_isolated hI (fun _ ht => hf.isolated ht) hc hd

end Arc

namespace Pass

theorem good_left (hp : R.Pass h x y t) : R.Good h x := by
  obtain ⟨_, hf, rfl, _⟩ := hp
  exact hf.good left_mem_uIcc

theorem good_right (hp : R.Pass h x y t) : R.Good h y := by
  obtain ⟨_, hf, _, rfl⟩ := hp
  exact hf.good right_mem_uIcc

theorem refl (hx : R.Good h x) : R.Pass h x x 0 := by
  refine ⟨fun _ => x, ?_, rfl, rfl⟩
  rw [uIcc_self]
  refine ⟨fun _ _ => hx, continuousOn_const, fun t ht => ?_, fun _ _ _ => ?_⟩
  · exact eventually_mem_nhdsWithin.mono fun u hu h => (h (hu.trans ht.symm)).elim
  · exact HasFDerivWithinAt.singleton

theorem symm (hp : R.Pass h x y t) : R.Pass h y x (-t) := by
  obtain ⟨_, hf, rfl, rfl⟩ := hp
  rw [← zero_sub]
  exact hf.pass ordConnected_uIcc right_mem_uIcc left_mem_uIcc

theorem mem_times (hp : R.Pass h x y t) : t ∈ R.times h x := ⟨y, hp⟩

end Pass

theorem zero_mem_times : 0 ∈ R.times h x ↔ R.Good h x :=
  ⟨fun ⟨_, hp⟩ => hp.good_left, fun hx => ⟨_, .refl hx⟩⟩

theorem uIcc_subset_times (ht : t ∈ R.times h x) :
    uIcc 0 t ⊆ R.times h x := by
  obtain ⟨_, f, hf, rfl, _⟩ := ht
  intro s hs
  rw [← sub_zero s]
  exact (hf.pass ordConnected_uIcc left_mem_uIcc hs).mem_times

theorem ordConnected_times (R : RegSys ι d Z) (h : ℝ) (x : RegPoint ι Z) :
    (R.times h x).OrdConnected := by
  refine ⟨?_⟩
  intro a ha b hb
  have h₀ : uIcc a 0 ⊆ R.times h x := by
    rw [uIcc_comm]; exact uIcc_subset_times ha
  exact Icc_subset_uIcc.trans <| uIcc_subset_uIcc_union_uIcc.trans
    (union_subset h₀ (uIcc_subset_times hb))

theorem flow_zero (hx : R.Good h x) : R.flow h 0 x = x := by
  obtain ⟨_, _, h₀, h₁⟩ := R.pass_flow (zero_mem_times.mpr hx)
  exact h₁.symm.trans h₀

variable {w : Z}

namespace PassOrd

theorem left_mem (hp : R.PassOrd z w t) : z ∈ R.ordinary := hp.1

theorem right_mem (hp : R.PassOrd z w t) : w ∈ R.ordinary := hp.2.1

theorem pass (hp : R.PassOrd z w t) : R.Pass (R.H z) (R.ofOrd z) (R.ofOrd w) t := hp.2.2

theorem energy (hp : R.PassOrd z w t) (hR : R.Valid) : R.H w = R.H z :=
  (hR.good_ofOrd_iff hp.right_mem).mp hp.pass.good_right

theorem refl (hz : z ∈ R.ordinary) : R.PassOrd z z 0 :=
  ⟨hz, hz, .refl (good_ofOrd hz)⟩

theorem symm (hp : R.PassOrd z w t) (hR : R.Valid) : R.PassOrd w z (-t) := by
  refine ⟨hp.right_mem, hp.left_mem, ?_⟩
  rw [hp.energy hR]
  exact hp.pass.symm

end PassOrd

theorem Pass.passOrd (hp : R.Pass h x y t) (hR : R.Valid)
    (hx : x.Ordinary) (hy : y.Ordinary) :
    R.PassOrd (x.read none) (y.read none) t := by
  have hl := hp.good_left
  have hr := hp.good_right
  refine ⟨hl.mem_ordinary hR hx, hr.mem_ordinary hR hy, ?_⟩
  rwa [hl.energy hR hx, hl.ofOrd_read hR hx, hr.ofOrd_read hR hy]

/-! ### Reparametrized solutions -/

/-- To prove a path gives a regularized passage, besides continuity, pointwise
membership in the energy surface, and isolation of contacts, it suffices to
verify the ordinary equations away from contact. The time `T` can be increasing
or decreasing (we require injectivity, and nonvanishing derivative at ordinary
points). -/
theorem pass_of_reparam (hI : I.OrdConnected) {T : ℝ → ℝ}
    (hT : ContinuousOn T I) (hinj : InjOn T I)
    (hf : ContinuousOn f I)
    (hg : ∀ s ∈ I, R.Good h (f s))
    (hi : ∀ s ∈ I, ∀ᶠ u in 𝓝[I] s, u ≠ s → (f u).Ordinary)
    (hd : ∀ s ∈ I, (f s).Ordinary → ∃ v ≠ 0, HasDerivWithinAt T v I s ∧
      HasDerivWithinAt (fun u => (f u).read none) (v • R.vec ((f s).read none)) I s)
    (ha : a ∈ I) (hb : b ∈ I) :
    R.Pass h (f a) (f b) (T b - T a) := by
  -- Invert the clock on the compact subinterval of interest.
  let S := uIcc a b
  have hS : S ⊆ I := hI.uIcc_subset ha hb
  let J := T '' S
  have hJ : J.OrdConnected :=
    (isPreconnected_uIcc.image T (hT.mono hS)).ordConnected
  let U := Function.invFunOn T S
  have hUS : MapsTo U J S := (surjOn_image T S).mapsTo_invFunOn
  have hUI := hUS.mono_right hS
  have hL : LeftInvOn U T S := (hinj.mono hS).leftInvOn_invFunOn
  have hR : RightInvOn U T J := (surjOn_image T S).rightInvOn_invFunOn
  have hc : ContinuousOn U J := by
    rw [continuousOn_iff_isClosed]
    intro A hA
    refine ⟨_, ((isCompact_uIcc.inter_right hA).image_of_continuousOn
      (hT.mono (inter_subset_left.trans hS))).isClosed, ?_⟩
    refine Subset.antisymm (fun t ht => ⟨⟨_, ⟨hUS ht.2, ht.1⟩, hR ht.2⟩, ht.2⟩) ?_
    rintro _ ⟨⟨u, ⟨hu, huA⟩, rfl⟩, ht⟩
    exact ⟨show U (T u) ∈ A from (hL hu).symm ▸ huA, ht⟩
  have htend : ∀ t ∈ J, Tendsto U (𝓝[J] t) (𝓝[I] (U t)) :=
    fun t ht => (hc t ht).tendsto_nhdsWithin hUI
  suffices harc : R.Arc h (fun t => f (U t)) J by
    have hp := harc.pass hJ (mem_image_of_mem T left_mem_uIcc)
      (mem_image_of_mem T right_mem_uIcc)
    rwa [hL left_mem_uIcc, hL right_mem_uIcc] at hp
  refine ⟨fun _ ht => hg _ (hUI ht), hf.comp hc hUI, ?_, ?_⟩
  · intro t ht
    filter_upwards [self_mem_nhdsWithin, (htend t ht).eventually (hi _ (hUI ht))]
      with u hu ho hne
    exact ho (fun he => hne (by rw [← hR hu, ← hR ht, he]))
  intro t ht ho
  obtain ⟨v, hv, hdT, hdf⟩ := hd _ (hUI ht) ho
  have hdu : HasDerivWithinAt U v⁻¹ J t :=
    HasFDerivWithinAt.of_local_left_inverse
      (f' := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 v hv))
      (htend t ht) hdT ht (eventually_mem_nhdsWithin.mono fun _ hu => hR hu)
  have hd := hdf.scomp t hdu hUI
  rwa [inv_smul_smul₀ hv] at hd

namespace Valid

variable (hR : R.Valid)
include hR

private theorem K_const (hI : I.OrdConnected) {g : ℝ → Z}
    (hg : ∀ s ∈ I, g s ∈ R.chartDom c)
    (hd : ∀ s ∈ I, HasDerivWithinAt g (R.XK c h (g s)) I s)
    (ha : a ∈ I) (hb : b ∈ I) :
    R.K c h (g a) = R.K c h (g b) := by
  refine const_of_deriv_zero (f := fun s => R.K c h (g s)) hI (fun s hs => ?_) ha hb
  have hk := (hR.analyticAt_K h (hg s hs)).differentiableAt.hasFDerivAt
  have hc := hk.comp_hasDerivWithinAt s (hd s hs)
  have hz : fderiv ℝ (R.K c h) (g s) (R.XK c h (g s)) = 0 :=
    eq_zero_of_neg_eq (hR.skew _ _).symm
  rwa [hz] at hc

theorem arc_ofOrd (hI : I.OrdConnected) {g : ℝ → Z}
    (hg : ∀ t ∈ I, g t ∈ R.ordinary)
    (hd : ∀ t ∈ I, HasDerivWithinAt g (R.vec (g t)) I t)
    (ha : a ∈ I) :
    R.Arc (R.H (g a)) (fun t => R.ofOrd (g t)) I := by
  refine ⟨?_, fun t ht => ?_, fun _ _ => ?_, fun t ht _ => ?_⟩
  · intro t ht
    have ck := hR.K_const (h := R.H (g a)) (c := none) hI hg
      (fun s hs => by rw [XK_none]; exact hd s hs) ht ha
    exact good_write (c := none) (hg t ht) (ck.trans (sub_self _))
  · exact (hR.analyticAt_ofOrd (hg t ht)).continuousAt.comp_continuousWithinAt
      (hd t ht).continuousWithinAt
  · exact eventually_mem_nhdsWithin.mono fun u hu _ => ordinary_ofOrd (hg u hu)
  · rw [read_ofOrd (hg t ht)]
    exact (hd t ht).congr (fun u hu => read_ofOrd (hg u hu)) (read_ofOrd (hg t ht))

theorem passOrd_of_deriv (hI : I.OrdConnected) {g : ℝ → Z}
    (hg : ∀ t ∈ I, g t ∈ R.ordinary)
    (hd : ∀ t ∈ I, HasDerivWithinAt g (R.vec (g t)) I t)
    (ha : a ∈ I) (hb : b ∈ I) :
    R.PassOrd (g a) (g b) (b - a) :=
  ⟨hg a ha, hg b hb, (hR.arc_ofOrd hI hg hd ha).pass hI ha hb⟩

private theorem isolated_clock {g : ℝ → Z}
    (hg : ∀ s ∈ I, g s ∈ R.chartDom c)
    (hd : ∀ s ∈ I, HasDerivWithinAt g (R.XK c h (g s)) I s)
    (s : ℝ) (hs : s ∈ I) :
    ∀ᶠ u in 𝓝[I] s, u ≠ s → 0 < R.clock c (g u) := by
  cases c with
  | none => exact Eventually.of_forall fun _ _ => zero_lt_one
  | some i =>
    suffices hp : ∀ᶠ u in 𝓝[I] s, u ≠ s → R.p i (g u) ≠ 0 by
      filter_upwards [hp, self_mem_nhdsWithin] with u hu huI hne
      exact (clock_pos_iff (hg u huI)).mpr (hu hne)
    have hd' : HasDerivWithinAt (fun u => R.p i (g u))
        (R.p i (R.XK (some i) h (g s))) I s :=
      ((ContinuousLinearMap.snd ℝ _ _).comp
        (R.proj i)).hasFDerivAt.comp_hasDerivWithinAt s (hd s hs)
    by_cases hp : R.p i (g s) = 0
    · have hv := hR.p_XK_ne (hg s hs) hp h
      rw [eventually_nhdsWithin_iff]
      exact (eventually_nhdsWithin_iff.mp (hd'.eventually_ne hv)).mono
        fun u hu huI hne => hu ⟨huI, hne⟩
    · exact (hd'.continuousWithinAt.tendsto.eventually_ne hp).mono fun _ h _ => h

/-- The physical clock is strictly increasing along a regularized chart solution. -/
theorem strictMonoOn_clock (hI : I.OrdConnected) {g : ℝ → Z} {T : ℝ → ℝ}
    (hg : ∀ s ∈ I, g s ∈ R.chartDom c)
    (hd : ∀ s ∈ I, HasDerivWithinAt g (R.XK c h (g s)) I s)
    (hT : ∀ s ∈ I, HasDerivWithinAt T (R.clock c (g s)) I s) :
    StrictMonoOn T I :=
  strictMonoOn_of_isolated hI (hR.isolated_clock hg hd)
    (fun s hs => (hT s hs).continuousWithinAt) fun s hs hpos => ⟨_, hpos, hT s hs⟩

/-- A regularized chart solution gives a passage, provided it starts on the
energy shell. -/
theorem pass_of_chart (hI : I.OrdConnected) {g : ℝ → Z} {T : ℝ → ℝ}
    (hg : ∀ s ∈ I, g s ∈ R.chartDom c)
    (hd : ∀ s ∈ I, HasDerivWithinAt g (R.XK c h (g s)) I s)
    (hT : ∀ s ∈ I, HasDerivWithinAt T (R.clock c (g s)) I s)
    (ha : a ∈ I) (hb : b ∈ I)
    (hk : R.K c h (g a) = 0) :
    R.Pass h (R.write c (g a)) (R.write c (g b)) (T b - T a) := by
  have hz (s) (hs : s ∈ I) := (hR.K_const hI hg hd hs ha).trans hk
  have hi := hR.isolated_clock hg hd
  refine pass_of_reparam (f := fun s => R.write c (g s))
    hI (fun s hs => (hT s hs).continuousWithinAt)
    (hR.strictMonoOn_clock hI hg hd hT).injOn ?_
    (fun s hs => good_write (hg s hs) (hz s hs)) ?_ ?_ ha hb
  · exact fun s hs => (hR.analyticAt_write (hg s hs)).continuousAt.comp_continuousWithinAt
      (hd s hs).continuousWithinAt
  · intro s hs
    filter_upwards [hi s hs, self_mem_nhdsWithin] with u hu huI hne
    exact (hR.ordinary_write_iff (hg u huI)).mpr (hu hne)
  intro s hs ho
  have hpos := (hR.ordinary_write_iff (hg s hs)).mp ho
  refine ⟨_, hpos.ne', hT s hs, ?_⟩
  cases c with
  | none =>
    rw [hR.read_write (hg s hs), clock, one_smul, ← R.XK_none h]
    exact (hd s hs).congr (fun u hu => hR.read_write (hg u hu)) (hR.read_write (hg s hs))
  | some i =>
    have he (t) (ht : t ∈ I) (hc : 0 < R.clock (some i) (g t)) :
        (R.write (some i) (g t)).read none = R.invert i (g t) := by
      have hp := (clock_pos_iff (hg t ht)).mp hc
      rw [R.write_some_ne i _ hp]
      exact read_ofOrd (hR.ordinary_invert (hg t ht) hp)
    have hp := (clock_pos_iff (hg s hs)).mp hpos
    rw [he s hs hpos, ← hR.intertwine (hg s hs) hp (hz s hs)]
    have hc := (analyticAt_invert hp).differentiableAt.hasFDerivAt
    refine (hc.comp_hasDerivWithinAt s (hd s hs)).congr_of_eventuallyEq ?_ (he s hs hpos)
    filter_upwards [hi s hs, self_mem_nhdsWithin] with u hu huI
    exact he u huI (if h : u = s then h.symm ▸ hpos else hu h)

end Valid

end RegSys
end OAI.MathematicalPhysics.NewtonianGravity
