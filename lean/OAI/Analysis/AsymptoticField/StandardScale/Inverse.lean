module

public import OAI.Analysis.AsymptoticField.StandardScale.Param
import OAI.Analysis.AsymptoticField.OpenImage
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Inversion at standard scale

We prove an inverse function theorem on standard neighborhoods, via
contraction on compact balls after normalization (minimize scalar residual),
open-image descent of regularity, then jet estimates for implicit solutions.
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace StandardScale
open Set Filter

variable [Scale]
variable {X X₀ : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [Model X (fun _ => X₀)] [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
  [ModelNorm X (fun _ => X₀)] [FiniteDimensional ℝ X₀]
variable {Y Y₀ : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  [Model Y (fun _ => Y₀)] [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
  [ModelNorm Y (fun _ => Y₀)] [FiniteDimensional ℝ Y₀]

open Function
open scoped Topology FastNormed FastCol FastAv

variable {x : X}

section
omit [FiniteDimensional ℝ X₀]

theorem fixed_point_cmag {S : Set X} {f : X → X}
    (hs : KSet S) (hne : S.Nonempty) (hf : NearlyInternalOn f S) (hm : MapsTo f S S)
    (h : ∀ y ∈ S, ∀ z ∈ S, y ≠ z → cmag (f y - f z) < cmag (y - z)) :
    ∃ y ∈ S, f y = y := by
  obtain ⟨y, hy, hmin⟩ := hs.exists_isMinOn hne (ni_cmag.after (hf.sub NearlyInternalOn.id))
  exact ⟨y, hy, by_contra fun hn => (h _ (hm hy) _ hy hn).not_ge (hmin (hm hy))⟩

/-- Solve `f y = z` near `x` from strict contraction bounds on id-f. -/
theorem solve_half {r : 𝓡} (hr : 0 ≤ r) {f : X → X} {z : X}
    (hf : NearlyInternalOn f {y | cmag (y - x) ≤ r})
    (h : ∀ y, cmag (y - x) ≤ r → ∀ w, cmag (w - x) ≤ r →
      cmag (y - f y - (w - f w)) ≤ cmag (y - w) / 2)
    (hz : cmag (z - f x) < r / 2) :
    ∃ y, cmag (y - x) < r ∧ f y = z := by
  have hx : cmag (x - x) ≤ r := by simpa
  let F y := y - f y + z
  have lip y (hy : cmag (y - x) ≤ r) w (hw : cmag (w - x) ≤ r) :
      cmag (F y - F w) ≤ cmag (y - w) / 2 := by
    unfold F; rw [add_sub_add_right_eq_sub]; exact h _ hy _ hw
  have hm y (hy : cmag (y - x) ≤ r) : cmag (F y - x) < r := by
    rw [← sub_add_sub_cancel (F y) (F x) x]
    have hx' : F x - x = z - f x := by simp [F, sub_add_eq_add_sub, sub_right_comm]
    refine (cmag_add_le ..).trans_lt ((add_lt_add_of_le_of_lt
      ((lip y hy x hx).trans (div_le_div_of_nonneg_right hy zero_le_two))
      ?_).trans_eq (add_halves r))
    exact hx'.symm ▸ hz
  obtain ⟨y, hy, e⟩ := fixed_point_cmag (kSet_cmag_ball x r) ⟨x, hx⟩
    ((NearlyInternalOn.id.sub hf).add (.const z)) (fun y hy => (hm y hy).le)
    (fun _ hy _ hw hn => (lip _ hy _ hw).trans_lt
      (half_lt_self (cmag_pos.mpr (sub_ne_zero.mpr hn))))
  refine ⟨y, e ▸ hm y hy, Eq.symm ?_⟩
  simpa [sub_add_eq_add_sub, sub_eq_iff_eq_add] using e

private theorem lower_of_half {x y : X} (h : cmag (x - y) ≤ cmag x / 2) :
    cmag x ≤ cmag y + cmag y := by
  have h1 : cmag x ≤ cmag x / 2 + cmag y := calc
    _ = cmag (x - y + y) := by rw [sub_add_cancel]
    _ ≤ _ := (cmag_add_le ..).trans (add_le_add_left h _)
  have h2 : cmag x / 2 ≤ cmag y := by
    exact le_of_add_le_add_left (by rw [add_halves]; exact h1)
  exact h1.trans (add_le_add_left h2 _)

private theorem zero_of_lower {x y : X} (h : cmag x ≤ cmag y + cmag y) (hy : y = 0) :
    x = 0 :=
  cmag_eq_zero.mp (le_antisymm (by simpa [hy] using h) (cmag_nonneg _))

end

/-- Inverse germ on standard neighborhoods. -/
def AvInverse (f : X → Y) (x : X) : Prop :=
  ∃ g : Y → X, AvMapAt g (f x) ∧
    (∀ᶠ y in aNhd x, g (f y) = y) ∧ (∀ᶠ z in aNhd (f x), f (g z) = z)

omit [FiniteDimensional ℝ X₀] [FiniteDimensional ℝ Y₀] in
theorem avInverse_of_image {f : X → Y} {U : Set X}
    (hf : RegularOn f U) (ho : OpenRep U)
    (ha : ∀ y ∈ U, AvMapAt f y)
    (hd : ∀ y ∈ U, Bijective (fderiv 𝓡 f y))
    (hl : ∀ y ∈ U, ∀ d, Limited (fderiv 𝓡 f y d) → Limited d)
    (hi : InjOn f U) (hx : U ∈ aNhd x) (him : f '' U ∈ aNhd (f x)) :
    AvInverse f x := by
  let g := invFunOn f U
  have hg : LeftInvOn g f U := hi.leftInvOn_invFunOn
  have hb := hg.rightInvOn_image
  have hr := hf.leftInv ho hd hg
  refine ⟨g, ⟨⟨_, him, hr⟩, ?_⟩, eventually_of_mem hx fun _ h => hg h,
    eventually_of_mem him fun _ h => hb h⟩
  filter_upwards [aNhd_eventually him] with z hz
  have hm : g z ∈ U := hg.mapsTo Subset.rfl (mem_of_aNhd hz)
  have hn := nhds_le_aNhd _ hz
  exact vjet_map_of_comp (v := .arch) (A := 1) (hr.regAt hn) (ha _ hm).jetNorm
    ((PositiveOrderJetBound.id limited_zero Subset.rfl).congr (eventually_of_mem hn fun _ h => hb h))
    (hl _ hm)

private theorem fixed_half (a : ℝ) : fixed (a / 2) = fixed a / 2 := by
  rw [fixed_div, ← one_add_one_eq_two, fixed_add, fixed_one, one_add_one_eq_two]

private theorem small_deriv {g : X → X} (hg : AvMapAt g x) (hd : fderiv 𝓡 g x = 0) :
    ∀ᶠ y in aNhd x, ∀ d, cmag (fderiv 𝓡 g y d) ≤ 1 / 2 * cmag d := by
  have unit : ∀ᶠ y in aNhd x, ∀ d, cmag d ≤ 1 → cmag (fderiv 𝓡 g y d) ≤ 1 / 2 := by
    refine (aCompact_cmag limited_one).uniform_aNhd fun d h => ?_
    have t := (hg.tangent (limited_unit h)).tendsto
    filter_upwards [t (cmag_mem_aNhd _ (half_pos zero_lt_one))] with p hp
    rw [mem_preimage, mem_ofPred, cdir_apply, cdir_apply, hd, zero_apply, sub_zero,
      fixed_half, fixed_one] at hp
    exact hp.le
  exact unit.mono fun _ h => cmag_linear_unit _ h

theorem avInverse_normalized {f : X → X}
    (hf : AvMapAt f x) (hd : fderiv 𝓡 f x = .id 𝓡 X) : AvInverse f x := by
  obtain ⟨V, hV, hr⟩ := hf.around
  let g y := y - f y
  have d y (h : AvMapAt f y) : fderiv 𝓡 g y = .id 𝓡 X - fderiv 𝓡 f y :=
    ((hasFDerivAt_id _).sub h.reg.diff.hasFDerivAt).fderiv
  have dg : fderiv 𝓡 g x = 0 := by rw [d x hf, hd, sub_self]
  obtain ⟨r, hp, hsub⟩ := (aNhd_basis_closed x).mem_iff.mp
    (inter_mem hV (hf.eventually.and (small_deriv (.sub .id hf) dg)))
  let C := {y | cmag (y - x) ≤ fixed r}
  let U := {y | cmag (y - x) < fixed r}
  have sub : U ⊆ C := fun _ h => le_of_lt h
  have reg : RegularOn f C := hr.mono (fun _ hy => (hsub hy).1)
  have lip y (hy : y ∈ C) z (hz : z ∈ C) :
      cmag (g y - g z) ≤ cmag (y - z) / 2 := by
    rw [← one_div_mul_eq_div]
    exact cmag_line_le (NearlyInternalOn.id.sub reg.ni)
      (fun _ h => differentiableAt_id.sub (hsub h).2.1.reg.diff)
      (fun _ h => (hsub h).2.2) (convex_cmag_ball ..) hy hz
  have bound y (hy : y ∈ U) v :
      cmag v ≤ cmag (fderiv 𝓡 f y v) + cmag (fderiv 𝓡 f y v) := by
    apply lower_of_half
    have h := (hsub (sub hy)).2.2 v
    rwa [d y (hsub (sub hy)).2.1, one_div_mul_eq_div] at h
  refine avInverse_of_image (reg.mono sub) (openRep_cball ..)
    (fun _ hy => (hsub (sub hy)).2.1) ?_ ?_ ?_ (cmag_mem_aNhd x hp) ?_
  · have := av_finite X
    intro y hy
    have hi : Injective (fderiv 𝓡 f y) := (injective_iff_map_eq_zero _).mpr
      (fun d => zero_of_lower (bound _ hy d))
    exact ⟨hi, (LinearMap.injective_iff_surjective (f := (fderiv 𝓡 f y).toLinearMap)).mp hi⟩
  · intro y hy d h
    exact (VScale.arch.of_le (cmag_nonneg _) (bound y hy d)).trans (VScale.le.add h h)
  · intro y hy z hz e
    exact sub_eq_zero.mp (zero_of_lower (lower_of_half (by
      rw [sub_sub_sub_comm]
      exact lip y (sub hy) z (sub hz))) (sub_eq_zero.mpr e))
  · filter_upwards [cmag_mem_aNhd (f x) (half_pos hp)] with z hz
    exact solve_half (fixed_pos_iff.mpr hp).le reg.ni lip (by rw [← fixed_half]; exact hz)

/-- Surjective on limited vectors. -/
def AvOnto (L : X →L[𝓡] Y) : Prop := ∀ d, Limited d → ∃ e, Limited e ∧ L e = d

omit [NormedSpace ℝ X₀] [ModelNorm X fun _ => X₀]
    [FiniteDimensional ℝ X₀] [FiniteDimensional ℝ Y₀] in
theorem AvOnto.surj {L : X →L[𝓡] Y} (h : AvOnto L) : Surjective L := by
  intro d
  obtain ⟨u, hu, he⟩ := cmag_scale_unit d
  obtain ⟨e, _, he'⟩ := h u (limited_unit hu)
  exact ⟨cmag d • e, by rw [L.map_smul, he', he]⟩

theorem AvOnto.bij {L : X →L[𝓡] X} (h : AvOnto L) : Bijective L := by
  have := av_finite X
  exact ⟨(LinearMap.injective_iff_surjective (f := L.toLinearMap)).mpr h.surj, h.surj⟩

theorem AvOnto.limited {L : X →L[𝓡] X} (h : AvOnto L) {d : X} (hd : Limited (L d)) :
    Limited d := by
  obtain ⟨_, he, he'⟩ := h _ hd
  exact h.bij.1 he' ▸ he

theorem AvOnto.exists_left {L : X →L[𝓡] X} (h : AvOnto L) :
    ∃ K : X →L[𝓡] X, Injective K ∧ LeftInverse K L ∧ ∀ y, Limited y → Limited (K y) := by
  have := av_finite X
  let e := (LinearEquiv.ofBijective L.toLinearMap h.bij).toContinuousLinearEquiv
  exact ⟨e.symm, e.symm.injective, e.symm_apply_apply,
    fun y hy => h.limited ((e.apply_symm_apply y).symm ▸ hy)⟩

/-- Local inversion at a point of standard-scale nondegeneracy. -/
theorem av_inverse {f : X → X}
    (hf : AvMapAt f x) (hd : AvOnto (fderiv 𝓡 f x)) :
    AvInverse f x := by
  obtain ⟨K, hi, hleft, hK⟩ := hd.exists_left
  have eq : fderiv 𝓡 (fun y => K (f y)) x = .id 𝓡 X := by
    refine (K.hasFDerivAt.comp x hf.reg.diff.hasFDerivAt).fderiv.trans ?_
    exact ContinuousLinearMap.ext hleft
  obtain ⟨g, hg, hl, hr⟩ := avInverse_normalized (hf.clm K hK) eq
  have aK : AvMapAt (fun y => K y) (f x) := AvMapAt.id.clm K hK
  exact ⟨_, aK.thenMap hg, hl, (aK.tendsto.eventually hr).mono fun _ h => hi h⟩

theorem av_inverse_param {f : X × Y → Y} {p : X × Y}
    (hf : AvMapAt f p)
    (hd : ∀ d, Limited d → ∃ e, Limited e ∧ fderiv 𝓡 f p (0, e) = d) :
    ∃ g : X × Y → Y, AvMapAt g (p.1, f p) ∧
      (∀ᶠ q in aNhd p, g (q.1, f q) = q.2) ∧
      (∀ᶠ q in aNhd (p.1, f p), f (q.1, g q) = q.2) := by
  have ha : AvOnto (fderiv 𝓡 (fun q => (q.1, f q)) p) := by
    rw [(hasFDerivAt_fst.prodMk hf.reg.diff.hasFDerivAt).fderiv]
    rintro ⟨x, y⟩ hl
    obtain ⟨e, he, he'⟩ := hd _ (hl.snd.sub (hf.fderiv (hl.fst.prod limited_zero)))
    refine ⟨(x, e), hl.fst.prod he, ?_⟩
    rw [ContinuousLinearMap.prod_apply]
    refine Prod.ext rfl ?_
    change fderiv 𝓡 f p (x, e) = y
    have : (x, e) = (x, (0 : Y)) + (0, e) := Prod.ext (add_zero _).symm (zero_add _).symm
    rw [this, ContinuousLinearMap.map_add, he', add_sub_cancel]
  obtain ⟨g, hg, hl, hr⟩ := av_inverse ((AvMapAt.id.fst).prod hf) ha
  refine ⟨_, hg.snd, hl.mono fun _ => congrArg Prod.snd, hr.mono fun q h => ?_⟩
  change ((g q).1, f (g q)) = q at h
  rw [Prod.ext_iff] at h
  have h1 : (g q).1 = q.1 := h.1
  rw [← h1]
  exact h.2

theorem av_implicit_param {f : X × Y → Y} {p : X × Y}
    (hf : AvMapAt f p)
    (hd : ∀ d, Limited d → ∃ e, Limited e ∧ fderiv 𝓡 f p (0, e) = d) :
    ∃ g : X → Y, AvMapAt g p.1 ∧ g p.1 = p.2 ∧
      (∀ᶠ x in aNhd p.1, f (x, g x) = f p) ∧
      (∀ᶠ q in aNhd p, f q = f p → g q.1 = q.2) := by
  obtain ⟨g, hg, hl, hr⟩ := av_inverse_param hf hd
  have ha : AvMapAt (fun x => (x, f p)) p.1 := .prod .id (.const _)
  exact ⟨_, ha.thenMap hg, of_aNhd hl, ha.tendsto.eventually hr,
    hl.mono fun q h he => by rw [he] at h; exact h⟩

end StandardScale

end

end OAI.Analysis.AsymptoticField
