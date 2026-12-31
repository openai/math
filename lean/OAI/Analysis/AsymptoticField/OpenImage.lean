module

public import OAI.Analysis.AsymptoticField.Glue
public import Mathlib.Analysis.Normed.Operator.Banach
public import OAI.Analysis.AsymptoticField.Magnitude
import OAI.Analysis.NormEstimates.ScopedInstances
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Open mapping theorem for nonsingular derivatives

See `OpenRep.image`, `RegularOn.descend`.

No lifting of smooth functions is needed. We characterize image membership
by finding a test neighborhood whose center maps closer to the target than
the "shell" does. This keeps the image itself countably presentable
(`OpenRep`). To get an actual preimage, minimize a *scalar-valued*
distance function and show that positive residual could be strictly
decreased by moving in a descent direction.

This notion of open mapping is strong enough not only for smooth inversion
of injective such maps, but more generally for descending regularity. To
this end we iterate descent along tangent maps.
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section

namespace AsymptoticField

open Filter Set Function Asymptotics
open scoped Topology

/-! ## Differential facts (independent of NI) -/

section Calculus

open scoped FastNormed

variable {𝕜 X Y Z : Type} [NontriviallyNormedField 𝕜]
variable [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
variable [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
variable {f : X → Y}

/-- At a local minimum of a residual, with invertible derivative, the
residual vanishes. Use a continuous field-valued norm `N`, and write
the residual after moving a small amount as a convex combination of
the original one and a strictly smaller one. -/
private theorem local_min_resid [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [OrderTopology 𝕜]
    {N : Y → 𝕜} (cont : Continuous N)
    (tri : ∀ a b, N (a + b) ≤ N a + N b) (hom : ∀ (t : 𝕜) a, N (t • a) = |t| * N a)
    (pos : ∀ a ≠ 0, N 0 < N a)
    {z : X} {y : Y} {L : X ≃L[𝕜] Y}
    (hd : HasFDerivAt f (L : X →L[𝕜] Y) z)
    (hm : ∀ᶠ x in 𝓝 z, N (f z - y) ≤ N (f x - y)) :
    f z = y := by
  by_contra ne
  let r := f z - y
  obtain ⟨v, hv⟩ : ∃ v, (L : X →L[𝕜] Y) v = -r := L.surjective _
  let e (t : 𝕜) := t⁻¹ • (f (z + t • v) - f z) + r
  have he : Tendsto e (𝓝[>] 0) (𝓝 0) := by
    have h := (hd.hasLineDerivAt v).tendsto_slope_zero_right.add_const r
    rwa [hv, neg_add_cancel] at h
  have small : ∀ᶠ t in 𝓝[>] 0, N (e t) < N r :=
    ((cont.tendsto 0).comp he).eventually_lt_const
      (pos _ (sub_ne_zero.mpr ne))
  have go : Tendsto (fun t : 𝕜 => z + t • v) (𝓝[>] 0) (𝓝 z) := by
    have line : Continuous (fun t : 𝕜 => z + t • v) := by fun_prop
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa only [zero_smul, add_zero] using line.tendsto 0
  have unit : ∀ᶠ t : 𝕜 in 𝓝[>] 0, t ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t, ⟨ht, ht'⟩, hs, hm⟩ := (unit.and (small.and (go.eventually hm))).exists
  have : f (z + t • v) - y = t • e t + (1 - t) • r := by
    dsimp only [e]
    rw [smul_add, smul_inv_smul₀ ht.ne', add_assoc, ← add_smul, add_sub_cancel, one_smul]
    exact (sub_add_sub_cancel _ _ _).symm
  apply hm.not_gt
  rw [this]
  apply (tri ..).trans_lt
  rw [hom, hom, abs_of_pos ht, abs_of_pos (sub_pos.mpr ht')]
  apply lt_of_lt_of_eq (add_lt_add_left (mul_lt_mul_of_pos_left hs ht) _)
  rw [← add_mul, add_sub_cancel, one_mul]

private theorem diff_descend {x : X} {g : Y → Z} {L : X ≃L[𝕜] Y}
    (hf : HasFDerivAt f (L : X →L[𝕜] Y) x) (hg : DifferentiableAt 𝕜 (g ∘ f) x)
    (hm : map f (𝓝 x) = 𝓝 (f x)) : DifferentiableAt 𝕜 g (f x) := by
  -- After subtracting the candidate derivative and composing with f,
  -- we have zero derivative. Transfer the little-o using
  -- ‖x'-x‖ = O(‖f x'-f x‖), then descend using the filter equality.
  let A := fderiv 𝕜 (g ∘ f) x
  let B := A.comp (L.symm : Y →L[𝕜] X)
  refine ⟨B, ?_⟩
  rw [hasFDerivAt_iff_isLittleO, ← hm, isLittleO_map]
  have hb : HasFDerivAt (B ∘ f) A x := by
    have h := B.hasFDerivAt.comp x hf
    have he : B.comp (L : X →L[𝕜] Y) = A := by
      ext v
      change A (L.symm (L v)) = A v
      rw [L.symm_apply_apply]
    rwa [he] at h
  have hh : HasFDerivAt ((g ∘ f) - B ∘ f) 0 x :=
    (sub_self A) ▸ hg.hasFDerivAt.sub hb
  refine IsLittleO.trans_isBigO ?_ (hf.isTheta_sub L.toHomeomorph.isInducing).symm.isBigO
  refine hh.isLittleO.congr (fun t => ?_) (fun _ => rfl)
  dsimp only [Pi.sub_apply, comp_apply]
  rw [zero_apply, sub_zero, map_sub, sub_sub_sub_comm]

theorem bijective_fderiv_triangular
    {W : Type} [NormedAddCommGroup W] [NormedSpace 𝕜 W] {g : X × Z → W} {p : X × Z}
    (hf : DifferentiableAt 𝕜 f p.1) (hg : DifferentiableAt 𝕜 g p)
    (hb : Bijective (fderiv 𝕜 f p.1))
    (hc : Bijective (fderiv 𝕜 (fun z => g (p.1, z)) p.2)) :
    Bijective (fderiv 𝕜 (fun q => (f q.1, g q)) p) := by
  let T := fderiv 𝕜 g p
  have df := hf.hasFDerivAt.comp p (ContinuousLinearMap.fst 𝕜 X Z).hasFDerivAt
  simp only [Function.comp_def] at df
  rw [(df.prodMk hg.hasFDerivAt).fderiv]
  have dg : HasFDerivAt (fun z => g (p.1, z)) (T.comp (.inr _ _ _)) p.2 :=
    hg.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)
  rw [dg.fderiv] at hc
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨u, v⟩ h
    have hu : u = 0 := hb.1 (by rw [map_zero]; exact congrArg Prod.fst h)
    subst u
    have hv : v = 0 := hc.1 (by rw [map_zero]; exact congrArg Prod.snd h)
    subst v
    rfl
  · rintro ⟨y, w⟩
    obtain ⟨u, rfl⟩ := hb.2 y
    obtain ⟨v, hv : T (0, v) = _⟩ := hc.2 (w - T (u, 0))
    refine ⟨(u, v), Prod.ext rfl ?_⟩
    change T (u, v) = w
    rw [show (u, v) = (u, 0) + (0, v) by ext <;> simp, map_add, hv, add_sub_cancel]

end Calculus

section

variable {X Y : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]
variable [Scale]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable [ModelVectorSpace X X₀]

/-! ## Opening the image -/

section Image
open scoped FastNormed

variable [∀ i, SeminormedAddCommGroup (Y₀ i)] [∀ i, NormedSpace ℝ (Y₀ i)] [ModelNorm Y Y₀]

variable {f : X → Y} {S K : Set X} {y : Y}

/-- At a local minimum of a residual, with invertible derivative, the residual vanishes. -/
theorem local_min_resid_cmag {z : X} {L : X ≃L[𝓡] Y}
    (hd : HasFDerivAt f (L : X →L[𝓡] Y) z)
    (hm : ∀ᶠ x in 𝓝 z, cmag (f z - y) ≤ cmag (f x - y)) :
    f z = y :=
  local_min_resid (continuousOn_univ.mp ni_cmag.continuousOn)
    cmag_add_le cmag_smul (fun _ he => cmag_zero.trans_lt (cmag_pos.mpr he)) hd hm

omit [ModelVectorSpace X X₀] in
private theorem KSet.surj_cmag (hk : KSet K) (hf : NearlyInternalOn f K) {x} (hx : x ∈ K)
    (h : ∀ z ∈ K, cmag (f z - y) ≤ cmag (f x - y) →
      K ∈ 𝓝 z ∧ ∃ L : X ≃L[𝓡] Y, HasFDerivAt f (L : X →L[𝓡] Y) z) :
    y ∈ f '' K := by
  have hm : NearlyInternalOn (fun z => cmag (f z - y)) K :=
    ni_cmag.after (hf.sub (NearlyInternalOn.const _))
  obtain ⟨z, hz, hmin⟩ := hk.exists_isMinOn ⟨_, hx⟩ hm
  obtain ⟨kn, _, hl⟩ := h z hz (hmin hx)
  exact ⟨_, hz, local_min_resid_cmag hl (eventually_of_mem kn (fun _ h => hmin h))⟩

private theorem image_criterion (hk : KSet K) (hb : Metric.ball 0 1 ⊆ K)
    (hb' : K ⊆ Metric.closedBall 0 1)
    (hs : IsOpen S) (hf : NearlyInternalOn f S)
    (hd : ∀ x ∈ S, ∃ L : X ≃L[𝓡] Y, HasFDerivAt f (L : X →L[𝓡] Y) x) :
    y ∈ f '' S ↔ ∃ p : X × 𝓡, ∀ w ∈ K,
      (p.2 ≠ 0 ∧ p.1 ∈ S ∧ p.1 + p.2 • w ∈ S) ∧
      (w ∈ Metric.ball 0 1 ∨ cmag (f p.1 - y) < cmag (f (p.1 + p.2 • w) - y)) := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨L, hL⟩ := hd x hx
    have h := (hL.isTheta_sub L.toHomeomorph.isInducing).symm.isBigO.eq_zero_imp
    obtain ⟨ε, hε, hn⟩ := Metric.mem_nhds_iff.mp (inter_mem (hs.mem_nhds hx) h)
    obtain ⟨r, hr, hr'⟩ := NormedField.exists_norm_lt 𝓡 hε
    have hnr := norm_pos_iff.mp hr
    refine ⟨(x, r), fun w hw => ?_⟩
    have hz : x + r • w ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
      exact (mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.mp (hb' hw))).trans_lt hr'
    obtain ⟨hsz, hi⟩ := hn hz
    refine ⟨⟨hnr, hx, hsz⟩, ?_⟩
    by_cases e : f (x + r • w) - f x = 0
    · have := hi e
      rw [add_sub_cancel_left, smul_eq_zero] at this
      rw [this.resolve_left hnr]
      exact Or.inl (Metric.mem_ball_self zero_lt_one)
    · right
      simp only [sub_self, cmag_zero, cmag_pos]
      exact e
  · rintro ⟨⟨x, r⟩, hp⟩
    dsimp only at hp
    have hz : (0 : X) ∈ K := hb (Metric.mem_ball_self zero_lt_one)
    let a w := x + r • w
    have ha : NearlyInternalOn a K := (NearlyInternalOn.const _).add
      ((NearlyInternalOn.const _).smul NearlyInternalOn.id)
    have hx : x ∈ a '' K := ⟨0, hz, by simp [a]⟩
    have i : a '' K ⊆ S := image_subset_iff.mpr fun w hw => (hp w hw).1.2.2
    refine image_mono i ((hk.image ha).surj_cmag (hf.mono i) hx ?_)
    intro z hz he
    refine ⟨?_, hd z (i hz)⟩
    obtain ⟨w, hw, rfl⟩ := hz
    have hwb := (hp w hw).2.resolve_right he.not_gt
    have hoa : IsOpenMap a :=
      ((Homeomorph.smulOfNeZero r (hp w hw).1.1).trans (Homeomorph.addLeft x)).isOpenMap
    exact hoa.image_mem_nhds (mem_of_superset (Metric.isOpen_ball.mem_nhds hwb) hb)

end Image

variable [ModelVectorSpace Y Y₀]
variable {f : X → Y} {S : Set X}

/-- An open mapping theorem. -/
theorem OpenRep.image (hs : OpenRep S) (hf : NearlyInternalOn f S)
    (hd : ∀ x ∈ S, ∃ L : X ≃L[𝓡] Y, HasFDerivAt f (L : X →L[𝓡] Y) x) :
    OpenRep (f '' S) := by
  obtain ⟨_, _, _⟩ := ModelVectorSpace.exists_norm (Z := Y) (Z₀ := Y₀)
  obtain ⟨K, hk, hb, hb'⟩ := cSet_univ.cut (0 : X) 1
  rw [univ_inter] at hb hb'
  rw [show f '' S = {y | y ∈ f '' S} from rfl]
  simp_rw [image_criterion hk hb hb' hs.isOpen hf hd]
  apply OpenRep.exists_proj
  apply OpenRep.forall_compact hk
  let x (p : (Y × X × 𝓡) × X) := p.1.2.1
  let r (p : (Y × X × 𝓡) × X) := p.1.2.2
  let a p := x p + r p • p.2
  let U := r ⁻¹' {0}ᶜ ∩ (x ⁻¹' S ∩ a ⁻¹' S)
  have hx : NearlyInternal x := NearlyInternalOn.id.fst.snd.fst
  have hr : NearlyInternal r := NearlyInternalOn.id.fst.snd.snd
  have ha : NearlyInternal a := hx.add (hr.smul NearlyInternalOn.id.snd)
  have hu : OpenRep U :=
    ((OpenRep.compl_singleton _).preimage hr).inter ((hs.preimage hx).inter (hs.preimage ha))
  simp only [← sub_pos (b := cmag _), and_or_left]
  have hm : NearlyInternalOn (fun p => cmag (f (a p) - p.1.1) - cmag (f (x p) - p.1.1)) U :=
    (ni_cmag.after ((hf.comp (ha.mono (subset_univ U))
      (fun _ hp => hp.2.2)).sub NearlyInternalOn.id.fst.fst)).sub
    (ni_cmag.after ((hf.comp (hx.mono (subset_univ U))
      (fun _ hp => hp.2.1)).sub NearlyInternalOn.id.fst.fst))
  exact (hu.inter_preimage NearlyInternalOn.id.snd (OpenRep.ball 0 1)).union
    (hu.inter_preimage hm (OpenRep.Ioi 0))

variable {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀]
variable [NormedAddCommGroup Z] [NormedSpace 𝓡 Z] [ModelVectorSpace Z Z₀]

include X₀ Y₀ in
theorem deriv_equiv {x : X} (hf : DifferentiableAt 𝓡 f x)
    (hd : Bijective (fderiv 𝓡 f x)) :
    ∃ L : X ≃L[𝓡] Y, HasFDerivAt f (L : X →L[𝓡] Y) x := by
  let : CompleteSpace X := ModelVectorSpace.complete
  let : CompleteSpace Y := ModelVectorSpace.complete
  exact ⟨ContinuousLinearEquiv.ofBijective (fderiv 𝓡 f x)
    (LinearMap.ker_eq_bot.mpr hd.1) (LinearMap.range_eq_top.mpr hd.2), hf.hasFDerivAt⟩

/-- If the region of small residual is interior and the differential
there is invertible, then the target belongs to the image. -/
theorem KSet.surj_near {K : Set X} (hk : KSet K) (hf : NearlyInternalOn f K) {x y} (hx : x ∈ K)
    (h : ∀ z ∈ K, ‖f z - y‖ ≤ ‖f x - y‖ →
      K ∈ 𝓝 z ∧ DifferentiableAt 𝓡 f z ∧ Bijective (fderiv 𝓡 f z)) :
    y ∈ f '' K := by
  obtain ⟨_, _, _⟩ := ModelVectorSpace.exists_norm (Z := Y) (Z₀ := Y₀)
  refine hk.surj_cmag hf hx fun z hz he => ?_
  have q := norm_mono (cmag_nonneg _) he
  rw [norm_cmag, norm_cmag] at q
  obtain ⟨m, d, b⟩ := h z hz q
  exact ⟨m, deriv_equiv d b⟩

theorem OpenRep.image_of_reg (hs : OpenRep S) (hf : RegularOn f S)
    (hd : ∀ x ∈ S, Bijective (fderiv 𝓡 f x)) :
    OpenRep (f '' S) :=
  OpenRep.image hs hf.ni fun x hx =>
    deriv_equiv (hf.diff.differentiableAt (hs.isOpen.mem_nhds hx)) (hd x hx)

theorem RegularOn.map_nhds (hf : RegularOn f S) (hs : OpenRep S)
    (hd : ∀ x ∈ S, Bijective (fderiv 𝓡 f x)) {x : X} (hx : x ∈ S) :
    map f (𝓝 x) = 𝓝 (f x) := by
  refine le_antisymm (hf.continuousOn.continuousAt (hs.isOpen.mem_nhds hx)) ?_
  intro t ht
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hs.isOpen.mem_nhds hx) (mem_map.mp ht))
  have hu := (OpenRep.image_of_reg (OpenRep.ball x r)
      (hf.mono (hb.trans inter_subset_left)) (fun y hy => hd y (hb hy).1)).isOpen
  exact mem_of_superset
    (hu.mem_nhds (mem_image_of_mem f (Metric.mem_ball_self hr)))
    (image_subset_iff.mpr (hb.trans inter_subset_right))

/-! ## Descending regularity -/

private theorem ni_descend_reg {g : Y → Z}
    (hf : RegularOn f S) (hg : RegularOn (g ∘ f) S) (hs : OpenRep S)
    (hd : ∀ x ∈ S, Bijective (fderiv 𝓡 f x)) : NearlyInternalOn g (f '' S) :=
  OpenRep.descend hs hf.ni (fun _ hu ho => OpenRep.image_of_reg ho
    (hf.mono hu) (fun x hx => hd x (hu hx))) hg.ni

/-- Descend regularity through an invertible-differential map. -/
theorem RegularOn.descend {g : Y → Z}
    (hf : RegularOn f S) (hg : RegularOn (g ∘ f) S) (hs : OpenRep S)
    (hd : ∀ x ∈ S, Bijective (fderiv 𝓡 f x)) : RegularOn g (f '' S) := by
  intro n
  induction n generalizing X Y X₀ Y₀ with
  | zero =>
    rw [RegularUpToOn]
    exact ni_descend_reg hf hg hs hd
  | succ n ih =>
    have df x hx := hf.diff.differentiableAt (hs.isOpen.mem_nhds (x := x) hx)
    have dg x (hx : x ∈ S) : DifferentiableAt 𝓡 g (f x) := by
      obtain ⟨_, hL⟩ := deriv_equiv (df x hx) (hd x hx)
      exact diff_descend hL (hg.diff.differentiableAt (hs.isOpen.mem_nhds hx))
        (hf.map_nhds hs hd hx)
    rw [RegularUpToOn]
    refine ⟨ni_descend_reg hf hg hs hd, fderiv 𝓡 g, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact (dg x hx).hasFDerivAt.hasFDerivWithinAt
    -- It remains to show (n-step) regularity of Dg. By chain rule
    -- the derivative evaluation map for g pulls back, along the tangent
    -- map F of f, to that for g ∘ f. Use the same descent, since F also
    -- has bijective derivative by block triangularity.
    let T := S ×ˢ (univ : Set X)
    let F (p : X × X) := (f p.1, fderiv 𝓡 f p.1 p.2)
    let G (p : Y × Y) := fderiv 𝓡 g p.1 p.2
    have hT : OpenRep T := hs.prod OpenRep.univ
    have hF : RegularOn F T :=
      (hf.comp (RegularOn.id (S := T)).fst (fun _ hp => hp.1)).prod (hf.tangent_open hs.isOpen)
    have hG : RegularOn (G ∘ F) T := by
      apply (hg.tangent_open hs.isOpen).congr
      intro p hp
      exact DFunLike.congr_fun (fderiv_comp p.1 (dg _ hp.1) (df _ hp.1)).symm _
    have he : F '' T = (f '' S) ×ˢ univ := by
      apply Subset.antisymm
      · rintro _ ⟨p, hp, rfl⟩
        exact ⟨⟨_, hp.1, rfl⟩, trivial⟩
      · rintro ⟨y, w⟩ ⟨⟨x, hx, e⟩, _⟩
        obtain ⟨v, hv⟩ := (hd x hx).2 w
        exact ⟨(x, v), ⟨hx, trivial⟩, Prod.ext e hv⟩
    rw [← he]
    apply ih hF hG hT
    intro p hp
    refine bijective_fderiv_triangular (g := fun q => fderiv 𝓡 f q.1 q.2)
      (df _ hp.1) (hF.diff.differentiableAt (hT.isOpen.mem_nhds hp)).snd (hd _ hp.1) ?_
    change Bijective (fderiv 𝓡 (fderiv 𝓡 f p.1) p.2)
    rw [(fderiv 𝓡 f p.1).fderiv]
    exact hd _ hp.1

theorem RegularOn.leftInv (hf : RegularOn f S) (hs : OpenRep S)
    (hd : ∀ x ∈ S, Bijective (fderiv 𝓡 f x))
    {g : Y → X} (hg : LeftInvOn g f S) : RegularOn g (f '' S) :=
  hf.descend (RegularOn.id.congr (fun _ hx => hg hx)) hs hd

theorem RegularOn.regular_leftInv (hf : Regular f) (hs : Surjective f)
    {g : Y → X} (h : LeftInverse g f)
    (hd : ∀ x, Bijective (fderiv 𝓡 f x)) : Regular g := by
  have hg := hf.leftInv .univ (fun x _ => hd x) (g := g) (fun x _ => h x)
  rwa [image_univ, hs.range_eq] at hg

end

/-! ## Inverting a family of regular maps -/

variable [Scale]

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-- A fiberwise transformation is also nonsingular in joint coordinates. -/
lemma bijective_fderiv_fiber {p : X → Y → Y} {x : X} {y : Y}
    (h : DifferentiableAt 𝓡 (uncurry p) (x, y))
    (hy : Bijective (fderiv 𝓡 (p x) y)) :
    Bijective (fderiv 𝓡 (fun z : X × Y => (z.1, p z.1 z.2)) (x, y)) := by
  exact bijective_fderiv_triangular differentiableAt_id h
    (by rw [fderiv_id]; exact bijective_id) hy

variable {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀] [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀]

theorem RegularOn.invFun_fiber {S : Set X} {p : X → Y → Y}
    (h : RegularOn (uncurry p) (S ×ˢ univ)) (hs : OpenRep S)
    (hp : ∀ x ∈ S, Bijective (p x))
    (hd : ∀ x ∈ S, ∀ y, Bijective (fderiv 𝓡 (p x) y)) :
    RegularOn (fun z => invFun (p z.1) z.2) (S ×ˢ univ) := by
  let g (z : X × Y) := (z.1, invFun (p z.1) z.2)
  have o := hs.prod (OpenRep.univ (X := Y))
  refine (((RegularOn.id.fst.prod h).leftInv o ?_ (g := g) ?_).mono ?_).snd
  · rintro ⟨x, y⟩ hxy
    exact bijective_fderiv_fiber
      (h.diff.differentiableAt (o.isOpen.mem_nhds hxy)) (hd _ hxy.1 _)
  · exact fun _ hz => Prod.ext rfl (leftInverse_invFun (hp _ hz.1).injective _)
  · exact fun z hz => ⟨g z, ⟨hz.1, trivial⟩,
      Prod.ext rfl (rightInverse_invFun (hp _ hz.1).surjective _)⟩

end AsymptoticField

end

end OAI.Analysis
