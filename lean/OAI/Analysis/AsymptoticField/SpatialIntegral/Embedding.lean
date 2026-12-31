module

public import OAI.Analysis.AsymptoticField.SpatialIntegral.Basic
public import OAI.Analysis.AsymptoticField.Matrix
public import OAI.Analysis.AsymptoticField.OpenImage
public import OAI.Analysis.AsymptoticField.KSet
public import OAI.Analysis.AsymptoticField.Magnitude
import OAI.Analysis.AsymptoticField.NI
import OAI.Analysis.AsymptoticField.Implicit

/-!
# Pushing compactly supported functions along regular embeddings

For an injective regular map on an open set in `AsymptoticVector d`, with nonzero
Jacobian (`IsChange`), two operations:

* `pullVol`, volume-weighted pullback.
* `chartPush`, push without weight.

Both extend by zero. We give support and nearly-internal/regular
properties under compact support assumptions, allowing parameters.
For the actual change-of-variables theorem see `SpatialIntegral.Change`.
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section
namespace SpatialIntegral
open Filter Set Function
open scoped Matrix Matrix.Norms.Elementwise
open scoped Topology FastCol

variable [Scale] {d : ℕ}

/-! ## Regularity and supports -/

theorem RegOn.abs {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] {S : Set X} {g : X → 𝓡}
    (h : RegularOn g S) (hne : ∀ x ∈ S, g x ≠ 0) : RegularOn (fun x ↦ |g x|) S := by
  have hl : RegularOn (fun x : 𝓡 ↦ |x|) (Iio 0) :=
    RegularOn.id.neg.congr fun _ hx ↦ abs_of_neg hx
  have hr : RegularOn (fun x : 𝓡 ↦ |x|) (Ioi 0) :=
    RegularOn.id.congr fun _ hx ↦ abs_of_pos hx
  exact (hl.union hr (.Iio _) (.Ioi _)).comp h fun _ hx ↦ lt_or_gt_of_ne (hne _ hx)

section
variable {Y : Type} {F : ℕ → Type} [Model Y F]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y F]

theorem regular_of_support {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
    {K S : Set X} {g : X → Y} (ho : OpenRep S) (hk : KSet K) (hs : K ⊆ S)
    (hg : RegularOn g S) (hsub : support g ⊆ K) : Regular g := by
  have hu : RegularOn g Kᶜ :=
    (RegularOn.const 0).congr fun _ hx ↦ Classical.byContradiction fun hc ↦ hx (hsub hc)
  exact (hg.union hu ho hk.cSet.openRep_compl).mono fun x _ ↦
    (Classical.em (x ∈ K)).imp (fun e ↦ hs e) id

variable {K S : Set (AsymptoticVector d)} {g : AsymptoticVector d → Y}

theorem spaceable_of_support (ho : OpenRep S) (hk : KSet K) (hs : K ⊆ S)
    (hg : NearlyInternalOn g S) (hsub : support g ⊆ K) : Spaceable g := by
  refine ⟨?_, BoundedSupport.iff_isBounded.mpr (hk.isBounded.subset hsub)⟩
  exact niOn_of_pull_cover₂ NearlyInternalOn.id ho hk.cSet.openRep_compl
    (fun x _ ↦ (Classical.em (x ∈ K)).imp (fun e ↦ hs e) id)
    (hg.mono inter_subset_right)
    ((NearlyInternalOn.const 0).congr fun _ hx ↦ of_not_not fun hn ↦ hx.2 (hsub hn))

end

/-! ## Embeddings -/

/-- Regular embedding on an open set. -/
structure IsChange (S : Set (AsymptoticVector d))
    (f : AsymptoticVector d → AsymptoticVector d) : Prop where
  op : OpenRep S
  reg : RegularOn f S
  inj : InjOn f S
  det : ∀ x ∈ S, (jacobianWithin univ f x).det ≠ 0

section
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-- Pull back as density (absolute Jacobian factor), extending by zero. -/
def pullVol (S : Set (AsymptoticVector d)) (f : AsymptoticVector d → AsymptoticVector d)
    (g : AsymptoticVector d → Y) : AsymptoticVector d → Y :=
  S.indicator fun x ↦ |(jacobianWithin univ f x).det| • g (f x)

/-- Push forward as function (without Jacobian), extending by zero. -/
def chartPush (S : Set (AsymptoticVector d)) (f : AsymptoticVector d → AsymptoticVector d)
    (g : AsymptoticVector d → Y) : AsymptoticVector d → Y :=
  (f '' S).indicator (g ∘ invFunOn f S)

namespace IsChange

variable {S K : Set (AsymptoticVector d)}
  {f : AsymptoticVector d → AsymptoticVector d} {g : AsymptoticVector d → Y}

theorem bijective (h : IsChange S f) (x) (hx : x ∈ S) :
    Bijective (fderiv 𝓡 f x) :=
  bijective_fderiv_of_det (h.det x hx)

theorem opImage (h : IsChange S f) : OpenRep (f '' S) :=
  OpenRep.image_of_reg h.op h.reg h.bijective

theorem regularOn_invFunOn (h : IsChange S f) :
    RegularOn (invFunOn f S) (f '' S) :=
  h.reg.leftInv h.op h.bijective h.inj.leftInvOn_invFunOn

theorem regularOn_abs_det (h : IsChange S f) :
    RegularOn (fun x ↦ |(jacobianWithin univ f x).det|) S :=
  RegOn.abs (h.reg.jacobianWithin_univ h.op.isOpen).det h.det

theorem support_pullVol (h : IsChange S f) (hs : K ⊆ S)
    (hsub : support g ⊆ f '' K) : support (pullVol S f g) ⊆ K := by
  rw [pullVol, support_indicator]
  rintro x ⟨hxs, hx⟩
  have hne : f x ∈ support g := fun he ↦ hx (by dsimp only; rw [he, smul_zero])
  exact h.inj.mem_of_mem_image hs hxs (hsub hne)

omit [NormedSpace 𝓡 Y] in
theorem chartPush_apply (h : IsChange S f) {x} (hx : x ∈ S) :
    chartPush S f g (f x) = g x := by
  rw [chartPush, indicator_of_mem (mem_image_of_mem f hx), comp_apply,
    h.inj.leftInvOn_invFunOn hx]

omit [NormedSpace 𝓡 Y] in
theorem support_chartPush (h : IsChange S f)
    (hsub : S ∩ support g ⊆ K) : support (chartPush S f g) ⊆ f '' K := by
  intro y hy
  change chartPush S f g y ≠ 0 at hy
  obtain ⟨x, hx, rfl⟩ : y ∈ f '' S := support_indicator_subset hy
  rw [h.chartPush_apply hx] at hy
  exact ⟨x, hsub ⟨hx, hy⟩, rfl⟩

variable {F : ℕ → Type} [Model Y F] [ModelVectorSpace Y F]

export SpatialIntegral (regular_of_support spaceable_of_support)

/-- Given a compact cover in the target, realize a cover by the image
of a compact in the source. -/
theorem cover {T} (h : IsChange T f) (k : KSet K) (e : K ⊆ f '' T) (s : S ⊆ K) :
    ∃ L, KSet L ∧ L ⊆ T ∧ S ⊆ f '' L :=
  ⟨_, k.image (h.regularOn_invFunOn.ni.mono e),
    image_subset_iff.mpr (fun _ hy ↦ (invFunOn_pos (e hy)).1),
    fun _ hy ↦ ⟨_, mem_image_of_mem _ (s hy), (invFunOn_pos (e (s hy))).2⟩⟩

theorem cover_global (hc : IsChange univ f) (hs : Surjective f)
    (hb : Bornology.IsBounded S) : ∃ K, KSet K ∧ S ⊆ f '' K := by
  obtain ⟨K, hK, sub⟩ := exists_kSet_superset hb
  have ht : K ⊆ f '' univ := by rw [image_univ, hs.range_eq]; exact subset_univ _
  exact (hc.cover hK ht sub).imp fun _ h ↦ ⟨h.1, h.2.2⟩

omit [ModelVectorSpace Y F] in
theorem reg_chartPush_image (h : IsChange S f) (hg : RegularOn g S) :
    RegularOn (chartPush S f g) (f '' S) :=
  (hg.comp h.regularOn_invFunOn (surjOn_image f S).mapsTo_invFunOn).congr fun _ hx ↦
    indicator_of_mem hx _

theorem spaceable_pullVol (h : IsChange S f) (hk : KSet K) (hs : K ⊆ S)
    (hg : NearlyInternal g) (hsub : support g ⊆ f '' K) : Spaceable (pullVol S f g) :=
  spaceable_of_support h.op hk hs ((h.regularOn_abs_det.ni.smul
    (hg.after h.reg.ni)).congr fun _ hx ↦ indicator_of_mem hx _) (h.support_pullVol hs hsub)

theorem spaceable_chartPush (h : IsChange S f) (hk : KSet K) (hs : K ⊆ S)
    (hg : NearlyInternalOn g S) (hsub : S ∩ support g ⊆ K) : Spaceable (chartPush S f g) :=
  spaceable_of_support h.opImage (hk.image (h.reg.ni.mono hs)) (image_mono hs)
    ((hg.comp h.regularOn_invFunOn.ni (surjOn_image f S).mapsTo_invFunOn).congr fun _ hx ↦
      indicator_of_mem hx _) (h.support_chartPush hsub)

theorem regular_chartPush (h : IsChange S f) (hk : KSet K) (hs : K ⊆ S)
    (hg : RegularOn g S) (hsub : S ∩ support g ⊆ K) : Regular (chartPush S f g) :=
  regular_of_support h.opImage (hk.image (h.reg.ni.mono hs)) (image_mono hs)
    (h.reg_chartPush_image hg) (h.support_chartPush hsub)

end IsChange
end

/-! ## Nearly internal push with parameters -/

/-- If `g` vanishes off the interior, the nearest point in our region
always gives the right value. Indeed, if the minimum distance is
positive, the nearest point can't be interior (move slightly closer). -/
private theorem value_nearest {Y : Type} [Zero Y] {g : AsymptoticVector d → Y}
    {V : Set (AsymptoticVector d)} (inside : ∀ z, g z ≠ 0 → V ∈ 𝓝 z)
    {z y : AsymptoticVector d} (least : ∀ w ∈ V, cmag (z - y) ≤ cmag (w - y)) :
    g z = g y := by
  by_cases e : z = y
  · rw [e]
  have pos := cmag_pos.mpr (sub_ne_zero.mpr e)
  have off : g y = 0 := by
    by_contra hn
    have h := least y (mem_of_mem_nhds (inside y hn))
    rw [sub_self, cmag_zero] at h
    exact pos.not_ge h
  rw [off]
  by_contra hn
  have c : Tendsto (fun t : 𝓡 ↦ t • (z - y) + y) (𝓝[<] 1) (𝓝 z) := by
    have h : Continuous (fun t : 𝓡 ↦ t • (z - y) + y) :=
      (continuous_id.smul continuous_const).add continuous_const
    simpa using (h.tendsto 1).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, h0, h1⟩ := ((c.eventually (inside z hn)).and (Ioo_mem_nhdsLT zero_lt_one)).exists
  have h := least _ ht
  rw [add_sub_cancel_right, cmag_smul, abs_of_pos h0] at h
  exact (mul_lt_of_lt_one_left pos h1).not_ge h

/-- Loading on a region parametrized by a compact set.

An NI address map `q` on `K` describes our region (including
possibly repeated copies: all `z` related to some `q x`). This
is with an additional arbitrary model parameter. The proposed
field `g` pulls back to an NI field `f`, and vanishes off the interior.
We want it jointly NI even after extending by zero this way.

It suffices that the internal distance to the copies of a given
point has an attained minimum `D`, jointly NI in the given point
and query point. Indeed, we can minimize that distance over all
of `K`; any minimizer gives the right value by the nearest-point argument. -/
theorem KSet.ni_push
    {P Y : Type} {P₀ Y₀ : ℕ → Type} [Model P P₀] [Model Y Y₀] [Zero Y]
    {T : Set P} {K : Set (AsymptoticVector d)} (k : KSet K)
    (R : AsymptoticVector d → AsymptoticVector d → Prop)
      {D : AsymptoticVector d → AsymptoticVector d → 𝓡} (hd : NearlyInternal (uncurry D))
    (cost : ∀ y x, IsLeast {a | ∃ z, R x z ∧ a = cmag (z - y)} (D y x))
    {q : P → AsymptoticVector d → AsymptoticVector d} {f g : P → AsymptoticVector d → Y}
    (hq : NearlyInternalOn (uncurry q) (T ×ˢ K)) (hf : NearlyInternalOn (uncurry f) (T ×ˢ K))
    (value : ∀ p ∈ T, ∀ x ∈ K, ∀ z, R (q p x) z → f p x = g p z)
    (inside : ∀ p ∈ T, ∀ y, g p y ≠ 0 → {z | ∃ x ∈ K, R (q p x) z} ∈ 𝓝 y) :
    NearlyInternalOn (uncurry g) (T ×ˢ univ) := by
  rcases K.eq_empty_or_nonempty with rfl | ne
  · refine (NearlyInternalOn.const 0).congr fun a ha ↦ of_not_not fun hn ↦ ?_
    obtain ⟨_, h, _⟩ := mem_of_mem_nhds (inside a.1 ha.1 a.2 hn)
    exact h
  have n := NearlyInternalOn.id (S := (T ×ˢ (univ : Set (AsymptoticVector d))) ×ˢ K)
  have pr := n.fst.fst.prod n.snd
  refine k.ni_argmin ne
    (hd.after (n.fst.snd.prod (hq.comp pr (fun _ h ↦ ⟨h.1.1, h.2⟩))))
    (hf.comp pr (fun _ h ↦ ⟨h.1.1, h.2⟩)) ?_
  rintro ⟨p, y⟩ ⟨hp, _⟩ x hx hm
  obtain ⟨z, h, e⟩ := (cost y (q p x)).1
  refine (value _ hp _ hx _ h).trans (value_nearest (inside _ hp) ?_)
  rintro w ⟨x', hx', h'⟩
  exact e.symm.trans_le ((hm _ hx').trans ((cost _ _).2 ⟨_, h', rfl⟩))

section
variable {P : Type} {P₀ : ℕ → Type} [Model P P₀] {D : Set P}
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {F : ℕ → Type} [Model Y F] [ModelVectorSpace Y F] {K S : Set (AsymptoticVector d)}

/-- A compactly supported push along a parametrized family of embeddings
is jointly NI, with *no* assumption on the parameter model. -/
theorem niOn_chartPush {f : P → AsymptoticVector d → AsymptoticVector d}
    {g : P → AsymptoticVector d → Y}
    (h : ∀ p ∈ D, IsChange S (f p)) (hk : KSet K) (hs : K ⊆ S)
    (hf : NearlyInternalOn (uncurry f) (D ×ˢ S)) (hg : NearlyInternalOn (uncurry g) (D ×ˢ S))
    (hsub : ∀ p ∈ D, S ∩ support (g p) ⊆ K) :
    NearlyInternalOn (fun q ↦ chartPush S (f q.1) (g q.1) q.2) (D ×ˢ univ) := by
  have sub := prod_mono (Subset.refl D) hs
  refine KSet.ni_push hk Eq (g := fun p ↦ chartPush S (f p) (g p))
    (D := fun y x ↦ cmag (x - y))
      (ni_cmag.after (NearlyInternalOn.id.snd.sub NearlyInternalOn.id.fst)) ?_
    (hf.mono sub) (hg.mono sub) ?_ ?_
  · exact fun y x ↦ ⟨⟨x, rfl, rfl⟩, by rintro _ ⟨_, rfl, rfl⟩; exact le_rfl⟩
  · rintro p hp x hx _ rfl
    exact ((h p hp).chartPush_apply (hs hx)).symm
  · intro p hp y hy
    have c := continuousOn_univ.mp
      ((h p hp).spaceable_chartPush hk hs (hg.holdLeft hp) (hsub p hp)).ni.continuousOn
    exact mem_of_superset (c.continuousAt.eventually_ne hy)
      ((h p hp).support_chartPush (hsub p hp))
end

/-! ## Regular push with parameters -/

variable {X Y : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]

/-- Compactly cover small neighborhoods of a KSet given room for
larger neighborhoods in the target. -/
lemma KSet.expand {K S : Set X} (hk : KSet K) {r R : ℝ} (hr : r < R)
    (h : ∀ x ∈ K, ∀ v, ‖v‖ < R → x + v ∈ S) :
    ∃ L, KSet L ∧ L ⊆ S ∧ ∀ x ∈ K, ∀ y, ‖y - x‖ ≤ r → y ∈ L := by
  obtain ⟨B, hB, hb, sub⟩ := exists_kSet_between_balls (0 : X) hr
  refine ⟨_, (hk.prod hB).image (NearlyInternalOn.id.fst.add NearlyInternalOn.id.snd), ?_, ?_⟩
  · exact image_subset_iff.mpr fun _ hz ↦
      h _ hz.1 _ (mem_ball_zero_iff.mp (sub hz.2))
  · exact fun x hx y hy ↦
      ⟨(x, y - x), ⟨hx, hb (mem_closedBall_zero_iff.mpr hy)⟩, add_sub_cancel x y⟩

/-- Continuous NI cutoff near a KSet, supported compactly in a given
`OpenRep`. Uses distance to KSet. -/
theorem KSet.exists_mask {K S : Set X} (hk : KSet K) (hs : K ⊆ S) (ho : OpenRep S) :
    ∃ C : X → 𝓡, NearlyInternal C ∧ (∀ x ∈ K, C x = 1) ∧
      ∃ L, KSet L ∧ support C ⊆ L ∧ L ⊆ S := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨_, NearlyInternalOn.const 0, by simp, ∅, kSet_empty, by simp, empty_subset _⟩
  obtain ⟨_, _, _⟩ := ModelVectorSpace.exists_norm (Z := X) (Z₀ := X₀)
  -- K + small shifts is still in S
  have hu : OpenRep {v | ∀ x ∈ K, x + v ∈ S} :=
    OpenRep.forall_compact hk (ho.preimage (NearlyInternalOn.id.snd.add NearlyInternalOn.id.fst))
  obtain ⟨r, hr, sub⟩ := Metric.isOpen_iff.mp hu.isOpen
    (x := 0) (fun x hx ↦ (add_zero x).symm ▸ hs hx)
  obtain ⟨t, ht, htr⟩ := Filter.nonempty_of_mem (inter_mem
    (self_mem_nhdsWithin (s := Ioi (0 : 𝓡)) (a := 0))
    (nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hr)))
  change 0 < t at ht
  obtain ⟨L, hL, hLS, near⟩ := KSet.expand hk (mem_ball_zero_iff.mp htr)
    (fun x hx v hv ↦ sub (mem_ball_zero_iff.mpr hv) x hx)
  -- maximum of tent functions
  let f (p : X × X) := max 0 ((t - cmag (p.1 - p.2)) / t)
  have hf : NearlyInternalOn f (univ ×ˢ K) :=
    (NearlyInternalOn.const _).max (((NearlyInternalOn.const _).sub
      (ni_cmag.after (NearlyInternalOn.id.fst.sub NearlyInternalOn.id.snd))).div
      (NearlyInternalOn.const _) (fun _ _ ↦ ht.ne'))
  have peak (x) := hk.colMax_spec hne (hf.holdLeft (mem_univ x))
  refine ⟨_, hk.ni_colMax hne hf, ?_, L, hL, ?_, hLS⟩
  · intro x hx
    refine (peak x).unique ⟨⟨x, hx, by simp [f, ht.ne']⟩, ?_⟩
    rintro _ ⟨_, -, rfl⟩
    exact max_le zero_le_one ((div_le_one ht).mpr (sub_le_self _ (cmag_nonneg _)))
  · intro x hx
    obtain ⟨y, hy, e⟩ := (peak x).1
    have hl : cmag (x - y) ≤ t := by
      by_contra! h
      exact hx (e.symm.trans (max_eq_left
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) ht.le)))
    exact near y hy x (norm_mono_cmag hl)

variable {D : Set X} {S K : Set (AsymptoticVector d)}
  {f : X → AsymptoticVector d → AsymptoticVector d}

/-- Regularity of parametric compact pushforward, even for closed
parameter interval (or more generally any unique-differential set).
Push a second, scalar mask which is one on support of the function.
On its nonzero set we have an inverse embedding; obtain NI by also pushing
the coordinates multiplied by the mask, and regularity by implicit
function theorem. Off the one-set we simply have zero. -/
theorem regularOn_chartPush {g : X → AsymptoticVector d → Y}
    (h : ∀ x ∈ D, IsChange S (f x)) (hk : KSet K) (hs : K ⊆ S)
    (hd : UniqueDiffOn 𝓡 D)
    (hf : RegularOn (uncurry f) (D ×ˢ S)) (hg : RegularOn (uncurry g) (D ×ˢ S))
    (hsub : ∀ x ∈ D, S ∩ support (g x) ⊆ K) :
    RegularOn (fun q ↦ chartPush S (f q.1) (g q.1) q.2) (D ×ˢ univ) := by
  rcases D.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact (RegularOn.const 0).congr fun _ hq ↦ hq.1.elim
  have ho := (h x₀ hx₀).op
  obtain ⟨C, hC, hCK, L, hL, hCL, hLS⟩ := KSet.exists_mask hk hs ho
  let T := D ×ˢ (univ : Set (AsymptoticVector d))
  have ht : UniqueDiffOn 𝓡 T := hd.prod uniqueDiffOn_univ
  let c (q : X × AsymptoticVector d) := chartPush S (f q.1) C q.2
  have hc : NearlyInternalOn c T :=
    niOn_chartPush (g := fun _ ↦ C) h hL hLS hf.ni (hC.after NearlyInternalOn.id.snd)
      (fun _ _ ↦ inter_subset_right.trans hCL)
  apply regularOn_split_mask ht hc hc.continuousOn
  · let R := {q ∈ T | c q ≠ 0}
    let m (q : X × AsymptoticVector d) := chartPush S (f q.1) (fun y ↦ C y • y) q.2
    have hm : NearlyInternalOn m T :=
      niOn_chartPush (g := fun _ y ↦ C y • y) h hL hLS hf.ni
        ((hC.after NearlyInternalOn.id.snd).smul NearlyInternalOn.id.snd) (fun _ _ _ hz ↦ hCL
          (fun he ↦ hz.2 (by dsimp only; rw [he, zero_smul])))
    let i q := (c q)⁻¹ • m q
    have hrs : R ⊆ T := fun _ hq ↦ hq.1
    have hi : NearlyInternalOn i R :=
      ((hc.mono hrs).inv (fun _ hq ↦ hq.2)).smul (hm.mono hrs)
    have he : ∀ q ∈ R, q.1 ∈ D ∧ i q ∈ S ∧ f q.1 (i q) = q.2 := by
      rintro ⟨x, y⟩ ⟨⟨hx, -⟩, hne⟩
      obtain ⟨z, hz, rfl⟩ := (h x hx).support_chartPush inter_subset_left hne
      dsimp only [i, c, m] at hne ⊢
      rw [(h x hx).chartPush_apply hz] at hne
      rw [(h x hx).chartPush_apply hz, (h x hx).chartPush_apply hz, inv_smul_smul₀ hne]
      exact ⟨hx, hz, rfl⟩
    have hr : UniqueDiffOn 𝓡 R := fun q hq ↦ (ht q hq.1).mono_nhds
      (nhdsWithin_le_iff.mpr (inter_mem self_mem_nhdsWithin
        ((hc.continuousOn q hq.1).eventually_ne hq.2)))
    have hir : RegularOn i R := by
      refine hf.implicit RegularOn.id.fst hi hr (hd.prod ho.isOpen.uniqueDiffOn)
        (RegularOn.id.snd.congr fun _ hq ↦ (he _ hq).2.2) ?_
      intro q hq
      obtain ⟨hx, hz, -⟩ := he q hq
      exact ⟨mem_of_superset (ho.isOpen.mem_nhds hz) (fun _ hy ↦ ⟨hx, hy⟩),
        (h _ hx).bijective _ hz⟩
    refine (hg.comp (RegularOn.id.fst.prod hir)
      (fun _ hq ↦ ⟨(he _ hq).1, (he _ hq).2.1⟩)).congr ?_
    intro q hq
    obtain ⟨hx, hz, heq⟩ := he q hq
    dsimp only [uncurry]
    rw [← heq, (h _ hx).chartPush_apply hz]
  · apply (RegularOn.const 0).congr
    rintro ⟨x, y⟩ ⟨⟨hx, -⟩, hne⟩
    by_contra hn
    obtain ⟨z, hz, rfl⟩ := (h x hx).support_chartPush (hsub x hx) hn
    exact hne (((h x hx).chartPush_apply (hs hz)).trans (hCK z hz))

end SpatialIntegral

end

end OAI.Analysis.AsymptoticField
