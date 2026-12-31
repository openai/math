module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NewsGeometryPolar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceMap
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cone
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManHessian
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.CapAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorReset

/-!
# Unbending

Undo the spatial-end bend by attaching the exact static region,
recovering the data on the new bottom and proving the depth above
it temporal on a uniform band.

* `Span`: common setting for past (regular cone vertex)
  and future (folded) legs.
* `Sewing`: specialization to the past case.

This gives the common past leg of `News.Leg`, with exact center
Cauchy data after spatial relabelling. See also the manuscript, Iq1.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP

set_option autoImplicit false
noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix

open Filter Set Coord
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-! ### Auxiliary topology -/
public lemma glue_closed {E F : Type*} [TopologicalSpace E] [NormalSpace E]
    {s t : Set E} {f g : E → F}
    (hs : IsClosed s) (ht : IsClosed t) (he : ∀ x ∈ s, x ∈ t → f =ᶠ[𝓝 x] g) :
    ∃ h : E → F, (∀ x ∈ s, h =ᶠ[𝓝 x] f) ∧ ∀ x ∈ t, h =ᶠ[𝓝 x] g := by
  classical
  obtain ⟨u, hu, hsub, hcl⟩ := normal_exists_closure_subset hs
    (ht.isOpen_compl.union (isOpen_interior (s := {x | f x = g x}))) (by
      intro x hx
      by_cases hx' : x ∈ t
      · exact .inr (mem_interior_iff_mem_nhds.mpr (he x hx hx'))
      · exact .inl hx')
  refine ⟨fun x => if x ∈ u then f x else g x,
    fun x hx => (hu.eventually_mem (hsub hx)).mono fun _ hy => ite_eq_left hy,
    fun x hx => ?_⟩
  by_cases h : x ∈ closure u
  · have : f =ᶠ[𝓝 x] g :=
      mem_interior_iff_mem_nhds.mp ((hcl h).resolve_left (not_not.mpr hx))
    filter_upwards [this] with y hy
    simp [hy]
  · exact (isClosed_closure.isOpen_compl.eventually_mem h).mono fun _ hy =>
      ite_eq_right (fun hmem => hy (subset_closure hmem))

/-! ### Sewing the edge -/

namespace Leg
open SmoothBranching.Extensions
open scoped RealArith

public structure Seam (l : Leg) (p : V 4) (c : Cartan.Cap) : Prop where
  g : l.g =ᶠ[𝓝 p] c.g
  Ω : l.Ω =ᶠ[𝓝 p] c.Ω

public structure AddedAt (R : ℝ) (D : V 4 → ℝ) (B : V 4 → V 4) (p : V 4) : Prop where
  rad : R ≤ SmoothBranching.rad (sp p)
  time : p 0 ≤ 0
  depth : 0 ≤ D p
  y : 0 ≤ B p 0

public abbrev Added (l : Leg) := AddedAt l.R l.depth l.bend

/-- Compact input, without any requirement specific to scri or a
fold. -/
public structure Box (n : ℕ∞ω) (m R : ℝ) (d : Data) (c : Cartan.Cap) (K : Set (V 4)) : Prop
    extends Quiet.Leg n m R d c K where
  compact : IsCompact K
  nonneg {p} : p ∈ K → 0 ≤ p 0 ∧ 0 ≤ c.Ω p
  bottom {x} : R ≤ rad x → (tx 0 x ∈ K ↔ rad x ≤ 10 * R)
  static : d.StaticEnd m R

/-- Region obtained by attaching the exact edge. -/
public structure Patch (l : Leg) (c : Cartan.Cap) (K : Set (V 4)) : Prop where
  threshold : 10 * l.R ≤ l.r
  b_eq (x) : l.b x = if l.R ≤ rad x then Static.B l.m l.R x - Static.F l.m x else 0
  s_eq : l.s = scaleS l.g l.Ω
  bound {p} : p ∈ K → rad (sp p) < l.r
  seam {p} : p ∈ K → l.Seam p c
  seam_edge {p} : (l.R ≤ rad (sp p) ∧ p 0 ≤ 0) ∨ l.r ≤ rad (sp p) →
    l.Seam p (Quiet.edge l.m l.R)
  mem {p} : p ∈ l.K ↔ p ∈ K ∨ l.Added p

/-- Set-up for both past and future legs. The vertex slot
`l.v` is unused; Cauchy data are given with the opposite
time orientation (flip the data first to unbend a future cap).
-/
public structure Span (l : Leg) (c : Cartan.Cap) (K : Set (V 4)) (n : ℕ∞ω) : Prop
    extends l.Patch c K, Box n l.m l.R (l.d.flipK.pullback l.σ) c K

/-- Quiet past leg. -/
public structure Sewing (l : Leg) (c : Cartan.Cap) (K : Set (V 4)) (n : ℕ∞ω := ∞) : Prop
    extends l.Patch c K where
  past : Quiet.Past n l.m l.R (l.d.flipK.pullback l.σ) c K l.v
  static : (l.d.flipK.pullback l.σ).StaticEnd l.m l.R
  σ_bij : Function.Bijective l.σ
  cd_σ : ContDiff ℝ n l.σ
  cd_inv : ContDiff ℝ n (Function.invFun l.σ)
  static_end : l.d.StaticEnd l.m l.r
  σ_tail (x) : l.r < rad x → l.σ x = x

lemma box {n m R d c K v} (h : Quiet.Past n m R d c K v) (hs : d.StaticEnd m R) :
    Box n m R d c K :=
  ⟨h.toLeg, h.compact, fun {p} hp => by
    by_cases he : p = v
    · subst p; exact ⟨h.time_pos.le, h.Ω_zero.ge⟩
    · exact (h.local_iff hp he).self_of_nhds.mp hp, fun _ => h.bottom, hs⟩

lemma Sewing.span {l : Leg} {c K n} (h : l.Sewing c K n) : l.Span c K n :=
  ⟨h.toPatch, box h.past h.static⟩

/-! ### Construction

Glue fields on a closed set large enough to cover the added region
and to allow external continuation far out.
-/

-- Outer radius and the region for the exact attachment.

public def margin (K : Set (V 4)) (R t : ℝ) :=
  max (max (10 * R) t) (sSup ((fun p => rad (sp p)) '' K) + 1)

@[expose] public def strip (R r : ℝ) :=
  {p : V 4 | (R ≤ rad (sp p) ∧ p 0 ≤ 0) ∨ r ≤ rad (sp p)}

section
variable {F : Type*}

public def mend (K : Set (V 4)) (R r : ℝ) (f g : V 4 → F) :=
  letI : Nonempty (V 4 → F) := ⟨f⟩
  Classical.epsilon fun h =>
    (∀ x ∈ K, h =ᶠ[𝓝 x] f) ∧ ∀ x ∈ strip R r, h =ᶠ[𝓝 x] g

-- Compatibility needed only at bottom points.

public lemma Box.mend {n m R d c K} (hp : Box n m R d c K)
    {r : ℝ} (bound : ∀ {p}, p ∈ K → rad (sp p) < r)
    {f g : V 4 → F}
    (he : ∀ x, R ≤ rad x → rad x ≤ 10 * R → f =ᶠ[𝓝 (tx 0 x)] g) :
    (∀ p ∈ K, mend K R r f g =ᶠ[𝓝 p] f) ∧
      ∀ p ∈ strip R r, mend K R r f g =ᶠ[𝓝 p] g := by
  have cx : Continuous (fun p : V 4 => rad (sp p)) := continuous_rad.comp continuous_sp
  have ht : IsClosed (strip R r) :=
    ((isClosed_le continuous_const cx).inter
      (isClosed_le (continuous_apply _) continuous_const)).union
        (isClosed_le continuous_const cx)
  refine Classical.epsilon_spec (glue_closed hp.compact.isClosed ht ?_)
  intro p hq ht
  obtain ⟨hx, h0⟩ := ht.resolve_right (bound hq).not_ge
  have ep : tx 0 (sp p) = p := by
    rw [← h0.antisymm (hp.nonneg hq).1, tx_sp]
  exact ep ▸ he _ hx ((hp.bottom hx).mp (ep.symm ▸ hq))

end

/-- Canonical unbending. `t` is an extra lower bound on the
threshold `r`. -/
@[expose] public def attach (m R : ℝ) (d : Data) (c : Cartan.Cap) (K : Set (V 4))
    (v : V 4) (σ : V 3 → V 3) (t : ℝ) : Leg :=
  let r := margin K R t
  let b := fun x => if R ≤ rad x then Static.B m R x - Static.F m x else 0
  let g := mend K R r c.g (Quiet.edge m R).g
  let u := mend K R r c.Ω (Quiet.edge m R).Ω
  let k := K ∪ {p | AddedAt R (fun p => p 0 - b (sp p)) (Static.bend m R) p}
  ⟨d, k, g, u, scaleS g u, b, v, σ, m, R, r⟩

public lemma attach_span {m R : ℝ} {d : Data} {n c K σ}
    (hp : Box n m R (d.flipK.pullback σ) c K) (ha : Quiet.Aligned m R c) (v t) :
    (attach m R d c K v σ t).Span c K n := by
  have bound {p} (hq : p ∈ K) : rad (sp p) < margin K R t :=
    have cx : Continuous (fun p : V 4 => rad (sp p)) := continuous_rad.comp continuous_sp
    (le_csSup (hp.compact.image cx).bddAbove (mem_image_of_mem _ hq)).trans_lt
      ((lt_add_one _).trans_le (le_max_right ..))
  obtain ⟨g, g'⟩ := hp.mend bound fun _ h₁ h₂ => (ha h₁ h₂).mono fun _ => And.left
  obtain ⟨u, u'⟩ := hp.mend bound fun _ h₁ h₂ => (ha h₁ h₂).mono fun _ => And.right
  exact ⟨⟨le_max_of_le_left (le_max_left ..), fun _ => rfl, rfl, bound,
    fun h => ⟨g _ h, u _ h⟩, fun h => ⟨g' _ h, u' _ h⟩, Iff.rfl⟩, hp⟩

open Function in
public lemma sewing {n : ℕ∞ω} (hn : n ≠ 0)
    {d e : Data} {m R : ℝ} {c K v} {φ : V 3 → V 3}
    (hp : Quiet.Past n m R e c K v) (ha : Quiet.Aligned m R c) (hs : e.StaticEnd m R)
    (hφ : Bijective φ) (cdφ : ContDiff ℝ n φ) (cdi : ContDiff ℝ n (invFun φ))
    (htail : ∃ r, ∀ x, r ≤ rad x → φ x = x)
    (hd : d.flipK = e.pullback φ) :
    ∃ l, Sewing l c K n ∧ l.d = d ∧ l.m = m ∧ l.R = R ∧ l.v = v ∧ l.σ = invFun φ := by
  obtain ⟨r₀, hr₀⟩ := Data.staticEnd_pullback_flip hs htail hd
  obtain ⟨r₁, hr₁⟩ := htail
  let σ := invFun φ
  have hl : LeftInverse σ φ := leftInverse_invFun hφ.1
  have hr : RightInverse σ φ := rightInverse_invFun hφ.2
  have hσ : Bijective σ := bijective_iff_has_inverse.mpr ⟨φ, hr, hl⟩
  have hσσ : invFun σ = φ := funext fun x =>
    hσ.1 ((rightInverse_invFun hσ.2 x).trans (hl x).symm)
  have he : d.flipK.pullback σ = e := by
    funext x
    rw [hd, ← Data.pullback_comp _ (cdφ.differentiable hn _)
      (cdi.differentiable hn _), show φ ∘ σ = id from funext hr, Data.pullback_id]
  subst e
  let l := attach m R d c K v σ (max r₀ r₁)
  obtain ⟨hr0, hr1⟩ : r₀ ≤ l.r ∧ r₁ ≤ l.r :=
    max_le_iff.mp (le_max_of_le_left (le_max_right ..))
  exact ⟨l, ⟨(attach_span (box hp hs) ha v _).toPatch,
    hp, hs, hσ, cdi, hσσ.symm ▸ cdφ, fun x hx => hr₀ x (hr0.trans hx),
    fun x hx => hφ.1 ((hr x).trans (hr₁ x (hr1.trans hx.le)).symm)⟩, rfl, rfl, rfl, rfl, rfl⟩

open Function in
public lemma sew_flip {n : ℕ∞ω} (hn : n ≠ 0)
    {d : Data} {m R : ℝ} {c K v}
    (hp : Quiet.Past n m R d.flipK c K v)
    (ha : Quiet.Aligned m R c) (hs : d.flipK.StaticEnd m R) :
    ∃ l, Sewing l c K n ∧ l.d = d ∧ l.m = m ∧ l.R = R ∧ l.v = v ∧ l.σ = id := by
  have inv : invFun (id : V 3 → V 3) = id := funext fun x =>
    leftInverse_invFun injective_id x
  rw [← inv]
  exact sewing hn hp ha hs bijective_id contDiff_id (inv.symm ▸ contDiff_id)
    ⟨0, fun _ _ => rfl⟩ (Data.pullback_id _).symm

variable {l : Leg} {c : Cartan.Cap} {K : Set (V 4)} {p : V 4} {x : V 3}

variable {n : ℕ∞ω}

namespace Seam

lemma grad (h : l.Seam p c) : l.N =ᶠ[𝓝 p] gradUp c.g c.Ω := by
  filter_upwards [h.g, h.Ω.eventuallyEq_nhds] with x hg hu
  rw [N, gradUp, gradUp, hg]
  simp only [pd, hu.fderiv_eq]

lemma vac (h : l.Seam p c) (hv : ∀ᶠ x in 𝓝 p, c.Vacuum n x) :
    ∀ᶠ x in 𝓝 p, RegVac l.g l.Ω x n ∧ Sliced (l.g x) := by
  filter_upwards [hv, h.g.eventuallyEq_nhds, h.Ω.eventuallyEq_nhds] with x hv hg hu
  exact ⟨(RegVac.cap hv).congr hg hu, hg.eq_of_nhds.symm ▸ hv.sliced.self_of_nhds⟩

public lemma phys (h : l.Seam p c) : l.physical =ᶠ[𝓝 p] c.physical :=
  phys_congr h.g h.Ω

end Seam

/-! ### Geometry -/

namespace Span
variable (h : l.Span c K n)
include h

lemma Rpos : 0 < l.R := by rarith [h.mass, h.radius]

lemma far (hx : l.R ≤ rad x) : Static.Outer l.m x :=
  ⟨h.mass, h.radius.trans_le hx⟩

public lemma b_edge (hx : Static.Outer l.m x) :
    l.b x = Static.B l.m l.R x - Static.F l.m x := by
  rw [h.b_eq]
  split
  · rfl
  · rename_i hn
    rw [Static.B_eq_F hx.rad_pos (by rarith [not_le.mp hn, h.Rpos]), sub_self]

public lemma depth_edge (hx : Static.Outer l.m (sp p)) :
    l.depth p = Static.F l.m (sp p) - l.bend p 0 := by
  rw [depth, h.b_edge hx, bend_zero]
  rarith

lemma b_inner (hx : rad x < 2 * l.R) : l.b x = 0 := by
  rw [h.b_eq]
  split
  · rename_i hn
    rw [Static.B_eq_F (h.far hn).rad_pos hx.le, sub_self]
  · rfl

lemma ev_inner (hx : rad x ≤ l.R) : l.b =ᶠ[𝓝 x] 0 :=
  (continuous_rad.continuousAt.eventually
    (gt_mem_nhds (show rad x < 2 * l.R by rarith [hx, h.Rpos]))).mono fun _ => h.b_inner

public lemma edge (hp : l.Added p) : l.Seam p (Quiet.edge l.m l.R) :=
  h.seam_edge (.inl ⟨hp.rad, hp.time⟩)

lemma edge_nonneg [Quiet.EdgeAPI] (hs : l.Seam p (Quiet.edge l.m l.R)) :
    0 ≤ l.Ω p ↔ 0 ≤ l.bend p 0 := by
  rw [hs.Ω.eq_of_nhds, le_iff_lt_or_eq, eq_comm, Quiet.EdgeAPI.Ω_pos_iff _ h.Rpos,
    Quiet.EdgeAPI.Ω_zero_iff _ h.Rpos, eq_comm, ← le_iff_lt_or_eq]
  rfl

variable [Static.API]

public lemma b_range : l.b x ∈ Icc (-3) 0 := by
  rcases le_total (rad x) l.R with hx | hx
  · rw [(h.ev_inner hx).eq_of_nhds]; exact ⟨by norm_num, le_rfl⟩
  · rw [h.b_edge (h.far hx)]
    have hf := Static.API.outerFacts (h.far hx)
    exact ⟨by rarith [hf.B_lower h.Rpos.le, hf.F_upper],
      sub_nonpos.mpr (hf.B_le_F _)⟩

public lemma cd_b : ContDiff ℝ ∞ l.b := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  rcases le_total (rad x) l.R with hx | hx
  · exact contDiffAt_const.congr_of_eventuallyEq (h.ev_inner hx)
  · have ho := h.far hx
    have hf := Static.API.outerFacts ho
    exact ((hf.B_cd l.R).sub hf.F_smooth.cd).congr_of_eventuallyEq
      (ho.eventually.mono fun _ => h.b_edge)

public lemma cd_depth : ContDiff ℝ ∞ l.depth :=
  (contDiff_apply ℝ ℝ 0).sub (h.cd_b.comp contDiff_sp)

public lemma zone (hp : l.Added p) : Static.Zone l.m (l.bend p) := by
  have ho := h.far hp.rad
  refine ⟨by rw [sp_bend]; exact ho, by rarith [hp.y], ?_⟩
  rarith [hp.depth, h.depth_edge ho, (Static.API.outerFacts ho).F_upper]

lemma edge_slice (hp : l.Added p) :
    Sliced (pullback l.bend (Static.h l.m) p) :=
  Static.API.sliced_bend (h.zone hp) h.Rpos hp.y hp.time

public lemma closed : IsClosed l.K := by
  rw [show l.K = K ∪ {p | l.Added p} by ext; exact h.mem]
  apply h.compact.isClosed.union
  let s := {p : V 4 | ((l.R ≤ rad (sp p) ∧ p 0 ≤ 0) ∧ 0 ≤ l.depth p)}
  have hs : IsClosed s :=
    ((isClosed_le continuous_const (continuous_rad.comp continuous_sp)).inter
      (isClosed_le (continuous_apply _) continuous_const)).inter
        (isClosed_le continuous_const h.cd_depth.continuous)
  have hc : ContinuousOn (fun p => l.bend p 0) s := fun _ hp =>
    ((continuous_apply _).continuousAt.comp
      (Static.API.bend_cd l.R (h.far hp.1.1)).continuousAt).continuousWithinAt
  rw [show {p | l.Added p} = s ∩ (fun p => l.bend p 0) ⁻¹' Ici 0 from
    Set.ext fun _ => ⟨fun ⟨a, b, c, d⟩ => ⟨⟨⟨a, b⟩, c⟩, d⟩, fun ⟨⟨⟨a, b⟩, c⟩, d⟩ => ⟨a, b, c, d⟩⟩]
  exact hc.preimage_isClosed_of_isClosed hs isClosed_Ici

public lemma bounded : ∃ c : ℝ, ∀ p ∈ l.K, |p 0| ≤ c := by
  obtain ⟨c, hc⟩ := (h.compact.image ((continuous_apply 0).abs)).bddAbove
  refine ⟨max c 3, fun p hp => ?_⟩
  rcases h.mem.mp hp with hp | hp
  · exact le_max_of_le_left (hc (mem_image_of_mem _ hp))
  · exact le_max_of_le_right (abs_le.mpr
      ⟨h.b_range.1.trans (sub_nonneg.mp hp.depth), hp.time.trans (by norm_num)⟩)

public lemma depth_nonneg (hp : p ∈ l.K) : 0 ≤ l.depth p := by
  rcases h.mem.mp hp with hp | hp
  · exact sub_nonneg.mpr (h.b_range.2.trans (h.nonneg hp).1)
  · exact hp.depth

public lemma decompose (hp : p ∈ l.K) (ht : 0 ≤ p 0) : p ∈ K := by
  rcases h.mem.mp hp with hp | hp
  · exact hp
  have hy := hp.y
  rw [bend_zero, hp.time.antisymm ht, sub_zero] at hy
  rw [← tx_sp p, hp.time.antisymm ht]
  exact (h.bottom hp.rad).mpr
    (((Static.API.outerFacts (h.far hp.rad)).B_nonneg _).mp hy)

omit [Static.API] in
public lemma inner_base (hx : rad x ≤ l.R) : l.base x = tx 0 x := by
  rw [base, (h.ev_inner hx).eq_of_nhds]; rfl

public lemma edge_base (hx : l.R ≤ rad x) : l.Added (l.base x) := by
  refine ⟨by simpa, h.b_range.2, by simp, ?_⟩
  rw [bend_zero, sp_base, base_zero, h.b_edge (h.far hx), sub_sub_cancel]
  rarith [(Static.API.outerFacts (h.far hx)).F_lower]

omit [Static.API] in
lemma R_lt (hx : l.r < rad x) : l.R < rad x := by
  rarith [h.threshold, hx, h.Rpos]

lemma K_tail (hx : l.r < rad (sp p)) :
    p ∈ l.K ↔ l.bend p 0 ∈ Icc 0 (Static.F l.m (sp p)) := by
  have ho := h.far (h.R_lt hx).le
  rw [h.mem, or_iff_right (fun hk => hx.not_ge (h.bound hk).le)]
  constructor
  · intro hp; exact ⟨hp.y, sub_nonneg.mp (h.depth_edge ho ▸ hp.depth)⟩
  · rintro ⟨hy, hf⟩
    refine ⟨(h.R_lt hx).le, ?_, (h.depth_edge ho).symm ▸ sub_nonneg.mpr hf, hy⟩
    rw [bend_zero] at hy
    refine (sub_nonneg.mp hy).trans (le_of_not_gt ?_)
    rw [(Static.API.outerFacts ho).B_pos]
    exact (h.threshold.trans_lt hx).not_gt

omit [Static.API] in
lemma edge_tail (hx : l.r < rad (sp p)) (hz : Static.Zone l.m (l.bend p)) :
    l.g p = l.R ^ 2 • Coord.pullback l.bend (Static.h l.m) p ∧
    l.Ω p = l.R * Far.y (l.bend p) := by
  have hs := h.seam_edge (.inr hx.le)
  have hw : Quiet.edgeWeight l.R (Far.y (l.bend p)) = l.R := by
    have hh : 4 * (l.R * Far.y (l.bend p)) - 1 ≤ 0 := by
      rw [Far.y, Far.t, Real.exp_neg, Real.exp_log hz.outer.rad_pos, sp_bend, inv_mul_eq_div,
        ← mul_div_assoc, ← mul_div_assoc, sub_nonpos,
        div_le_iff₀ (h.far (h.R_lt hx).le).rad_pos]
      rarith [h.Rpos * hz.2.2, h.Rpos, hx, h.threshold]
    simp [Quiet.edgeWeight, Real.smoothTransition.zero_of_nonpos hh]
  rw [hs.g.eq_of_nhds, hs.Ω.eq_of_nhds]
  exact ⟨congrArg (fun w => w^2 • _) hw, congrArg (· * _) hw⟩

variable [Quiet.EdgeAPI]

omit [Static.API] in
public lemma Ω_nonneg (hp : p ∈ l.K) : 0 ≤ l.Ω p := by
  rcases h.mem.mp hp with hp | hp
  · rw [(h.seam hp).Ω.eq_of_nhds]
    exact (h.nonneg hp).2
  · exact (h.edge_nonneg (h.edge hp)).mpr hp.y

omit [Static.API] in
lemma add_point (hd : 0 ≤ l.depth p) (hu : 0 ≤ l.Ω p) (ht : p 0 < 0) : p ∈ l.K := by
  have hx : l.R ≤ rad (sp p) := by
    by_contra! hx
    exact ht.not_ge ((h.ev_inner hx.le).eq_of_nhds.ge.trans (sub_nonneg.mp hd))
  have hs := h.seam_edge (.inl ⟨hx, ht.le⟩)
  exact h.mem.mpr (.inr ⟨hx, ht.le, hd, (h.edge_nonneg hs).mp hu⟩)

public lemma local_iff (hp : p ∈ l.K) {P : V 4 → Prop} (all : ∀ q ∈ l.K, P q)
    (fill : p ∈ K → ∀ᶠ q in 𝓝 p, 0 ≤ q 0 → 0 ≤ c.Ω q → P q → q ∈ K) :
    ∀ᶠ q in 𝓝 p, q ∈ l.K ↔ 0 ≤ l.depth q ∧ 0 ≤ l.Ω q ∧ P q := by
  have ev : ∀ᶠ q in 𝓝 p, 0 ≤ q 0 → 0 ≤ l.Ω q → P q → q ∈ K := by
    rcases lt_or_ge (p 0) 0 with ht | ht
    · filter_upwards [(continuous_apply _).continuousAt.eventually (gt_mem_nhds ht)]
        with q hq hle using (hq.not_ge hle).elim
    · have hK := h.decompose hp ht
      filter_upwards [fill hK, (h.seam hK).Ω] with q hq eq
      rwa [eq]
  filter_upwards [ev] with q hq
  refine ⟨fun h' => ⟨h.depth_nonneg h', h.Ω_nonneg h', all _ h'⟩, fun ⟨hd, hu, hP⟩ => ?_⟩
  rcases lt_or_ge (q 0) 0 with ht | ht
  · exact h.add_point hd hu ht
  · exact h.mem.mpr (.inl (hq ht hu hP))

public lemma vac (hp : p ∈ l.K) :
    ∀ᶠ x in 𝓝 p, RegVac l.g l.Ω x (min n ∞) ∧ Sliced (l.g x) := by
  rcases h.mem.mp hp with hk | ha
  · exact (h.seam hk).vac ((h.vacuum hk).mono fun _ hx => hx.of_le (min_le_left ..))
  · exact (h.edge ha).vac ((Quiet.EdgeAPI.vacuum h.Rpos (h.zone ha) (h.edge_slice ha)).mono
      fun _ hx => hx.of_le (min_le_right ..))

lemma equations [CurvatureAPI] [BianchiAPI] (hp : p ∈ l.K)
    (hn : 3 ≤ n) (hf : n ≤ ∞) {m : ℕ∞ω} (hm : m + 2 ≤ n) :
    ∀ᶠ q in 𝓝 p, l.Equations m q := by
  have hv := h.vac hp
  rw [min_eq_left hf] at hv
  exact hv.eventually_nhds.mono fun _ he => RegVac.equations hn h.s_eq
    (he.mono fun _ => And.left) he.self_of_nhds.2 hm

/-! ### Recover the data

On the unbent edge bottom the physical metric germ (after straightening by
`shift`) is also obtained by taking a larger auxiliary bend radius with the
given point in its horizontal region.
-/
lemma edge_phys (hx : l.R ≤ rad x) {r : ℝ} (hr : rad x < 2 * r) :
    pullback l.shift l.physical =ᶠ[𝓝 (tx 0 x)]
      pullback (Static.bend l.m r) (Far.phys (Static.h l.m)) := by
  have cd : ContDiff ℝ ∞ l.shift :=
    ((contDiff_apply ℝ ℝ 0).add (h.cd_b.comp contDiff_sp)).tx contDiff_sp
  have hp := (h.edge (h.edge_base hx)).phys
  rw [← shift_tx_zero, Quiet.EdgeAPI.physical _ h.Rpos] at hp
  have ct : Tendsto sp (𝓝 (tx 0 x)) (𝓝 x) := by simpa using continuous_sp.tendsto (tx 0 x)
  have ev := ct.eventually (h.far hx).eventually
  have hb : l.bend ∘ l.shift =ᶠ[𝓝 (tx 0 x)] Static.bend l.m r := by
    filter_upwards [ev, ct.eventually
      (continuous_rad.continuousAt.eventually (gt_mem_nhds hr))] with p ho hp
    rw [Function.comp_apply, bend, Static.bend, sp_shift, shift_zero, h.b_edge ho,
      Static.bend, Static.B_eq_F ho.rad_pos hp.le]
    congr 1; rarith
  refine EventuallyEq.trans ?_ (pullback_congr hb _)
  filter_upwards [cd.continuous.continuousAt.eventually hp, ev] with p he ho
  have cb : DifferentiableAt ℝ l.bend (l.shift p) :=
    (Static.API.bend_cd _ (by rw [sp_shift]; exact ho)).differentiableAt (by decide)
  rw [pullback_comp cb (cd.differentiable (by decide) p), pullback, he]
  rfl

public lemma data [SecondAPI] (hp : l.base x ∈ l.K) :
    sliceData (pullback l.shift l.physical) 0 =ᶠ[𝓝 x] l.d.flipK.pullback l.σ := by
  rcases le_or_gt (rad x) l.R with hx | hx
  · rw [h.inner_base hx] at hp
    have hk := h.decompose hp le_rfl
    have hb : l.shift =ᶠ[𝓝 (tx 0 x)] id := by
      have ct : Tendsto sp (𝓝 (tx 0 x)) (𝓝 x) := by simpa using continuous_sp.tendsto (tx 0 x)
      filter_upwards [ct.eventually (h.ev_inner hx)] with p hp
      simp [shift, hp]
    have hg := pullback_congr hb l.physical
    rw [pullback_id] at hg
    have ct : Continuous (tx 0 : V 3 → V 4) := continuous_const.tx continuous_id
    filter_upwards [ct.continuousAt.eventually (hg.trans (h.seam hk).phys).eventuallyEq_nhds,
      h.inner hk hx]
    exact fun _ he h => (sliceData_congr he).trans h.2
  · filter_upwards [continuous_rad.continuousAt.eventually (lt_mem_nhds hx)] with x hx
    replace hx := hx.le
    have hr : rad x < 2 * rad x := by rarith [hx, h.Rpos]
    rw [sliceData_congr (h.edge_phys hx hr), h.static x hx]
    exact (Static.API.bottomFacts (h.far hx)).sliceData hr

end Span

/-! ### Temporal bottom band

On the unbent edge near zero depth the depth differential is a positive
combination of the two optical differentials, with a uniform depth range.
-/
private lemma optical_arith {a r y t b : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hs : t * y ≤ 0)
    (h : 0 < a*t - r*y) (hb : 0 < b) : 0 < b*t - r*y := by
  rcases mul_nonpos_iff.mp hs with ⟨ht, hy⟩ | ⟨ht, hy⟩
  · rcases ht.eq_or_lt with e | h'
    · subst t; simpa using h
    · rarith [hb * h', hr * hy]
  · rarith [h, ha * ht, hr * hy]

section
open Static
variable [Static.API] {m : ℝ}

lemma static_sign (hz : Zone m p) (v : V 4) (hv : bil (Static.h m p) v v ≤ 0) :
    (Far.dt p ⬝ᵥ v) * (Far.dy p ⬝ᵥ v) ≤ 0 := by
  have hf := Static.API.zoneFacts hz
  rw [hf.bil_h] at hv
  have hp := mul_pos (show 0 < lap m p by rarith [hf.lap_lower]) hz.outer.rad_pos
  by_contra! hn
  have hnn (w : V 3) : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rarith [hv, hp * hn, sq_nonneg (L m p) * hnn (fderiv ℝ Raw.ang p v)]

def amp (m : ℝ) (x : V 3) : ℝ :=
  Raw.alpha (z m x) * F m x ^ 2 * (1 - z m x * F m x) / 2

lemma amp_lower (ho : Outer m x) : 1/2 < amp m x := by
  have hz : 0 ≤ z m x := div_nonneg (by rarith [ho.1]) ho.rad_pos.le
  have hz' : z m x < 1/10 := (div_lt_iff₀ ho.rad_pos).mpr (by rarith [ho.1, ho.2])
  have ha : 1 ≤ Raw.alpha (z m x) := by
    apply (le_div_iff₀ (by rarith [hz'])).mpr
    rarith [hz, hz * hz, hz * hz * hz]
  have hf := Static.API.outerFacts ho
  have hs : 2 < Raw.alpha (z m x) * F m x ^ 2 := by
    rarith [ha * sq_nonneg (F m x), hf.F_lower, hf.F_lower * hf.F_lower]
  have hb : 1/2 < 1 - z m x * F m x := by rarith [hz * hf.F_upper, hz']
  unfold amp
  rarith [hs, hb, hs * hb]

lemma d_depth_flat (ho : Outer m (sp p)) (v : V 4) :
    fderiv ℝ (fun q : V 4 => F m (sp q) - q 0) p v =
      (amp m (sp p) - (F m (sp p) - p 0)) * (Far.dt p ⬝ᵥ v) -
        rad (sp p) * (Far.dy p ⬝ᵥ v) := by
  have hf := Static.API.outerFacts ho
  have hd := (hf.F_smooth.cd.differentiableAt (by decide)).hasFDerivAt
  calc
    _ = fderiv ℝ (F m) (sp p) (sp v) - v 0 :=
      DFunLike.congr_fun (((hd.comp p (spCLM 3).hasFDerivAt).sub
        (hasFDerivAt_apply _ _)).fderiv) v
    _ = _ := by
      rw [hf.d_F, Far.dy_dot ho.ne_zero, Far.t, Real.exp_neg, Real.exp_log ho.rad_pos,
        mul_inv_cancel_left₀ ho.rad_pos.ne']
      rw [show -(dir (sp p) ⬝ᵥ sp v) / rad (sp p) = Far.dt p ⬝ᵥ v by
        rw [Far.dt_dot ho.ne_zero, dir, smul_dotProduct, smul_eq_mul, sq, div_mul_eq_div_div]
        rw [inv_mul_eq_div]; rarith]
      unfold amp
      rarith

/-- The flat-bottom depth at the static end is temporal on a uniform
band, in the bent coordinates. Use also when the unbending is done
on a future leg rather than a past leg. -/
lemma temporal_edge [Quiet.EdgeAPI] {R : ℝ}
    (hR : 0 < R) (hz : Zone m (Static.bend m R p))
    (ht : p 0 ≤ 0) (hy : 0 ≤ Static.bend m R p 0)
    (hd : F m (sp p) - Static.bend m R p 0 ≤ 1/2)
    {g : Mat 4 4} (hg : g = (Quiet.edge m R).g p) (hs : Sliced g)
    (v : V 4) (hv : (Cone.ofSlice g).causal v) (hn : v ≠ 0) :
    0 < fderiv ℝ (fun x => F m (sp x) - Static.bend m R x 0) p v := by
  have ho : Outer m (sp p) := by simpa using hz.outer
  let q := Static.bend m R p
  let w := jacmat (Static.bend m R) p *ᵥ v
  have hb : bil (Static.h m q) w w ≤ 0 := by
    have hh := (hs.causal_iff.mp hv).1
    rw [hg, Quiet.edge] at hh
    simp only [Quiet.edgeMetric, pullback, smul_bil, bil_pull] at hh
    exact le_of_not_gt fun hb => hh.not_gt (mul_pos
      (sq_pos_of_pos (Quiet.EdgeAPI.edgeWeight_pos hR _)) hb)
  have cb := (Static.API.bend_cd R ho).differentiableAt (by decide)
  have cb' := (Static.API.bend_cd R hz.outer).differentiableAt (by decide)
  have hw : jacmat (Static.bend m R) q *ᵥ w = v := by
    dsimp only [w, q]
    rw [Matrix.mulVec_mulVec, ← jacmat_comp cb' cb,
      show Static.bend m R ∘ Static.bend m R = id from funext (Static.bend_bend m R),
      jacmat_id, Matrix.one_mulVec]
  obtain ⟨a, ha', hm⟩ := Static.API.d_bend hz.outer hR hy (by
    rw [Static.sp_bend, Static.bend_zero]; rarith [ht])
  have hv' : 0 < jacmat (Static.bend m R) q 0 ⬝ᵥ w :=
    (hs.causal_pos hv hn).trans_eq (congrFun hw 0).symm
  rw [hm, sub_dotProduct, smul_dotProduct, smul_dotProduct] at hv'
  let f (q : V 4) := F m (sp q) - q 0
  have cf : DifferentiableAt ℝ f (Static.bend m R p) :=
    (((Static.API.outerFacts hz.outer).F_smooth.cd.differentiableAt
      (by decide)).comp _ differentiable_sp.differentiableAt).sub (differentiableAt_apply ..)
  rw [show (fun x => F m (sp x) - Static.bend m R x 0) = f ∘ Static.bend m R by ext; simp [f],
    fderiv_comp p cf cb, ContinuousLinearMap.comp_apply, ← jacmat_mulVec]
  unfold f
  rw [d_depth_flat hz.outer]
  refine optical_arith ha' hz.outer.rad_pos (static_sign hz w hb) hv' ?_
  rw [Static.sp_bend]
  exact sub_pos.mpr (hd.trans_lt (amp_lower ho))

end

namespace Span
open Cone.Extensions
variable [Static.API] [Quiet.EdgeAPI] (h : l.Span c K n)
include h

@[expose] public def Band (l : Leg) (p : V 4) : Prop :=
  0 < l.Ω p ∧ (Cone.ofSlice (l.g p)).temporal (fun i => pd i l.depth p)

lemma edge_band (ha : l.Added p) (hd : l.depth p ≤ 1/2) : Band l p := by
  have ho := h.far ha.rad
  have hz := h.zone ha
  constructor
  · rw [(h.edge ha).Ω.eq_of_nhds, Quiet.EdgeAPI.Ω_pos_iff _ h.Rpos]
    change 0 < l.bend p 0
    rarith [hd, h.depth_edge ho, (Static.API.outerFacts ho).F_lower]
  intro v hv hn
  have hs := (h.vac (h.mem.mpr (.inr ha))).self_of_nhds.2
  rw [dotProduct_comm]
  suffices 0 < fderiv ℝ l.depth p v by
    rw [fderiv_apply_eq_sum_pd] at this; exact this
  have he : l.depth =ᶠ[𝓝 p] fun x => Static.F l.m (sp x) - l.bend x 0 :=
    (continuous_sp.continuousAt.eventually ho.eventually).mono fun _ hx => h.depth_edge hx
  rw [he.fderiv_eq]
  exact temporal_edge h.Rpos hz ha.time ha.y (he.eq_of_nhds.symm.trans_le hd)
    (h.edge ha).g.eq_of_nhds hs v hv hn

public lemma base_band (hp : l.base x ∈ l.K) : Band l (l.base x) := by
  rcases le_total (rad x) l.R with hx | hx
  · rw [h.inner_base hx] at hp ⊢
    have hk := h.decompose hp le_rfl
    have ct : Tendsto sp (𝓝 (tx 0 x)) (𝓝 x) := by simpa using continuous_sp.tendsto (tx 0 x)
    have hb : l.depth =ᶠ[𝓝 (tx 0 x)] fun p => p 0 := by
      filter_upwards [ct.eventually (h.ev_inner hx)] with q hq
      simp [depth, hq]
    rw [Band, (h.seam hk).Ω.eq_of_nhds, (h.inner hk hx).self_of_nhds.1]
    refine ⟨zero_lt_one, ?_⟩
    have hs := (h.vac (h.mem.mpr (.inl hk))).self_of_nhds.2
    convert hs.temporal using 1
    funext i
    rw [hb.pd_eq, pd_proj, Pi.single_apply]
    simp only [eq_comm (a := (0 : Fin 4))]
  · exact h.edge_band (h.edge_base hx) (by rw [depth_base]; norm_num)

lemma ev_band (hp : p ∈ l.K) (hb : Band l p) : ∀ᶠ q in 𝓝 p, Band l q := by
  obtain ⟨hv, hs⟩ := (h.vac hp).self_of_nhds
  have hc := hv.metric.contDiffAt.continuousAt.tendsto.cone_ofSlice hs
    hv.metric.eventually_isSymm
  have hd : Continuous (fun p i => pd i l.depth p) :=
    continuous_pi fun i => (h.cd_depth.pd (m := ∞) i le_rfl).continuous
  exact (hv.cd.continuousAt.eventually (lt_mem_nhds hb.1)).and
    (hc.eventually_temporal (hd.tendsto p) hb.2)

public lemma band : ∃ δ, 0 < δ ∧ ∀ p ∈ l.K, l.depth p ≤ δ → Band l p := by
  have he (p) (hk : p ∈ K) (hd : l.depth p ≤ 0) : ∀ᶠ q in 𝓝 p, Band l q := by
    have hp := h.mem.mpr (.inl hk)
    apply h.ev_band hp
    have e := l.depth_eq_zero.mp (hd.antisymm (h.depth_nonneg hp))
    rw [e] at hp ⊢
    exact h.base_band hp
  obtain ⟨δ, hδ, hδ'⟩ := widen_compact h.compact h.cd_depth.continuous.continuousOn he
  refine ⟨min δ (1/2), lt_min hδ (by norm_num), fun p hp hd => ?_⟩
  rcases h.mem.mp hp with hk | ha
  · exact hδ' p hk (le_min_iff.mp hd).1
  · exact h.edge_band ha (le_min_iff.mp hd).2

end Span

/-! ### The quiet past -/

namespace Sewing
variable (h : l.Sewing c K n)
include h

lemma vertex : l.v ∈ l.face :=
  ⟨h.mem.mpr (.inl h.past.vertex),
    (h.seam h.past.vertex).Ω.eq_of_nhds.trans h.past.Ω_zero⟩

lemma cone_iff :
    ∀ᶠ p in 𝓝 l.v, p ∈ l.K ↔ 0 ≤ l.Ω p ∧ 0 ≤ l.N p 0 := by
  have hs := h.seam h.past.vertex
  filter_upwards [hs.Ω, hs.grad, h.past.cone_iff,
    (continuous_apply _).continuousAt.eventually (lt_mem_nhds h.past.time_pos)]
    with p hu hg hc ht
  rw [h.mem, or_iff_left (fun ha => ht.not_ge ha.time), hu, hg, hc]

variable [Static.API]

lemma base_mem : l.base x ∈ l.K := by
  rw [h.mem]
  rcases le_total (rad x) l.R with hx | hx
  · rw [h.span.inner_base hx]
    exact .inl (h.past.bottom.mpr (by rarith [hx, h.span.Rpos]))
  · exact .inr (h.span.edge_base hx)

variable [Quiet.EdgeAPI]

lemma local_iff (hp : p ∈ l.K) (hn : p ≠ l.v) :
    ∀ᶠ q in 𝓝 p, q ∈ l.K ↔ 0 ≤ l.depth q ∧ 0 ≤ l.Ω q := by
  simpa using h.span.local_iff hp (P := fun _ => True) (by simp) fun hk =>
    (h.past.local_iff hk hn).mono fun _ e ht ho _ => e.mpr ⟨ht, ho⟩

lemma outflow (hp : p ∈ l.face) (hn : p ≠ l.v) : 0 < l.N p 0 := by
  rcases h.mem.mp hp.1 with hk | ha
  · rw [(h.seam hk).grad.eq_of_nhds]
    exact (h.past.scri hk hn ((h.seam hk).Ω.eq_of_nhds.symm.trans hp.2)).1
  · rw [(h.span.edge ha).grad.eq_of_nhds]
    exact (Quiet.EdgeAPI.outflow h.span.Rpos (h.span.zone ha) (h.span.edge_slice ha)
      ((h.span.edge ha).Ω.eq_of_nhds.symm.trans hp.2)).1

lemma s_neg : l.s l.v < 0 := by
  have hv := (h.span.vac h.vertex.1).self_of_nhds.1
  obtain ⟨b, hb, he⟩ := h.past.hess
  have hs := h.seam h.past.vertex
  rw [h.s_eq, scaleS_apex hv.metric h.vertex.2 (s := b)]
  · exact hb
  · rw [hessian_congr hs.g hs.Ω, hs.g.eq_of_nhds, he]

public lemma good_of_le [CurvatureAPI] [BianchiAPI] [SecondAPI]
    (hn : 3 ≤ n) (hf : n ≤ ∞) {m : ℕ∞ω} (hm : m + 2 ≤ n) : l.Good m where
  equations _ hp := h.span.equations hp hn hf hm
  closed := h.span.closed
  bounded := h.span.bounded
  cd_b := h.span.cd_b.of_le (le_self_add.trans (hm.trans hf))
  depth_nonneg _ := h.span.depth_nonneg
  Ω_nonneg _ := h.span.Ω_nonneg
  local_iff _ := h.local_iff
  vertex := h.vertex
  crit := (h.seam h.past.vertex).Ω.fderiv_eq.trans h.past.crit
  s_neg := h.s_neg
  cone_iff := h.cone_iff
  outflow _ := h.outflow
  base_mem _ := h.base_mem
  band := h.span.band
  sliceData := funext fun _ => (h.span.data h.base_mem).eq_of_nhds
  σ_bij := h.σ_bij
  cd_σ := h.cd_σ.of_le (le_self_add.trans hm)
  cd_inv := h.cd_inv.of_le (le_self_add.trans hm)
  mass := h.past.mass
  bend_radius := h.past.radius
  threshold := h.threshold
  static_end := h.static_end
  σ_tail := h.σ_tail
  b_tail _ hx := h.span.b_edge (h.span.far (h.span.R_lt hx).le)
  g_tail _ hx hz := (h.span.edge_tail hx hz).1
  Ω_tail _ hx hz := (h.span.edge_tail hx hz).2
  K_tail _ := h.span.K_tail

omit h in
public lemma good [CurvatureAPI] [BianchiAPI] [SecondAPI] (hs : l.Sewing c K) :
    l.Good ∞ :=
  hs.good_of_le (by decide) le_rfl le_rfl

end Sewing
end Leg

public theorem leg_provider [Static.API] [Quiet.EdgeAPI] [CurvatureAPI] [BianchiAPI]
    [SecondAPI] : LegAPI where
  leg h := by
    obtain ⟨_, _, _, _, _, _, _, hp, ha, hs, hφ, cdφ, cdi, htail, hd⟩ := h.2
    obtain ⟨_, hs, he, _⟩ := Leg.sewing (by decide) hp ha hs hφ cdφ cdi htail hd
    exact ⟨_, hs.good, he⟩
  polar h := h.polar

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.NP.leg_provider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP
