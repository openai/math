module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FutureComparison
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Count
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorNormalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManInverse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTangentBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManProd
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Monotone

/-!
# Chronology comparison

This supplies `ComparisonAPI`. For the local separation application
(`comparison`), we also use the Einstein rigidity theorem from `Count`.

We need the chronological reconstruction result (cf. citations HKM
and Malament). We give a proof in the form
needed here. We work locally also at finite regularity for `local_conformal`:
the metrics need only be C^(k+1), for k ≥ 1; the incidence geometry and
transition map are C^k. Read 'smooth' as C^k in that case.

* We first prove web regularity on an open set of a four-dimensional
  vector space. This takes an incidence function with similar properties
  to a world function. Any homeomorphism between such spaces preserving
  the incidence relation (these functions' zeros) has the same regularity.
* Cutting with triples of incident surfaces we get corresponding smooth
  probes; their optical functions intertwine up to monotone changes in
  parameter. Thus in many coordinate systems our map looks componentwise.
* Why that gives regularity: use input coordinates starting with an
  optical function a but output coordinates starting with a *different*
  one C (lowercase symbols on source, uppercase counterparts on target).
  Arrange that the remaining coordinates are b and B, thus B after our
  map doesn't change when moving just in a. Now the derivative of the
  parameter change for a can be computed by holding b fixed, once at
  a point where the parameter change from c to C is differentiable.
  Since (a, c) is submersive, we can do this computation at *every*
  nearby value of a with the *same* value of c. That also enables a smooth
  bootstrap. See `Web.propagate`.
* In small exponential charts, we have such incidence via the world
  function. Its negative locus detects chronology in either direction;
  use strong causality to also handle ambient chronology. Thus chronological
  isomorphisms give diffeomorphisms. Matching cones gives conformality.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

noncomputable section
section
namespace Web
open Function Set Filter Module
open scoped Topology ContDiff

local notation "D" => fderiv ℝ
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Order where
  k : ℕ∞ω
  pos : 1 ≤ k
  top : k ≤ ∞

lemma Order.nz (m : Order) : m.k ≠ 0 := (zero_lt_one.trans_le m.pos).ne'

variable {m : Order}

structure Subm (m : Order) (a : E → F) (x : E) : Prop where
  cd : ContDiffAt ℝ m.k a x
  onto : Surjective (D a x)

namespace Subm

lemma scalar {a : E → ℝ} (ha : ContDiffAt ℝ m.k a x)
    {v} (hv : D a x v ≠ 0) : Subm m a x := by
  refine ⟨ha, fun y => ⟨(y / D a x v) • v, ?_⟩⟩
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]

variable {a : E → F}

lemma add (ha : Subm m a x) {b : E → ℝ} (hb : ContDiffAt ℝ m.k b x)
    {v} (hv : D a x v = 0) (hv' : D b x v ≠ 0) : Subm m (fun z => (a z, b z)) x := by
  refine ⟨ha.cd.prodMk hb, ?_⟩
  rw [((ha.cd.differentiableAt m.nz).hasFDerivAt.prodMk
    (hb.differentiableAt m.nz).hasFDerivAt).fderiv]
  rintro ⟨y, t⟩
  obtain ⟨w, hw⟩ := ha.onto y
  refine ⟨w + ((t - D b x w) / D b x v) • v, Prod.ext ?_ ?_⟩
  · simp [hv, hw]
  · simp [div_mul_cancel₀ _ hv']

variable [FiniteDimensional ℝ F]

lemma kernel (a : E → F) (x : E) (hd : finrank ℝ F < finrank ℝ E) :
    ∃ v : E, v ≠ 0 ∧ D a x v = 0 := by
  by_contra! h
  apply hd.not_ge
  refine LinearMap.finrank_le_finrank_of_injective (f := (D a x).toLinearMap) ?_
  intro u v e
  by_contra hne
  exact h _ (sub_ne_zero.mpr hne) (by rw [map_sub]; exact sub_eq_zero.mpr e)

variable [FiniteDimensional ℝ E]

lemma invert (ha : Subm m a x) (hd : finrank ℝ E = finrank ℝ F) :
    ∃ g, ContDiffAt ℝ m.k g (a x) ∧ (∀ᶠ z in 𝓝 x, g (a z) = z) ∧ ∀ᶠ z in 𝓝 (a x), a (g z) = z := by
  let := FiniteDimensional.complete ℝ E
  let e := (LinearEquiv.ofBijective (D a x).toLinearMap
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr ha.onto, ha.onto⟩)
      |>.toContinuousLinearEquiv
  have h : HasStrictFDerivAt a (e : _ →L[ℝ] _) x := ha.cd.hasStrictFDerivAt m.nz
  exact ⟨_, ha.cd.to_localInverse h.hasFDerivAt m.nz,
    h.eventually_left_inverse, h.eventually_right_inverse⟩

omit [FiniteDimensional ℝ E] in
lemma split (ha : Subm m a x) :
    ∃ g, ContDiffAt ℝ m.k g (a x) ∧ g (a x) = x ∧ ∀ᶠ z in 𝓝 (a x), a (g z) = z := by
  obtain ⟨L, hL⟩ := LinearMap.exists_rightInverse_of_surjective (D a x).toLinearMap
    (LinearMap.range_eq_top.mpr ha.onto)
  let u (z : F) := x + L.toContinuousLinearMap z
  have hu : ContDiff ℝ m.k u := contDiff_const.add (L.toContinuousLinearMap.contDiff)
  have h0 : u 0 = x := by simp [u]
  have h : Subm m (a ∘ u) 0 := by
    refine ⟨(h0.symm ▸ ha.cd : ContDiffAt ℝ m.k a (u 0)).comp 0 hu.contDiffAt, ?_⟩
    have hda : HasFDerivAt a (D a x) (u 0) := by
      rw [h0]
      exact (ha.cd.differentiableAt m.nz).hasFDerivAt
    have hdu : HasFDerivAt u L.toContinuousLinearMap 0 :=
      L.toContinuousLinearMap.hasFDerivAt.const_add x
    rw [(hda.comp 0 hdu).fderiv]
    exact fun z => ⟨z, DFunLike.congr_fun hL z⟩
  obtain ⟨g, hg, hl, hr⟩ := h.invert rfl
  refine ⟨u ∘ g, ?_⟩
  rw [show a x = (a ∘ u) 0 from congrArg a h0.symm]
  exact ⟨hu.contDiffAt.comp _ hg, (congrArg u hl.self_of_nhds).trans h0, hr⟩

end Subm

abbrev T := ℝ × (ℝ × ℝ)

lemma Subm.post {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {a : E → F} (ha : Subm m a x) (e : F ≃L[ℝ] G) : Subm m (e ∘ a) x := by
  refine ⟨e.contDiff.contDiffAt.comp _ ha.cd, ?_⟩
  rw [(e.hasFDerivAt.comp _ (ha.cd.differentiableAt m.nz).hasFDerivAt).fderiv]
  exact e.surjective.comp ha.onto

/-- A plentiful supply of pairs of submersions. -/
def Rich (m : Order) (r : (E → ℝ) → (E → ℝ) → Prop) (x y : E) : Prop :=
  ∀ v : E, v ≠ 0 → ∀ w : E, w ≠ 0 →
    ∃ a A, Subm m a x ∧ Subm m A y ∧ r a A ∧ D a x v ≠ 0 ∧ D A y w ≠ 0

variable {y : E} {r : (E → ℝ) → (E → ℝ) → Prop}

lemma Rich.step [FiniteDimensional ℝ F] (h : Rich m r x y)
    {a A : E → F} (ha : Subm m a x) (hA : Subm m A y) (d : finrank ℝ F < finrank ℝ E) :
    ∃ b B, r b B ∧ Subm m (fun z => (a z, b z)) x ∧ Subm m (fun z => (A z, B z)) y := by
  obtain ⟨v, hv, hv'⟩ := Subm.kernel a x d
  obtain ⟨w, hw, hw'⟩ := Subm.kernel A y d
  obtain ⟨b, B, hb, hB, hr, hv'', hw''⟩ := h v hv w hw
  exact ⟨_, _, hr, ha.add hb.cd hv' hv'', hA.add hB.cd hw' hw''⟩

lemma Rich.fill (h : Rich m r x y)
    {a A : E → ℝ} (ha : Subm m a x) (hA : Subm m A y) (d : finrank ℝ E = 4) :
    ∃ b B p P q Q, r b B ∧ r p P ∧ r q Q ∧
      Subm m (fun z => (a z, b z, p z, q z)) x ∧ Subm m (fun z => (A z, B z, P z, Q z)) y := by
  obtain ⟨_, _, hb, h₁, h₂⟩ := h.step ha hA (by simp [d])
  obtain ⟨_, _, hp, h₁, h₂⟩ := h.step h₁ h₂ (by simp [d])
  obtain ⟨_, _, hq, h₁, h₂⟩ := h.step h₁ h₂ (by simp [d])
  exact ⟨_, _, _, _, _, _, hb, hp, hq,
    (h₁.post (.prodAssoc ..)).post (.prodAssoc ..),
    (h₂.post (.prodAssoc ..)).post (.prodAssoc ..)⟩

variable {n : ℕ} {a A c C : E → ℝ} {φ ψ : ℝ → ℝ}

lemma lt_inf (n : ℕ) : (n : ℕ∞ω) < ∞ := WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)

/-- Move to the differentiability locus of ψ while keeping `a` fixed. -/
lemma move (h : Subm m (fun z => (a z, c z)) x) (hs : (n : ℕ∞ω) ≤ m.k)
    (hψ : ∃ᶠ t in 𝓝 (c x), DifferentiableAt ℝ ψ t)
    (r : E → (ℝ →L[ℝ] ℝ) → ℝ →L[ℝ] ℝ)
    (hr : ∀ᶠ z in 𝓝 x, ∀ L, ContDiffAt ℝ n (fun y => r y L) z ∧
      (HasFDerivAt ψ L (c z) → HasFDerivAt φ (r z L) (a z))) :
    ContDiffAt ℝ (n + 1) φ (a x) := by
  obtain ⟨g, hg, he, hp⟩ := h.split
  have tend : Tendsto g (𝓝 (a x, c x)) (𝓝 x) := by simpa only [he] using hg.continuousAt.tendsto
  have hgood := (((hg.of_le hs).eventually (lt_inf n).ne).and
    ((tend.eventually hr).and hp)).eventually_nhds
  obtain ⟨s, hs, hs'⟩ := (hψ.and_eventually
    ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hgood)).exists
  let L := D ψ s
  let r' (t : ℝ) := r (g (t, s)) L
  have ev : ∀ᶠ t in 𝓝 (a x), HasFDerivAt φ (r' t) t := by
    filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hs'] with t ht
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj ht.2.2
    have h₃ := (ht.2.1 L).2
    rw [h₁, h₂] at h₃
    exact h₃ hs.hasFDerivAt
  obtain ⟨hgs, hrs, -⟩ := hs'.self_of_nhds
  refine contDiffAt_succ_iff_hasFDerivAt.mpr ⟨r', ⟨_, ev, fun _ ht => ht⟩, ?_⟩
  exact (hrs L).1.comp (a x) (hgs.comp (a x) (contDiffAt_id.prodMk contDiffAt_const))

open ContinuousLinearMap

/-- With coordinates `(a, b)`, suppose locally
`φ(a) = k(ψ(u(a, b)), θ(b))`, with `u(a, b) = c`.
Differentiate keeping `b` frozen. -/
lemma propagate
    {b : E → F} {θ : F → F} {k u : ℝ × F → ℝ}
    (h : Subm m (fun z => (a z, c z)) x)
    (hψ : ∃ᶠ t in 𝓝 (c x), DifferentiableAt ℝ ψ t) (hs : (n : ℕ∞ω) + 1 ≤ m.k)
    (hst : ContDiffAt ℝ n (fun z => (a z, b z)) x)
    (hST : ContDiffAt ℝ n (fun z => (ψ (c z), θ (b z))) x)
    (hu : ContDiffAt ℝ m.k u (a x, b x))
    (hk : ContDiffAt ℝ m.k k (ψ (c x), θ (b x)))
    (he : ∀ᶠ z in 𝓝 x, u (a z, b z) = c z)
    (hp : ∀ᶠ z in 𝓝 (a x, b x), φ z.1 = k (ψ (u z), θ z.2)) :
    ContDiffAt ℝ (n + 1) φ (a x) := by
  let i := inl ℝ ℝ F
  apply move h (le_self_add.trans hs) hψ (fun z L =>
    D k (ψ (c z), θ (b z)) ∘L i ∘L L ∘L D u (a z, b z) ∘L i)
  have hs₁ := (hu.fderiv_right hs).comp x hst
  have hs₂ := (hk.fderiv_right hs).comp x hST
  filter_upwards [hs₁.eventually (lt_inf n).ne, hs₂.eventually (lt_inf n).ne,
    hst.continuousAt.eventually ((hu.of_le m.pos).eventually (lt_inf 1).ne),
    hST.continuousAt.eventually ((hk.of_le m.pos).eventually (lt_inf 1).ne),
    he, hst.continuousAt.eventually hp.eventually_nhds] with z h₁ h₂ hu' hk' e p L
  refine ⟨h₂.clm_comp (contDiffAt_const.clm_comp
    (contDiffAt_const.clm_comp (h₁.clm_comp contDiffAt_const))), fun hd => ?_⟩
  rw [← e] at hd hk' ⊢
  have du := (hu'.differentiableAt (by decide)).hasFDerivAt
  have dk := (hk'.differentiableAt (by decide)).hasFDerivAt
  have d₁ := hd.comp (a z) (du.comp (a z) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (a z) (b z)))
  have d₂ := (hasFDerivAt_prodMk_left _ (θ (b z))).comp (a z) d₁
  exact (dk.comp (a z) d₂).congr_of_eventuallyEq
    ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually p)

def Link (m : Order) (f : E → E) (x : E) (a A : E → ℝ) : Prop :=
  Subm m a x ∧ ContDiffAt ℝ m.k A (f x) ∧
    ∃ φ : ℝ → ℝ, (∀ᶠ z in 𝓝 x, A (f z) = φ (a z)) ∧
      ∃ᶠ t in 𝓝 (a x), DifferentiableAt ℝ φ t

variable [FiniteDimensional ℝ E] {f : E → E}

lemma upgrade_aux [FiniteDimensional ℝ F]
    (hf : ContDiffAt ℝ n f x)
    (ha : Link m f x a A)
    (hc : Link m f x c C)
    (hn : (n : ℕ∞ω) + 1 ≤ m.k)
    (hac : Subm m (fun z => (a z, c z)) x)
    {b B : E → F} (hs : Subm m (fun z => (a z, b z)) x)
    (ht : Subm m (fun z => (C z, B z)) (f x))
    {θ : F → F} (hb : ∀ᶠ z in 𝓝 x, B (f z) = θ (b z))
    (dim : finrank ℝ E = finrank ℝ (ℝ × F)) :
    ContDiffAt ℝ (n + 1) (A ∘ f) x := by
  obtain ⟨ha, hA, φ, hφ, -⟩ := ha
  obtain ⟨hc, -, ψ, hψ, pd⟩ := hc
  suffices h : ContDiffAt ℝ (n + 1) φ (a x) from
    (h.comp x (ha.cd.of_le hn)).congr_of_eventuallyEq hφ
  obtain ⟨g, hg, gl, gr⟩ := hs.invert dim
  obtain ⟨h, hh, hl, _⟩ := ht.invert dim
  refine propagate (θ := θ) (u := c ∘ g) (k := A ∘ h) hac pd hn
    (hs.cd.of_le (le_self_add.trans hn)) ?_ ?_ ?_ ?_ ?_
  · apply ((ht.cd.of_le (le_self_add.trans hn)).comp x hf).congr_of_eventuallyEq
    filter_upwards [hψ, hb] with z e₁ e₂ using Prod.ext e₁.symm e₂.symm
  · refine ContDiffAt.comp _ ?_ hg
    rw [gl.self_of_nhds]
    exact hc.cd
  · rw [← hψ.self_of_nhds, ← hb.self_of_nhds]
    refine ContDiffAt.comp _ ?_ hh
    rwa [hl.self_of_nhds]
  · exact gl.mono fun _ e => congrArg c e
  · have all := hφ.and (hψ.and (hb.and (hf.continuousAt.eventually hl)))
    have tend := hg.continuousAt.tendsto
    rw [gl.self_of_nhds] at tend
    filter_upwards [gr, tend.eventually all]
    rintro ⟨s, t⟩ e ⟨ea, ec, eb, eh⟩
    dsimp
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    rw [ec, eb, e₂] at eh
    rw [e₁] at ea
    rw [eh, ea]

lemma upgrade (dim : finrank ℝ E = 4) (rich : Rich m (Link m f x) x (f x))
    (hn : (n : ℕ∞ω) + 1 ≤ m.k)
    (hf : ContDiffAt ℝ n f x) (ha : Link m f x a A) :
    ContDiffAt ℝ (n + 1) (A ∘ f) x := by
  obtain ⟨v, hv, hv'⟩ := Subm.kernel a x (by simp [dim])
  obtain ⟨c, C, hc, hC, rc, ne, -⟩ := rich v hv v hv
  obtain ⟨b, B, p, P, q, Q, rb, rp, rq, hs, ht⟩ := rich.fill ha.1 hC dim
  obtain ⟨θ, hb, -⟩ := rb.2.2
  obtain ⟨π, hp, -⟩ := rp.2.2
  obtain ⟨η, hq, -⟩ := rq.2.2
  refine upgrade_aux hf ha rc hn (ha.1.add hc.cd hv' ne) hs ht
    (θ := fun z : T => (θ z.1, π z.2.1, η z.2.2)) ?_ (by simp [dim])
  filter_upwards [hb, hp, hq] with z h₁ h₂ h₃ using Prod.ext h₁ (Prod.ext h₂ h₃)

lemma rich_regular (dim : finrank ℝ E = 4) (rich : Rich m (Link m f x) x (f x))
    (hf : ContDiffAt ℝ 0 f x) : ContDiffAt ℝ m.k f x := by
  obtain ⟨v, hv, -⟩ := Subm.kernel (fun _ => (0 : ℝ)) x (by simp [dim])
  obtain ⟨a, A, ha, hA, ra, -⟩ := rich v hv v hv
  obtain ⟨b, B, p, P, q, Q, rb, rp, rq, -, h⟩ := rich.fill ha hA dim
  obtain ⟨g, hg, gl, -⟩ := h.invert (by simp [dim])
  suffices s : ∀ n : ℕ, (n : ℕ∞ω) ≤ m.k → ContDiffAt ℝ n f x by
    generalize he : m.k = k at s ⊢
    induction k with
    | top => exact False.elim ((by decide : (∞ : ℕ∞ω) < ω).not_ge (he ▸ m.top))
    | coe k =>
      induction k with
      | top => exact contDiffAt_infty.mpr fun n => s n (lt_inf n).le
      | coe n => exact s n le_rfl
  intro n hn
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Nat.cast_succ] at hn
    have ih := ih (le_self_add.trans hn)
    have h₁ := upgrade dim rich hn ih ra
    have h₂ := upgrade dim rich hn ih rb
    have h₃ := upgrade dim rich hn ih rp
    have h₄ := upgrade dim rich hn ih rq
    rw [Nat.cast_succ]
    apply ((hg.of_le hn).comp x
      (h₁.prodMk (h₂.prodMk (h₃.prodMk h₄)))).congr_of_eventuallyEq
    exact (hf.continuousAt.eventually gl).mono (fun _ h => h.symm)

/-- Incidence geometry as supplied by a world function in a small chart. -/
structure Incidence (m : Order) (w : E → E → ℝ) (U : Set E) : Prop where
  refl {x : E} : x ∈ U → w x x = 0
  symm {x y : E} : x ∈ U → y ∈ U → w x y = w y x
  cd {x y : E} : x ∈ U → y ∈ U → ContDiffAt ℝ m.k (uncurry w) (x, y)
  sub {x y : E} : x ∈ U → y ∈ U → x ≠ y → ∃ v, D (w x) y v ≠ 0
  /-- The normals along any open patch span. -/
  dense {x y v : E} : x ∈ U → y ∈ U → w y x = 0 → v ≠ 0 →
    ∃ᶠ z in 𝓝 y, z ≠ x ∧ w z x = 0 ∧ D (w z) x v ≠ 0

variable {w W : E → E → ℝ} {U : Set E}

/-- Make an optical function: the time at which a probe intersects the
cone. Its differential is (minus) a given world-function differential. -/
lemma optic (h : Incidence m w U) (hx : x ∈ U) (hy : U ∈ 𝓝 y)
    (p : ℝ → E) (hp : ContDiffAt ℝ m.k p 0) (hp' : p 0 = y)
    (he : ∀ᶠ t in 𝓝 0, w x (p t) = t) :
    ∃ a : E → ℝ, ContDiffAt ℝ m.k a x ∧ a x = 0 ∧ D a x = -(D (w y) x) ∧
      ∀ᶠ z in 𝓝 (x, (0 : ℝ)), w (p z.2) z.1 = 0 ↔ a z.1 = z.2 := by
  subst y
  let := FiniteDimensional.complete ℝ E
  let k (z : E × ℝ) := w (p z.2) z.1
  have hk : ContDiffAt ℝ m.k k (x, 0) :=
    (h.cd (mem_of_mem_nhds hy) hx).comp (x, 0)
      ((hp.comp (x, 0) contDiffAt_snd).prodMk contDiffAt_fst)
  have eqn : ∀ᶠ t in 𝓝 0, k (x, t) = t := by
    filter_upwards [he, hp.continuousAt.preimage_mem_nhds hy]
    exact fun t ht ht' => (h.symm ht' hx).trans ht
  have hd := (hk.differentiableAt m.nz).hasFDerivAt
  have e : D k (x, 0) ∘L inr ℝ E ℝ = ContinuousLinearMap.id ℝ ℝ :=
    (hd.comp 0 (hasFDerivAt_prodMk_right x 0)).unique
      ((hasFDerivAt_id (𝕜 := ℝ) 0).congr_of_eventuallyEq eqn)
  have i : (D k (x, 0) ∘L inr ℝ E ℝ).IsInvertible := by
    rw [e]
    exact ⟨.refl .., rfl⟩
  have hn := m.nz
  refine ⟨_, hk.contDiffAt_implicitFunction hn i, hk.implicitFunction_apply_self hn i, ?_, ?_⟩
  · have g : D (w (p 0)) x = D k (x, 0) ∘L inl ℝ E ℝ := by
      have q := (hd.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x (0 : ℝ))).fderiv
      exact q
    rw [(hk.hasStrictFDerivAt_implicitFunction hn i).hasFDerivAt.fderiv, g]
    simp [e]
  · have hz := hk.eventually_apply_eq_iff_implicitFunction hn i
    rwa [eqn.self_of_nhds] at hz

structure Match (m : Order) (w W : E → E → ℝ) (e : OpenPartialHomeomorph E E) : Prop where
  s : Incidence m w e.source
  t : Incidence m W e.target
  maps {x y : E} : x ∈ e.source → y ∈ e.source → (w x y = 0 ↔ W (e x) (e y) = 0)

variable {e : OpenPartialHomeomorph E E}

omit [FiniteDimensional ℝ E] in
lemma Incidence.subm (h : Incidence m w U) (hx : x ∈ U) (hy : y ∈ U)
    (hne : x ≠ y) : Subm m (w x) y := by
  obtain ⟨v, hv⟩ := h.sub hx hy hne
  exact .scalar ((h.cd hx hy).comp y (contDiffAt_const.prodMk contDiffAt_id)) hv

omit [FiniteDimensional ℝ E] in
lemma Match.choose (h : Match m w W e) (hx : x ∈ e.source)
    {v V : E} (hv : v ≠ 0) (hV : V ≠ 0) :
    ∃ y ∈ e.source, y ≠ x ∧ w y x = 0 ∧
      D (w y) x v ≠ 0 ∧ D (W (e y)) (e x) V ≠ 0 := by
  obtain ⟨p, ⟨_, hp, hd⟩, hs⟩ := ((h.s.dense hx hx (h.s.refl hx) hv).and_eventually
    (eventually_mem_set.mpr (e.open_source.mem_nhds hx))).exists
  have ev : ∀ᶠ y in 𝓝 p, D (w y) x v ≠ 0 :=
    (((h.s.cd hs hx).fderiv (g := fun _ => x) contDiffAt_const
      (m := 0) m.pos).continuousAt.clm_apply continuousAt_const).eventually_ne hd
  have ev' : ∀ᶠ q in 𝓝 (e p), q ∈ e.target := e.open_target.mem_nhds (e.map_source hs)
  obtain ⟨q, ⟨ne, hq, dq⟩, ht, du⟩ :=
    ((h.t.dense (e.map_source hx) (e.map_source hs) ((h.maps hs hx).mp hp) hV).and_eventually
      (ev'.and ((e.tendsto_symm hs).eventually ev))).exists
  have hm := e.map_target ht
  rw [← e.right_inv ht] at ne hq dq
  exact ⟨_, hm, ne_of_apply_ne _ ne, (h.maps hm hx).mpr hq, du, dq⟩

/-- A fixed cone through `x` gives corresponding hypersurfaces. -/
def Surface (e : OpenPartialHomeomorph E E) (x : E) (a A : E → ℝ) : Prop :=
  ∀ z ∈ e.source, a z = a x → A (e z) = A (e x)

omit [FiniteDimensional ℝ E] in
lemma Match.surfaces (h : Match m w W e) (hx : x ∈ e.source) :
    Rich m (Surface e x) x (e x) := by
  intro v hv V hV
  obtain ⟨y, hy, ne, hp, h₁, h₂⟩ := h.choose hx hv hV
  have ne' := e.injOn.ne hy hx ne
  refine ⟨_, _, h.s.subm hy hx ne, h.t.subm (e.map_source hy) (e.map_source hx) ne',
    fun z hz eqn => ?_, h₁, h₂⟩
  rw [(h.maps hy hz).mp (eqn.trans hp), (h.maps hy hx).mp hp]

open MeasureTheory in
lemma frequently_diff {inv : ℝ → ℝ}
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt φ t ∧ inv (φ t) = t) :
    ∃ᶠ t in 𝓝 0, DifferentiableAt ℝ φ t := by
  intro hn
  obtain ⟨s, t, hst, hp⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h.and hn)
  have hc : ContinuousOn φ (Ioo s t) := fun _ hx => (hp hx).1.1.continuousWithinAt
  have hi : LeftInvOn inv φ (Ioo s t) := fun _ hx => (hp hx).1.2
  have ae : ∀ᵐ z ∂volume.restrict (Ioo s t), DifferentiableWithinAt ℝ φ (Ioo s t) z := by
    rcases hc.strictMonoOn_of_injOn_Ioo (hst.1.trans hst.2) hi.injOn with pm | pm
    · exact pm.monotoneOn.ae_differentiableWithinAt measurableSet_Ioo
    · filter_upwards [pm.antitoneOn.neg.ae_differentiableWithinAt measurableSet_Ioo] with z hz
      simpa using hz.neg
  have : (MeasureTheory.ae (volume.restrict (Ioo s t))).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero]
    exact (isOpen_Ioo.measure_pos volume ⟨_, hst⟩).ne'
  obtain ⟨z, hd, hz⟩ := (ae.and (ae_restrict_mem measurableSet_Ioo)).exists
  exact (hp hz).2 (hd.differentiableAt (isOpen_Ioo.mem_nhds hz))

lemma probe [FiniteDimensional ℝ F] {b : E → F}
    (h : Subm m (fun z => (a z, b z)) x)
    (d : finrank ℝ E = finrank ℝ (ℝ × F)) (hx : a x = 0) :
    ∃ p : ℝ → E, ContDiffAt ℝ m.k p 0 ∧ p 0 = x ∧
      (∀ᶠ t in 𝓝 0, a (p t) = t ∧ b (p t) = b x) ∧
      (∀ᶠ z in 𝓝 x, b z = b x → p (a z) = z) := by
  obtain ⟨g, hg, gl, gr⟩ := h.invert d
  rw [← hx]
  refine ⟨fun t => g (t, b x), hg.comp (a x) (contDiffAt_id.prodMk contDiffAt_const),
    gl.self_of_nhds, ?_, ?_⟩
  · filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually gr]
    exact fun _ ht => Prod.mk.inj ht
  · filter_upwards [gl] with z hz he
    rwa [← he]

lemma Match.links (h : Match m w W e) (dim : finrank ℝ E = 4) (hx : x ∈ e.source) :
    Rich m (Link m e x) x (e x) := by
  intro v hv V hV
  -- A pair of cones with good normals
  obtain ⟨y, hy, ne, hp, h₁, h₂⟩ := h.choose hx hv hV
  rw [h.s.symm hy hx] at hp
  have hX := e.map_source hx
  have hY := e.map_source hy
  -- Add three more through the endpoint, retaining transversality in both spaces
  obtain ⟨_, _, _, _, _, _, b₁, b₂, b₃, r, R⟩ :=
    (h.surfaces hy).fill (h.s.subm hx hy ne.symm)
      (h.t.subm hX hY (e.injOn.ne hx hy ne.symm)) dim
  -- Slice down to curves
  have d : finrank ℝ E = finrank ℝ (ℝ × T) := by simp [T, dim]
  obtain ⟨p, cp, p0, rp, -⟩ := probe r d hp
  have hP := (h.maps hx hy).mp hp
  obtain ⟨P, cP, P0, rP, lP⟩ := probe R d hP
  obtain ⟨a, ca, ax, da, oa⟩ :=
    optic h.s hx (e.open_source.mem_nhds hy) p cp p0 (rp.mono fun _ => And.left)
  obtain ⟨A, cA, Ax, dA, oA⟩ :=
    optic h.t hX (e.open_target.mem_nhds hY) P cP P0 (rP.mono fun _ => And.left)
  -- The change in curve parameter
  let φ (t : ℝ) := W (e x) (e (p t))
  have tp := cp.continuousAt.tendsto
  rw [p0] at tp
  have tq := (e.continuousAt hy).tendsto.comp tp
  have tφ := R.cd.fst.continuousAt.tendsto.comp tq
  change Tendsto φ _ (𝓝 (W (e x) (e y))) at tφ
  rw [hP] at tφ
  have mem : ∀ᶠ t in 𝓝 (0 : ℝ), p t ∈ e.source := tp (e.open_source.mem_nhds hy)
  have change_p : ∀ᶠ t in 𝓝 0, P (φ t) = e (p t) := by
    filter_upwards [rp, mem, tq.eventually lP] with t h₀ ht hl
    obtain ⟨g₁, rest⟩ := Prod.mk.inj h₀.2
    obtain ⟨g₂, g₃⟩ := Prod.mk.inj rest
    exact hl (Prod.ext (b₁ _ ht g₁) (Prod.ext (b₂ _ ht g₂) (b₃ _ ht g₃)))
  -- Link
  have d₁ : D a x v ≠ 0 := by simpa [da] using h₁
  have d₂ : D A (e x) V ≠ 0 := by simpa [dA] using h₂
  refine ⟨a, A, .scalar ca d₁, .scalar cA d₂, ⟨.scalar ca d₁, cA, φ, ?_, ?_⟩, d₁, d₂⟩
  · have ta := ca.continuousAt.tendsto
    rw [ax] at ta
    filter_upwards [ta.eventually change_p, ta.eventually mem, e.open_source.mem_nhds hx,
      (tendsto_id.prodMk_nhds ta).eventually oa,
      ((e.continuousAt hx).tendsto.prodMk_nhds (tφ.comp ta)).eventually oA]
      with z he hm hz hs ht
    apply ht.mp
    change W (P (φ (a z))) (e z) = 0
    rw [he]
    exact (h.maps hm hz).mp (hs.mpr rfl)
  · rw [ax]
    refine frequently_diff (inv := fun t => w x (e.symm (P t))) ?_
    filter_upwards [change_p, rp, mem, (cp.of_le (by simp : 0 ≤ m.k)).eventually (lt_inf 0).ne]
      with t he hr ht hct
    refine ⟨?_, by rw [he, e.left_inv ht]; exact hr.1⟩
    exact (h.t.cd hX (e.map_source ht)).continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds ((e.continuousAt ht).comp hct.continuousAt).tendsto)

/-- A homeomorphism preserving incidence in both directions must be smooth. -/
theorem smooth (dim : finrank ℝ E = 4) (hs : Incidence m w e.source)
    (ht : Incidence m W e.target)
    (hm : ∀ x ∈ e.source, ∀ y ∈ e.source, w x y = 0 ↔ W (e x) (e y) = 0)
    (hx : x ∈ e.source) : ContDiffAt ℝ m.k e x :=
  rich_regular dim (Match.links ⟨hs, ht, fun hx hy => hm _ hx _ hy⟩ dim hx)
    (contDiffAt_zero.mpr ⟨_, e.open_source.mem_nhds hx, e.continuousOn⟩)

end Web
end

section
namespace Chronology
open SmoothBranching.Extensions
open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise

local notation "E" => V 4

section Algebra
variable {g h : Mat 4 4}

lemma kernel (g h : Mat 4 4) (x y : E) :
    ∃ v : E, v ≠ 0 ∧ bil g x v = 0 ∧ bil h y v = 0 := by
  let b (g : Mat 4 4) (x : E) : E →ₗ[ℝ] ℝ :=
    ⟨⟨bil g x, bil_add_right g x⟩, bil_smul_right g x⟩
  have k : ((b g x).prod (b h y)).ker ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp [V])
  obtain ⟨v, hv, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot k
  rw [LinearMap.mem_ker] at hv
  exact ⟨v, ne, Prod.mk.inj hv⟩

variable {x y t : E}

lemma ray (hg : Lorentz g) (ht : bil g t t = -1)
    (hx : bil g t x = 0) (ne : x ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ r^2 = bil g x x ∧
      ∀ s : ℝ, s^2 = r^2 → bil g (s • t + x) (s • t + x) = 0 := by
  have p := hg.perp_pos (by rw [ht]; norm_num) hx ne
  refine ⟨_, Real.sqrt_pos.2 p, Real.sq_sqrt p.le, fun s hs => ?_⟩
  rw [bil_add_self hg.isSymm, bil_smul_smul, bil_smul_left, ht, hx,
    hs, Real.sq_sqrt p.le]
  ring

lemma proportional (hg : Lorentz g) (hh : Lorentz h)
    (null : ∀ x, bil g x x = 0 → bil h x x = 0) :
    ∃ c : ℝ, 0 < c ∧ h = c ^ 2 • g := by
  obtain ⟨t, ht⟩ := hg.exists_unit
  let k := -(bil h t t)
  have ortho (x) (hx : bil g t x = 0) :
      bil h t x = 0 ∧ bil h x x = k * bil g x x := by
    rcases eq_or_ne x 0 with rfl | ne
    · simp [bil_zero_right]
    obtain ⟨r, p, hr, hp⟩ := ray hg ht hx ne
    have e₁ := null _ (hp r rfl)
    have e₂ := null _ (hp (-r) (neg_sq r))
    rw [bil_add_self hh.isSymm, bil_smul_smul, bil_smul_left] at e₁ e₂
    constructor
    · have : r * bil h t x = 0 := by linear_combination (e₁ - e₂) / 4
      exact (mul_eq_zero.mp this).resolve_left p.ne'
    · rw [← hr]
      unfold k
      linear_combination (e₁ + e₂) / 2
  have pos : 0 < k := by
    obtain ⟨s, hs⟩ := hh.exists_neg
    obtain ⟨x, ne, hx, hx'⟩ := kernel g h t s
    have px := hg.perp_pos (by rw [ht]; norm_num) hx ne
    have py := hh.perp_pos hs hx' ne
    rw [(ortho x hx).2] at py
    exact pos_of_mul_pos_left py px.le
  refine ⟨_, Real.sqrt_pos.2 pos, ?_⟩
  rw [Real.sq_sqrt pos.le]
  refine bil_ext_self hh.isSymm (hg.isSymm.smul _) (fun x => ?_)
  obtain ⟨s, z, hz, rfl⟩ : ∃ s : ℝ, ∃ z, bil g t z = 0 ∧ x = s • t + z := by
    refine ⟨-(bil g t x), _, ?_, (add_sub_cancel ..).symm⟩
    rw [bil_sub_right, bil_smul_right, ht]
    ring
  obtain ⟨a, b⟩ := ortho z hz
  rw [smul_bil, bil_add_self hh.isSymm, bil_smul_smul, bil_smul_left, a, b,
    bil_add_self hg.isSymm, bil_smul_smul, bil_smul_left, ht, hz]
  unfold k
  ring

lemma frequently_not_perp (hg : Lorentz g) (hx : x ≠ 0) (y) :
    ∃ᶠ z in 𝓝 y, bil g x z ≠ 0 := by
  intro hn
  apply hx
  apply ext_bil_left hg.det_ne
  intro u
  have hp : ∀ᶠ z in 𝓝 y, bil g x z = 0 := hn.mono fun _ => not_not.mp
  have ht : Tendsto (fun t : ℝ => y + t • u) (𝓝[>] 0) (𝓝 y) := by
    simpa using (tendsto_const_nhds (x := y)).add
      ((tendsto_id'.mpr nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).smul
        (tendsto_const_nhds (x := u)))
  obtain ⟨t, he, hpos⟩ := ((ht.eventually hp).and self_mem_nhdsWithin).exists
  rw [bil_add_right, hp.self_of_nhds, bil_smul_right, zero_add] at he
  rw [bil_zero_left]
  exact (mul_eq_zero.mp he).resolve_left (ne_of_gt hpos)

lemma frequently_transverse_ne (hg : Lorentz g) (hx : x ≠ 0)
    (ne : y ≠ 0) (hy : bil g y y = 0) :
    ∃ᶠ z in 𝓝 y, bil g z z = 0 ∧ bil g x z ≠ 0 := by
  intro hn
  have he : bil g x y = 0 := not_not.mp (fun h => hn.self_of_nhds ⟨hy, h⟩)
  obtain ⟨t, ht⟩ := hg.exists_neg
  obtain ⟨u, nu, tu, yu⟩ := kernel g g t y
  have qu := (hg.perp_pos ht tu nu).ne'
  let R (v : E) := y - (2 * bil g y v / bil g v v) • v
  have cq : ContinuousAt (fun v => bil g v v) u := continuousAt_const.bil continuousAt_id continuousAt_id
  have ct : ContinuousAt R u := continuousAt_const.sub
    (((continuousAt_const.mul (continuousAt_const.bil continuousAt_const continuousAt_id)).div
      cq qu).smul continuousAt_id)
  have ev := ct.tendsto
  rw [show R u = y by simp [R, yu]] at ev
  obtain ⟨w, hw, hw'⟩ := ((frequently_not_perp hg hx u).and_eventually
    (((ev.eventually hn).and (cq.eventually_ne qu)).eventually_nhds)).exists
  have cw : ContinuousAt (bil g x) w :=
    continuousAt_const.bil continuousAt_const continuousAt_id
  obtain ⟨v, yv, xv, h, q⟩ :=
    ((frequently_not_perp hg ne w).and_eventually ((cw.eventually_ne hw).and hw')).exists
  apply h
  unfold R
  constructor
  · rw [bil_sub_self hg.isSymm, hy, bil_smul_smul, bil_smul_right]
    field_simp
    ring
  · rw [bil_sub_right, he, zero_sub, bil_smul_right]
    exact neg_ne_zero.mpr (mul_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) yv) q) xv)

lemma frequently_transverse (hg : Lorentz g) (hx : x ≠ 0)
    (hy : bil g y y = 0) :
    ∃ᶠ z in 𝓝 y, bil g z z = 0 ∧ bil g x z ≠ 0 := by
  by_cases e : y = 0
  · subst y
    obtain ⟨t, ht⟩ := hg.exists_unit
    obtain ⟨z, nz, hz, -⟩ := kernel g g t t
    obtain ⟨r, hr, -, h⟩ := ray hg ht hz nz
    have ne : r • t + z ≠ 0 := by
      intro eqn
      have := congrArg (bil g t) eqn
      rw [bil_add_right, hz, bil_smul_right, ht, bil_zero_right] at this
      linarith only [this, hr]
    obtain ⟨w, hw, hw'⟩ := (frequently_transverse_ne hg hx ne (h r rfl)).exists
    have tend : Tendsto (fun s : ℝ => s • w) (𝓝[>] 0) (𝓝 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      simpa using! (continuous_id.smul (continuous_const (y := w))).tendsto (0 : ℝ)
    intro hn
    obtain ⟨s, hs, hp⟩ := ((tend.eventually hn).and self_mem_nhdsWithin).exists
    exact hs ⟨by rw [bil_smul_smul, hw, mul_zero],
      by rw [bil_smul_right]; exact mul_ne_zero (ne_of_gt hp) hw'⟩
  · exact frequently_transverse_ne hg hx e hy

end Algebra

open Lor

variable {M : Mfd 4} {g : Lor M} {x y : M}

variable {U V : Set M}
variable {m : Web.Order}

lemma localize [PathTheory] (hg : g.GoodOn U)
    (h : g.Chron U x y)
    (hv : ∀ ⦃z⦄, g.Causal U x z → g.Causal U z y → z ∈ V) : g.Chron V x y := by
  obtain ⟨p, hp, hm, rfl, rfl⟩ := h
  refine ⟨p, hp, ?_, rfl, rfl⟩
  intro t ht
  have c := hp.causalOn (fun _ hs => hg.good _ (hm hs))
  exact hv (c.causal_of_le hm ht.1 (Icc_subset_Icc_right ht.2))
    (c.causal_of_le hm ht.2 (Icc_subset_Icc_left ht.1))

public lemma negative [GeoAPI] [NormalAPI] [PathTheory] (n : g.Normal V)
    (hx : x ∈ V) (hy : y ∈ V) :
    g.world V x y < 0 ↔ g.Chron V x y ∨ g.Chron V y x := by
  constructor
  · intro h
    have t := n.lives_log hx hy
    rw [n.chron_iff hx hy, n.chron_iff hy hx, n.log_swap hx hy,
      ← t.flow_time_iff n.toRegular]
    apply (n.good _ t.pos_mem).time_or_neg
    change g.normSq _ < 0
    rw [t.normSq_flow n.toRegular]
    unfold world at h
    linarith only [h]
  · rintro (h | h)
    · exact (n.world_neg_iff (h.causal n.toGoodOn)).mpr h
    · rw [n.world_comm hx hy]
      exact (n.world_neg_iff (h.causal n.toGoodOn)).mpr h

/-- The world function in any small chart gives a rich incidence geometry. -/
lemma incidence [GeoAPI] [NormalAPI] [ConnectAPI] (n : g.Normal V)
    (hg : g.Regular (m.k + 1) V) (p : OpenPartialHomeomorph E M)
    (mem : ∀ z ∈ p.source, p z ∈ V)
    (reg : ∀ z ∈ p.source, CdAt (flat 4) M m.k p z)
    (det : ∀ z ∈ p.source, (jac (flat 4) M p z).det ≠ 0) :
    Web.Incidence m (fun s t => g.world V (p t) (p s)) p.source := by
  let w (s t) := g.world V (p t) (p s)
  have unit z hz := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (det z hz))
  have der s t (hs : s ∈ p.source) (ht : t ∈ p.source) v :
      fderiv ℝ (w s) t v =
      -bil (g.mat (p t)) (g.log V (p t) (p s)).vec (jac (flat 4) M p t *ᵥ v) := by
    have e := jac_comp (M := flat 4) (f := p) t (n.world_cdAt (mem t ht) (mem s hs))
      ((reg t ht).of_le m.pos)
    rw [← n.world_jac (mem t ht) (mem s hs), Matrix.mulVec_mulVec, ← e,
      jac_eq_fderiv, linCL_symm_mulVec]
    rfl
  change Web.Incidence m w p.source
  refine ⟨?_, fun hs ht => n.world_comm (mem _ ht) (mem _ hs), ?_, ?_, ?_⟩
  · intro s hs
    unfold w world normSq
    simp [n.log_self (mem s hs), bil_zero_right]
  · intro s t hs ht
    have h₁ := n.cdAt_log_of_regular (k := m.k) hg m.pos m.top (mem t ht) (mem s hs)
    have h₂ := ConnectAPI.cdAt_half_normSq (p := g.log V (p t) (p s))
      (hg.isMetricAt (mem t ht)) hg.reg₂
    have h₁₂ := CdAt.comp (M := M ×ᵐ M) (N := M.TM hg.reg₂)
      (f := Function.uncurry (g.log V))
      (p t, p s) (h₂.of_le le_self_add) h₁
    have hp := CdAt.prodMap (M := flat 4) (N := flat 4) (t, s) (reg t ht) (reg s hs)
    have h₃ := CdAt.comp (M := flat 4 ×ᵐ flat 4) (N := M ×ᵐ M)
      (f := Prod.map p p) (t, s) h₁₂ hp
    exact ((cdAt_iff_contDiffAt (flat 4 ×ᵐ flat 4) line).mp h₃).comp (s, t)
      (contDiffAt_snd.prodMk contDiffAt_fst)
  · intro s t hs ht hne
    by_contra! h
    have e : g.log V (p t) (p s) = ⟨p t, 0⟩ := by
      refine Tangent.ext rfl (ext_bil_left (hg.good _ (mem t ht)).toLorentz.det_ne ?_)
      intro u
      obtain ⟨v, rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr (unit t ht) u
      simpa [der _ _ hs ht, bil_zero_left] using h v
    apply hne
    apply p.injOn hs ht
    rw [← n.exp_log (mem t ht) (mem s hs), e, n.toRegular.exp_zero (mem t ht)]
  · intro s t v hs ht e hv
    let u := (g.log V (p s) (p t)).vec
    let d := jac (flat 4) M p s *ᵥ v
    let a (z : E) := g.exp V ⟨p s, z⟩
    have hd : d ≠ 0 := by
      simpa using (Matrix.mulVec_injective_of_isUnit (unit s hs)).ne hv
    have he : bil (g.mat (p s)) u u = 0 :=
      (div_eq_zero_iff.mp e).resolve_right (by norm_num)
    have lor : Lorentz (g.mat (p s)) := (hg.good _ (mem s hs)).toLorentz
    have life : g.Lives V ⟨p s, u⟩ 1 := n.lives_log (mem s hs) (mem t ht)
    have fiber := (Tangent.cd_fiber (k := m.k) hg.reg₂ (p s) u).continuousAt.tendsto
    have tend : Tendsto a (𝓝 u) (𝓝 (p t)) := by
      rw [← n.exp_log (mem s hs) (mem t ht)]
      exact (life.cdAt_exp hg m.pos m.top).continuousAt.tendsto.comp fiber
    intro hn
    have hvy := tend.eventually (p.open_target.eventually_mem (p.map_source ht))
    have hvz := ((p.tendsto_symm ht).comp tend).eventually hn
    have hvl := fiber.eventually (life.eventually_phase n.toRegular)
    obtain ⟨z, ⟨hz, hdz⟩, hm, hl, bad⟩ :=
      ((frequently_transverse lor hd he).and_eventually (hvy.and (hvl.and hvz))).exists
    let y := p.symm (a z)
    have e₂ : g.log V (p s) (p y) = ⟨p s, z⟩ := by
      rw [show p y = a z from p.right_inv hm]
      exact n.log_exp hl
    apply bad
    change y ≠ s ∧ w y s = 0 ∧ fderiv ℝ (w y) s v ≠ 0
    rw [der y s (p.map_target hm) hs, e₂]
    refine ⟨fun eq => hdz ?_, ?_, neg_ne_zero.mpr ?_⟩
    · rw [eq, n.log_self (mem s hs)] at e₂
      rw [show z = 0 from congrArg Tangent.vec e₂.symm, bil_zero_right]
    · unfold w world normSq
      rw [e₂]
      exact (div_eq_zero_iff.mpr (.inl hz))
    · rwa [bil_comm lor.isSymm]

/-- Local incidence representation, with identity linearization at the
center and quadratic radial test. -/
structure Badge (m : Web.Order) (g : Lor M) (U : Set M) (x : M)
    (p : OpenPartialHomeomorph E M) (w : E → E → ℝ) : Prop where
  zero : (0 : E) ∈ p.source
  center : p 0 = x
  smooth : CdAt (flat 4) M m.k p 0
  inv : CdAt M (flat 4) m.k p.symm x
  jacobian : jac (flat 4) M p 0 = 1
  incidence : Web.Incidence m w p.source
  radial {s} : s ∈ p.source → (w s 0 = 0 ↔ bil (g.mat x) s s = 0)
  func s t : w s t = g.world U (p t) (p s)

lemma badge [GeoAPI] [NormalAPI] [ConnectAPI]
    (m : Web.Order) (n : g.Normal V) (v : g.Regular (m.k + 1) V) (hv : x ∈ V)
    {W : Set M} (hw : W ∈ 𝓝 x) :
    ∃ p w, Badge m g V x p w ∧ Set.MapsTo p p.source W := by
  let f : E → M := g.exp V ∘ Tangent.mk x
  have life := g.lives_zero_vec hv 1
  have e₀ : f 0 = x := n.toRegular.exp_zero hv
  have fiber := Tangent.cd_fiber (k := m.k) v.reg₂ x
  have reg s (hs : g.Lives V ⟨x, s⟩ 1) : CdAt (flat 4) M m.k f s :=
    CdAt.comp (M := flat 4) (N := M.TM v.reg₂) (f := Tangent.mk x) s
      (hs.cdAt_exp v m.pos m.top) (fiber s)
  have jac0 : jac (flat 4) M f 0 = 1 := by
    have j := m.pos
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [show f = g.exp V ∘ Tangent.mk x from rfl,
      jac_comp (N := M.TM v.reg₂) 0 ((life.cdAt_exp v m.pos m.top).of_le j)
        ((fiber 0).of_le j), ← Matrix.mulVec_mulVec,
      Tangent.jac_fiber_mulVec, n.toRegular.jac_exp_zero hv, zero_add,
      Matrix.one_mulVec]
  have hd : (jac (flat 4) M f 0).det ≠ 0 := by rw [jac0, Matrix.det_one]; exact one_ne_zero
  obtain ⟨e, mem, he, inv⟩ := (reg 0 life).local_inverse' m.pos hd
  have good := ((fiber 0).continuousAt.eventually (life.eventually_phase n.toRegular)).and
    (((reg 0 life).eventually_det_ne m.pos hd).and
      ((reg 0 life).continuousAt.eventually (eventually_mem_set.mpr
        (show W ∈ 𝓝 (f 0) by rwa [e₀]))))
  obtain ⟨S, hS, ho, hz⟩ := mem_nhds_iff.mp good
  let p := e.restrOpen S ho
  have hp : ⇑p = f := he.symm
  have lives {s} (hs : s ∈ p.source) : g.Lives V ⟨x, s⟩ 1 := (hS hs.2).1
  have memV s (hs : s ∈ p.source) : p s ∈ V := by rw [hp]; exact (lives hs).pos_mem
  have memW {s} (hs : s ∈ p.source) : p s ∈ W := by rw [hp]; exact (hS hs.2).2.2
  refine ⟨p, fun s t => g.world V (p t) (p s),
    ⟨⟨mem, hz⟩, by rwa [hp], by rw [hp]; exact reg 0 life,
    ?_, by rwa [hp], incidence n v p memV ?_ ?_, ?_, fun _ _ => rfl⟩, @memW⟩
  · rw [e₀] at inv
    exact inv
  · intro s hs; rw [hp]; exact reg _ (lives hs)
  · intro s hs; rw [hp]; exact (hS hs.2).2.1
  · intro s hs
    have hlog : g.log V x (f s) = ⟨x, s⟩ := n.log_exp (lives hs)
    rw [hp, e₀, world, hlog, div_eq_zero_iff, or_iff_left (by norm_num)]

section Negative

open Web
variable {w W : E → E → ℝ} {e : OpenPartialHomeomorph E E}

structure Negative (m : Web.Order) (w W : E → E → ℝ) (e : OpenPartialHomeomorph E E) : Prop where
  s : Incidence m w e.source
  t : Incidence m W e.target
  neg {x y : E} : x ∈ e.source → y ∈ e.source → 0 ≤ w x y * W (e x) (e y)

lemma Negative.inv (h : Negative m w W e) : Negative m W w e.symm :=
  ⟨h.t, h.s, fun hx hy => by
    rw [mul_comm]
    simpa only [e.right_inv hx, e.right_inv hy] using h.neg (e.map_target hx) (e.map_target hy)⟩

lemma Negative.zero (h : Negative m w W e) {x y} (hx : x ∈ e.source) (hy : y ∈ e.source)
    (hw : w x y = 0) : W (e x) (e y) = 0 := by
  rcases eq_or_ne x y with rfl | ne
  · exact h.t.refl (e.map_source hx)
  have ht := h.t.cd (e.map_source hx) (e.map_source hy)
  have c : ContinuousAt (fun z => W (e x) (e z)) y :=
    ht.continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds (e.continuousAt hy).tendsto)
  obtain ⟨g, hg, he, hr⟩ := (h.s.subm hx hy ne).split
  rw [hw] at hg he hr
  have q := hg.continuousAt.tendsto
  rw [he] at q
  have p := hr.and (q.eventually (e.open_source.eventually_mem hy))
  apply le_antisymm
  · refine le_of_tendsto ((c.tendsto.comp q).mono_left (nhdsWithin_le_nhds (s := Iio 0))) ?_
    filter_upwards [self_mem_nhdsWithin, p.filter_mono nhdsWithin_le_nhds] with t ht ht'
    have hn : w x (g t) < 0 := ht'.1.trans_lt ht
    exact le_of_not_gt fun hp => (h.neg hx ht'.2).not_gt (mul_neg_of_neg_of_pos hn hp)
  · refine ge_of_tendsto ((c.tendsto.comp q).mono_left (nhdsWithin_le_nhds (s := Ioi 0))) ?_
    filter_upwards [self_mem_nhdsWithin, p.filter_mono nhdsWithin_le_nhds] with t ht ht'
    have hn : 0 < w x (g t) := ht'.1.symm ▸ ht
    exact le_of_not_gt fun hp => (h.neg hx ht'.2).not_gt (mul_neg_of_pos_of_neg hn hp)

lemma Negative.smooth (h : Negative m w W e) {x} (hx : x ∈ e.source) :
    ContDiffAt ℝ m.k e x := by
  refine Web.smooth (by simp [SmoothBranching.V]) h.s h.t (fun y hy z hz => ⟨h.zero hy hz, fun hz' => ?_⟩) hx
  have p := h.inv.zero (e.map_source hy) (e.map_source hz) hz'
  rwa [e.left_inv hy, e.left_inv hz] at p

lemma restrict {S S' : Set E} (h : Incidence m w S) (s : S' ⊆ S) : Incidence m w S' where
  refl hx := h.refl (s hx)
  symm hx hy := h.symm (s hx) (s hy)
  cd hx hy := h.cd (s hx) (s hy)
  sub hx hy := h.sub (s hx) (s hy)
  dense hx hy := h.dense (s hx) (s hy)

end Negative

/-- A smooth coordinate map fixing zero and respecting radial nullity
must send the null cone into the null cone also to first order. -/
lemma null_deriv (g h : Mat 4 4) {f : E → E} (cf : ContDiffAt ℝ m.k f 0)
    (f0 : f 0 = 0)
    (null : ∀ᶠ z in 𝓝 0, bil g z z = 0 → bil h (f z) (f z) = 0)
    (v : E) (hv : bil g v v = 0) :
    bil (pull h (jac (flat 4) (flat 4) f 0)) v v = 0 := by
  have tend : Tendsto (fun t : ℝ => t • f (t⁻¹ • v)) atTop (𝓝 (fderiv ℝ f 0 v)) := by
    simpa only [zero_add, f0, sub_zero] using
      (cf.differentiableAt m.nz).hasFDerivAt.lim v
        (c := fun x : ℝ => x) (l := atTop)
        (tendsto_atTop_mono (fun x => le_abs_self x) tendsto_id)
  have t : Tendsto (fun t : ℝ => t⁻¹ • v) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul (tendsto_const_nhds (x := v))
  rw [bil_pull, jac_flat_mulVec]
  refine tendsto_nhds_unique (tendsto_const_nhds.bil tend tend)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [t.eventually null] with s hs
  simp [bil_smul_smul, hs (by rw [bil_smul_smul, hv, mul_zero])]

lemma Negative.nonzero {w W : E → E → ℝ} {e : OpenPartialHomeomorph E E}
    (h : Negative m w W e) {z} (hz : z ∈ e.source) :
    (jac (flat 4) (flat 4) e z).det ≠ 0 := by
  have h₁ := cdAt_flat_iff.mpr ((h.smooth hz).of_le m.pos)
  have h₂ := cdAt_flat_iff.mpr
    ((h.inv.smooth (e.map_source hz)).of_le m.pos)
  have he : e.symm ∘ e =ᶠ[𝓝 z] id :=
    (e.open_source.eventually_mem hz).mono (fun _ h => e.left_inv h)
  have hd : (jac (flat 4) (flat 4) (e.symm ∘ e) z).det ≠ 0 := by
    rw [jac_congr he, jac_id, Matrix.det_one]
    exact one_ne_zero
  rw [jac_comp (M := flat 4) (N := flat 4) (f := e) z h₂ h₁, Matrix.det_mul] at hd
  exact right_ne_zero_of_mul hd

lemma Badge.inv_center {p w} (hp : Badge m g U x p w) : p.symm x = 0 := by
  rw [← hp.center, p.left_inv hp.zero]

section Change
variable {N : Mfd 4} {h : Lor N} {T : Set N}

/-- Chronological rigidity in normal neighborhoods. If locally the world
functions have weakly matching signs for all pairs, the map is regular,
nonsingular, and conformal. -/
public theorem local_conformal [GeoAPI] [NormalAPI] [ConnectAPI]
    {k : ℕ∞ω} (hk : 1 ≤ k) (hk' : k ≤ ∞)
    (n : g.Normal U) (n' : h.Normal T) (rg : g.Regular (k + 1) U) (rh : h.Regular (k + 1) T)
    (f : OpenPartialHomeomorph M N) (hx : x ∈ f.source) (hu : x ∈ U) (ht : f x ∈ T)
    (hn : ∀ᶠ z in 𝓝 (x, x), 0 ≤ g.world U z.1 z.2 * h.world T (f z.1) (f z.2)) :
    CdAt M N k f x ∧ (jac M N f x).det ≠ 0 ∧
    ∃ c : ℝ, 0 < c ∧ pull (h.mat (f x)) (jac M N f x) = c^2 • g.mat x := by
  let m : Web.Order := ⟨k, hk, hk'⟩
  rw [nhds_prod_eq] at hn
  obtain ⟨U₁, h₁, U₂, h₂, hsub⟩ := mem_prod_iff.mp hn
  obtain ⟨p, w, hp, pmem⟩ := badge m n rg hu (inter_mem h₁ h₂)
  obtain ⟨q, W, hq, -⟩ := badge m n' rh ht univ_mem
  let e := p.trans (f.trans q.symm)
  have ez : (0 : E) ∈ e.source := by
    refine ⟨hp.zero, ?_, ?_⟩
    · change p 0 ∈ _
      rwa [hp.center]
    · change f (p 0) ∈ q.target
      rw [hp.center, ← hq.center]
      exact q.map_source hq.zero
  have e0 : e 0 = 0 := by
    change q.symm (f (p 0)) = 0
    rw [hp.center, hq.inv_center]
  have em {s} (hs : s ∈ e.source) : e s ∈ q.source := (e.map_source hs).1.1
  have eqn {s} (hs : s ∈ e.source) : q (e s) = f (p s) := q.right_inv hs.2.2
  have neg : Negative m w W e := by
    refine ⟨restrict hp.incidence (fun _ h => h.1),
      restrict hq.incidence (fun _ h => h.1.1), ?_⟩
    intro s t hs ht
    rw [hp.func, hq.func, eqn hs, eqn ht]
    exact @hsub (p t, p s) ⟨(pmem ht.1).1, (pmem hs.1).2⟩
  have ce := cdAt_flat_iff.mpr (neg.smooth ez)
  have cp := hp.smooth
  have cq : CdAt (flat 4) N m.k q (e 0) := by rw [e0]; exact hq.smooth
  have he : f ∘ p =ᶠ[𝓝 (0 : E)] q ∘ e :=
    (e.open_source.eventually_mem ez).mono (fun _ hs => (eqn hs).symm)
  have cf : CdAt M N m.k f x := by
    have cf0 : CdAt (flat 4) N m.k (f ∘ p) (p.symm x) := by
      rw [hp.inv_center]
      exact (CdAt.comp (M := flat 4) (N := flat 4) (f := e) 0 cq ce).congr_of_eventuallyEq he
    apply (cf0.comp x hp.inv).congr_of_eventuallyEq
    have hx' : x ∈ p.target := by rw [← hp.center]; exact p.map_source hp.zero
    exact (p.open_target.eventually_mem hx').mono
      (fun _ hs => congrArg f (p.right_inv hs).symm)
  have j : jac M N f x = jac (flat 4) (flat 4) e 0 := by
    rw [← hp.center] at cf ⊢
    rw [← Matrix.mul_one (jac M N _ _), ← hp.jacobian,
      ← jac_comp (M := flat 4) (N := M) (f := p) 0 (cf.of_le m.pos) (cp.of_le m.pos),
      jac_congr (M := flat 4) (N := N) he,
      jac_comp (M := flat 4) (N := flat 4) (f := e) 0 (cq.of_le m.pos) (ce.of_le m.pos), e0,
      hq.jacobian, Matrix.one_mul]
  rw [j]
  refine ⟨cf, neg.nonzero ez, proportional (n.good _ hu).toLorentz
    ((n'.good _ ht).toLorentz.pull (neg.nonzero ez)) (null_deriv _ _ (neg.smooth ez) e0 ?_)⟩
  filter_upwards [e.open_source.eventually_mem ez] with z hz hv
  rw [← hq.radial (em hz)]
  have h0 := neg.zero hz ez ((hp.radial hz.1).mpr hv)
  rwa [e0] at h0

end Change

section Chron

variable {X Y : Region} {f : X.M → Y.M}

/-- Inverse chronology matching. -/
lemma inverse (m : X.ChronMatch Y f) {k : Y.M → X.M}
    (h : InvOn k f X.U Y.U) : Y.ChronMatch X k := by
  have mt : MapsTo k Y.U X.U := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := m.1.surjOn hy
    rwa [h.1 hx]
  refine ⟨⟨mt, h.2.injOn, fun x hx => ⟨_, m.1.mapsTo hx, h.1 hx⟩⟩, ?_⟩
  rcases m.2 with h' | h'
  · left; intro y hy z hz; rw [h' _ (mt hy) _ (mt hz), h.2 hy, h.2 hz]
  · right; intro y hy z hz; rw [h' _ (mt hz) _ (mt hy), h.2 hy, h.2 hz]

variable [PathTheory]

lemma continuous (m : X.ChronMatch Y f)
    (r : X.g.Regular ∞ X.U) (s : Y.g.Regular ∞ Y.U) (h : Y.g.StronglyCausal Y.U) :
    ContinuousOn f X.U := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  intro V hV
  have hm := m.1.mapsTo hx
  obtain ⟨W, hw, catchAll⟩ := h hm V hV
  have freq := s.toGoodOn.frequent_chron (s.isOpen.mem_nhds hm)
  obtain ⟨a, ha, wa⟩ := (freq.2.and_eventually (eventually_mem_set.mpr hw)).exists
  obtain ⟨b, hb, wb⟩ := (freq.1.and_eventually (eventually_mem_set.mpr hw)).exists
  suffices e : ∀ᶠ z in 𝓝 x, Y.g.Chron Y.U a (f z) ∧ Y.g.Chron Y.U (f z) b by
    exact e.mono (fun z hz =>
      catchAll wa wb (hz.1.causal s.toGoodOn) (hz.2.causal s.toGoodOn))
  obtain ⟨a', ma, rfl⟩ := m.1.surjOn ha.left_mem
  obtain ⟨b', mb, rfl⟩ := m.1.surjOn hb.right_mem
  rcases m.2 with d | d
  · rw [← d _ ma _ hx] at ha
    rw [← d _ hx _ mb] at hb
    filter_upwards [ha.eventually_right r.toGoodOn r.isOpen,
      hb.eventually_left r.toGoodOn r.isOpen] with z h₁ h₂
    exact ⟨(d _ ma _ h₁.right_mem).mp h₁, (d _ h₂.left_mem _ mb).mp h₂⟩
  · rw [← d _ hx _ ma] at ha
    rw [← d _ mb _ hx] at hb
    filter_upwards [ha.eventually_left r.toGoodOn r.isOpen,
      hb.eventually_right r.toGoodOn r.isOpen] with z h₁ h₂
    exact ⟨(d _ h₁.left_mem _ ma).mp h₁, (d _ mb _ h₂.right_mem).mp h₂⟩

variable [GeoAPI] [NormalAPI] [ConnectAPI]

omit [ConnectAPI] in
lemma local_neg (r : g.Regular ∞ U) (hx : x ∈ U) (h : g.StrongAt U x) :
    ∃ V, g.Normal V ∧ g.Regular ∞ V ∧ x ∈ V ∧
      ∀ᶠ z : M × M in 𝓝 (x, x),
        g.world V z.1 z.2 < 0 ↔ g.Chron U z.1 z.2 ∨ g.Chron U z.2 z.1 := by
  obtain ⟨V, n, hv, sub⟩ := (r.of_le (show 2 ≤ (∞ : ℕ∞ω) by decide)).exists_normal hx univ_mem
  rw [inter_univ] at sub
  obtain ⟨W, hw, hc⟩ := h V (n.isOpen.mem_nhds hv)
  refine ⟨V, n, r.mono n.isOpen sub, hv, ?_⟩
  have ev := eventually_mem_set.mpr (inter_mem (n.isOpen.mem_nhds hv) hw)
  filter_upwards [continuousAt_fst.eventually ev, continuousAt_snd.eventually ev] with z ha hb
  rw [negative n ha.1 hb.1]
  exact or_congr
    ⟨fun h => h.mono sub, fun h => localize r.toGoodOn h (hc ha.2 hb.2)⟩
    ⟨fun h => h.mono sub, fun h => localize r.toGoodOn h (hc hb.2 ha.2)⟩

theorem conformal (m : X.ChronMatch Y f)
    (r : X.g.Regular ∞ X.U) (h : X.g.StronglyCausal X.U)
    (s : Y.g.Regular ∞ Y.U) (i : Y.g.StronglyCausal Y.U) :
    Conformal X.M Y.M X.g.mat Y.g.mat X.U Y.U f := by
  have claim x (hx : x ∈ X.U) :
      CdAt X.M Y.M ∞ f x ∧ (jac X.M Y.M f x).det ≠ 0 ∧
      ∃ c : ℝ, 0 < c ∧ pull (Y.g.mat (f x)) (jac X.M Y.M f x) = c^2 • X.g.mat x := by
    let : Nonempty X.M := ⟨x⟩
    have ek := m.1.invOn_invFunOn
    have mk := inverse m ek
    let e : OpenPartialHomeomorph X.M Y.M :=
      { toFun := f
        invFun := Function.invFunOn f X.U
        source := X.U
        target := Y.U
        map_source' := m.1.mapsTo
        map_target' := mk.1.mapsTo
        left_inv' := ek.1
        right_inv' := ek.2
        open_source := r.isOpen
        open_target := s.isOpen
        continuousOn_toFun := continuous m r s i
        continuousOn_invFun := continuous mk s r h }
    have hy := m.1.mapsTo hx
    obtain ⟨V, n, rg, hv, neg⟩ := local_neg r hx (h hx)
    obtain ⟨T, n', rh, ht, neg'⟩ := local_neg s hy (i hy)
    refine local_conformal (k := ∞) (by decide) le_rfl n n' rg rh e hx hv ht ?_
    have ct := (e.continuousAt hx).tendsto
    have ev := r.isOpen.eventually_mem hx
    filter_upwards [neg, (ct.prodMap_nhds ct).eventually neg',
      continuousAt_fst.eventually ev, continuousAt_snd.eventually ev] with z g g' ha hb
    have iff : X.g.world V z.1 z.2 < 0 ↔ Y.g.world T (e z.1) (e z.2) < 0 := by
      refine g.trans (Iff.trans ?_ g'.symm)
      rcases m.2 with d | d
      · exact or_congr (d _ ha _ hb) (d _ hb _ ha)
      · exact (or_congr (d _ ha _ hb) (d _ hb _ ha)).trans or_comm
    by_cases p : X.g.world V z.1 z.2 < 0
    · exact (mul_pos_of_neg_of_neg p (iff.mp p)).le
    · exact mul_nonneg (not_lt.mp p) (not_lt.mp (iff.not.mp p))
  exact ⟨r.isOpen, fun x hx => (claim x hx).1.cdWithinAt, m.1.mapsTo,
    fun x hx => (claim x hx).2.1, fun x hx => (claim x hx).2.2⟩

end Chron

public theorem comparison [PathTheory] [GeoAPI] [NormalAPI]
    [ConnectAPI] [CurvatureAPI] [BianchiAPI] : ComparisonAPI where
  conformal := conformal
  distinguished := by
    intro α Λ X h
    have ni : Pairwise fun i j => ¬ Immerses (X i) (X j).M (X j).g.mat (X j).U := by
      rintro i j ne ⟨f, hf⟩
      obtain ⟨c, hr, e⟩ := rigid (h.einstein i) (h.einstein j)
        Subset.rfl (h.connected i).isPreconnected hf (.inl (h.witness i))
      obtain ⟨p, hp, s⟩ := h.local_sep i
      exact ne (s j _ f c Subset.rfl hp hr e)
    have r i : (X i).Regular ∞ := (h.einstein i).toRegular
    exact ⟨ni, fun {i j} ne f m =>
      ni ne ⟨f, conformal m (r i) (h.strong i) (r j) (h.strong j)⟩⟩

end Chronology
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Future.Chronology.comparison

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future
