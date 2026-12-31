module

public import OAI.Analysis.IncompressibleFlow.AmbientExtension.Shape
public import OAI.Analysis.DifferentialForms.SolenoidalCutoff.Bog.Theory
import OAI.Analysis.VectorCalculus.DifferentialOperators
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Qualitative volume correction with parameters

We use the one-coordinate method of Paper I, "Transport of densities with a prescribed
boundary collar," here coupled with fragmentation at the level of the divergence equation.

The conclusion is `prescribe`, over a finite-dimensional parameter space.
For a positive Gevrey density equal to 1 off a compactum in the product of that
space with a connected open workspace U, differing from 1 by data of integral
zero at every parameter, realize it as a Jacobian there. If for given parameter
sets the data vanish globally / uniformly near a closed protected set K with
nonempty connected complement in U, the realization fixes space globally /
near K at those parameters.
-/

open OAI.Analysis.Calculus.Gevrey OAI.Analysis.DifferentialForms.SolenoidalCutoff
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.IncompressibleFlow

@[expose] public noncomputable section

open Set Function Filter Metric _root_.MeasureTheory
open scoped Topology

namespace AmbientExtension.Ambient

open scoped FastVector

/-!
## Solving divergence in an open set

Parameterized compactly supported Gevrey data in a connected open set.
The construction fragments in balls. Modulo divergences the support can be
transported along any path (transfer the data by translations and solve local
divergence for the difference). The final zero-integral data in one ball are
solved once more by the compact divergence operator.

We include a relative version: if on certain parameters the data vanish near
a prescribed closed set (complement in the open set nonempty and connected),
the primitives can too. Vanishing on a neighborhood uniform in the parameters.
-/

section

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Set P} {U W K : Set R3} {f g : P → R3 → E}

/-- Test functions uniformly compactly supported in space, also vanishing off
an arbitrary set of parameters. -/
structure Test (A : Set P) (U : Set R3) (f : P → R3 → E) : Prop where
  joint : LocallyGevrey (uncurry f)
  off : ∀ p ∉ A, ∀ x, f p x = 0
  supp : ∃ S, IsCompact S ∧ S ⊆ U ∧ ∀ p, support (f p) ⊆ S

namespace Test

theorem mono {B} (hf : Test A U f) (h : A ⊆ B) (hu : U ⊆ W) : Test B W f := by
  obtain ⟨S, hS, hSU, hs⟩ := hf.supp
  exact ⟨hf.joint, fun p hp => hf.off p (fun ha => hp (h ha)), S, hS, hSU.trans hu, hs⟩

theorem support_subset (hf : Test A U f) (p) : support (f p) ⊆ U := by
  obtain ⟨_, _, hSU, hs⟩ := hf.supp
  exact (hs p).trans hSU

theorem zero : Test A U (0 : P → R3 → E) :=
  ⟨fun _ => gevreyAt_const, fun _ _ _ => rfl, ∅, isCompact_empty, empty_subset _, by simp⟩

theorem slice (hf : Test A U f) (p) : LocallyGevrey (f p) :=
  fun x => ((gevreyAt_const (c := p)).prodMk gevreyAt_id).post (hf.joint (p, x))

theorem integrable (hf : Test A U f) (p) : Integrable (f p) := by
  obtain ⟨S, hS, -, hs⟩ := hf.supp
  exact (hf.slice p).continuous.integrable_of_hasCompactSupport
    (.of_support_subset_isCompact hS (hs p))

theorem add (hf : Test A U f) (hg : Test A U g) : Test A U (f + g) := by
  obtain ⟨S, hS, hSU, hs⟩ := hf.supp
  obtain ⟨T, hT, hTU, ht⟩ := hg.supp
  exact ⟨fun q => (hf.joint q).add (hg.joint q),
    fun p hp x => by simp [hf.off p hp, hg.off p hp],
    _, hS.union hT, union_subset hSU hTU,
    fun p => (support_add (f p) (g p)).trans (union_subset_union (hs p) (ht p))⟩

theorem neg (hf : Test A U f) : Test A U (-f) := by
  obtain ⟨S, hS, hSU, hs⟩ := hf.supp
  exact ⟨fun q => (hf.joint q).neg, fun p hp x => by simp [hf.off p hp],
    S, hS, hSU, fun p => by rw [Pi.neg_apply, support_neg]; exact hs p⟩

theorem sub (hf : Test A U f) (hg : Test A U g) : Test A U (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem split (hf : Test A (U ∪ W) f) (hU : IsOpen U) (hW : IsOpen W) :
    ∃ g h, Test A U g ∧ Test A W h ∧ f = g + h ∧
      ∀ p x, f p x = 0 → g p x = 0 := by
  obtain ⟨S, hS, hSU, hs⟩ := hf.supp
  have hsub : S \ W ⊆ U := fun _ hx => (hSU hx.1).resolve_right hx.2
  obtain ⟨χ, hχ, hc, hu, -, he⟩ := exists_gev_cutoff (hS.diff hW) hU hsub
  let g := fun p => χ • f p
  have hg : Test A U g :=
    ⟨fun q => ((gevreyAt_snd (p := q)).post (hχ _)).smul (hf.joint q),
      fun p hp x => by simp [g, hf.off p hp], _, hc, hu,
      fun p => (support_smul_subset_left χ (f p)).trans subset_closure⟩
  refine ⟨g, f - g, hg, ?_, (add_sub_cancel _ _).symm, fun p x hx => by simp [g, hx]⟩
  let T := interior {x | χ x = 1}
  have hT : S \ W ⊆ T := fun x hx =>
    mem_interior_iff_mem_nhds.mpr (mem_nhdsSet_iff_forall.mp he x hx)
  have hTW : S \ T ⊆ W := fun _ hx => by_contra fun hn => hx.2 (hT ⟨hx.1, hn⟩)
  have hh := hf.sub (hg.mono .rfl subset_union_left)
  refine ⟨hh.joint, hh.off, S \ T, hS.diff isOpen_interior, hTW, fun p x hx => ?_⟩
  constructor
  · apply hs p
    intro hz
    exact hx (by simp [g, hz])
  · intro ht
    have ht' : χ x = 1 := show x ∈ {x | χ x = 1} from interior_subset ht
    exact hx (by simp [g, ht'])

theorem shift {z : R3} (hf : Test A U f)
    (h : MapsTo (fun x => x - z) U W) :
    Test A W (fun p x => f p (x + z)) := by
  obtain ⟨S, hS, hSU, hs⟩ := hf.supp
  refine ⟨fun q => ((gevreyAt_fst (p := q)).prodMk
    (gevreyAt_snd.add gevreyAt_const)).post (hf.joint _),
    fun p hp x => hf.off p hp _, _, hS.image (continuous_id'.sub (continuous_const (y := z))),
    (h.mono hSU .rfl).image_subset, fun p x hx => ⟨x + z, hs p hx, add_sub_cancel_right x z⟩⟩

end Test

variable [FiniteDimensional ℝ P]

theorem solve_ball {a : R3} {r : ℝ} (hr : 0 < r)
    {f : P → R3 → ℝ} (hf : Test A (closedBall a r) f)
    (hi : ∀ p, ∫ x, f p x = 0) :
    ∃ u, Test A (closedBall a r) u ∧ ∀ p x, coordDivergence (u p) x = f p x := by
  let u := fun p => bogDiv a r (f p)
  have est := Bog.bogDiv_est ℝ a hr
  have joint : LocallyGevrey (uncurry u) := by
    rintro ⟨p, x⟩
    obtain ⟨s, hs, C, -, hj⟩ := hf.joint.gOn.jetOn
      ((isCompact_closedBall p 1).prod (isCompact_closedBall a (3 * r)))
    let w := min s (r / Bog.totalCost)
    have hw : 0 < w := lt_min hs (div_pos hr Bog.totalCost_pos)
    refine ⟨w, hw, Bog.totalCost * r * C, ?_⟩
    filter_upwards [continuousAt_fst.preimage_mem_nhds (closedBall_mem_nhds p one_pos)]
      with y hy k
    exact est.jetOn_param le_rfl hw.le (min_le_right ..)
      ((hj k).shrink (min_le_left ..)) y ⟨hy, mem_univ _⟩
  have off (p) (hp : p ∉ A) (x) : u p x = 0 := by
    have hz : f p = 0 := funext (hf.off p hp)
    simpa [u, hz] using est.smul 0 (hf.slice p).continuous.continuousOn (mem_univ x)
  refine ⟨u, ⟨joint, off, _, isCompact_closedBall _ _, .rfl,
    fun p => Bog.support_bogDiv hr (hf.support_subset p)⟩, fun p x => ?_⟩
  simpa [hi] using Bog.coordDivergence_bogDiv hr
    ((hf.slice p).contDiff.of_le (by simp)) (hf.support_subset p) x

omit [FiniteDimensional ℝ P] in
theorem div_add {u v : P → R3 → R3} {B T}
    (hu : Test A U u) (hv : Test B T v) (p x) :
    coordDivergence ((u + v) p) x = coordDivergence (u p) x + coordDivergence (v p) x :=
  coordDivergence_op.add (hu.slice p x).differentiableAt (hv.slice p x).differentiableAt

/-- Move a remainder into the base set `O`, modulo a divergence in `U`. -/
def Routed (A : Set P) (U O : Set R3) (f : P → R3 → ℝ) : Prop :=
  ∃ u g, Test A U u ∧ Test A O g ∧ (∀ p x, f p x = coordDivergence (u p) x + g p x) ∧
    ∀ p, ∫ x, f p x = ∫ x, g p x

theorem route {O : Set R3}
    (hU : IsOpen U) (hc : IsPreconnected U)
    (hne : (interior O ∩ U).Nonempty)
    {f : P → R3 → ℝ} (hf : Test A U f) :
    Routed A U O f := by
  let Good (W : Set R3) :=
    IsOpen W ∧ ∀ f, Test A W f → Routed A U O f
  have union (W W') (h : Good W) (h' : Good W') : Good (W ∪ W') := by
    refine ⟨h.1.union h'.1, fun k hk => ?_⟩
    obtain ⟨f, f', hf, hf', rfl, -⟩ := hk.split h.1 h'.1
    obtain ⟨u, g, hu, hg, he, hi⟩ := h.2 _ hf
    obtain ⟨u', g', hu', hg', he', hi'⟩ := h'.2 _ hf'
    refine ⟨_, _, hu.add hu', hg.add hg', fun p x => ?_, fun p => ?_⟩
    · rw [div_add hu hu']
      simp only [Pi.add_apply, he, he']
      exact add_add_add_comm ..
    · rw [Pi.add_apply, Pi.add_apply, integral_add' (hf.integrable p) (hf'.integrable p),
        integral_add' (hg.integrable p) (hg'.integrable p), hi, hi']
  have root : Good (interior O) := by
    refine ⟨isOpen_interior, fun k hk =>
      ⟨0, k, Test.zero, hk.mono .rfl interior_subset, ?_, fun _ => rfl⟩⟩
    simp [coordDivergence, partialDeriv]
  let Pnt (x : R3) := ∃ W, Good W ∧ x ∈ W
  have transfer (a : R3) (r : ℝ) (hr : 0 < r) (hs : closedBall a r ⊆ U)
      (x y) (hx : x ∈ ball a r) (hy : y ∈ ball a r) (h : Pnt y) : Pnt x := by
    obtain ⟨W, hW, hyW⟩ := h
    let z := x - y
    let V := ball a r ∩ (fun t => t - z) ⁻¹' (W ∩ ball a r)
    refine ⟨V, ⟨isOpen_ball.inter ((hW.1.inter isOpen_ball).preimage
      (continuous_id'.sub continuous_const)), ?_⟩, hx, ?_⟩
    case refine_2 => simpa [z] using (show y ∈ W ∩ ball a r from ⟨hyW, hy⟩)
    intro k hk
    let l p t := k p (t + z)
    have hl : Test A (W ∩ ball a r) l := hk.shift (fun _ ht => ht.2)
    have hil (p) : ∫ t, l p t = ∫ t, k p t := integral_add_right_eq_self _ _
    obtain ⟨u, g, hu, hg, he, hi⟩ := hW.2 _ (hl.mono .rfl inter_subset_left)
    have hd : Test A (closedBall a r) (k - l) :=
      (hk.mono .rfl (fun _ ht => ball_subset_closedBall ht.1)).sub
        (hl.mono .rfl (fun _ ht => ball_subset_closedBall ht.2))
    have hid (p) : ∫ t, (k - l) p t = 0 := by
      rw [Pi.sub_apply, integral_sub' (hk.integrable p) (hl.integrable p), hil, sub_self]
    obtain ⟨v, hv, hve⟩ := solve_ball hr hd hid
    refine ⟨_, g, (hv.mono .rfl hs).add hu, hg, fun p t => ?_, fun p => (hil p).symm.trans (hi p)⟩
    rw [div_add hv hu, hve, add_assoc, ← he, Pi.sub_apply, Pi.sub_apply, sub_add_cancel]
  have all : ∀ x ∈ U, Pnt x := by
    obtain ⟨a, ha, haU⟩ := hne
    intro x hx
    refine const_pred hc ?_ haU hx ⟨_, root, ha⟩
    intro y hy
    obtain ⟨r, hr, hs⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hy)
    have hyy : y ∈ ball y r := mem_ball_self hr
    filter_upwards [isOpen_ball.mem_nhds hyy] with z hz _
    exact ⟨transfer y r hr hs z y hz hyy, transfer y r hr hs y z hyy hz⟩
  obtain ⟨S, hS, hSU, hs⟩ := hf.supp
  obtain ⟨W, hW, hSW⟩ : ∃ W, Good W ∧ S ⊆ W := by
    refine hS.induction_on ⟨_, root, empty_subset _⟩ ?_ ?_ ?_
    · rintro _ _ h ⟨W, hW, hsub⟩
      exact ⟨W, hW, h.trans hsub⟩
    · rintro _ _ ⟨W, hW, h⟩ ⟨W', hW', h'⟩
      exact ⟨_, union W W' hW hW', union_subset_union h h'⟩
    · intro x hx
      obtain ⟨W, hW, hx⟩ := all x (hSU hx)
      exact ⟨W, mem_nhdsWithin_of_mem_nhds (hW.1.mem_nhds hx), W, hW, .rfl⟩
  exact hW.2 f ⟨hf.joint, hf.off, S, hS, hSW, hs⟩

theorem solve_divergence
    (hU : IsOpen U) (hc : IsPreconnected U)
    (hK : IsClosed K) (hc' : IsConnected (U \ K))
    {f : P → R3 → ℝ} (hf : Test A U f) (hi : ∀ p, ∫ x, f p x = 0)
    {B : Set P} (hnear : ∀ᶠ x in 𝓝ˢ K, ∀ p ∈ B, f p x = 0) :
    ∃ u, Test A U u ∧ (∀ p x, coordDivergence (u p) x = f p x) ∧
      ∀ᶠ x in 𝓝ˢ K, ∀ p ∈ B, u p x = 0 := by
  let V := interior {x | ∀ p ∈ B, f p x = 0}
  have hKV : K ⊆ V := fun x hx =>
    mem_interior_iff_mem_nhds.mpr (mem_nhdsSet_iff_forall.mp hnear x hx)
  let W := U \ K
  have hW : IsOpen W := hU.sdiff hK
  have hsub : U ⊆ (U ∩ V) ∪ W := by
    intro x hx
    by_cases h : x ∈ K
    · exact .inl ⟨hx, hKV h⟩
    · exact .inr ⟨hx, h⟩
  -- Split off the data near K (vanishing at relative parameters).
  obtain ⟨f₁, f₂, hf₁, hf₂, he, hz⟩ :=
    (hf.mono .rfl hsub).split (hU.inter isOpen_interior) hW
  have hf₁' : Test (A \ B) U f₁ := by
    refine Test.mono (show Test (A \ B) (U ∩ V) f₁ from ⟨hf₁.joint, ?_, hf₁.supp⟩)
      .rfl inter_subset_left
    intro p hp x
    by_cases hb : p ∈ B
    · by_contra h
      have hx := (hf₁.support_subset p h).2
      exact h (hz p x ((show x ∈ {x | ∀ p ∈ B, f p x = 0} from interior_subset hx) p hb))
    · exact hf₁.off p (fun ha => hp ⟨ha, hb⟩) x
  obtain ⟨a, ha⟩ := hc'.nonempty
  obtain ⟨r, hr, hs⟩ := nhds_basis_closedBall.mem_iff.mp (hW.mem_nhds ha)
  have ha' : a ∈ interior (closedBall a r) :=
    mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ hr)
  -- Route both parts into the same ball in W, the second via W alone.
  obtain ⟨u₁, g₁, hu₁, hg₁, he₁, hi₁⟩ := route hU hc ⟨a, ha', ha.1⟩ hf₁'
  obtain ⟨u₂, g₂, hu₂, hg₂, he₂, hi₂⟩ := route hW hc'.isPreconnected ⟨a, ha', ha⟩ hf₂
  have hig (p) : ∫ x, (g₁ + g₂) p x = 0 := by
    rw [Pi.add_apply, integral_add' (hg₁.integrable p) (hg₂.integrable p), ← hi₁, ← hi₂,
      ← integral_add' (hf₁.integrable p) (hf₂.integrable p), ← Pi.add_apply, ← he, hi]
  -- There the residual mean vanishes; finish locally.
  obtain ⟨v, hv, hve⟩ := solve_ball hr ((hg₁.mono sdiff_subset .rfl).add hg₂) hig
  have hu := hu₂.add (hv.mono .rfl hs)
  refine ⟨_, (hu₁.mono sdiff_subset .rfl).add (hu.mono .rfl sdiff_subset), fun p x => ?_, ?_⟩
  · rw [div_add hu₁ hu, div_add hu₂ hv, hve, he]
    simp only [Pi.add_apply, he₁, he₂]
    abel
  · obtain ⟨S, hS, hSW, h⟩ := hu.supp
    have hsub : K ⊆ Sᶜ := fun _ hx hs => (hSW hs).2 hx
    filter_upwards [hS.isClosed.isOpen_compl.mem_nhdsSet.mpr hsub] with x hx p hp
    rw [Pi.add_apply, Pi.add_apply, hu₁.off p (fun ha => ha.2 hp), zero_add]
    exact notMem_support.mp (fun hm => hx (h p hm))

end

/-!
## Volume adjustment

A Moser-type transport in compact Gevrey families. Solve divergence, then move
along a line of densities in small steps. We avoid a flow by making corrections
one coordinate at a time; the displacement is defined by a scalar monotone
equation. The formulas preserve vanishing properties needed for a relative
version.
-/

theorem detD_line_add {x : R3} (v : R3) {f : R3 → ℝ} (h : DifferentiableAt ℝ f x) :
    detD (fun y => y + f y • v) x = 1 + fderiv ℝ f x v := by
  let b := Module.finBasis ℝ R3
  let c := Module.finBasis ℝ ℝ
  let L := (fderiv ℝ f x).toLinearMap
  let d : ℝ →ₗ[ℝ] R3 := LinearMap.id.smulRight v
  change detD (id + fun y => f y • v) x = _
  rw [detD, ((hasFDerivAt_id x).add (h.hasFDerivAt.smul_const v)).fderiv]
  change LinearMap.det (LinearMap.id + d.comp L) = 1 + L v
  have he : LinearMap.det (LinearMap.id + d.comp L) =
      LinearMap.det (LinearMap.id + L.comp d) := by
    rw [← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix c]
    rw [map_add, map_add, LinearMap.toMatrix_id, LinearMap.toMatrix_id,
      LinearMap.toMatrix_comp b c, LinearMap.toMatrix_comp c b, Matrix.det_one_add_mul_comm]
  rw [he, LinearMap.det_ring]
  simp [d]

private theorem ftc {f : ℝ → ℝ} (h : Continuous f) (t : ℝ) :
    HasDerivAt (fun r => ∫ s in 0..r, f s) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable ..)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Equivalence of two densities via a family supported in `U`, relative to
a (fiber-dependent) set `L`. -/
def Transport (U : Set R3) (L : P → Set R3) (f g : P → R3 → ℝ) : Prop :=
  ∃ D : P → R3 → R3, Family U D ∧
    (∀ p x, f p x = detD (D p) x * g p (D p x)) ∧ ∀ p, EqOn (D p) id (L p)

variable [FiniteDimensional ℝ P] {U : Set R3} {L : P → Set R3}
  {f g : P → R3 → ℝ}

theorem transport_equiv (U : Set R3) (L : P → Set R3) :
    Equivalence (Transport U L) where
  refl f := ⟨_, Family.refl, by simp, fun _ _ _ => rfl⟩
  symm := by
    rintro f g ⟨D, h, he, hL⟩
    refine ⟨_, h.inv, fun p y => ?_, fun p x hx => ?_⟩
    · obtain ⟨x, rfl⟩ := (h.diff p).bij.surjective y
      rw [(h.diff p).left x, he, ← mul_assoc, ← detD_comp ((h.inv.diff p).gev _) ((h.diff p).gev _)]
      rw [show invFun (D p) ∘ D p = id from funext (h.diff p).left, detD_id, one_mul]
    · exact (h.diff p).bij.injective (((h.diff p).right x).trans (hL p hx).symm)
  trans := by
    rintro f g h ⟨D, d, de, dL⟩ ⟨E, e, ee, eL⟩
    refine ⟨_, e.comp d, fun p x => ?_, fun p x hx => ?_⟩
    · rw [de, ee, detD_comp ((e.diff p).gev _) ((d.diff p).gev _),
        mul_comm (detD (E p) (D p x)) (detD (D p) x), mul_assoc]
      rfl
    · exact (congrArg (E p) (dL p hx)).trans (eL p hx)

private theorem shift_equation (v x : R3) {g φ t : R3 → ℝ}
    (hg : Continuous g) (hφ : DifferentiableAt ℝ φ x) (ht : DifferentiableAt ℝ t x)
    (he : ∀ x, ∫ s in (0 : ℝ)..(t x), g (x + s • v) = φ x) :
    g x + fderiv ℝ φ x v =
      detD (fun y => y + t y • v) x * g (x + t x • v) := by
  let a := fun z : ℝ => x + z • v
  have a₀ : a 0 = x := by simp [a]
  let F z := ∫ s in (0 : ℝ)..z, g (a s)
  have hc : Continuous (fun z => g (a z)) := hg.comp
    (continuous_const.add (continuous_id.smul continuous_const))
  have hd (z) : HasDerivAt F (g (a z)) z := ftc hc z
  have heq : (fun z => F z + φ (a z)) = (fun z => F (z + t (a z))) := by
    funext z
    rw [← he]
    have hfun : (fun s => g (a z + s • v)) = (fun s => g (a (z + s))) := by
      funext s
      simp [a, add_smul, add_assoc]
    rw [hfun, intervalIntegral.integral_comp_add_left (fun z => g (a z)), add_zero]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable ..) (hc.intervalIntegrable ..)
  have h₁ : HasDerivAt (fun z => F z + φ (a z)) (g (a 0) + fderiv ℝ φ x v) 0 :=
    (hd 0).add (show HasDerivAt _ _ _ from hφ.hasFDerivAt.hasLineDerivAt v)
  rw [heq, a₀] at h₁
  have h₂ : HasDerivAt (fun z => F (z + t (a z))) _ 0 :=
    (hd _).comp (h := fun z => z + t (a z)) 0
      ((hasDerivAt_id' 0).add (show HasDerivAt _ _ _ from ht.hasFDerivAt.hasLineDerivAt v))
  rw [detD_line_add v ht, h₁.unique h₂, mul_comm]
  simp [a]

/-- Transport when the discrepancy is a single directional derivative. -/
theorem transport_direction (v : R3) {m : ℝ} (hm : 0 < m)
    (hf : ∀ p x, 0 < f p x)
    (hg : LocallyGevrey (uncurry g)) (hb : ∀ p x, m ≤ g p x)
    {A : Set P} {φ : P → R3 → ℝ} (hφ : Test A U φ)
    (hz : ∀ p x, x ∈ L p → φ p x = 0)
    (he : ∀ p x, f p x = g p x + fderiv ℝ (φ p) x v) :
    Transport U L f g := by
  let I (q : P × R3) (t : ℝ) := ∫ s in 0..t, g q.1 (q.2 + s • v)
  have gc (p) : Continuous (g p) := hg.continuous.comp (continuous_const.prodMk continuous_id')
  have c (q : P × R3) : Continuous (fun s : ℝ => g q.1 (q.2 + s • v)) :=
    (gc q.1).comp (continuous_const.add (continuous_id'.smul continuous_const))
  have d (q t) : HasDerivAt (I q) (g q.1 (q.2 + t • v)) t := ftc (c q) t
  have r (q) : UniformRise m (I q) := by
    refine ⟨hm, monotone_of_hasDerivAt_nonneg
      (fun t => (d q t).sub ((hasDerivAt_id' t).const_mul m)) ?_⟩
    exact fun t => sub_nonneg.mpr ((mul_one m).le.trans (hb ..))
  have onto (q) := (r q).surj (continuous_iff_continuousAt.mpr fun t => (d q t).continuousAt)
  have gI : LocallyGevrey (uncurry I) := by
    rintro q
    change GevreyAt (fun z : (P × R3) × ℝ =>
      ∫ s in 0..z.2, g z.1.1 (z.1.2 + s • v)) q
    refine gevreyAt_integral₂ gevreyAt_const gevreyAt_snd fun s _ => ?_
    exact ((((gevreyAt_fst (p := (q, s))).fst.fst).prodMk
      (gevreyAt_fst.fst.snd.add (gevreyAt_snd.smul gevreyAt_const))).post (hg _))
  -- Solve for the displacement τ via monotone inversion on each v-line through x.
  let τ p x := invFun (I (p, x)) (φ p x)
  have hτ p x : I (p, x) (τ p x) = φ p x :=
    rightInverse_invFun (onto _) _
  have gi : LocallyGevrey (uncurry (fun q => invFun (I q))) :=
    gI.inverseParam onto (fun q t => (r q).invertible (d q t).differentiableAt)
      (fun q => leftInverse_invFun (r q).strictMono.injective)
  have gτ : LocallyGevrey (uncurry τ) :=
    fun q => (gevreyAt_id.prodMk (hφ.joint q)).post (gi _)
  let D p x := x + τ p x • v
  -- By line differentiation (shift_equation), this transports f to g.
  have hD (p x) : f p x = detD (D p) x * g p (D p x) := by
    have gd := ((gevreyAt_const (c := p)).prodMk gevreyAt_id).post (gτ (p, x))
    exact (he p x).trans (shift_equation v x (gc p)
      (hφ.slice p x).differentiableAt gd.differentiableAt (hτ p))
  have fix (p x) (hx : φ p x = 0) : D p x = x := by
    have ht : τ p x = 0 := (r (p, x)).strictMono.injective (by rw [hτ, hx]; simp [I])
    simp [D, ht]
  obtain ⟨S, hS, hSU, hs⟩ := hφ.supp
  refine ⟨D, Family.mk' (fun q => gevreyAt_snd.add ((gτ q).smul gevreyAt_const)) ?_ hS hSU ?_,
    hD, fun p x hx => fix p x (hz p x hx)⟩
  · intro p x
    exact pos_of_mul_pos_left (by rw [← hD]; exact hf p x)
      (hm.trans_le (hb p (D p x))).le
  · intro p x hx
    exact fix p x (notMem_support.mp (fun h => hx (hs p h)))

theorem transport_div {A : Set P} (hA : IsCompact A)
    {u : P → R3 → R3} (hu : Test A U u)
    (hf : ∀ p x, 0 < f p x) (he : ∀ p x, f p x = 1 + coordDivergence (u p) x)
    (hz : ∀ p x, x ∈ L p → u p x = 0) :
    Transport U L f (fun _ _ => 1) := by
  -- partial divergence
  let w (S : Finset (Fin 3)) (p) (x) := ∑ i ∈ S, partialDeriv i (u p) x i
  have gw (S) : LocallyGevrey (uncurry (w S)) := by
    intro q
    have gd : GevreyAt (fun z : P × R3 => fderiv ℝ (u z.1) z.2) q :=
      GevreyAt.fderiv (f := fun z : P × R3 => u z.1)
        (((gevreyAt_fst (p := (q, q.2))).fst.prodMk gevreyAt_snd).post (hu.joint _)) gevreyAt_snd
    change GevreyAt (fun z : P × R3 => ∑ i ∈ S, partialDeriv i (u z.1) z.2 i) q
    exact gevreyAt_sum fun i _ => (gd.clm_apply (gevreyAt_const (c := unitVec i))).piLp_apply i
  obtain ⟨K, hK, hKU, hs⟩ := hu.supp
  have off (S) (p x) (h : (p, x) ∉ A ×ˢ K) : w S p x = 0 := by
    have hloc : u p =ᶠ[𝓝 x] 0 := by
      by_cases hp : p ∈ A
      · filter_upwards [hK.isClosed.isOpen_compl.mem_nhds (show x ∉ K from
          fun hx => h ⟨hp, hx⟩)] with y hy using notMem_support.mp (fun h => hy (hs p h))
      exact .of_forall (hu.off p hp)
    simp [w, partialDeriv, hloc.fderiv_eq]
  -- Move linearly from density 1 to f. Transport is locally constant in t:
  let d (t : ℝ) p x := 1 + t * w Finset.univ p x
  have gd (t) : LocallyGevrey (uncurry (d t)) :=
    fun q => gevreyAt_const.add (gevreyAt_const.mul (gw _ q))
  have d₀ : d 0 = fun _ _ => 1 := by funext; simp [d]
  have d₁ : d 1 = f := by funext p x; rw [he]; exact congrArg _ (one_mul _)
  let e := transport_equiv U L
  rw [← d₀, ← d₁]
  refine const_rel isPreconnected_Icc (e.comap d) ?_
    (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
  intro t ht
  -- make a partial move, in just the coordinates in S.
  let stage S (s : ℝ) p x := d t p x + (s - t) * w S p x
  -- Positivity: for s close enough to t we have a uniform lower bound m.
  obtain ⟨a, ha, hb⟩ := (hA.prod hK).exists_forall_le' (gd t).continuous.continuousOn
    (a := 0) (by
      rintro ⟨p, x⟩ -
      change 0 < 1 + t * coordDivergence (u p) x
      have hpos := hf p x
      rw [he] at hpos
      rcases ht.1.eq_or_lt with h | h
      · simp [← h]
      linarith only [ht.2, mul_pos h hpos])
  let m := min 1 (a / 2)
  have hm : 0 < m := lt_min one_pos (half_pos ha)
  have lev (S) : ∀ᶠ s in 𝓝 t, ∀ p x, m ≤ stage S s p x := by
    have h : ∀ᶠ s in 𝓝 t, ∀ q ∈ A ×ˢ K, m < stage S s q.1 q.2 := by
      refine (hA.prod hK).eventually_forall_of_forall_eventually fun q hq => ?_
      have hc : Continuous (fun z : ℝ × P × R3 => stage S z.1 z.2.1 z.2.2) :=
        ((gd t).continuous.comp continuous_snd).add
          ((continuous_fst.sub continuous_const).mul ((gw S).continuous.comp continuous_snd))
      apply hc.continuousAt.eventually
      apply lt_mem_nhds
      simp only [stage, sub_self, zero_mul, add_zero]
      exact ((min_le_right ..).trans_lt (half_lt_self ha)).trans_le (hb q hq)
    filter_upwards [h] with s hs p x
    by_cases hx : (p, x) ∈ A ×ˢ K
    · exact (hs _ hx).le
    · simp [stage, d, off _ p x hx, m]
  -- Realize any partial move by induction adding one coordinate at a time.
  have ev (S) : ∀ᶠ s in 𝓝 t, Transport U L (stage S s) (d t) := by
    induction S using Finset.induction_on with
    | empty =>
      exact .of_forall fun s => by
        rw [show stage ∅ s = d t from by funext; simp [stage, w]]
        exact e.refl _
    | @insert i S hi ih =>
      filter_upwards [ih, lev S, lev (insert i S)] with s ih hb hb'
      let φ p x := (s - t) * u p x i
      have hφ : Test A U φ := by
        refine ⟨fun q => gevreyAt_const.mul ((hu.joint q).piLp_apply i),
          fun p hp x => by simp [φ, hu.off p hp], K, hK, hKU, fun p x hx => hs p ?_⟩
        exact fun he => hx (by simp [φ, he])
      refine e.trans (transport_direction (unitVec i) hm (fun p x => hm.trans_le (hb' p x))
        (fun q => (gd t q).add (gevreyAt_const.mul (gw S q))) hb hφ
        (fun p x hx => by simp [φ, hz p x hx]) ?_) ih
      intro p x
      have hd : fderiv ℝ (φ p) x (unitVec i) = (s - t) * partialDeriv i (u p) x i := by
        let T : R3 →L[ℝ] ℝ := (s - t) • EuclideanSpace.proj i
        change fderiv ℝ (T ∘ u p) x (unitVec i) = _
        rw [(T.hasFDerivAt.comp x (hu.slice p x).hasFDerivAt).fderiv]
        rfl
      rw [hd]
      simp only [stage, w, Finset.sum_insert hi]
      ring
  filter_upwards [ev Finset.univ] with s hs _
  rw [show stage Finset.univ s = d s from by funext; dsimp [stage, d]; ring] at hs
  exact e.symm hs

/-- Prescribe Jacobians, with parameters, support control and relative constraints. -/
theorem prescribe
    (hU : IsOpen U) (hc : IsPreconnected U)
    {K} (hK : IsClosed K) (hc' : IsConnected (U \ K))
    {A T B : Set P} (hT : IsCompact T) (hA : A ⊆ T)
    (hf : ∀ p x, 0 < f p x)
    (hg : Test A U (fun p x => f p x - 1))
    (hi : ∀ p, ∫ x, f p x - 1 = 0)
    (hnear : ∀ᶠ x in 𝓝ˢ K, ∀ p ∈ B, f p x = 1) :
    ∃ D, Family U D ∧ (∀ p x, detD (D p) x = f p x) ∧ (∀ p ∉ A, D p = id) ∧
      ∀ᶠ x in 𝓝ˢ K, ∀ p ∈ B, D p x = x := by
  obtain ⟨u, hu, hue, hun⟩ := solve_divergence hU hc hK hc' hg hi
    (hnear.mono fun x hx p hp => sub_eq_zero.mpr (hx p hp))
  obtain ⟨D, hD, he, hz⟩ := transport_div (L := fun p => {x | u p x = 0}) hT
    (hu.mono hA .rfl) hf (fun p x => by rw [hue]; abel) (fun _ _ => id)
  exact ⟨D, hD, fun p x => by simpa only [mul_one] using (he p x).symm,
    fun p hp => funext fun x => hz p (hu.off p hp x),
    hun.mono fun _ hx p hp => hz p (hx p hp)⟩

theorem prescribe_single {f : R3 → ℝ}
    (hU : IsOpen U) (hc : IsConnected U)
    (hf : ∀ x, 0 < f x) (hg : LocallyGevrey f)
    {S} (hS : IsCompact S) (hSU : S ⊆ U) (hs : ∀ x ∉ S, f x = 1)
    (hi : ∫ x, f x - 1 = 0) :
    ∃ D, IsDiff D ∧ (∀ x, detD D x = f x) ∧
      ∃ T, IsCompact T ∧ T ⊆ U ∧ EqOn D id Tᶜ := by
  have hc' : IsConnected (U \ ∅) := by simpa
  have ht : Test (univ : Set (Fin 0 → ℝ)) U (fun _ x => f x - 1) :=
    ⟨fun q => ((gevreyAt_snd (p := q)).post (hg _)).sub gevreyAt_const,
      fun p hp => (hp (mem_univ _)).elim, S, hS, hSU, fun _ x hx =>
        by_contra fun h => hx (sub_eq_zero.mpr (hs x h))⟩
  obtain ⟨D, hD, he, -⟩ := prescribe (B := ∅) (f := fun _ => f)
    hU hc.isPreconnected isClosed_empty hc' isCompact_univ .rfl
    (fun _ => hf) ht (fun _ => hi) (by simp)
  obtain ⟨T, hT, hTU, hs⟩ := hD.supp
  exact ⟨_, hD.diff 0, he 0, T, hT, hTU, hs 0⟩

end AmbientExtension.Ambient

end

end OAI.Analysis.IncompressibleFlow
