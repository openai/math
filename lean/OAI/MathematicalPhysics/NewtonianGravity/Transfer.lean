module

public import OAI.MathematicalPhysics.NewtonianGravity.Level
import OAI.MathematicalPhysics.NewtonianGravity.LevelBasic
import OAI.MathematicalPhysics.NewtonianGravity.Geometry
import OAI.MathematicalPhysics.NewtonianGravity.Disintegration

/-!
# Restoring the center of mass

Paper I §2.3, for the levels used in this project. The main lemma is
`Mass.Pos.vol_disintegrate`: each level volume is a mixture of
translations of centered joint volumes. It is important that disintegration
holds *on every prescribed level*, including exceptional angular values.
We work only on the regular loci, and check trunk regularity a.e.
We include two bodies as well. For a measurable event invariant under
Galilean translations, a nullity assertion (or an infinite-volume assertion)
on every centered joint therefore implies the same assertion for every level.

The disintegration proof has two parts:

* Disintegrate first by the whole trunk (center, energy and angular momentum),
  using a.e. regularity even on individually prescribed levels.
* Pull the measures on trunk fibers back to centered ones. This is by translation,
  and in fact there is no density factor: translation also acts by a volume-preserving
  affine map on the trunk, since adding the center variables changes energy-angular
  momentum by a quadratic offset.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

open MeasureTheory
open scoped FastNormed FastBox FastVolume

/-! ## Full rank of the trunk

We want the intrinsic centered energy-angular constraints to have full rank
a.e., even on prescribed laboratory levels. This file proves this via rank of
the "trunk", i.e. the center variables and energy-angular momentum together.
We first provide deterministic rank checks; then show the a.e. statement. Our proof
is somewhat different from the dimension-count in the paper (which is formulated
for general level functions); in the specific settings used we can also include
two bodies without isolating them.

* Relative equilibria are harmless because the centered virial is almost surely
  nonzero on every level (radial velocity variation).
* The only remaining cause of trunk failure is failure of angular rank. The
  derivative in centered variables always contains a whole two-plane of
  angular variations (in space; in plane it already has full rank). On
  laboratory regular joint levels, center position is a.s. nonzero, so
  the center contribution also has such a two-plane. Intersecting them
  gives variations of centered angular momentum even on the laboratory
  joint. This prevents concentration on centered angular momentum zero,
  hence also on angular-rank failure.
-/

section Rank

-- Use specialized versions for speed.
open ContinuousLinearMap renaming map_zero → clm_zero, map_add → clm_add, map_neg → clm_neg,
  map_sub → clm_sub, map_smul → clm_smul

/-! ### Angular linear algebra -/

section
variable {d : ℕ}

public lemma Trunk.exists_wedge_ne_zero (hd : d ≠ 1) {x : V d} (hx : x ≠ 0) :
    ∃ y, wedge x y ≠ 0 := by
  by_contra! h
  apply hd
  calc
    _ = Module.finrank ℝ (V d) := finrank_euclideanSpace_fin.symm
    _ = 1 := (finrank_eq_one_iff_of_nonzero' x hx).mpr fun y =>
      ((wedge_eq_zero_iff hx).mp (h y)).imp fun _ => Eq.symm

-- Two wedges can cancel nontrivially.
lemma wedge_cancel (hd : d ≠ 1) {x y : V d} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ u v, wedge x u ≠ 0 ∧ wedge x u + wedge y v = 0 := by
  by_cases h : wedge x y = 0
  · obtain ⟨v, hv⟩ := Trunk.exists_wedge_ne_zero hd hy
    obtain ⟨t, rfl⟩ := (wedge_eq_zero_iff hx).mp h
    have e : wedge x (t • v) = wedge (t • x) v := by rw [clm_smul, clm_smul]; rfl
    exact ⟨t • v, -v, e ▸ hv, by rw [e, clm_neg, add_neg_cancel]⟩
  · exact ⟨y, x, h, by rw [wedge_swap, neg_add_cancel]⟩

lemma spin_kernel (hd : d = 2 ∨ d = 3) {Ω : Biv d} (hΩ : Ω ≠ 0) {x y : V d}
    (hx : spin Ω x = 0) (hy : spin Ω y = 0) :
    wedge x y = 0 := by
  rcases hd with rfl | rfl
  · rw [spin_two, smul_apply, smul_eq_zero] at hy
    rcases hy with e | e
    · exact (hΩ (by rw [biv_two Ω, e, zero_smul])).elim
    · have h : y = 0 := norm_eq_zero.mp (by rw [← norm_perp, e, norm_zero])
      rw [h, clm_zero]
  · rw [spin_three] at hx hy
    obtain ⟨t, rfl⟩ := (wedge_eq_zero_iff hΩ).mp hx
    rw [clm_smul, smul_apply, hy, smul_zero]

/-- Variations of a nonzero wedge cover the angular space. -/
public lemma exists_dwedge_eq (hd : d = 2 ∨ d = 3)
    {x y : V d} (h : wedge x y ≠ 0) (J : Biv d) :
    ∃ u v, wedge x v + wedge u y = J := by
  let L := ((wedge x).coprod (wedge.flip y)).toLinearMap
  suffices Function.Surjective L by
    obtain ⟨⟨v, u⟩, e⟩ := this J
    exact ⟨u, v, e⟩
  apply LinearMap.range_eq_top.mp
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro Ω hΩ
  rw [Submodule.mem_orthogonal'] at hΩ
  by_contra ne
  refine h (spin_kernel hd ne ?_ ?_)
  · refine ext_inner_right ℝ fun _ => ?_
    rw [inner_spin_left, inner_zero_left]
    exact hΩ _ ⟨(_, 0), add_eq_left.mpr (clm_zero (wedge.flip y))⟩
  · refine ext_inner_right ℝ fun _ => ?_
    rw [inner_spin_left, inner_zero_left, wedge_swap, inner_neg_right, neg_eq_zero]
    exact hΩ _ ⟨(0, _), add_eq_right.mpr (clm_zero (wedge x))⟩

end

namespace Mass.Pos

section

variable {ι : Type} [Fintype ι] {m : Mass ι} {d : ℕ}
variable (hm : m.Pos) (hd : d = 2 ∨ d = 3) {z : Phase ι d}

include hm

-- Vary just one body; hence we cover the angular variations from its pair of axes.
lemma pick (z : Phase ι d) (i : ι) (u v : V d) :
    ∃ w, fderiv ℝ m.J z w = wedge (z.1 i) v + wedge u (z.2 i) := by
  classical
  let a (x : V d) : Config ι d := Pi.single i ((m i)⁻¹ • x)
  have ha x q : m.form wedge q (a x) = wedge (q i) x := by
    unfold a
    rw [form_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rw [Pi.single_eq_same, clm_smul, smul_inv_smul₀ (hm i).ne']
    · intro j _ h
      rw [Pi.single_eq_of_ne h, clm_zero, smul_zero]
  refine ⟨(a u, a v), ?_⟩
  rw [fderiv_J_apply, form_wedge_swap, ha, ha, ← wedge_swap u, add_comm]

include hd in
lemma full_angular_of_ne (h : m.J z ≠ 0) : Function.Surjective (fderiv ℝ m.J z) := by
  obtain ⟨i, hi⟩ : ∃ i, wedge (z.1 i) (z.2 i) ≠ 0 := by
    by_contra! he
    rw [J_apply] at h
    exact h (Finset.sum_eq_zero fun i _ => by rw [he i, smul_zero])
  intro j
  obtain ⟨u, v, rfl⟩ := exists_dwedge_eq hd hi j
  exact hm.pick _ i u v

/-! ### Splitting and realization of trunk-derivative values -/

variable [Nontrivial ι]

-- Angular derivative in center variables
def orbital (a c : V d × V d) := wedge c.1 a.2 + wedge a.1 c.2

omit hm [Fintype ι] [Nontrivial ι] in
lemma orbital_zero (a : V d × V d) : orbital a 0 = 0 ∧ orbital 0 a = 0 := by
  simp only [orbital, Prod.fst_zero, Prod.snd_zero, clm_zero, zero_apply, add_zero, and_self]

lemma dJ_split' (z w : Phase ι d) :
    fderiv ℝ m.J z w =
    fderiv ℝ m.J (m.centralPhase z) (m.centralPhase w) + orbital (m.com z) (m.com w) := by
  rw [m.fderiv_J_apply, m.fderiv_J_apply, orbital, add_add_add_comm]
  exact congrArg₂ (· + ·) (hm.J_split (w.1, z.2)) (hm.J_split (z.1, w.2))

lemma dJ_central (z w : Phase ι d) :
    fderiv ℝ m.J (m.centralPhase z) (m.centralPhase w) =
      fderiv ℝ m.J (m.centralPhase z) w := by
  have h := hm.com_centralPhase z
  simpa only [hm.centralPhase_of_com_zero h, h, (orbital_zero _).2, add_zero]
    using (hm.dJ_split' (m.centralPhase z) w).symm

lemma dJ_split (z w : Phase ι d) :
    fderiv ℝ m.J z w =
    fderiv ℝ m.J (m.centralPhase z) w + orbital (m.com z) (m.com w) :=
  (hm.dJ_split' z w).trans (by rw [hm.dJ_central])

-- Energy can be freely varied even holding center and angular momentum fixed.
def Free (m : Mass ι) (z : Phase ι d) : Prop :=
  ∃ w, m.com w = 0 ∧ fderiv ℝ m.J (m.centralPhase z) w = 0 ∧ fderiv ℝ m.H z w ≠ 0

-- Assembly principle: the possible values of the trunk derivative, given
-- energy freedom, are parametrized by arbitrary center and energy variation
-- and any point in the range of the centered angular derivative.
lemma realize (hz : z ∈ ordinary) (hf : Free m z) (c : V d × V d)
    (b : ℝ) {δ : Biv d} (hδ : ∃ u, fderiv ℝ m.J (m.centralPhase z) u = δ) :
    ∃ w, fderiv ℝ m.trunk z w = (c, b, δ + orbital (m.com z) c) ∧
      fderiv ℝ m.J (m.centralPhase z) w = δ := by
  obtain ⟨u, hu⟩ := hδ
  obtain ⟨v, hv⟩ := hm.surjective_com c
  let p := m.centralPhase (u - v) + v
  obtain ⟨q, hqc, hqj, hqh⟩ := hf
  let w := p + ((b - fderiv ℝ m.H z p) / fderiv ℝ m.H z q) • q
  have hc : m.com w = c := by
    rw [clm_add, clm_smul, hqc, smul_zero, add_zero, clm_add, hm.com_centralPhase, zero_add, hv]
  have hj : fderiv ℝ m.J (m.centralPhase z) w = δ := by
    rw [clm_add, clm_smul, hqj, smul_zero, add_zero, clm_add, hm.dJ_central, clm_sub,
      sub_add_cancel, hu]
  have hh : fderiv ℝ m.H z w = b := by
    rw [clm_add, clm_smul, smul_eq_mul, div_mul_cancel₀ _ hqh, add_sub_cancel]
  exact ⟨w, by rw [m.fderiv_trunk_apply hz, hm.dJ_split, hc, hj, hh], hj⟩

lemma regular_of_full (hz : z ∈ ordinary) (hf : Free m z)
    (hj : Function.Surjective (fderiv ℝ m.J (m.centralPhase z))) :
    z ∈ regularSet m.trunk := by
  refine ⟨m.contDiffAt_trunk hz, ?_⟩
  rintro ⟨c, b, j⟩
  obtain ⟨w, hw, -⟩ := hm.realize hz hf c b (hj (j - orbital (m.com z) c))
  exact ⟨w, by rw [hw, sub_add_cancel]⟩

/-! ### Radial velocity variation -/

-- Half time derivative of centered moment of inertia.
def B (m : Mass ι) (z : Phase ι d) : ℝ :=
  m.pairing z.2 (m.central z.1)

lemma radial (hz : z ∈ ordinary) :
    m.com (0, m.central z.1) = 0 ∧
    fderiv ℝ m.J (m.centralPhase z) (0, m.central z.1) = 0 ∧
    fderiv ℝ m.H z (0, m.central z.1) = B m z := by
  refine ⟨hm.com_eq_zero.mpr ⟨clm_zero _, hm.cm_central _⟩, ?_, ?_⟩
  · simp only [fderiv_J_apply, clm_zero, zero_apply, centralPhase_fst, form_wedge_self, add_zero]
  · simp only [m.fderiv_H_apply hz, clm_zero, sub_zero, B]

lemma free_of_B (hz : z ∈ ordinary) (h : B m z ≠ 0) : Free m z :=
  let ⟨hc, hj, hh⟩ := hm.radial hz
  ⟨_, hc, hj, hh.symm ▸ h⟩

-- Alternative centered pointwise criterion by scaling variation.
lemma free_of_nonzero (hz : z ∈ ordinary) (h0 : m.com z = 0)
    (h : 2 * m.H z + m.U z.1 ≠ 0) : Free m z := by
  obtain ⟨hq, hv⟩ := hm.com_eq_zero.mp h0
  refine ⟨(-z.1, z.2), hm.com_eq_zero.mpr ⟨?_, hv⟩, ?_, ?_⟩
  · simp only [clm_neg, hq, neg_zero]
  · simp only [hm.centralPhase_of_com_zero h0, fderiv_J_apply, clm_neg, neg_apply, neg_add_cancel]
  · rw [m.fderiv_H_apply hz]
    change m.inertia z.2 - m.pairing _ (-z.1) ≠ 0
    rw [clm_neg, pairing_comm, pairing_accel, neg_neg, ← two_mul_K, m.K_eq_H_add_U,
      mul_add, two_mul (m.U _), ← add_assoc, add_sub_cancel_right]
    exact h

end

variable {ι : Type} [Fintype ι] [Nontrivial ι] {m : Mass ι} (hm : m.Pos)
  {d : ℕ} (hd : d = 2 ∨ d = 3) {z : Phase ι d}

/-! ### Pointwise checks for centered points -/

section
include hm hd

public theorem goodCenter_of_pair (hz : z ∈ ordinary) (h0 : m.com z = 0)
    (h : 2 * m.H z + m.U z.1 ≠ 0) {i j : ι}
    (hp : wedge (z.1 i - z.1 j) (z.2 i - z.2 j) ≠ 0) :
    z ∈ m.goodCenter d := by
  refine ⟨hz, h0, hm.regular_of_full hz (hm.free_of_nonzero hz h0 h) ?_⟩
  rw [hm.centralPhase_of_com_zero h0]
  intro b
  obtain ⟨u, v, rfl⟩ := exists_dwedge_eq hd hp b
  obtain ⟨a, ha⟩ := hm.pick z i u v
  obtain ⟨b, hb⟩ := hm.pick z j u v
  exact ⟨a - b, by rw [clm_sub, ha, hb, clm_sub, clm_sub, sub_apply, sub_add_sub_comm]⟩

public theorem goodCenter_of_mem (hz : z ∈ ordinary) (h0 : m.com z = 0)
    (h : 2 * m.H z + m.U z.1 ≠ 0 ∨ m.pairing z.1 z.2 ≠ 0)
    (hJ : m.J z ≠ 0) :
    z ∈ m.goodCenter d := by
  have hf : Free m z := by
    rcases h with h | h
    · exact hm.free_of_nonzero hz h0 h
    · apply hm.free_of_B hz
      rw [B, m.central_of_cm_zero (hm.com_eq_zero.mp h0).1, pairing_comm]
      exact h
  refine ⟨hz, h0, hm.regular_of_full hz hf ?_⟩
  rw [hm.centralPhase_of_com_zero h0]
  exact hm.full_angular_of_ne hd hJ

end

/-! ### Almost everywhere energy freedom -/

section
omit [Nontrivial ι]
variable (m)

-- On an exceptional set of positive volume, functions vanishing there
-- would have to have zero tangential derivative a.e. there.
lemma ae_tangent (l : Level d) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (g : Phase ι d → F) (hg : ContDiff ℝ 1 g) :
    ∀ᵐ z ∂m.vol l, g z = 0 → ∀ w, l.proj (fderiv ℝ m.trunk z w) = 0 →
      fderiv ℝ g z w = 0 := by
  have h := ae_fiberVol_deriv_eq_zero (m.integrals l) l.value g 0
  have h' := Measure.ae_smul_measure (ae_restrict_of_ae (s := ordinary) h) (m.scaling d)
  filter_upwards [m.ae_mem_locus l, h'] with z hz hz' e w hw
  exact hz' hg.contDiffAt e w (by rw [m.fderiv_integrals_apply l hz.2]; exact hw)

open ContinuousLinearMap in
lemma dB_radial (z : Phase ι d) :
    fderiv ℝ (B m) z (0, m.central z.1) = m.inertia (m.central z.1) := by
  have hf := (m.pairing.comp (snd ..)).hasFDerivAt (x := z)
  have hg := (m.central.comp (fst ..)).hasFDerivAt (x := z)
  refine (DFunLike.congr_fun (hf.clm_apply hg).fderiv _).trans ?_
  change m.pairing z.2 (m.central 0) + m.pairing _ _ = _
  rw [clm_zero, clm_zero, zero_add]
  rfl

end

include hm

lemma ae_free (l : Level d) : ∀ᵐ z ∂m.vol l, Free m z := by
  have hB : ContDiff ℝ 1 (B (d := d) m) :=
    (m.pairing.contDiff.comp contDiff_snd).clm_apply (m.central.contDiff.comp contDiff_fst)
  filter_upwards [m.ae_mem_locus l, ae_tangent m l _ hB] with z hz ht
  have ho := hz.2
  apply hm.free_of_B ho
  intro e
  obtain ⟨hc, hj, hh⟩ := hm.radial ho
  have hw : fderiv ℝ m.trunk z (0, m.central z.1) = 0 := by
    rw [m.fderiv_trunk_apply ho, hm.dJ_split, hc, hh, e, hj, (orbital_zero _).1, add_zero]
    rfl
  apply (hm.inertia_pos (regularConfig_ne_zero (m.central_mem.mpr ho))).ne'
  rw [← dB_radial]
  exact ht e _ (by rw [hw, clm_zero])

/-! ### Almost everywhere angular momentum -/

omit hm in
lemma exists_centered_ne_zero (m : Mass ι) (hz : z ∈ ordinary) :
    ∃ i, (m.centralPhase z).1 i ≠ 0 := by
  by_contra! h
  exact regularConfig_ne_zero (m.central_mem.mpr hz) (funext h)

-- In the laboratory case, center position is a.s. nonzero:
-- variation parallel to center momentum doesn't affect angular momentum.
lemma ae_center (l : Level d) :
    ∀ᵐ z ∂m.vol l, (∀ c, l.proj (c, 0, 0) = 0) → (m.com z).1 ≠ 0 := by
  let X : Phase ι d →L[ℝ] V d := (ContinuousLinearMap.fst ..).comp m.com
  filter_upwards [m.ae_mem_locus l, hm.ae_free l, ae_tangent m l X X.contDiff]
    with z hz hf ht hl e
  obtain ⟨x, hx, hx'⟩ : ∃ x ≠ 0, wedge x (m.com z).2 = 0 := by
    by_cases h : (m.com z).2 = 0
    · obtain ⟨i, hi⟩ := exists_centered_ne_zero m hz.2
      exact ⟨_, hi, by rw [h, clm_zero]⟩
    exact ⟨_, h, wedge_self _⟩
  obtain ⟨w, hw, -⟩ := hm.realize hz.2 hf (x, 0) 0 ⟨0, clm_zero _⟩
  have ho : orbital (m.com z) (x, 0) = 0 := by simp only [orbital, hx', clm_zero, add_zero]
  have h := ht e w (by rw [hw, ho, add_zero, hl])
  rw [X.fderiv] at h
  rw [m.fderiv_trunk_apply hz.2] at hw
  exact hx ((congr_arg (fun a => a.1.1) hw).symm.trans h)

omit hm in
lemma proj_cases (l : Level d) :
    (∀ j, l.proj (0, 0, j) = 0) ∨
    (∀ c, l.proj (c, 0, 0) = 0) ∨
    ∃ E J, l = .joint E J := by
  cases l with
  | lab | labEnergy | labJoint => exact .inr (.inl fun _ => rfl)
  | centered | energy => exact .inl fun _ => rfl
  | joint => exact .inr (.inr ⟨_, _, rfl⟩)

include hd

/-- In all settings except prescribed zero-centered-angular joints,
centered angular momentum is a.s. nonzero. -/
public theorem ae_angular_ne_zero (l : Level d) (hl : ∀ E, l ≠ .joint E 0) :
    ∀ᵐ z ∂m.vol l, m.J (m.centralPhase z) ≠ 0 := by
  filter_upwards [m.ae_mem_locus l, hm.ae_free l, hm.ae_center l,
      ae_tangent m l _ (m.contDiff_J.comp m.centralPhase.contDiff)] with z hz hf hc ht e
  obtain ⟨i, hi⟩ := exists_centered_ne_zero m hz.2
  let q := (m.centralPhase z).1 i
  have kill (c) (x) (hx : wedge q x ≠ 0)
      (hp : l.proj (c, 0, wedge q x + orbital (m.com z) c) = 0) : False := by
    obtain ⟨w, hw, hj⟩ := hm.realize hz.2 hf c 0 (δ := wedge q x)
      (by simpa only [clm_zero, zero_apply, add_zero] using hm.pick (m.centralPhase z) i 0 x)
    have h := ht e w (by rw [hw]; exact hp)
    rw [fderiv_comp z (m.differentiable_J _) m.centralPhase.differentiableAt,
        m.centralPhase.fderiv, ContinuousLinearMap.comp_apply, hm.dJ_central, hj] at h
    exact hx h
  have hd' : d ≠ 1 := by rcases hd with rfl | rfl <;> decide
  rcases proj_cases l with hp | hp | ⟨E, J, rfl⟩
  · -- No angular constraint.
    obtain ⟨x, hx⟩ := Trunk.exists_wedge_ne_zero hd' hi
    exact kill 0 x hx (hp _)
  · -- Laboratory: cancel a nontrivial centered wedge against a center wedge.
    change q ≠ 0 at hi
    obtain ⟨x, y, hx, he⟩ := wedge_cancel hd' hi (hc hp)
    apply kill (0, y) x hx
    simp only [orbital, clm_zero, zero_apply, zero_add, he, hp]
  · -- Centered joint.
    obtain ⟨-, h0, -, hj, -⟩ := m.mem_locus_joint.mp hz
    rw [hm.centralPhase_of_com_zero h0, hj] at e
    exact hl E (by rw [e])

/-- Full rank of the trunk almost everywhere, for disintegration. -/
public theorem ae_regular_trunk (l : Level d) :
    ∀ᵐ z ∂m.vol l, z ∈ regularSet m.trunk := by
  by_cases hl : ∃ E, l = .joint E 0
  · obtain ⟨E, rfl⟩ := hl
    exact (m.ae_mem_locus (.joint E 0)).mono fun _ hz => hz.1.1
  filter_upwards [m.ae_mem_locus l, hm.ae_free l, hm.ae_angular_ne_zero hd l (not_exists.mp hl)]
    with z hz hf hj
  exact hm.regular_of_full hz.2 hf (hm.full_angular_of_ne hd hj)

end Mass.Pos
end Rank

/-! ## Disintegration and transfer -/

open Set
open scoped ENNReal

-- Translation which acts on constraint deviations by a shear.
open ContinuousLinearMap in
lemma transport_translation {E A B : Type}
    [FastBox E] [FastVolume E] [FastBox A] [FastVolume A] [FastBox B] [FastVolume B]
    (f : E → A × B) (a b : A × B) (t : E) (S : A →L[ℝ] B)
    (h : ∀ x, f (x + t) - a = ((f x - b).1, (f x - b).2 + S (f x - b).1)) :
    (∀ x, x + t ∈ regFiber f a ↔ x ∈ regFiber f b) ∧
      ∀ s, fiberVol f b ((· + t) ⁻¹' s) = fiberVol f a s := by
  let L := (fst ℝ A B).prod (snd ℝ A B + S.comp (fst ..))
  have hL : jac L = 1 := by
    rw [jac_lower_triangular rfl L (.id ℝ A) (.id ℝ B) (fun _ => rfl),
      jac_id, jac_id, one_mul]
    intro y
    change y + S 0 = y
    rw [S.map_zero, add_zero]
  have hL' : 0 < jac L := hL.symm ▸ one_pos
  have hg : ContDiff ℝ 1 (· + t) := contDiff_id.add contDiff_const
  have hj (x : E) : jac (fderiv ℝ (· + t) x) = 1 := by
    rw [fderiv_add_const, fderiv_fun_id, jac_id]
  constructor
  · exact fun x => mem_regFiber_iff hg.contDiffAt (by rw [hj]; exact one_pos) hL' (.of_forall h)
  · have hc : Carries (ENNReal.ofReal 1 • fiberVol f b) (fiberVol f a) (· + t) univ :=
      carries_fiberVol_smul isOpen_univ hg.contDiffOn (add_left_injective t).injOn
        one_pos (fun x _ => by rw [hj, hL, one_mul]) hL' (fun x _ => h x)
    intro s
    simpa only [ENNReal.ofReal_one, one_smul, image_univ,
      (add_right_surjective t).range_eq, univ_inter] using hc.measure_preimage s

variable {ι : Type} [Fintype ι] [Nontrivial ι] {m : Mass ι} {d : ℕ}

public lemma Level.base_pos (l : Level d) : 0 < l.base univ := by
  obtain ⟨x, hx⟩ := l.surjective_proj l.value
  exact fiberVol_pos (x := x)
    ⟨⟨l.proj.contDiff.contDiffAt, by rw [l.proj.fderiv]; exact l.surjective_proj⟩, hx⟩
    Filter.univ_mem

public lemma Level.ae_proj_eq (l : Level d) :
    ∀ᵐ a ∂l.base, l.proj a = l.value :=
  (ae_mem_regFiber _ _).mono fun _ ha => ha.2

namespace Mass.Pos

/-! ### Center offsets in energy-angular momentum -/

def offset (x : V d × V d) : ℝ × Biv d :=
  (‖x.2‖ ^ 2 / 2, wedge x.1 x.2)

open ContinuousLinearMap in
def mixed (c : V d × V d) : V d × V d →L[ℝ] ℝ × Biv d :=
  ((innerSL ℝ c.2).comp (snd ..)).prod
    ((wedge.flip c.2).comp (fst ..) + (wedge c.1).comp (snd ..))

lemma offset_add (x c : V d × V d) :
    offset (x + c) = offset x + offset c + mixed c x := by
  refine Prod.ext ?_ ?_
  · change ‖x.2 + c.2‖ ^ 2 / 2 = ‖x.2‖ ^ 2 / 2 + ‖c.2‖ ^ 2 / 2 + inner ℝ c.2 x.2
    rw [norm_add_sq_real, real_inner_comm, add_right_comm, add_div, add_div, mul_div_cancel_left₀]
    exact two_ne_zero
  · change wedge (x.1 + c.1) (x.2 + c.2) =
      wedge x.1 x.2 + wedge c.1 c.2 + (wedge x.1 c.2 + wedge c.1 x.2)
    simp only [ContinuousLinearMap.map_add, add_apply]
    ac_rfl

/-- The joint corresponding to given trunk data is itself a fiber at this
recentered trunk value. -/
def recentered (a : Trunk d) : Trunk d :=
  (0, a.2 - offset a.1)

def lift (m : Mass ι) (a : Trunk d) : Phase ι d → Phase ι d :=
  galilean ((Real.sqrt m.total)⁻¹ • a.1)

variable (hm : m.Pos)

include hm

lemma trunk_split (z : Phase ι d) :
    m.trunk z = (m.com z, m.HJ (m.centralPhase z) + offset (m.com z)) :=
  Prod.ext rfl (Prod.ext (hm.H_split z) (hm.J_split z))

lemma transport (a : Trunk d) :
    (∀ z, lift m a z ∈ regFiber m.trunk a ↔ z ∈ regFiber m.trunk (recentered a)) ∧
      ∀ s, fiberVol m.trunk (recentered a) (lift m a ⁻¹' s) = fiberVol m.trunk a s := by
  let u := (Real.sqrt m.total)⁻¹ • a.1
  apply transport_translation _ _ _ (constPhase u) (mixed a.1)
  intro z
  rw [← galilean_apply, hm.trunk_split, hm.trunk_split,
    hm.centralPhase_galilean, hm.com_galilean,
    smul_inv_smul₀ (Real.sqrt_pos.mpr hm.total_pos).ne', offset_add]
  refine Prod.ext ?_ ?_
  · exact (add_sub_cancel_right (m.com z) a.1).trans (sub_zero _).symm
  · simp only [recentered, Prod.snd_sub, Prod.fst_sub, sub_zero]
    rw [← add_assoc, add_sub_right_comm, ← add_assoc, sub_sub_eq_add_sub]

/-- In particular the entire regular centered joint contributes, not just
a relatively open part. -/
public lemma mem_locus_galilean (l : Level d) {a : Trunk d} (ha : l.proj a = l.value)
    {z : Phase ι d} (hz : z ∈ m.locus (.joint a.energy a.angular)) :
    galilean ((Real.sqrt m.total)⁻¹ • a.1) z ∈ m.locus l := by
  have hr := ((hm.transport a).1 z).mpr hz.1
  have ho : lift m a z ∈ ordinary := (galilean_mem _).mpr hz.2
  refine (m.mem_locus l).mpr ⟨ho, (congrArg l.proj hr.2).trans ha, fun x => ?_⟩
  obtain ⟨y, rfl⟩ := l.surjective_proj x
  obtain ⟨w, rfl⟩ := hr.1.2 y
  exact ⟨w, m.fderiv_integrals_apply l ho w⟩

lemma volume_lift (a : Trunk d) (s : Set (Phase ι d)) :
    m.vol (.joint a.energy a.angular) (lift m a ⁻¹' s) =
      m.scaling d * fiberVol m.trunk a (s ∩ ordinary) := by
  have e : lift m a ⁻¹' ordinary = ordinary := Set.ext fun _ => galilean_mem _
  rw [m.vol_apply, ← (hm.transport a).2, preimage_inter, e]
  rfl

/-! ### Disintegration -/

variable (hd : d = 2 ∨ d = 3) (l : Level d) {s : Set (Phase ι d)}

include hd

public theorem vol_disintegrate (hs : MeasurableSet s) :
    m.vol l s = ∫⁻ a : Trunk d, m.vol (.joint a.energy a.angular)
      (galilean ((Real.sqrt m.total)⁻¹ • a.1) ⁻¹' s) ∂l.base := by
  calc
    _ = m.vol l (s ∩ regularSet m.trunk) :=
      (measure_inter_conull (hm.ae_regular_trunk hd l)).symm
    _ = ∫⁻ a, m.scaling d * fiberVol m.trunk a (s ∩ ordinary) ∂l.base := by
      rw [lintegral_const_mul' _ _ (m.scaling_lt_top d).ne,
        Level.base, lintegral_fiberVol_comp_apply _ _ _ (hs.inter isOpen_ordinary.measurableSet),
        m.vol_apply, inter_right_comm]
      rfl
    _ = _ := lintegral_congr fun a => (hm.volume_lift a s).symm

/-! ### Null and infinite-volume transfer -/

public section

variable (hs : MeasurableSet s) (hgal : ∀ w, ∀ z ∈ ordinary, galilean w z ∈ s ↔ z ∈ s)

include hs hgal

private lemma vol_invariant {r : ℝ≥0∞} (h : ∀ E J, m.vol (.joint E J) s = r) :
    m.vol l s = r * l.base univ := by
  rw [hm.vol_disintegrate hd l hs, ← lintegral_const]
  apply lintegral_congr
  intro a
  refine Eq.trans ?_ (h a.energy a.angular)
  exact measure_congr ((m.ae_mem_locus _).mono fun z hz => propext (hgal _ z hz.2))

/-- Transfer a null assertion from all centered joints. -/
theorem vol_eq_zero (h : ∀ E J, m.vol (.joint E J) s = 0) :
    m.vol l s = 0 :=
  (hm.vol_invariant hd l hs hgal h).trans (zero_mul _)

/-- Transfer a null assertion, avoiding the zero-angular joints. -/
theorem vol_eq_zero_of_ne (hl : ∀ E, l ≠ .joint E 0)
    (h : ∀ E J, J ≠ 0 → m.vol (.joint E J) s = 0) :
    m.vol l s = 0 := by
  let t : Set (Phase ι d) := {z | m.J (m.centralPhase z) ≠ 0}
  rw [← measure_inter_conull (t := t) (hm.ae_angular_ne_zero hd l hl)]
  apply hm.vol_eq_zero hd
  · exact hs.inter (isOpen_ne_fun ((m.contDiff_J (n := 1)).continuous.comp
      m.centralPhase.continuous) continuous_const).measurableSet
  · intro w z hz
    simp only [mem_inter_iff, t, mem_ofPred, hm.centralPhase_galilean, hgal w z hz]
  intro E J
  by_cases hJ : J = 0
  · have he : ∀ᵐ z ∂m.vol (.joint E J), z ∉ s ∩ t := by
      apply (m.ae_mem_locus _).mono
      intro z hz hzt
      obtain ⟨-, h0, -, hj, -⟩ := m.mem_locus_joint.mp hz
      exact hzt.2 (by rw [hm.centralPhase_of_com_zero h0, hj, hJ])
    exact measure_mono_null (fun _ => not_not_intro) (ae_iff.mp he)
  exact measure_mono_null inter_subset_left (h E J hJ)

/-- Transfer an infinite-volume assertion from all centered joints. -/
theorem vol_eq_top (h : ∀ E J, m.vol (.joint E J) s = ∞) :
    m.vol l s = ∞ :=
  (hm.vol_invariant hd l hs hgal h).trans (ENNReal.top_mul l.base_pos.ne')

end
end Mass.Pos

end OAI.MathematicalPhysics.NewtonianGravity
