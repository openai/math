module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondAir
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelRank
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationGood
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondPBHFlux
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondTailRestrict
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.SecondKernelEvolution
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelSystem
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelDark
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.SecondKernelDynamics
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH.FlatAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH.Narrows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsRepeat

/-!
# Closing the backward PBH rank argument

V J6.

Abstract forced Jordan property `CanBend` closes the adjoint argument.
If dark modes exist in the dual, choose a complex eigenvector there
and use the pair of its real and imaginary parts (`test_all`).
Unfold the affine echo across
one block. Projection U on restricted deck seams is isomorphic to that
on full seams. Hence the affine defect, tested against this eigenfunctional,
equals a seam response. The two consecutive pieces of that response
reassemble into a pairing against retU. In pair notation, writing A
for the act, R for the realification of z, and x₀ for projected
initial data, the identity is

    A b + R w = A w + A retU(F),
    w = x₀ - kick(prev F),

when the affine defect corresponds to A b. The real functional vector
l has l A = Rᵀ l; thus l·b = l·retU(F). This step uses no hard time
cutoffs on forces. After removing gauge forces (by forward PBH),
the latter pairing against a stress vanishes by the flux theorem.

-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped ContDiff
open Filter Topology

open ER Weak

open Aug Kernel Wedge

variable {c : Source.Config} [c.Ready] {s : Station c} {R : ℝ}

/-! ## Dual echo eigenfunctionals -/

section
variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Complexification: all real components lie in D. -/
def colors (D : Submodule ℝ (U →L[ℝ] ℝ)) : Submodule ℂ (U →L[ℝ] ℂ) where
  carrier := {v | ∀ f : ℂ →L[ℝ] ℝ, f.comp v ∈ D}
  zero_mem' := fun f => by rw [ContinuousLinearMap.comp_zero]; exact D.zero_mem
  add_mem' hx hy f := by
    rw [ContinuousLinearMap.comp_add]
    exact D.add_mem (hx f) (hy f)
  smul_mem' z _ hx f := hx (f.comp (z • ContinuousLinearMap.id ℝ ℂ))

theorem colors_nontrivial {D : Submodule ℝ (U →L[ℝ] ℝ)} (hd : D ≠ ⊥) :
    Nontrivial (colors D) := by
  obtain ⟨v, hv, hn⟩ := D.exists_mem_ne_zero_of_ne_bot hd
  let w := Complex.ofRealCLM.comp v
  have hw : w ∈ colors D := by
    intro f
    have : f.comp w = f 1 • v := by
      ext x
      change f ↑(v x) = f 1 * v x
      rw [mul_comm, ← smul_eq_mul, ← map_smul, Complex.real_smul, mul_one]
    exact this ▸ D.smul_mem _ hv
  refine ⟨⟨⟨w, hw⟩, 0, fun h => hn ?_⟩⟩
  exact congrArg (fun w : colors D => Complex.reCLM.comp w.val) h

theorem complex_dual [FiniteDimensional ℝ U] {D : Submodule ℝ (U →L[ℝ] ℝ)}
    {A : U →L[ℝ] U} (hinv : ∀ v ∈ D, v.comp A ∈ D) (hd : D ≠ ⊥) :
    ∃ z : ℂ, ∃ T ∈ colors D, T ≠ 0 ∧ ∀ x, T (A x) = z * T x := by
  let := colors_nontrivial hd
  have := Module.Finite.of_restrictScalars_finite ℝ ℂ (U →L[ℝ] ℂ)
  let F : Module.End ℂ (colors D) := {
    toFun := fun v => ⟨v.val.comp A, fun f => hinv _ (v.property f)⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue (K := ℂ) (V := colors D) F
  obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
  exact ⟨z, v.val, v.property, fun h => hv.2 (Subtype.ext h),
    fun x => congrArg (fun v : colors D => v.val x) hv.apply_eq_smul⟩

end

/-- This uses the transpose of `spin` since we pair by summing over real indices. -/
def Left {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (A : U ≃L[ℝ] U) (z : ℂ) (l : Bool → U →L[ℝ] ℝ) : Prop :=
  ∀ j b, l j (A b) = ∑ i, row z i j * l i b

/-- Test a real invariant subspace of the dual of an expanding system.
We only need to test against affine echo defects, paired with dual
echoes on or outside the unit circle. -/
theorem test_all {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    {D : Submodule ℝ (U →L[ℝ] ℝ)} {A : U ≃L[ℝ] U}
    (heigen : ∀ (T : U →ₗ[ℝ] ℂ) z, T ≠ 0 → (∀ b, T (A b) = z * T b) → 1 ≤ ‖z‖)
    (hD : ∀ T ∈ D, T.comp A.toContinuousLinearMap ∈ D)
    (h : ∀ z : ℂ, 1 ≤ ‖z‖ → ∀ l : Bool → U →L[ℝ] ℝ, (∀ i, l i ∈ D) →
      Left A z l → ∀ b : Bool → U, ∑ i, l i (b i) = 0) :
    D = ⊥ := by
  by_contra hd
  obtain ⟨z, T, hm, hn, he⟩ := complex_dual hD hd
  have hz := heigen T.toLinearMap z
    (fun e => hn (ContinuousLinearMap.coe_injective e)) he
  let f (i : Bool) := if i then Complex.imCLM else Complex.reCLM
  let l i := (f i).comp T
  have he' : Left A (star z) l := by
    intro j b
    change f j (T (A.toContinuousLinearMap b)) = _
    rw [he, Fintype.sum_bool]
    cases j <;> simp [row, l, f, sub_eq_add_neg, add_comm]
  specialize h (star z) (by rwa [norm_star]) l (fun i => hm _) he'
  apply hn
  ext b
  apply Complex.ext
  · simpa [Fintype.sum_bool, l, f] using h (fun i => if i then 0 else b)
  · simpa [Fintype.sum_bool, l, f] using h (fun i => if i then b else 0)

section
variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {A : U ≃L[ℝ] U} {B : V ≃L[ℝ] V} {z : ℂ} {l : Bool → U →L[ℝ] ℝ}

/-- Defect equation from the period unfolding. Up to image of B-z,
the seam jump d equals B applied to the retarded coefficient g. -/
def Residue (B : V ≃L[ℝ] V) (z : ℂ) (d g : Bool → V) : Prop :=
  ∃ w, ∀ i, d i + spin z w i = B (w i) + B (g i)

/-- Given defect equation on restricted system B with isomorphism P,
recover the pairing identity on original system A. -/
theorem Left.residue (he : Left A z l) {b f : Bool → U} {g : Bool → V}
    (P : U ≃L[ℝ] V) (ha : ∀ x, P (A x) = B (P x)) (hp : ∀ i, P (f i) = g i)
    (h : Residue B z (fun i => P (A (b i))) g) :
    ∑ i, l i (b i) = ∑ i, l i (f i) := by
  obtain ⟨w, hw⟩ := h
  choose v hv using fun i => (P.surjective.comp A.surjective) (w i)
  change ∀ i, P (A (v i)) = w i at hv
  have eq (i) : b i + spin z v i = A (v i) + f i := by
    apply A.injective
    apply P.injective
    simp only [map_add, map_spin, hv, ha (A _), ha (f i), hp]
    exact hw i
  have eq' (i) := congrArg (l i) (eq i)
  unfold Left at he
  simp only [spin, map_add, map_smul, smul_eq_mul, he, Fintype.sum_bool] at eq'
  rw [Fintype.sum_bool, Fintype.sum_bool]
  linear_combination eq' true + eq' false

end

/-! ## Period unfolding -/

variable {z : ℂ} {F : Bool → TenF} {x : Bool → Run c ℝ}

section
variable {p : Play c}
omit [c.Ready]

/-- Two consecutive kicks recover the residue normalized to seam zero. -/
theorem two_kicks (h : p.Dynamics) {f} (hr : Retarded c f)
    (hd : During (Set.Icc (-p.L) p.L) f) :
    p.act (p.retU f) = p.act (p.kick (shift (-p.L) f)) + p.kick f := by
  have hz := h.seam_early (i := -1) hr
    (by simpa using hd.mono Set.Icc_subset_Ici_self)
  have hi := h.seam_late (i := 1) hr
    (by simpa using hd.mono Set.Icc_subset_Iic_self)
  have hlo := h.seam hr (-1)
  simp only [neg_add_cancel, hz, map_zero, zero_add, Int.cast_neg,
    Int.cast_one, neg_one_mul] at hlo
  simpa only [zero_add, hi, zpow_one, hlo, Int.cast_zero, zero_mul, shift_zero] using h.seam hr 0

theorem Fed.residue (h : p.Dynamics) (hb : Fed p z x F)
    (hs : ∀ i, (p.linSnap 0 (x i) 0).Has (p.slice 0) (work c))
    {d : Bool → p.Unstable}
    (hd : ∀ i, p.seamU (x i) 1 = spin z (fun j => p.seamU (x j) 0) i + d i) :
    Residue p.act z d (fun i => p.retU (F i)) := by
  refine ⟨fun i => p.seamU (x i) 0 - p.kick (shift (-p.L) (F i)), fun i => ?_⟩
  have hr j := (hb.transient j).toRetarded
  have hm j := ((hr j).shift (-p.L)).smul (row z i j)
  have hm' := (hm false).add (hm true)
  have he := h.kick_block ((hr i).add hm') (hb.block i) (hs i)
  simp only [h.kick_add (hr i) hm', h.kick_add (hm false) (hm true),
    h.kick_smul ((hr _).shift _), hd, spin] at he
  simp only [spin, smul_sub, map_sub, two_kicks h (hr i) (hb.during i)]
  linear_combination (norm := abel) he

end

/-! ## Affine defects on seams -/

section
variable {p : Play c}

/-- Linear reading at the initial seam, projected. -/
structure Measured (p : Play c) (x : Run c ℝ) (a : p.Unstable) : Prop where
  reg : p.Reg Set.univ c.W x
  data : ∃ v, p.Reads (work c) x 0 v ∧ p.part v = a

namespace Measured
variable (hp : p.Host) {x y : Run c ℝ} {a b : p.Unstable}
include hp

lemma add (hx : Measured p x a) (hy : Measured p y b) : Measured p (x+y) (a+b) := by
  obtain ⟨_, hv, rfl⟩ := hx.data
  obtain ⟨_, hw, rfl⟩ := hy.data
  exact ⟨hx.reg.add hy.reg, _, hp.reads_add five_work (Set.mem_univ _) hx.reg hy.reg hv hw,
    hp.part_add hv.has hw.has⟩

lemma smul (hx : Measured p x a) (r : ℝ) : Measured p (r • x) (r • a) := by
  obtain ⟨_, hv, rfl⟩ := hx.data
  exact ⟨hx.reg.smul _, _, hp.reads_smul five_work (Set.mem_univ _) hx.reg hv r,
    hp.part_smul hv.has r⟩

omit [c.Ready] in
lemma initial (hr : p.Reg Set.univ c.W x)
    (hx : (p.linSnap 0 x 0).Has (p.slice 0) (work c)) :
    Measured p x (p.seamU x 0) := by
  refine ⟨hr, _, hp.stage.holds_encode five_work hx, ?_⟩
  rw [Play.seamU, Int.cast_zero, zero_mul]
  rfl

lemma continued (a : p.Unstable) : Measured p (p.continued a) a := by
  have hv := hp.reads_continued a 0
  simp only [Int.cast_zero, zero_mul, zpow_zero] at hv
  exact ⟨(hp.dynamics.continued a).reg, _, hv, (hp.part_val a.val).trans (hp.take_unstable a)⟩

lemma finish (hx : Measured p x a) (hy : p.Reg Set.univ c.W y)
    (he : p.Same Set.univ (y.shift p.L) x) : p.seamU y 1 = a := by
  obtain ⟨_, hv, rfl⟩ := hx.data
  have hr : p.Reg Set.univ c.W (y.shift p.L) := by
    simpa using hy.shift hp (J := Set.univ) 1 (fun _ _ => Set.mem_univ _)
  have hw := hp.reads_past hx.reg hr (he.symm.mono (Set.subset_univ _)) hv
  rw [Play.seamU, hp.reads_encode five_work]
  rw [← hp.reads_shift_zero, Int.cast_one, one_mul]
  exact hw

end Measured
end

variable {D : Drum} {b : Bool → s.U}

theorem Bend.seam (hb : Bend s D z b x) (hd : s.Deck D) (i) :
    (s.deckPlay D).seamU (x i) 1 =
      spin z (fun j => (s.deckPlay D).seamU (x j) 0) i + hd.resU (b i) := by
  have h := hd.host
  have h₁ j := Measured.smul h (Measured.initial h (hb.reg j) (hb.has j)) (row z i j)
  refine Measured.finish h (Measured.add h (Measured.add h (h₁ _) (h₁ _))
    (Measured.continued h _)) (hb.reg _) ?_
  exact (hb.twist i).trans ((Play.Same.refl _).add (hd.resU_continued (b i)).symm)

theorem Left.pairing (hd : s.Deck D) {l : Bool → s.U →L[ℝ] ℝ}
    (he : Left s.orbit.act z l)
    (hb : Bend s D z (fun i => s.orbit.act (b i)) x)
    (hf : Fed (s.deckPlay D) z x F) :
    ∑ i, l i (b i) = ∑ i, l i (s.orbit.retU (F i)) :=
  he.residue hd.resU hd.resU_act (fun i => hd.resU_retU (hf.transient i))
    (hf.residue hd.host.dynamics hb.has (hb.seam hd))

/-! ## Zero pairing and contradiction -/

theorem gauge_remove (hg : s.Good) (hl : s.Lobby R)
    (pb : s.inDark R = ⊥) {f g : TenF} (hf : Transient c f)
    (hc : ∃ a, Colorless s (f-g) a) : s.orbit.retU f = s.orbit.retU g := by
  obtain ⟨a, hc⟩ := hc
  have h := (hg.rayFields hl).gauge pb hc.transient hc.reg hc.start hc.eq
  have hm : Transient c g := by simpa using hf.sub hc.transient
  simpa only [h, zero_add, sub_add_cancel] using hg.host.dynamics.retU_add hc.transient hm

/-- Close the adjoint half: after forward PBH and out-dark recognition (as
Lie type), the out-dark subspace is zero. -/
public theorem reverse (hg : s.Good) (hc : s.Controlled) (hl : s.Lobby R)
    (pb : s.inDark R = ⊥)
    (hv : ∀ l ∈ s.outDark R, ∃ v : 𝒲 VecF, WOn v s.clear ∧
      (∀ x ∈ s.clear, WEq (s.adjointField l) (JPhys (fun y => -y 0) s.orbit.pull v) x) ∧
      (∀ x ∈ s.clear, 0 < s.airGap x → WEq v 0 x)) :
    s.outDark R = ⊥ := by
  have hb : CanBend s := can_bend hg hc
  have := hg.host.dynamics.finite
  refine test_all hg.host.dynamics.eigen ?_ ?_
  · intro l h
    simpa only [zpow_one] using ((hg.system hl).out_echo 1 l).mpr h
  intro ζ hz l hm he' b
  obtain ⟨D, E, hD, hE, x, F, hx, hF, f, d, hk, hc⟩ := hb ζ hz (fun i => s.orbit.act (b i))
  rw [he'.pairing hD hx hF]
  simp_rw [show ∀ i, s.orbit.retU (F i) = s.orbit.retU (s.labFromStress (f i))
    from fun i => gauge_remove hg hl pb (hF.transient i) (hc i)]
  refine s.flux_zero hE l (row ζ) he' (fun i => hv _ (hm i)) f d
    (fun i => (hk.stress i).test) (fun i => (hk.stress i).zero)
    (fun i => (hk.current i).test) ?_
  intro i x hx hx' hg
  filter_upwards [hk.div i x hx hx' hg] with y hy
  rw [hy, Fintype.sum_bool, spin, add_comm]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH
