module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Readout.EnergyAndExteriorReadoutChange
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Readout.Green
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.ReductionToZonalMoments
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.ZJet
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Moment
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FreeFlightSignal.Deck
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Cavity.Frame
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MovingLoop.SoundOfHarmonicTrack

/-!
# Quiet moment identity in folded coordinates

Paper II A6.7. With axisymmetric interior data and no incident field,
the outgoing moment derivatives need only be tested against zonals;
they are given by the quiet meridian observable.

Here we derive this, allowing stress. At a fixed time, force testing
against an arbitrary standard solid is given by meridian bulk and
edge integrals against its first and second derivatives. This immediately gives:

* the evaluation on zonals;
* invariance under standard axial rotation of the solid (just shift the angle).

We also record vanishing for the first-degree zonal by direct integration
by parts. We conclude that bounds on the quiet observable and moment
amplitude give slow exterior moments (`Flow.quiet`), using the spanning
observation of `Meridian.zonal_span`.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Readout

open Analysis.AsymptoticField Set Filter Meridian PhysicalLayer Slot
open MovingLoop (rev)
open scoped Matrix Matrix.Norms.Elementwise Topology FastVJet FastCol

variable [Scale] {d : ℕ}

/-! ## Restriction of test gradients to meridians -/

section

private lemma d_rev (a) (x v : Plane) :
    HasRegularDerivAlongAt x v (rev a) (rev a v) :=
  (Cavity.cd_rev (HasRegularDerivAlongAt.const a) HasRegularDerivAlongAt.id).of_eq (by simp)

/-- Meridian first derivative. -/
def slope (j : VJet d) (a : 𝓡) (x v : Plane) :=
  VJet.ceval (fixed j) (rev a x) ⬝ᵥ rev a v

lemma slope_periodic (j : VJet d) : Function.Periodic (slope j) (2 * cpi) := by
  intro a
  funext x v
  simp only [slope, rev, csin_periodic a, ccos_periodic a]

/-- Differentiate once more on a meridian. -/
def curvature (g : Plane → Plane → 𝓡) (x v : Plane) : 𝓡 :=
  dirDerivWithin univ v (fun y => g y v) x

lemma curvature_slope [HarmCol] (j : VJet d) a x v :
    curvature (slope j a) x v =
      dirDerivWithin univ (rev a v) (VJet.ceval (fixed j)) (rev a x) ⬝ᵥ rev a v := by
  have he := (VJet.regular_ceval_at_jetNorm (fixed j)).regAt (x := rev a x) univ_mem
  exact ((((he.cdat _).comp (d_rev a x v)).dot (.const _)).of_eq (by simp)).eqn

lemma curvature_grad (k : ℕ) (x v : Plane) :
    curvature (FreeFlightSignal.grad k) x v = FreeFlightSignal.hess k x v v := by
  rw [curvature, dirDerivWithin_univ, FreeFlightSignal.fderiv_grad]

private def spin (θ : ℝ) : AsymptoticMatrix3 :=
  (rhoMat θ).map fixedHom

private lemma orth (θ) : (spin θ)ᵀ * spin θ = 1 := by
  rw [spin, ← Matrix.transpose_map, ← Matrix.map_mul, rhoMat_orth,
    Matrix.map_one _ (map_zero _) (map_one _)]

private lemma spin_rev (θ a x) :
    (spin θ)ᵀ *ᵥ rev a x = rev (a - fixed θ) x := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, rev, spin, rhoMat,
      ccos_sub, csin_sub, csin_fixed, ccos_fixed] <;>
    ring!

variable [HarmColAlgebra]

lemma slope_rotate (j : VJet d) θ a :
    slope (orbit j θ) a = slope j (a - fixed θ) := by
  have e : fixed (orbit j θ) = VJet.crotate (spin θ) (fixed j) :=
    (represents_fixed _).eq
      (VJet.represents_crotate (fun _ _ => represents_fixed _) (represents_fixed j))
  funext x v
  rw [slope, slope, e, VJet.ceval_crotate (orth θ), dotProduct_comm,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, spin_rev, spin_rev,
    dotProduct_comm]

variable [HarmTheory]

lemma potential_moment (i : Fin (d + 1)) (a : 𝓡) (x : Plane) :
    VJet.cpotential (fixed (zunit i)) (rev a x) = FreeFlightSignal.moment i.val 0 0 x := by
  rw [cpotential_zunit, FreeFlightSignal.moment_potential, MovingLoop.Chord.cyl_rev]
  rfl

lemma slope_zunit (i : Fin (d + 1)) a :
    slope (zunit i) a = FreeFlightSignal.grad i.val := by
  funext x v
  have hp : RegularAt (VJet.cpotential (fixed (zunit i))) (rev a x) :=
    ((VJet.regular_cpotential d).regAt univ_mem).holdLeft
  have hc := ((hp.cdat _).comp (d_rev a x v)).eqn
  rw [funext (potential_moment i a)] at hc
  rw [slope, ← VJet.cgrad_cpotential, cgrad_dotProduct,
    ← hc, dirDerivWithin_univ, FreeFlightSignal.fderiv_potential]

omit [HarmColAlgebra] in
lemma ceval_pole [HarmCol] (x : AsymptoticVector3) :
    VJet.ceval (fixed (zunit (0 : Fin (d + 1)))) x = asymptoticUnitVec 2 := by
  have h : (zpot 𝓡 0).eval = Prod.snd := by
    rw [zpot_range 1 (by decide)]
    ext; simp [zpotCoeff]
  rw [ceval_zunit]
  ext i
  simp [zgrad, h, fderiv_snd, asymptoticUnitVec, Pi.single_apply]

end

/-! ## Work on the slab -/

section

/-- One circle's meridian data. -/
structure Hoop where
  pos : Plane
  tangent : Plane
  vel : Plane
  mass : 𝓡
  load : 𝓡

namespace Hoop

variable (A : Hoop)

def normal : Plane :=
  (A.pos.1 * A.tangent.2, -A.pos.1 * A.tangent.1)

/-- Work against a general harmonic gradient with meridian first derivative `g`. -/
def field (g : Plane → Plane → 𝓡) :=
  A.mass * (curvature g A.pos A.vel - A.load * g A.pos (1, 0))

def edge (g : Plane → Plane → 𝓡) :=
  let N := A.normal
  2⁻¹ * (Meridian.dot A.vel A.vel * g A.pos N) - g A.pos A.vel * Meridian.dot A.vel N

lemma field_grad (k) :
    A.field (FreeFlightSignal.grad k) = A.mass * FreeFlightSignal.bulk k A.pos A.vel A.load := by
  rw [field, curvature_grad]; rfl

lemma edge_grad (k) :
    A.edge (FreeFlightSignal.grad k) = FreeFlightSignal.edge k A.pos A.vel A.tangent := by
  simp [edge, FreeFlightSignal.edge, normal, Meridian.dot, sq]

/-- Physical interpretation at one point in the slab. -/
structure Fits (M : Slab) (t : 𝓡 × 𝓡) (b f : AsymptoticVector3 → AsymptoticVector3)
    (z : AsymptoticVector3) : Prop where
  y : M.Y (t, z) = rev (z 1) A.pos
  j : |M.J (t, z)| = A.mass
  v : b (M.Y (t, z)) = rev (z 1) A.vel
  n : surface (sectionY M t) z = rev (z 1) A.normal
  eqn : f (M.Y (t, z)) = b (M.Y (t, z)) ⨯₃ ccurl univ b (M.Y (t, z)) -
    A.load • rev (z 1) (1, 0)

end Hoop

/-- Hoop data as a function of label, stack location and height. -/
abbrev Profile := 𝓡 → Block → Strip → 𝓡 → 𝓡 → Hoop

def low (P : Profile) (x) := P x .inner .lf 0 Strip.lf.start
def high (P : Profile) (x) := P x .outer .rf 0 Strip.rf.stop

def tally (P : Profile) (x) (g : Plane → Plane → 𝓡) :=
  FreeFlightSignal.deck (fun b s y q => (P x b s y q).field g) +
    (high P x).edge g - (low P x).edge g

/-- Observable: meridian test at index k (zonal of degree k+1). -/
def tone (P : Profile) (k : ℕ) :=
  intervalIntegral 0 1 fun x => tally P x (FreeFlightSignal.grad k)

/-- Correspondence on the film (and vacuum outside): read hoop data at
each film point, through any covering pin. -/
structure Circling (M : Slab) (t : 𝓡 × 𝓡)
    (b f : AsymptoticVector3 → AsymptoticVector3) (P : Profile) : Prop where
  atlas : Atlas M
  base : t ∈ M.base
  top : M.top = wide.hi
  per : M.period = 1
  sign : ∀ z ∈ core M, M.J (t, z) ≤ 0
  vac {x} : x ∉ M.shell t.2 t.1 → f x = 0 ∧ ccurl univ b x = 0
  fit {z} {p : StripGridPoint} : (t, z) ∈ M.film → p.Covers (z 2) →
    (P (z 0) p.block p.strip p.y (p.localQ (z 2))).Fits M t b f z

variable {M : Slab} {t : 𝓡 × 𝓡} {b f : AsymptoticVector3 → AsymptoticVector3} {P : Profile}

/-- Test integrand in physical space. -/
def pairing (f : AsymptoticVector3 → AsymptoticVector3) (j : VJet d) (x : AsymptoticVector3) :=
  VJet.ceval (fixed j) x ⬝ᵥ f x

/-- Stress flux for jet testing, in physical space. -/
def stream (b : AsymptoticVector3 → AsymptoticVector3) (j : VJet d) :=
  flux (VJet.ceval (fixed j)) b

lemma pairing_ni [HarmCol] (hf : Regular f) (j : VJet d) : NearlyInternal (pairing f j) :=
  ((VJet.regular_ceval_at_jetNorm _).dot hf).ni

lemma stream_regular [HarmCol] (hb : Regular b) (j : VJet d) : Regular (stream b j) :=
  flux_regular (VJet.regular_ceval_at_jetNorm _) hb

namespace Hoop.Fits

variable {A : Hoop} {z : AsymptoticVector3} (h : A.Fits M t b f z)
include h

lemma bulk_eq [HarmCol] (S : Snapshot b f) (j : VJet d) :
    |M.J (t, z)| *
      (pairing f j (M.Y (t, z)) - cdiv univ (stream b j) (M.Y (t, z))) =
        A.field (slope j (z 1)) := by
  rw [pairing, h.eqn, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    sub_right_comm, stream, stress ((VJet.regular_ceval_at_jetNorm _).regAt univ_mem)
      (S.rb.regAt univ_mem) (S.div _),
    VJet.cdiv_ceval, mul_zero, sub_zero, h.j, h.v, h.y, field, curvature_slope]
  rfl

lemma edge_eq (j : VJet d) :
    pullFlux (sectionY M t) (stream b j) z 2 =
      A.edge (slope j (z 1)) := by
  rw [pullFlux_top, h.n, sectionY, stream, flux, h.v, h.y, halfSq, Cavity.rev_dot,
    sub_dotProduct, smul_dotProduct, smul_dotProduct, Cavity.rev_dot]
  simp [edge, slope, mul_assoc]

end Hoop.Fits

namespace Circling

variable (C : Circling M t b f P)
include C

/-- No vertical stress. -/
lemma vertical (x) : asymptoticUnitVec 2 ⬝ᵥ f x = asymptoticUnitVec 2 ⬝ᵥ b x ⨯₃ ccurl univ b x := by
  by_cases hx : x ∈ M.shell t.2 t.1
  · obtain ⟨z, hz, rfl⟩ := Slab.mem_shell.mp hx
    rw [(C.fit hz (readPin_covers _)).eqn, dotProduct_sub, dotProduct_smul]
    simp [asymptoticUnitVec, rev]
  rw [(C.vac hx).1, (C.vac hx).2, map_zero]

lemma pin (x a) (p : StripGridPoint) (q) (hq : q ∈ Icc qBand.lo qBand.hi) :
    (P x p.block p.strip p.y q).Fits M t b f ![x, a, p.coord q] := by
  have hc := p.coord_core_iff.mpr hq
  have hz : (t, ![x, a, p.coord q]) ∈ M.film := by
    refine ⟨C.base, ?_⟩
    rw [C.top]
    exact p.coord_core hq
  have h := C.fit (p := p) hz ⟨.inr hc.1, .inr hc.2⟩
  change (P x _ _ _ (p.localQ (p.coord q))).Fits _ _ _ _ _ at h
  rwa [p.localQ_coord] at h

lemma fits_low (x a) : (low P x).Fits M t b f ![x, a, 0] := by
  rw [← StripGridPoint.coord_first]
  exact C.pin _ _ StripGridPoint.first _ (left_mem_Icc.mpr qBand.lo_le)

lemma fits_high (x a) : (high P x).Fits M t b f ![x, a, M.top] := by
  rw [C.top, ← StripGridPoint.coord_last]
  exact C.pin _ _ StripGridPoint.last _ (left_mem_Icc.mpr qBand.lo_le)

variable [HarmCol] (S : Snapshot b f)
include S

/-- The first axial force test vanishes (direct integration by parts). -/
theorem pole [HarmTheory]
    {K} (ht : Decay b K) :
    spaceIntegral (pairing f (zunit (0 : Fin (d + 1)))) = 0 := by
  convert test_const (asymptoticUnitVec 2) S.rb S.div ht S.curl using 1
  congr 1; funext x
  rw [pairing, ceval_pole, C.vertical]

/-- The bulk-plus-edges meridian work at an angle is given by
vertical stack integration. -/
theorem work_eq (j : VJet d) (x a) :
    work M t (pairing f j) (stream b j) x a = tally P x (slope j a) := by
  simp only [work, column, alongZ, tally]
  rw [(C.fits_low x a).edge_eq, (C.fits_high x a).edge_eq, ← add_sub_assoc]
  congr 2
  rw [C.top]
  apply FreeFlightSignal.intervalIntegral_eq_deck
  · have h := pull_ni C.atlas C.base ((pairing_ni S.rf j).sub
      ((stream_regular S.rb j).cdiv uniqueDiffOn_univ).ni)
    have h' := slice_z h x a
    rw [uIcc_of_le C.atlas.top_pos.le, C.top] at h'
    exact h'
  · intro p q hq; exact (C.pin x a p q hq).bulk_eq S j

lemma space_eq (j : VJet d) :
    spaceIntegral (pairing f j) =
      intervalIntegral 0 1 fun x => intervalIntegral 0 (2 * cpi) fun a => tally P x (slope j a) := by
  rw [space_eq_work C.atlas C.base (pairing_ni S.rf j)
    (fun x hx => by rw [pairing, (C.vac hx).1, dotProduct_zero])
    (stream_regular S.rb j) C.sign, C.per]
  exact intervalIntegral_congr fun _ _ => intervalIntegral_congr fun _ _ => C.work_eq S ..

lemma tally_ni (j : VJet d) : NearlyInternal (fun q : 𝓡 × 𝓡 => tally P q.1 (slope j q.2)) := by
  simp_rw [← C.work_eq S]
  exact work_ni C.atlas C.base (pairing_ni S.rf j) (stream_regular S.rb j)

variable [HarmColAlgebra]

theorem orbit_eq (j : VJet d) (θ) :
    spaceIntegral (pairing f (orbit j θ)) = spaceIntegral (pairing f j) := by
  rw [C.space_eq S, C.space_eq S]
  refine intervalIntegral_congr fun x _ => ?_
  have hn : NearlyInternal (fun a => tally P x (slope j a)) :=
    (C.tally_ni S j).after (f := fun a => (x, a)) ((NearlyInternalOn.const _).prod .id)
  rw [← intervalIntegral_shift_period hn ((slope_periodic j).comp (tally P x)) (-fixed θ)]
  refine intervalIntegral_congr fun a _ => ?_
  rw [slope_rotate, sub_eq_add_neg, add_comm]

theorem zonal [HarmTheory] (i : Fin (d + 1)) :
    spaceIntegral (pairing f (zunit i)) = (2 * cpi) • tone P i.val := by
  have hn : NearlyInternal (fun x => tally P x (FreeFlightSignal.grad i.val)) := by
    simp_rw [← slope_zunit i 0]
    exact (C.tally_ni S _).after (f := fun x => (x, 0)) (NearlyInternalOn.id.prod (.const _))
  rw [C.space_eq S, tone, ← intervalIntegral_smul (hn.mono (subset_univ _))]
  simp only [slope_zunit, intervalIntegral_const, sub_zero]

end Circling

end

/-! ## Bounds -/

variable {P : Set 𝓡} {s : 𝓡} {B : ℝ}

section Recovery

private theorem axial_bound [HarmTheory] [HarmColAlgebra] [HarmMomentTheory]
    {j : Col (VJet d)} (hB : 0 ≤ B)
    (hz : ∀ i, ‖VJet.cform (fixed (zunit i)) j‖ ≤ B)
    (hd : ∀ v θ, ‖VJet.cform (fixed (orbit v θ - v)) j‖ ≤ B) :
    ‖j‖ ≤ B := by
  let S : Submodule ℝ (VJet d) :=
    { carrier := {v | ‖VJet.cform (fixed v) j‖ ≤ B}
      zero_mem' := by
        simp [hB]
      add_mem' := by
        intro u v hu hv
        simp only [mem_ofPred, fixed_add, map_add, add_apply]
        exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hu hv)
      smul_mem' := by
        intro r v hv
        simp only [mem_ofPred, fixed_smul, map_smul, smul_apply, norm_smul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (norm_fixed_le _)).trans hv }
  exact VJet.norm_le_of_cform (Meridian.zonal_span (P := S) hz hd)

private theorem axial_jet [HarmTheory] [HarmColAlgebra] [HarmMomentTheory]
    {g : 𝓡 → Col (VJet d)} (hg : RegularAt g s) (hB : 0 ≤ B)
    (hz : ∀ i, JetBound P (fun t => VJet.cform (fixed (zunit i)) (g t)) s B)
    (hd : ∀ v θ, JetBound P (fun t => VJet.cform (fixed (orbit v θ - v)) (g t)) s B) :
    JetBound P g s B := by
  refine ⟨hg, fun vs hvs => axial_bound hB (fun i => ?_) (fun v θ => ?_)⟩
  · rw [← hg.cdr.cds_clm]
    exact (hz i).bound vs hvs
  · rw [← hg.cdr.cds_clm]
    exact (hd v θ).bound vs hvs

end Recovery

/-- Physical realization of a given tone. -/
def Rings (b f : AsymptoticVector3 → AsymptoticVector3) (μ : ℕ → 𝓡) :=
  ∃ M t R, Circling M t b f R ∧ tone R = μ

variable [Params] [HarmFrame] [HarmColAlgebra] [HarmMomentTheory] [HarmCol] [HarmTheory]
  [NearlyInternal.ColKernelTheory]

/-- Slow exterior moments from the quiet signal and an amplitude bound.
`μ k` is the observable of degree `k+1`, needed only for `0 < k ≤ d`. -/
theorem Flow.quiet {I : Set 𝓡} {b f : Fields} (F : Flow I b f)
    (hs : s ∈ I) (hp : ∀ v ∈ P, ‖v‖ ≤ 1)
    (ha : ‖exhale d (b s)‖ ≤ B)
    {μ : ℕ → 𝓡 → 𝓡}
    (h : ∀ᶠ t in 𝓝 s, Rings (b t) (f t) (fun k => μ k t))
    (hq : ∀ k, 0 < k → k ≤ d → JetBound P (μ k) s B) :
    JetBound P (fun t => exhale d (b t)) s B := by
  have hn := F.times.mem_nhds hs
  have hr := (F.emission d).regAt hn
  have hb := (norm_nonneg _).trans ha
  have h0 : JetBound P (fun _ => (0 : 𝓡)) s B := (JetBound.const _).mono (by rwa [norm_zero])
  refine JetBound.of_deriv hr (axial_jet (hr.cd 1) hb (fun i => ?_) (fun v θ => ?_))
    (hr.eventually.mono fun _ h => hasDerivAt_dirDerivWithin h.diff)
    ha (fun _ hv => mul_le_of_le_one_left hb (hp _ hv))
  · by_cases hi : i = 0
    · subst i
      apply h0.congr
      filter_upwards [hn, h] with t ht ⟨M, p, R, C, _⟩
      rw [F.test ht]
      obtain ⟨_, h⟩ := F.far ht
      exact C.pole (F.snap t ht) h
    · have hi : 0 < i.val := Nat.pos_of_ne_zero fun h => hi (Fin.ext h)
      have h1 := (JetBound.const (2 * cpi)).smul (hq _ hi (by omega))
      rw [norm_mul, norm_cpi, norm_ofNat_col, one_mul, one_mul] at h1
      apply h1.congr
      filter_upwards [hn, h] with t ht ⟨M, p, R, C, e⟩
      rw [F.test ht]
      exact (C.zonal (F.snap _ ht) i).trans (congrArg ((2 * cpi) • ·) (congrFun e i.val))
  · apply h0.congr
    filter_upwards [hn, h] with t ht ⟨M, p, R, C, _⟩
    rw [fixed_sub, map_sub, sub_apply, F.test ht, F.test ht]
    exact sub_eq_zero.mpr (C.orbit_eq (F.snap _ ht) v θ)

end HarmonicTransfer.Readout

end

end OAI.MathematicalPhysics.NavierStokes
