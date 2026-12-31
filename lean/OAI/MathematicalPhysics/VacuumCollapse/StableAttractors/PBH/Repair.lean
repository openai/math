module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.TraceAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelConcert
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondPBHDuetApprox
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondTailRestrict
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenue
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcInterpolate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BasicReal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BranchAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugInputAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.ShortAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugSpectral
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.StateAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Finite
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondLobbyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondPackedAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Displacement
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationCommit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondStationNearAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailArena
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailSmoothAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.SecondTailStrip
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Pull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondUniform
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCKEval
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.Punct

/-!
# Repairing probe cubes ([V] J2)

Given an approximate probe cube solving on a deck (wedge) with small forcing, we
produce a true station cube (in particular, solving on the full domain and without
forcing). The first half works out this construction with branches.
In the second half, we show that this replacement preserves waveforms, via low bounds on the
entire wedge and all-order bounds on compact subsets of its interior.

* `ForcedCube` is the hypothesis, from `Duet.Approx`. The constant cube is also a
  special case; we use it with a tiny perturbation in profile for the marker argument.
* Up to agreement, the forced plays live on a controlled branch restricted to the deck.
  Indeed we find the corresponding parameter cubes, including seam coordinates,
  and check all the smallness and regularity conditions for branch uniqueness.
* Thus we can simply change parameters and take the full branch solutions,
  yielding the desired true stations.
* Crucially we have quantitative control on the change (see `Paired`) **even
  after taking mixed differences**. This uses joint regularity of the branch
  and secant estimates.
* `ForcedCube.repair` constructs the cube. `Repaired.concert` gives the data needed
  to continue dark spaces along it. `Repaired.transfer` gives the estimates needed
  to import the waveform calculation from `Duet`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH.Repair

set_option autoImplicit false

open scoped Source.Config

open Set Filter Topology
open Source (Config)
open ER Aug Beat Tail Station Wedge
open Duet (pullCube)
open scoped Accelerate FastAdditive

variable {c : Config} {s : Station c} {D : Drum} {B : Set (X 3)}
  {K J : Scale}

local notation "δ" => Duet.step J

/-! ## Paired cubes

The carrier is `K`; `J` is larger than any of its powers. Cube differences are
normalized by the step `δ = 1/J`. Pairing: cubes are moderate through differences
at scale `K`, based at 0, and the change stays moderate even with an extra
factor `√J`.
-/

theorem bigger (h : IsStep K δ) : J.Bd 0 K.val := by
  apply Scale.bigger_iff.mpr
  rintro ⟨a, ha⟩
  exact (ha.inv J.val_mag.lo.ne_zero).not_negl h.negl

def gain (J : Scale) : ℋ ℝ := J.val ^ (0.5 : ℝ)

theorem gain_mag : J.Mag 0.5 (gain J) := J.pow_mag _

theorem gain_inv_negl (h : IsStep K δ) : K.Negl (gain J)⁻¹ :=
  Scale.Negl.of_boost (bigger h) gain_mag.inv.bd (by norm_num)

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable (K J) in
/-- A moderate cube with center zero. -/
structure Kick (x : ℋ (Cube E)) : Prop where
  modt : CubeModt K δ x
  center : Ev (x.center = 0)

variable {x y : ℋ (Cube E)} {x' y' : ℋ (Cube F)}

theorem Kick.cv (hx : Kick K J x) (hs : IsStep K δ) (i j : Slot) :
    Cv (x i j) 0 :=
  hx.modt.cv hs (cv_const.congr_ev (hx.center.mono fun e => e.symm)) i j

theorem Kick.zero : Kick K J (fun _ _ => (0 : E)) :=
  ⟨.zero, Ev.all rfl⟩

theorem Kick.prod (hx : Kick K J x) (hx' : Kick K J x') :
    Kick K J (fun i j => (x i j, x' i j)) :=
  ⟨hx.modt.prod hx'.modt, by evt [hx.center, hx'.center] with e f; exact Prod.ext e f⟩

theorem Kick.clm (hx : Kick K J x) (L : E →L[ℝ] F) :
    Kick K J (fun i j => L (x i j)) :=
  ⟨hx.modt.clm L, hx.center.mono fun e => (congrArg L e).trans (map_zero L)⟩

variable (K J) in
structure Paired (x y : ℋ (Cube E)) : Prop where
  left : Kick K J x
  right : Kick K J y
  change : CubeModt K δ (fun i j => gain J • (y i j - x i j))

namespace Paired

theorem prod (h : Paired K J x y) (h' : Paired K J x' y') :
    Paired K J (fun i j => (x i j, x' i j)) (fun i j => (y i j, y' i j)) :=
  ⟨h.left.prod h'.left, h.right.prod h'.right, h.change.prod h'.change⟩

/-- Postcompose and compare at finite points. The scaled change stays moderate
at carrier (secant lemma), giving even an order -1/2 bound at the larger scale. -/
theorem after (h : Paired K J x y) (hs : IsStep K δ)
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {z : ℋ U} {w : U} (hc : Cv z w)
    {f : E × U → F} (hf : CAt 2 f (0, w))
    {u v : ℋ (Cube F)} (he : Ev (∀ i j, u i j = f (x i j, z) ∧ v i j = f (y i j, z)))
    (i j : Slot) :
    J.Bd (-0.5) (Cube.diff δ v i j - Cube.diff δ u i j) := by
  have hp : K.PolyAt 2 (fun b => f (b, z)) y.center := by
    have hy := h.right.cv hs none none
    exact ((Scale.PolyAt.id (.of_cv hy)).prodMk (.const (.of_cv hc))).thenPost
      (.of_cv hf (hy.prodMk_nhds hc)) (by decide)
  have hg := h.right.modt.post_secant h.left.modt hs
    (by evt [h.right.center, h.left.center] with ey ex; exact ey.trans ex.symm) h.change hp
  have hb := (hg i j).boost (bigger hs)
  apply ((gain_mag.inv.bd.smul hb).mono (le_of_eq (add_zero _))).congr
  evt [(gain_mag (J := J)).lo.ne_zero, he] with hn he
  have eu : u = _ := funext fun i => funext fun j => (he i j).1
  have ev : v = _ := funext fun i => funext fun j => (he i j).2
  rw [Cube.diff_smul, inv_smul_smul₀ hn, Cube.diff_sub, eu, ev]

theorem refl (hx : Kick K J x) : Paired K J x x :=
  ⟨hx, hx, by simp only [sub_self, smul_zero]; exact .zero⟩

theorem shrink (hs : IsStep K δ) (hx : Kick K J x) :
    Paired K J (fun i j => (gain J)⁻¹ • x i j) (fun _ _ => 0) := by
  refine ⟨⟨hx.modt.mul_const (gain_inv_negl hs).modt, ?_⟩, .zero,
    (CubeModt.zero.sub hx.modt).congr ?_⟩
  · exact hx.center.mono fun e => (congrArg (_ • ·) e).trans (smul_zero _)
  evt [(gain_mag (J := J)).lo.ne_zero] with hn
  funext i j
  rw [smul_sub, smul_zero, smul_inv_smul₀ hn]

theorem bump (hs : IsStep K δ) (hx : Kick K J x) (hy : Kick K J y) :
    Paired K J x (fun i j => x i j + (gain J)⁻¹ • y i j) := by
  refine ⟨hx, ⟨hx.modt.add (hy.modt.mul_const (gain_inv_negl hs).modt), ?_⟩, hy.modt.congr ?_⟩
  · evt [hx.center, hy.center] with e f
    change x.center + _ • y.center = _
    rw [e, f, smul_zero, add_zero]
  evt [(gain_mag (J := J)).lo.ne_zero] with hn
  funext i j
  rw [add_sub_cancel_left, smul_inv_smul₀ hn]

end Paired

end

/-! ## Packaging differences in global CK spaces

Several inputs are field cubes for which we know that the noncentral differences
are globally moderate in a given CK norm. We will lift the change from center
to that normed space. The point is that we need both corner estimates (negligible)
and difference estimates (moderate) and also want to feed the cubes into Banach
space maps.
-/

private theorem corner_mem {E : Type} [AddCommGroup E] [Module ℝ E]
    {d : ℝ} (hd : d ≠ 0) (P : Submodule ℝ E) (x : Cube E)
    (h : ∀ i j, Cube.diff d x i j ∈ P) (i j : Slot) : x i j ∈ P := by
  have one {y : Slot → E} (hy : ∀ i, Cube.diff1 d y i ∈ P) : ∀ i, y i ∈ P
    | none => hy none
    | some i => by
      have hdif : d • (d⁻¹ • (y (some i) - y none)) ∈ P := P.smul_mem d (hy (some i))
      rw [smul_inv_smul₀ hd] at hdif
      exact (P.sub_mem_iff_left (hy none)).mp hdif
  exact one (fun k => one (fun i => h i k) i) j

theorem corners {P : ℋ (Cube Prop)} (h : ∀ i j : Slot, Ev (P i j)) :
    Ev (∀ i j, P i j) :=
  eventually_all.mpr fun i => eventually_all.mpr (h i)

section
variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {x : ℋ (Cube (E → F))}

variable (S : Submodule ℝ (CKSpace k (univ : Set E) F))

/-- Lift a field kick into a submodule of global CK space.

For membership, it suffices to check it on the corners assuming they have CK lifts.
For moderateness we really use differences. -/
private theorem lift_ck (hs : IsStep K δ) (hx : Ev (x.center = 0))
    (h : ∀ i j, CMod K k (Cube.diff δ x i j))
    (hm : Ev (∀ i j (v : CKSpace k univ F), v.val = x i j → v ∈ S)) :
    ∃ y : ℋ (Cube S), Kick K J y ∧ Ev (∀ i j, (y i j).val.val = x i j) := by
  choose r hr hb using h
  let val : CKSpace k univ F →ₗ[ℝ] (E → F) := ⟨⟨CKSpace.val, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have inj : Function.Injective val :=
    fun _ _ h => CKSpace.ext fun _ _ => congrFun h _
  have hex : Ev (∃ y : Cube S,
      (∀ i j, (y i j).val.val = x i j) ∧ ∀ i j, ‖Cube.diff δ y i j‖ ≤ r i j) := by
    evt [hs.positive, corners hb, hm] with hd hb hm
    -- First lift differences.
    choose z hz he using fun i j => (hb i j).ckBd univ
    simp only [interior_univ, closure_univ] at he
    have hv i j : val (z i j) = _ := funext fun a => (he i j (mem_univ a)).symm
    -- Thus corners lift too.
    choose u hu using corner_mem hd.ne' (LinearMap.range val) x (fun i j => ⟨_, hv i j⟩)
    let y : Cube S := fun i j => ⟨_, hm i j _ (hu i j)⟩
    refine ⟨y, hu, fun i j => ?_⟩
    -- Differences coincide by linearity and injectivity.
    have ey : (fun i j => val (S.subtype (y i j))) = x := funext fun i => funext (hu i)
    have ed : S.subtype (Cube.diff δ y i j) = z i j := by
      apply inj
      rw [Cube.map_diff, Cube.map_diff, ey, hv]
    exact (congrArg norm ed).trans_le (hz i j)
  obtain ⟨y, hy⟩ := Ev.exists_iff.mp hex
  obtain ⟨hval, hbd⟩ := Ev.and_iff.mp hy
  refine ⟨y, ⟨fun i j => (hr i j).mono_norm (hbd.mono fun e => e i j), ?_⟩, hval⟩
  evt [hx, hval]
  exact Subtype.ext (inj ((hval ..).trans (hx.trans (map_zero val).symm)))

private theorem lift_change (hs : IsStep K δ) {a : ℋ (E → F)} (ha : Ev (x.center = a))
    (h : ∀ i j, (i ≠ none ∨ j ≠ none) → CMod K k (Cube.diff δ x i j))
    (hm : Ev (∀ i j (v : CKSpace k univ F), v.val = x i j - a → v ∈ S)) :
    ∃ y : ℋ (Cube S), Kick K J y ∧ Ev (∀ i j, (y i j).val.val = x i j - a) := by
  have change (i j) : CMod K k (Cube.diff δ (fun i j => x i j - a) i j) := by
    by_cases h0 : i = none ∧ j = none
    · obtain ⟨rfl, rfl⟩ := h0
      refine ⟨0, .zero, ha.mono ?_⟩
      intro _ e
      change CBd _ (x.center - a) _
      rw [e, sub_self]
      exact CBd.zero
    · simp only [Cube.diff_sub, Cube.diff_const, ite_eq_right h0, sub_zero]
      exact h i j (not_and_or.mp h0)
  exact lift_ck S hs (ha.mono fun e => sub_eq_zero.mpr e) change hm

private theorem lift_bare (hs : IsStep K δ) {a : ℋ (E → F)} (ha : Ev (x.center = a))
    (h : ∀ i j, (i ≠ none ∨ j ≠ none) → CMod K k (Cube.diff δ x i j)) :
    ∃ y : ℋ (Cube (CKSpace k univ F)), Kick K J y ∧
      Ev (∀ i j, (y i j).val = x i j - a) := by
  obtain ⟨y, hy, he⟩ := lift_change ⊤ hs ha h (Ev.all (by simp))
  exact ⟨_, hy.clm (Submodule.subtypeL ⊤), he⟩

private theorem corner_change [Finite ι] (hs : IsStep K δ) {a : ℋ (E → F)}
    (ha : Ev (x.center = a)) (h : ∀ i j, (i ≠ none ∨ j ≠ none) → CMod K k (Cube.diff δ x i j))
    (i j : Slot) {r : ℝ} (hr : 0 < r) :
    Ev (CBd k (x i j - a) r) := by
  obtain ⟨y, hy, he⟩ := lift_bare hs ha h
  have hv := hy.cv hs i j
  have hn : Ev (‖y i j‖ < r) :=
    hv.norm.eventually (gt_mem_nhds (by rwa [norm_zero]))
  evt [he, hn]
  rw [← he]
  exact (ckBd_univ_iff.mp (y i j).ckBd).mono hn.le

end

/-! ## The inputs

Take the change of profile and the forcing in the known plays as parameter cubes.
In the new parameters we drop the forcing and optionally add a very small
marker term to the profile.
-/

variable {p : ℋ (Cube (Play c))}

namespace ForcedCube

variable (hp : ForcedCube s D B K J p)
include hp

private theorem profile_center :
    Ev ((Cube.center fun i j => (p i j).profile) = s.profile) :=
  hp.center.mono fun e => congrArg Play.profile e

private theorem lift_profile :
    ∃ y : ℋ (Cube (Psy c B)), Kick K J y ∧
      Ev (∀ i j, (y i j).funOf = (p i j).profile - s.profile) := by
  refine lift_change (psy c B) hp.isStep hp.profile_center
    (fun i j w => hp.msg i j w (profileReg c)) ?_
  evt [hp.profile, hp.profile_center] with h hc
  intro i j v he
  apply Submodule.subset_span
  change Source.Valid _ ∧ tsupport _ ⊆ B
  rw [he, ← hc]
  have hs := h none none
  exact ⟨(h i j).1.sub hs.1, (tsupport_sub ..).trans (union_subset (h i j).2 hs.2)⟩

private theorem lift_force :
    ∃ y : ℋ (Cube (PerForce c s.L)), Kick K J y ∧
      Ev (∀ i j, (y i j).val.val = gain J • (p i j).force) := by
  have hmod (i j) : CMod K (forceReg c)
      (Cube.diff δ (fun i j => gain J • (p i j).force) i j) := by
    obtain ⟨b, hb, h⟩ := hp.force i j
    refine ⟨‖gain J‖ * b, ?_, ?_⟩
    · exact (Scale.Negl.of_boost (bigger hp.isStep)
        (gain_mag.bd.norm.mul hb) (by norm_num)).modt
    evt [h]
    rw [Cube.diff_smul]
    exact h.const_smul (gain J)
  refine lift_ck (perForce c s.L) hp.isStep ?_ hmod ?_
  · evt [hp.center] with hc
    have : (p none none).force = 0 := congrArg Play.force hc
    exact (congrArg (gain J • ·) this).trans (smul_zero _)
  evt [hp.fixed, hp.solves] with hf hs
  intro i j v he
  have h := (hs i j).periodic.force
  rw [(hf i j).1] at h
  apply Submodule.subset_span
  change Cyl.Periodic _ _
  rw [he]
  exact fun x => congrArg (gain J • ·) (h x)

end ForcedCube

def pulse (J : Scale) (i : Slot) : ℋ ℝ :=
  if i.isSome then Duet.step J else 0

/-- Coefficient of the marker in a new profile: an extra-small step on one axis. -/
def markCoeff (J : Scale) (i : Slot) : ℋ ℝ :=
  (gain J)⁻¹ * pulse J i

theorem markCoeff_ne (hs : IsStep K δ) :
    Ev (markCoeff J (some false) ≠ 0) := by
  evt [hs.positive, (gain_mag (J := J)).lo.ne_zero] with hd hn
  exact mul_ne_zero (inv_ne_zero hn) hd.ne'

private theorem cv_markCoeff (hs : IsStep K δ) (i : Slot) : Cv (markCoeff J i) 0 := by
  have hm : K.Modt (pulse J i) := by
    cases i
    · exact .zero
    · exact hs.negl.modt
  exact ((gain_inv_negl hs).mul_modt hm).cv

private theorem pulse_modt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hs : IsStep K δ) (a : E) :
    Kick K J (fun i _ => pulse J i • a) := by
  refine ⟨fun i j => ?_, Ev.all (zero_smul ℝ _)⟩
  have hm := (K.const_bd (if i.isSome ∧ j = none then a else 0)).modt
  apply hm.congr
  evt [hs.positive] with hd
  cases i <;> cases j <;> simp [Cube.diff, Cube.diff1, pulse, -inv_inv, inv_smul_smul₀ hd.ne']

/-- Old and new changes of input feed are paired: no rate change, paired profiles,
forcing dropped from small to zero. This does not count the finite-dimensional
knob correction of the branch itself. -/
private theorem ForcedCube.doses (hp : ForcedCube s D B K J p) (φ : Psy c B) :
    ∃ d₀ d₁ : ℋ (Cube (Dose c B s.L)), Paired K J d₀ d₁ ∧
      Ev (∀ i j,
        s.orbit.feed + (d₀ i j).send false = (p i j).feed ∧
        s.orbit.feed + (d₁ i j).send false =
          (s.v, (p i j).profile + markCoeff J i • φ.funOf, 0)) := by
  obtain ⟨x, hx, xe⟩ := hp.lift_profile
  obtain ⟨y, hy, ye⟩ := hp.lift_force
  have hpulse := Paired.bump hp.isStep hx (pulse_modt hp.isStep φ)
  refine ⟨_, _, (Paired.refl .zero).prod
    (hpulse.prod (Paired.shrink hp.isStep hy)), ?_⟩
  evt [xe, ye, hp.fixed, (gain_mag (J := J)).lo.ne_zero] with xe ye hf hn
  intro i j
  refine ⟨Prod.ext ?_ (Prod.ext ?_ ?_), Prod.ext ?_ (Prod.ext ?_ ?_)⟩
  · exact (add_zero _).trans (hf i j).2.1.symm
  · change s.profile + (x i j).funOf = _
    rw [xe, add_sub_cancel]
  · change 0 + (gain J)⁻¹ • (y i j).val.val = _
    rw [zero_add, ye, inv_smul_smul₀ hn]
  · exact add_zero _
  · change s.profile + ((x i j).funOf + (gain J)⁻¹ • pulse J i • φ.funOf) = _
    rw [← add_assoc, xe, add_sub_cancel, smul_smul]
    rfl
  exact add_zero _

/-! ## Closeness and seam data -/

/-- Arbitrarily close in branch distance. -/
private theorem ForcedCube.nearby (hp : ForcedCube s D B K J p) (hb : (s.deckPlay D).Host)
    (i j : Slot) {r : ℝ} (hr : 0 < r) :
    Ev ((s.deckPlay D).delta (p i j) < r) := by
  have hc : Ev ((Cube.center fun i j => (p i j).G) = (s.deckPlay D).G) :=
    hp.center.mono fun e => congrArg Play.G e
  have h := corner_change hp.isStep hc hp.metric i j (half_pos hr)
  evt [h, hp.fixed, hp.solves] with h hf hs'
  have hs := hs' i j
  have he := (hf i j).1
  apply lt_of_le_of_lt _ (half_lt_self hr)
  apply (hb.solves.delta_le_iff hb.stage hs he (half_pos hr).le).mpr
  constructor
  · intro w hw x hx
    have hw' : (w.length : ℕ∞) ≤ mid c := Nat.cast_le.mpr (hw.trans watch_le_mid)
    have h1 := hb.solves.G_reg.lower hw' x hx
    have h2 := hs.G_reg.lower hw' x (by rwa [he])
    rw [dist_comm, dist_eq_norm, ← pds_sub w h2 h1]
    exact h.bound w (hw.trans (by unfold watch; omega)) x
  · have ez : (p i j).slots = (s.deckPlay D).slots := (hf i j).2.2
    rw [ez]
    intro w _ t
    exact (dist_self _).le.trans (half_pos hr).le

/-!
The readout coordinates are continuous linear observations of the initial state.
Since slots in the forced plays don't change, the **change** of that state is
represented by the snapshot of the change of tail (and zero slot data).
This is a continuous linear operation on global CK space. Hence we can push
the moderate cube of tail changes forward.
-/

section
variable {A : Stage} {k : ℕ}

private theorem force_diff (hk : 5 ≤ k) (x : Force k) :
    Differentiable ℝ x.val :=
  x.cBd.reg.differentiable (by exact_mod_cast (by omega : k ≠ 0))

private theorem add_snap (hk : 5 ≤ k)
    (z : ℝ → Desk c ℝ) {f : Tensor ℝ}
    (hf : ∀ y ∈ A.D, DifferentiableAt ℝ f y) (x : Force k) :
    Snap.Agree (A.slice 0)
      ((Snap.fromPair z f 0).ofReal + (Snap.fromPair 0 x.val 0).ofReal)
      ((Snap.fromPair z (f + x.val) 0).ofReal) := by
  constructor
  · exact add_zero _
  intro u hu
  apply Prod.ext
  · exact funext fun i => (Complex.ofReal_add ..).symm
  · change _ + _ = Complex.ofReal ∘ pd 0 (f + x.val) _
    have he : pd 0 (f + x.val) (X.cons 0 u) = _ :=
      pd_add _ (hf _ hu) (force_diff hk x _)
    rw [he]
    exact funext fun i => (Complex.ofReal_add ..).symm

private theorem clm_of_graph {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (R : E → F → Prop) (M : ℝ)
    (he : ∀ x, ∃ u, R x u ∧ ‖u‖ ≤ M * ‖x‖)
    (ha : ∀ x y u v w, R x u → R y v → R (x + y) w → w = u + v) :
    ∃ L : E →L[ℝ] F, ∀ x, R x (L x) := by
  choose f hf hb using he
  let A := AddMonoidHom.mk' f fun _ _ => ha _ _ _ _ _ (hf _) (hf _) (hf _)
  exact ⟨A.toRealLinearMap (AddMonoidHomClass.continuous_of_bound A _ hb), hf⟩

/-- Continuous linear passage from a global CK tail to seam state.
Use the snap estimate and bounded projection. -/
private theorem snapshot (ha : A.Valid) (c : Config) (hk : 5 ≤ k) :
    ∃ L : Force k →L[ℝ] RealSpace c k, ∀ x,
      A.Holds k 0 (Snap.fromPair 0 x.val 0).ofReal (L x).raw := by
  obtain ⟨C, _, hc⟩ := snap_estimate c k hk
  obtain ⟨M, hm⟩ := ha.project_op c k
  refine clm_of_graph
    (fun (x : Force k) (v : RealSpace c k) =>
      A.Holds k 0 (Snap.fromPair 0 x.val 0).ofReal v.raw) (M * C) ?_ ?_
  · intro x
    obtain ⟨w, hw, he⟩ := hc 0 x.val 0 ‖x‖ x.cBd
      ((norm_zero).le.trans (norm_nonneg _))
    have h := (ha.holds_project hk hw.has).congr
      (he.symm.mono (fun _ hx => ha.small hx))
    refine ⟨(A.project 0 w).realBundle k, ?_⟩
    change A.Holds _ _ _ _ ∧ (level c).norm _ (RealSpace.raw _) ≤ _
    rw [State.raw_realBundle h.has (h.real ha hk), mul_assoc]
    exact ⟨h, ((hm 0).bd hw).norm_le⟩
  · intro x y _ _ _ hu hv hw
    apply RealSpace.ext
    exact hw.unique ha hk ((hu.add ha hk hv).congr
      (add_snap hk 0 (fun z _ => force_diff hk x z) y))

end

variable [c.Ready]
variable {n : ℕ}

private theorem corner_data {b u : Play c} (g : Grid c n)
    (hb : b.Host) (hu : u.Solves) (he : u.toStage = b.toStage) (hz : u.slots = b.slots)
    (x : Force (work c)) (hx : x.val = u.tail - b.tail) (v : RealSpace c (work c))
    (hv : b.Holds (work c) 0 (Snap.fromPair 0 x.val 0).ofReal v.raw) :
    u.Candidate ∧ g.read (u.state 0 - b.state 0) 0 = g.observe (v, 0) := by
  have hd : b.HasData (work c) 0 :=
    (hb.data_high 0).lower (by budget c [])
  have hadd := add_snap five_work b.slots
    (fun _ hy => (hb.tail_reg _ ⟨hy, trivial⟩).diff (by budget c [])) x
  have h := ((hd.holds hb.stage five_work).add hb.stage five_work hv).congr hadd
  have hu' : u.Valid := he.symm ▸ hb.stage
  have h' : u.Holds (work c) 0 (u.snap 0).ofReal (b.state 0 + v.raw) := by
    rw [hx, add_sub_cancel, ← hz] at h
    rw [he]
    exact h
  refine ⟨⟨hu, (h'.lower (by budget c [])).hasC⟩, ?_⟩
  have hstate : u.state 0 - b.state 0 = v.raw :=
    sub_eq_of_eq_add' (h'.encode_eq hu' five_work)
  rw [hstate, Grid.read, v.bundle]

/-- The kick in readout coordinates. -/
private theorem ForcedCube.seam (hp : ForcedCube s D B K J p)
    (hb : (s.deckPlay D).Host) (g : Grid c n) :
    ∃ y : ℋ (Cube (X n)), Kick K J y ∧
      Ev (∀ i j, (p i j).Candidate ∧
        g.read ((p i j).state 0 - (s.deckPlay D).state 0) 0 = y i j) := by
  have hc : Ev ((Cube.center fun i j => (p i j).tail) = (s.deckPlay D).tail) :=
    hp.center.mono fun e => congrArg Play.tail e
  obtain ⟨x, hx, xe⟩ := lift_bare (k := work c) hp.isStep hc fun i j hij => by
    obtain ⟨r, hr, h⟩ := hp.tail i j hij
    exact ⟨r, hr, h.mono fun hb => hb.lower (by budget c [])⟩
  obtain ⟨L, hL⟩ := snapshot hb.stage c five_work
  refine ⟨_, ((hx.clm L).prod .zero).clm g.observe, ?_⟩
  evt [xe, hp.solves, hp.fixed] with xe hs hf
  intro i j
  exact corner_data g hb (hs i j) (hf i j).1 (hf i j).2.2 (x i j) (xe i j) (L (x i j)) (hL _)

/-! ## Repair

A preparation puts common support and grid hypotheses on our domain.
Under these hypotheses we will repair a forced cube, producing a true station
cube near it. We specify our goal for the remainder of this file in `Repaired`.
-/

variable {R : ℝ}

/-- Common deck preparation. -/
structure Prep (s : Station c) (D : Drum) (R : ℝ) (B : Set (X 3))
    (g : Grid c n) : Prop where
  deck : s.Deck D
  enhanced : s.Enhanced
  lobby : s.Lobby R
  compact : IsCompact B
  packed : ∀ x ∈ B, Veil.Packed D x
  common : s.CommonGrid g
  support : ∀ z, tsupport (g.knob z) ⊆ B

/-- Single repaired corner: a converging station sequence with the deck
and several other properties preserved, plus uniform high estimates. -/
structure Corner (s : Station c) (D : Drum) (R : ℝ) (t : ℋ (Station c)) : Prop where
  cvg : Cvg t s
  good : Ev (t.Deck D ∧ t.Enhanced ∧ t.Controlled ∧ t.Lobby R ∧ t.v = s.v)
  clear : Clear ordinary s.v D (t.deckPlay D)

/-- Reading the full branch solution gives the forced play's values on the deck. -/
def Matches (D : Drum) (a a' : Play c) : Prop :=
  a.slots = a'.slots ∧ EqOn a.pull a'.pull D.wedge

variable {g : Grid c n}

variable (s D K J p R) in
/-- Successful repair. The new cube consists of stations with properties
preserved per corner. Both old and new cubes are read via full-play branch
coordinates, paired. -/
structure Repaired (q : ℋ (Cube (Station c))) : Prop where
  center : Ev (q.center = s)
  corner (i j : Slot) : Corner s D R (q i j)
  coordinates :
    ∃ (n : ℕ) (g : Grid c n) (B : Set (X 3)) (_ : Box B)
      (_ : g.Works s.orbit) (b : Branch s.orbit g false B)
      (a d : ℋ (Cube (Param s.orbit n B))),
      Paired K J a d ∧
      Ev (∀ i j, Matches D (p i j) (b.play (a i j))) ∧
      Ev (∀ i j, (q i j).orbit = b.play (d i j))

omit [c.Ready] in
theorem Prep.box (h : Prep s D R B g) : Box B :=
  Box.of_axis h.compact (fun _ hx => (h.packed _ hx).1)

omit [c.Ready] in
private theorem Matches.of_twin {a a' : Play c} (he : a.D = D.wedge) (h : a.Twin a') :
    Matches D a a' := by
  have hp : a.phi = a'.phi := by unfold Play.phi Play.pose; rw [h.slots]
  refine ⟨h.slots, fun x hx => ?_⟩
  have hg := (Play.Twin.iff.mp h).2.2.2
  rw [he] at hg
  rw [Pull.pull_bi, Pull.pull_bi, hp, hg hx]

namespace ForcedCube

variable (hp : ForcedCube s D B K J p) (h : Prep s D R B g) (φ : Psy c B)
    (b : Branch s.orbit g false B)
include hp h

/-- The new full-play parameter cube. Compare via a common restricted branch
where the known plays are identified as solutions at paired parameters. -/
private theorem parameters :
    ∃ a d : ℋ (Cube (Param s.orbit n B)), Paired K J a d ∧
      Ev (∀ i j, Matches D (p i j) (b.play (a i j))) ∧
      Ev (∀ i j, s.orbit.feed + (d i j).1.send false =
        (s.v, (p i j).profile + markCoeff J i • φ.funOf, 0)) := by
  obtain ⟨x, y, hxy, he⟩ := hp.doses φ
  obtain ⟨z, hz, hseam⟩ := hp.seam h.deck.host g
  let a : ℋ (Cube (Param s.orbit n B)) := fun i j => (x i j, z i j)
  let d : ℋ (Cube (Param s.orbit n B)) := fun i j => (y i j, z i j)
  have had : Paired K J a d := hxy.prod (.refl hz)
  refine ⟨a, d, had, ?_, he.mono fun e i j => (e i j).2⟩
  -- Match the old forced cube by branch uniqueness on the restricted domain.
  obtain ⟨b', _, he'⟩ := h.deck.restrict_branch h.common h.box b
  have hb := h.deck.host
  have hg := h.common.deck h.deck
  obtain ⟨r, hr, hu⟩ := b'.uniq hb hg (by simp) h.box
  refine corners fun i j => ?_
  have cv := had.left.cv hp.isStep i j
  evt [cv.eventually hu, he, hp.fixed, hseam, hp.nearby hb i j hr] with u e hf hs hn
  have trial : g.Trial (s.deckPlay D) ((a i j).1.send false) (a i j).2 0 (p i j) := by
    refine ⟨(hf i j).1, ?_, (hs i j).1, (hs i j).2⟩
    have : g.control 0 = 0 := by rw [Grid.control, map_zero]; rfl
    rw [this, add_zero]
    exact (e i j).1.symm
  have heq : (p i j).D = D.wedge := by rw [trial.stage]; rfl
  have hm := Matches.of_twin heq (u _ _ trial (by rwa [norm_zero]) hn).2
  erw [he'] at hm
  exact hm

/-! ### Uniform deck upgrade for the new stations -/

omit [c.Ready] in
/-- Every profile we use stays bounded through any fixed number of derivatives. -/
private theorem uniform_profile (i j : Slot) {f : ℋ Source.Profile} {z : ℋ (X n)}
    (hz : Cv z 0) (he : Ev (f = (p i j).profile + markCoeff J i • φ.funOf + g.knob z)) :
    Ev (tsupport f ⊆ B) ∧ (∀ x : ℋ (X 3), ordinary.Sym ⊤ f x 1 1) := by
  constructor
  · evt [he, hp.profile] with he hs
    rw [he]
    exact (tsupport_add ..).trans (union_subset
      ((tsupport_add ..).trans (union_subset (hs i j).2
        ((tsupport_smul_subset_right (fun _ => markCoeff J i) _).trans φ.support))) (h.support z))
  intro x
  have hd : ordinary.Sym ⊤ ((p i j).profile - s.profile) x 1 1 :=
    .of_fin fun k _ => .of_cb
      (corner_change hp.isStep hp.profile_center (fun u v w => hp.msg u v w k) i j zero_lt_one) x
  have hm : ordinary.Sym ⊤ (markCoeff J i • φ.funOf) x 1 1 := by
    simpa only [mul_one] using! (Gauge.Sym.const (cv_markCoeff hp.isStep i).dom).smul
      (φ.valid.profile_sym _ x)
  have hk : ordinary.Sym ⊤ (g.knob z) x 1 1 := by
    refine .of_fin fun k _ => ?_
    obtain ⟨M, hk⟩ := h.common.works.knob_profile_bd k
    exact (Gauge.Sym.of_cb (.all (hk z)) x).mono (Cv.dom (cv_const.mul hz.norm))
  refine (((hd.add (h.deck.good.profile.profile_sym _ x)).add hm).add hk).congr ?_
  evt [he]
  exact .of_forall fun y => by simp [he]

/-- Commit the branch at the new parameters, one corner at a time.
The feed condition here is _before_ the knob correction. -/
private theorem corner (i j : Slot)
    (d : ℋ (Param s.orbit n B)) (hc : Cv d 0)
    (hf : Ev (s.orbit.feed + d.1.send false =
      (s.v, (p i j).profile + markCoeff J i • φ.funOf, 0)))
    (hd : i = none → j = none → Ev (d = 0)) :
    ∃ u : ℋ (Station c), Corner s D R u ∧ Ev (u.orbit = b.play d) ∧
      (i = none → j = none → Ev (u = s)) ∧
      Ev (∃ z, u.profile = (p i j).profile + markCoeff J i • φ.funOf + g.knob z) := by
  have hs := h.deck.good.host
  have hn := b.near hs h.common.works (by simp) h.box hc
  have feed : Ev ((b.play d).feed =
      (s.v, (p i j).profile + markCoeff J i • φ.funOf + g.knob (b.knob d), 0)) := by
    evt [hc.eventually b.trial, hf] with ht hf
    rw [ht.feed, hf]
    exact Prod.ext (add_zero _) (Prod.ext rfl (add_zero _))
  have hz : Ev ((b.play d).force = 0) := feed.mono fun e => congrArg Feed.force e
  -- Choose a new station, with exact center.
  obtain ⟨u, hcvg, hu, he, enhanced, hu0⟩ :
      ∃ u : ℋ (Station c), Cvg u s ∧ Ev u.Good ∧ Ev (u.orbit = b.play d) ∧ Ev u.Enhanced ∧
      (i = none → j = none → Ev (u = s)) := by
    by_cases hij : i = none ∧ j = none
    · refine ⟨s, (cvg_iff h.deck.good (.all h.deck.good)).mpr ?_, .all h.deck.good, ?_,
        .all h.enhanced, fun _ _ => .all rfl⟩
      · intro ε he
        evt []
        constructor <;> simp [he.le]
      · evt [hd hij.1 hij.2] with e
        rw [e, b.origin.2]
    obtain ⟨u, hcvg, hu⟩ := h.deck.good.commit_near _ hn hz
    exact ⟨u, hcvg, hu.mono fun h => h.1, hu.mono fun h => h.2.1,
      hu.mono fun hu => hu.2.2 h.enhanced, fun i j => (hij ⟨i, j⟩).elim⟩
  have hv : Ev (u.v = s.v) := by
    evt [he, feed]
    exact congrArg Feed.rates ((congrArg Play.feed he).trans feed)
  have hep : Ev (u.profile = (p i j).profile + markCoeff J i • φ.funOf + g.knob (b.knob d)) := by
    evt [he, feed]
    exact congrArg Feed.profile ((congrArg Play.feed he).trans feed)
  refine ⟨u, ?_, he, hu0, hep.mono fun ep => ⟨_, ep⟩⟩

  -- Deck persistence and upgrade.
  have hknob := Cv.post hc b.cont_knob
  rw [b.origin.1] at hknob
  obtain ⟨hsupp, hsym⟩ := hp.uniform_profile h φ i j hknob hep
  have hu' : Ev (u.Good ∧ u.v = s.v ∧ FitsLow D u.profile) :=
    hu.and (hv.and (hsupp.mono fun hb => fitsLow_of_packed h.packed h.deck.sound hb))
  obtain ⟨M, hm⟩ := hn.state_bound hs
  obtain ⟨_, clear⟩ := h.deck.family hcvg hu' hsym
    (contained_of_compact _ h.compact (fun _ hx => (h.packed _ hx).1) hsupp)
    (snap_of_bounded _ hu ⟨M, by evt [hm, he]; rw [he]; exact hm⟩)
  have controlled : Ev u.Controlled := by
    evt [he, hn.controlled hs (h.common.works.controlled hs)] with he hc'
    change u.orbit.Controlled
    rwa [he]
  exact ⟨hcvg, (h.deck.persists hcvg hu').and
    (enhanced.and (controlled.and ((h.lobby.persist h.deck.good hcvg hu).and hv))), clear⟩

/-- On a common preparation, repair a forced cube, optionally adding
a small `φ`-perturbation to profiles. Additional change is in knob range. -/
theorem repair :
    ∃ q, Repaired s D K J p R q ∧
      Ev (∀ i j, ∃ z, (q i j).profile =
        (p i j).profile + markCoeff J i • φ.funOf + g.knob z) := by
  obtain ⟨b⟩ : Nonempty (Branch s.orbit g false B) :=
    h.deck.good.host.branch h.common.works (by simp) h.box
  obtain ⟨a, d, pair, ma, hf⟩ := hp.parameters h φ b
  choose u hu he hu0 hep using fun i j => hp.corner h φ b i j _ (pair.right.cv hp.isStep i j)
    (hf.mono fun hf => hf i j) (by rintro rfl rfl; exact pair.right.center)
  exact ⟨fun i j => u i j, {
      center := hu0 none none rfl rfl
      corner := hu
      coordinates := ⟨n, g, B, h.box, h.common.works, b, a, d, pair, ma, corners he⟩
    }, corners hep⟩

end ForcedCube

/-! ## Bounds

To preserve waveforms we need both low estimates everywhere on the deck
and all-order estimates on interior compacta. For low estimates we use
pairing. For high estimates we use interpolation: crude bounds on the
repaired cube along with the prior symbol bounds and low estimates.

### Postcomposition at points

On the **full** domain, the closed wedge lies strictly inside, so traces
give jointly regular maps of branch parameter and point (even for reading
at a boundary point of the wedge). This will let us compare the pulls
directly using paired coordinates.
-/

variable {q : ℋ (Cube (Station c))}

private theorem joint {E F P ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [Finite ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {k : ℕ} {S : Set E} {x : E} {f : P → E → F} {r : P → CKSpace k S F}
    (hk : 5 ≤ k) (hr : CAt 3 r 0) (hf : ∀ᶠ d in 𝓝 0, Depicts (r d) (f d)) (hx : S ∈ 𝓝 x) :
    CAt 3 (fun z => f z.1 z.2) (0, x) := by
  have h : CAt 3 (CKSpace.eval [] : E → CKSpace k S F →L[ℝ] F) x := by
    cases k with
    | zero => omega
    | succ n =>
      exact (CKSpace.cOn_eval x (mem_interior_iff_mem_nhds.mpr hx)).lower
        (by exact_mod_cast (by omega : 3 ≤ n))
  refine CAt.congr ((h.comp (0, x) contDiffAt_snd).clm_apply (hr.comp (0, x) contDiffAt_fst)) ?_
  filter_upwards [continuousAt_fst.eventually hf, continuousAt_snd hx] with z hf hx
  exact (hf.jet [] (by simp) hx).symm

private theorem plot (hd : s.Deck D) (hg : g.Works s.orbit) (hb : Box B)
    (b : Branch s.orbit g false B) :
    (∀ t, CAt 2 (fun z => (b.play z.1).slots z.2) (0, t)) ∧
      ∀ x ∈ D.wedge, CAt 2 (fun z => (b.play z.1).pull z.2) (0, x) := by
  have hs := hd.good.host
  -- Abstract the parameter space.
  suffices ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] (u : P → Play c),
      u 0 = s.orbit → (∀ᶠ d in 𝓝 0, (u d).toStage = s.orbit.toStage ∧ (u d).Solves) →
      CAt 10 (fun d => (u d).trace s.orbit.toStage univ (2 * c.W)) 0 →
      (∀ t, CAt 2 (fun z => (u z.1).slots z.2) (0, t)) ∧
        ∀ x ∈ D.wedge, CAt 2 (fun z => (u z.1).pull z.2) (0, x) by
    exact this _ b.play b.origin.2 (b.trial.mono fun _ h => ⟨h.stage, h.candidate.solves⟩)
      (b.smooth_trace hs hg (by simp) hb)
  intro P _ _ u he hu ht
  have tr := ht.lower (show 3 ≤ _ from by decide)
  have high : 5 ≤ 2 * c.W := by budget c []
  have rep : ∀ᶠ d in 𝓝 0, Reports ((u d).trace s.orbit.toStage univ (2 * c.W))
      (u d).G (u d).slots := by
    filter_upwards [hu] with d hv
    rw [← hv.1]
    exact hv.2.trace (hv.1.symm ▸ hs.stage) (by budget c [])
  have hslot (t) : CAt 3 (fun z => (u z.1).slots z.2) (0, t) :=
    joint high tr.snd (rep.mono fun _ h => h.slots) univ_mem
  refine ⟨(fun t => (hslot t).lower (by decide)), fun x hx => ?_⟩
  have hφ : CAt 3 (fun z => (u z.1).phi z.2) (0, x) := by
    apply Pull.plot_phi
    · rw [he]
      exact hs.solves.sol.ok.pose _ (mem_univ _)
    exact hslot _
  simp_rw [Pull.pull_bi]
  have hj := (hφ.fderiv_snd (l := 2) le_rfl).clm Mat.clmEquiv.symm.toContinuousLinearMap
  apply Pull.bi_reg hj hj
  refine (joint high tr.fst (rep.mono fun _ h => h.field) ?_).lower (by decide)
  filter_upwards [hd.sound.tube_nhds hx.1] with y hy
  exact ⟨hy, trivial⟩

private theorem compact_block (hd : s.Deck D) {x : ℋ (X 4)} (hx : Ev (x ∈ D.wedge)) :
    ∃ (m : ℋ ℤ) (y : X 4), y ∈ D.wedge ∧
      Ev (x + m • X.cons s.L 0 ∈ D.wedge) ∧ Cv (x + m • X.cons s.L 0) y := by
  have hs := hd.host.stage
  have hp : 0 < s.L := hs.pos
  choose z hz using fun x : X 4 => (existsUnique_add_zsmul_mem_Ico hp (x 0) 0).exists
  have hb : Ev (x + z x • X.cons s.L 0 ∈ (s.deckPlay D).slab (Icc 0 (0 + s.L))) := by
    evt [hx]
    refine ⟨(hs.periodic_D.zsmul (z x) x).mpr hx, ?_⟩
    simpa using Ico_subset_Icc_self (hz x)
  obtain ⟨y, hy, hc⟩ := exists_cv_mem (hs.compact_slab isCompact_Icc) hb
  exact ⟨z x, y, hy.1, by evt [hb]; exact hb.1, hc⟩

namespace Repaired

variable (h : Repaired s D K J p R q) (hp : ForcedCube s D B K J p) (hd : s.Deck D)
include h hp hd

private theorem slots_low {x : ℋ ℝ} {y : ℝ} (hc : Cv x y) (i j : Slot) :
    J.Bd (-0.5) (Cube.diff δ (fun i j => (q i j).orbit.slots) i j x -
                 Cube.diff δ (fun i j => (p i j).slots) i j x) := by
  obtain ⟨_, _, _, hb, hg, b, _, _, pair, hm, he⟩ := h.coordinates
  simp only [← Cube.diff_apply]
  refine pair.after hp.isStep hc ((plot hd hg hb b).1 y) ?_ i j
  evt [hm, he]
  intro i j
  rw [(hm i j).1, he i j]
  exact ⟨rfl, rfl⟩

/-- Comparing pull values on the whole wedge. To read at finite points we
reduce to a compact block by periodicity. -/
private theorem low {x : ℋ (X 4)} (hx : Ev (x ∈ D.wedge)) (i j : Slot) :
    J.Bd (-0.5) (Cube.diff δ (fun i j => (q i j).orbit.pull) i j x -
                 Cube.diff δ (pullCube p) i j x) := by
  obtain ⟨_, _, _, hb, hg, b, _, _, pair, hm, he⟩ := h.coordinates
  obtain ⟨m, y, hy, hy', hc⟩ := compact_block hd hx
  simp only [← Cube.diff_apply]
  refine pair.after hp.isStep hc ((plot hd hg hb b).2 y hy) ?_ i j
  refine corners fun i j => ?_
  evt [hy', hm, he, hp.fixed, hp.solves, (h.corner i j).good, (h.corner i j).cvg.period]
    with hy hm he hf hs hq hl
  constructor
  · have per : Function.Periodic (p i j).pull (X.cons s.L 0) := by
      have : (p i j).L = s.L := by rw [(hf i j).1]; rfl
      rw [← this]
      exact (hs i j).pull_periodic
    exact (per.zsmul m x).symm.trans ((hm i j).2 hy)
  · have per : Function.Periodic (q i j).orbit.pull (X.cons s.L 0) := by
      rw [← hl]
      exact hq.1.pull_periodic
    rw [← he i j]
    exact (per.zsmul m x).symm

end Repaired

/-! ### High bounds on the repaired stations

From the deck upgrade we have unit-cost symbol bounds in ordinary gauge
for the slots, and weighted bounds for `G` which reduce to unit-cost in
the regime we need: compactly in the interior, hence away from the axis.
So too for the pulls.
-/

namespace Corner

variable {x : ℋ (X 4)} {y : X 4}

variable {t : ℋ (Station c)} (h : Corner s D R t) (hd : s.Deck D)
include h hd

private theorem G_sym (hc : Cv x y) (hy : y ∈ interior D.wedge) :
    ordinary.Sym ⊤ t.orbit.G x 1 1 := by
  have hg : Source.Good c s.v := hd.host.feed.rates
  have hm : 0 ≤ Source.m s.v := by
    have hw : (1 : ℝ) ≤ c.W := by budget c []
    linarith only [hg.reg, hw, hg.m_bounds.1]
  have hi : Ev (x ∈ interior D.wedge) := hc.ev (isOpen_interior.mem_nhds hy)
  by_cases hs : Ev (x ∈ D.strip)
  · have hr := hd.sound.strip_ρ (hc.mem_closed hd.sound.isClosed_strip hs)
      (hd.sound.interior_punct_wedge hy)
    refine (h.clear.smooth.strip (Ev.all hd.sound) hm ?_).cost (fun i => ?_)
    · evt [hi, hs]
      exact ⟨mem_univ _, hs, hd.sound.interior_punct_wedge hi⟩
    simp only [Drum.cost_rpow]
    exact (hc.post (hd.sound.ρ_reg.continuous.continuousAt.rpow_const (Or.inl hr.1.ne'))).dom
  refine h.clear.smooth.outside x ?_
  evt [hi, Ev.not_iff.mpr hs] with hi hs
  exact ⟨mem_univ _, interior_subset hi, hs⟩

private theorem phi_sym (hc : Cv x y) : ordinary.Sym ⊤ t.orbit.phi x 1 1 := by
  have hid : ordinary.Sym ⊤ id x 1 1 :=
    (hc.safe (s := univ) univ_mem).sym (fun _ _ => contDiffAt_id)
  have hcp : Cv (t.orbit.pose (x 0)) (s.orbit.pose (y 0)) :=
    (h.cvg.slots _ _ (hc.post (continuous_apply 0).continuousAt)).val.post
      (continuous_fst.fst.continuousAt)
  have hv : (s.orbit.pose (y 0)).Valid := hd.host.solves.sol.ok.pose _ (mem_univ _)
  have hm : ordinary.Sym ⊤ (t.orbit.phi - id) x 1 1 :=
    Source.ChartWay.fwd.unit (h.clear.slots _).fst.fst
      (hcp.safe (Source.Pose.isOpen_valid.mem_nhds hv))
  exact (hm.add hid).congr (Ev.all (by simp))

private theorem pull_sym (hc : Cv x y) (hy : y ∈ interior D.wedge) :
    ordinary.Sym ⊤ t.orbit.pull x 1 1 := by
  have hj : ordinary.Sym ⊤ (jac t.orbit.phi) x 1 1 := by
    refine .pi fun i => .pi fun j => ?_
    change ordinary.Sym ⊤ (fun z => pd j t.orbit.phi z i) x 1 1
    simpa only [Pi.one_apply, one_mul] using (((h.phi_sym hd hc).pd (l := ⊤) j le_top).apply i)
  have hf := (h.G_sym hd hc hy).prodMk hj
  obtain ⟨u, hu⟩ := hf.val.exists_cv
  exact (hf.smooth (fun _ _ => Pull.bi_reg contDiffAt_snd contDiffAt_snd contDiffAt_fst)
    (hu.safe (s := univ) univ_mem)).congr
      (Ev.all (.of_forall (Pull.pull_bi t.orbit)))

end Corner

/-! ### Interpolation to all orders on interior compacta

The difference of differences is small at scale `J`, while the crude all-order
estimate there has a fixed loss even with unit derivative price (the carrier
is negligible in the log order). Renew and then switch back.
-/

section

variable {M ι : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] [Axes M ι]
  {x : ℋ M} {y : M}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set M} {f g : ℋ (Cube (M → E))}

variable (K J U f g) in
/-- Estimates for the final interpolation, for fields on an open set
`U` (wedge interior for the metric; universe for the slots). -/
structure PairBounds : Prop where
  isStep : IsStep K δ
  smooth : Ev (∀ i j, COn ⊤ (g i j) U)
  left {x : ℋ M} {y : M} (_ : y ∈ U) (_ : Cv x y) (i j : Slot) :
    K.g.Sym ⊤ (Cube.diff δ f i j) x (fun _ => K.val) (K.val ^ (10 : ℝ))
  right {x : ℋ M} {y : M} (_ : y ∈ U) (_ : Cv x y) (i j : Slot) :
    ordinary.Sym ⊤ (g i j) x 1 1
  low {x : ℋ M} {y : M} (_ : y ∈ U) (_ : Cv x y) (i j : Slot) :
    J.Bd (-0.5) (Cube.diff δ g i j x - Cube.diff δ f i j x)

private theorem toLarge {a : ℋ (M → E)} {b : ℝ} (hs : IsStep K δ)
    (ha : K.g.Sym ⊤ a x (fun _ => K.val) (K.val ^ b)) :
    J.g.Sym ⊤ a x 1 1 := by
  refine .of_one_cost ha.uc fun w hw _ => ?_
  have hb := Scale.of_dom_bd (ha.bound_iso w hw)
    ((K.pow_mag b).bd.mul (K.val_mag.bd.pow w.length))
  exact Scale.Bd.zero_iff.mp (hb.modt.boost (bigger hs))

private theorem fromLarge {a : ℋ (M → E)} (hs : IsStep K δ)
    (ha : J.g.Sym ⊤ a x 1 (J.val ^ (-0.5 : ℝ))) (b : ℝ) :
    K.g.Sym ⊤ a x (fun _ => K.val) (K.val ^ b) := by
  refine Gauge.Sym.cost_iso (.of_one_cost ha.uc fun w hw _ => ?_) K.one_dom
  have hb := Scale.Bd.of_dom (ha.bound_one w hw)
  exact ((Scale.Negl.of_boost (bigger hs) hb (by norm_num)) b).dom

private theorem rich_monad [Fintype ι] (J : Scale) (y : M) {b : ℝ} (hb : 0 < b) :
    J.g.Rich (fun _ => J.val ^ b) {x | Cv x y} (fun _ => 1) := by
  have hn : Ev (J.val ^ b ≠ 0) := by evt []; exact (Real.rpow_pos_of_pos J.pos _).ne'
  refine Gauge.rich_width (fun _ => hn) fun x hx v hv => ⟨?_, .refl⟩
  refine Cv.perturb_bd (K := J) hx ?_ (neg_neg_of_pos hb)
  simp only [add_sub_cancel_left]
  refine Scale.of_dom_bd ?_ (J.pow_mag b).inv.bd
  simpa only [mul_one] using (Gauge.Box.iso hn).mp hv

private theorem rough_diff {r : ℋ ℝ} {v : ℋ (Slot → M → E)}
    (hv : ∀ i : Slot, J.g.Sym ⊤ (v i) x 1 r) (i : Slot) :
    J.g.Sym ⊤ (Cube.diff1 δ v i) x 1 (J.val * r) := by
  cases i with
  | none =>
    refine (hv none).mono ?_
    simpa only [one_mul] using (J.one_dom (P := J.g)).mul_right r
  | some i =>
    simp only [Cube.diff1, Duet.step, inv_inv]
    exact (Gauge.Sym.const .refl).smul ((hv (some i)).sub (hv none))

namespace PairBounds

variable (h : PairBounds K J U f g)
include h

/-- Change in fields is carrier-negligible to all orders, even in differences. -/
private theorem tiny [Fintype ι] (hy : y ∈ U) (hc : Cv x y) (i j : Slot) (b : ℝ) :
    K.g.Sym ⊤ (Cube.diff δ g i j - Cube.diff δ f i j)
      x (fun _ => K.val) (K.val ^ b) := by
  apply fromLarge h.isStep
  rw [show (fun [Cur] => J.val ^ (-0.5 : ℝ)) = (fun [Cur] => 1 * J.val ^ (-0.5 : ℝ)) by simp]
  refine Gauge.renew (S := {z | Cv z y}) (wt := fun _ => 1)
    (s := J.val ^ (-0.5 : ℝ)) ?_ ⟨2.5, fun z hz => ?_⟩ ?_ hc
  · intro ε he
    simp only [Pi.one_apply, one_mul]
    exact rich_monad J y he
  · simp only [one_mul]
    have hlo := ((J.pow_mag (-0.5)).mul (J.pow_mag 2.5)).lo
    have hg := rough_diff (J := J)
       (fun i => rough_diff (fun j => (h.right hy hz i j).of_ordinary) j) i
    simp only [mul_one] at hg
    exact (hg.mono (((J.val_mag.mul J.val_mag).bd.mono (by norm_num)).dom_of_lo hlo)).sub
      ((toLarge h.isStep (h.left hy hz i j)).mono
        (((J.const_bd 1).mono (by norm_num)).dom_of_lo hlo))
  · intro z hz
    simp only [one_mul]
    exact (h.low hy hz i j).dom

omit h in
private theorem cube_reg {v : Cube (M → E)} (hv : ∀ i j, CAt ⊤ (v i j) y)
    (d : ℝ) (i j : Slot) : CAt ⊤ (Cube.diff d v i j) y := by
  have one {w : Slot → M → E} (hw : ∀ i, CAt ⊤ (w i) y)
      (k : Slot) : CAt ⊤ (Cube.diff1 d w k) y := by
    cases k with
    | none => exact hw _
    | some _ => exact contDiffAt_const.smul ((hw _).sub (hw none))
  exact one (fun i => one (hv i) j) i

private theorem poly [Fintype ι] [LocallyCompactSpace M] (ho : IsOpen U) (hy : y ∈ U) :
    ∀ᶠ W in patches y, CubePoly K δ W g := by
  obtain ⟨_, hc, hi, hs⟩ := exists_compact_subset ho hy
  refine patches_iff.mpr ⟨_, mem_interior_iff_mem_nhds.mp hi, fun W hw _ i j =>
    ⟨10, ?_, fun x hx => ?_⟩⟩
  · evt [h.smooth] with hg
    intro x hx
    exact cube_reg (fun i j => hg i j x (hs (hw hx))) _ i j
  obtain ⟨z, hz, he⟩ := exists_cv_mem hc (x := x) (by evt [hx]; exact hw hx)
  simp only [Real.rpow_one]
  refine ((h.tiny (hs hz) he i j 10).add (h.left (hs hz) he i j)).congr ?_
  evt []
  simp

end PairBounds

theorem fixed_sym [LocallyCompactSpace M] {v : M → E} (hv : COn ⊤ v U) (ho : IsOpen U)
    (hf : Ev (f = fun _ _ => v)) (hy : y ∈ U) (hc : Cv x y) (i j : Slot) :
    K.g.Sym ⊤ (Cube.diff δ f i j) x (fun _ => K.val) (K.val ^ 10) := by
  have h : K.g.Sym ⊤ (if i = none ∧ j = none then v else 0) x 1 1 := by
    split
    · exact (hc.safe (ho.mem_nhds hy)).sym hv
    exact .zero
  have hk := K.one_dom (P := K.g)
  refine ((h.cost_iso hk).mono (by simpa only [one_pow] using hk.pow 10)).congr ?_
  evt [hf]; rw [hf, Cube.diff_const]

end

/-! ### Estimates for concert and listening -/

theorem deck_pull (hd : s.Deck D) : COn ⊤ s.orbit.pull (interior D.wedge) :=
  fun _ hx => hd.pull_smooth _ ⟨interior_subset hx, hd.sound.interior_punct_wedge hx⟩

namespace Repaired

variable (h : Repaired s D K J p R q) (hp : ForcedCube s D B K J p) (hd : s.Deck D)
include h hp hd

private theorem metric_bounds :
    PairBounds K J (interior D.wedge) (pullCube p) (fun i j => (q i j).orbit.pull) where
  isStep := hp.isStep
  smooth := by
    refine corners (fun i j => ?_)
    evt [(h.corner i j).good] with hg
    exact deck_pull hg.1
  left {x y} hy hc i j := by
    norm_num
    exact hp.sym i j x y hy hc
  right hy hc i j := (h.corner i j).pull_sym hd hc hy
  low hy hc := h.low hp hd (hc.ev (mem_interior_iff_mem_nhds.mp hy))

private theorem slots_bounds :
    PairBounds K J univ (fun i j => (p i j).slots) (fun i j => (q i j).orbit.slots) where
  isStep := hp.isStep
  smooth := by
    refine corners (fun i j => ?_)
    evt [(h.corner i j).good] with hg
    exact hg.1.slots
  left hy hc i j := by
    norm_num
    refine fixed_sym hd.slots isOpen_univ ?_ hy hc i j
    evt [hp.fixed] with hf
    funext i j
    exact (hf i j).2.2
  right _ _ i j := (h.corner i j).clear.slots _
  low _ hc := h.slots_low hp hd hc

/-- The new cube has the bounds for continuation of dark spaces. -/
theorem concert : s.Concert D R K δ q where
  step := hp.isStep
  center := h.center
  corners := by
    refine corners (fun i j => ?_)
    evt [(h.corner i j).good] with hg
    exact ⟨hg.1, hg.2.2.2⟩
  cvg i j := (h.corner i j).cvg
  metric _ hx := (h.metric_bounds hp hd).poly isOpen_interior hx
  slots x := (h.slots_bounds hp hd).poly isOpen_univ (mem_univ x)
  coordinates := by
    obtain ⟨n, g, B, hb, hg, b, _, d, pair, _, he⟩ := h.coordinates
    exact ⟨n, g, false, B, hb, hg, b, d, pair.right.center.and he, pair.right.modt⟩

/-- The new pull preserves waveform information. -/
theorem transfer : Duet.Transfer D K J p (fun i j => (q i j).orbit.pull) where
  smooth := (h.metric_bounds hp hd).smooth
  tiny i j _ _ hy hc := (h.metric_bounds hp hd).tiny hy hc i j
  low i j _ hx := .of_boost (bigger hp.isStep)
    (h.low hp hd (by evt [hx]; exact interior_subset hx) i j) (by norm_num)

end Repaired

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH.Repair
