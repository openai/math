module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.EvalDefinition
public import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscCol
public import OAI.Analysis.AsymptoticField.AnalyticDisc.Family
public import OAI.Analysis.AsymptoticField.Param
public import OAI.Analysis.AsymptoticField.Matrix
public import Mathlib.Analysis.Calculus.TangentCone.Pi
import OAI.Analysis.AsymptoticField.JetScale

/-!
# Banded fields and charts

A field on a reference spool has bandwidth specified by uniform
disc tests and amplitude bound. This file develops some basic tools,
in particular stability under differentiation and periodicity along
the full integer lattice. We also set up the basic tube support
and chart facts.
Also exports the parametric and matrix tools for downstream use.
-/

open OAI.Analysis AsymptoticField.AnalyticDisc
open AsymptoticField.PlanarIsometry NormEstimates
open scoped AsymptoticField.Hyperfinite

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LaunchDepth

open AsymptoticField Set Filter
open scoped FastCol FastMatrix FastNormed Topology Matrix Matrix.Norms.Elementwise

variable [Scale]

section Band

open IsUltrametricDist

variable {X Y : Type} {X₀ Y₀ : ℕ → Type}
variable [Model X X₀] [Model Y Y₀]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

attribute [local instance low] ModelVectorSpace.complete ModelVectorSpace.ultraDist

omit [Model X X₀] [Model Y Y₀] in
theorem dirDerivWithin_periodic {f : X → Y} {v : X}
    (hp : Function.Periodic f v) (d : X) :
    Function.Periodic (dirDerivWithin univ d f) v := by
  intro p
  simp only [dirDerivWithin, fderivWithin_univ]
  rw [← fderiv_comp_add_right, show (fun x => f (x + v)) = f from funext hp]

namespace Band

variable {r s A B : ℝ} {f g : AsymptoticVector3 → X}

theorem nonneg (hf : Band r f A) : 0 ≤ A :=
  (norm_nonneg _).trans (hf.bound 0)

theorem rebind (hf : Band r f A) (hb : ∀ p, ‖f p‖ ≤ B) : Band r f B :=
  { hf with bound := hb }

theorem weaken (hf : Band r f A) (h : A ≤ B) : Band r f B :=
  hf.rebind fun p => (hf.bound p).trans h

theorem shrink (hf : Band r f A) (hs : 0 < s) (hsr : s ≤ r) : Band s f A :=
  { hf with pos := hs, line := fun p _ hv => hf.line p (hv.trans hsr) }

theorem congr (hf : Band r f A) (h : ∀ p, f p = g p) : Band r g A := funext h ▸ hf

theorem bdisc (hf : Band r f A) (p : AsymptoticVector3) {v : AsymptoticVector3} (hv : ‖v‖ ≤ r) :
    BDisc (fun z : 𝓡 => f (p + z • v)) A :=
  (hf.line p hv).bdisc fun _ _ => hf.bound _

theorem discMap (hf : Band r f A) : DiscMap 𝓡 univ {v | ‖v‖ ≤ r} f A :=
  fun _ _ _ hv => hf.bdisc _ hv

theorem region (hf : Band r f A) : DiscRegion 𝓡 univ {v : AsymptoticVector3 | ‖v‖ ≤ r} :=
  .univ_norm hf.pos

/-! ## Elementary operations -/

theorem const (hr : 0 < r) {x : X} (hx : ‖x‖ ≤ A) : Band r (fun _ => x) A :=
  ⟨hr, fun _ => rfl, NearlyInternalOn.const _, fun _ _ _ => Disc.const _, fun _ => hx⟩

theorem zero (hr : 0 < r) (ha : 0 ≤ A) : Band r (fun _ => (0 : X)) A :=
  const hr (by simpa)

theorem prodMk {h : AsymptoticVector3 → Y} (hf : Band r f A) (hh : Band r h A) :
    Band r (fun p => (f p, h p)) A :=
  ⟨hf.pos, fun p => Prod.ext (hf.periodic p) (hh.periodic p), hf.ni.prod hh.ni,
    fun p _ hv => (hf.line p hv).prodMk (hh.line p hv),
    fun p => max_le (hf.bound p) (hh.bound p)⟩

theorem fst {h : AsymptoticVector3 → X × Y} (hh : Band r h A) :
    Band r (fun p => (h p).1) A :=
  ⟨hh.pos, hh.periodic.comp Prod.fst, hh.ni.fst,
    fun p _ hv => (hh.line p hv).fst, fun p => (le_max_left ..).trans (hh.bound p)⟩

theorem snd {h : AsymptoticVector3 → X × Y} (hh : Band r h A) :
    Band r (fun p => (h p).2) A :=
  ⟨hh.pos, hh.periodic.comp Prod.snd, hh.ni.snd,
    fun p _ hv => (hh.line p hv).snd, fun p => (le_max_right ..).trans (hh.bound p)⟩

section
variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem apply {h : AsymptoticVector3 → ι → X} (hh : Band r h A) (i : ι) :
    Band r (fun p => h p i) A :=
  ⟨hh.pos, hh.periodic.comp (· i), hh.ni.apply i,
    fun p _ hv => (hh.line p hv).apply i,
    fun p => (norm_le_pi_norm _ _).trans (hh.bound p)⟩

theorem entry {h : AsymptoticVector3 → Matrix ι κ X} (hh : Band r h A) (i : ι) (j : κ) :
    Band r (fun p => h p i j) A :=
  ((show Band r (fun p i j => h p i j) A from hh).apply i).apply j

variable [Nonempty ι] [Nonempty κ]

theorem pi {h : AsymptoticVector3 → ι → X} (hh : ∀ i, Band r (fun p => h p i) A) : Band r h A := by
  inhabit ι
  exact ⟨(hh default).pos, fun p => funext fun i => (hh i).periodic p,
    NearlyInternalOn.pi (fun i => (hh i).ni),
    fun p _ hv => Disc.pi (fun i => (hh i).line p hv),
    fun p => (pi_norm_le_iff_of_nonneg (hh default).nonneg).mpr fun i => (hh i).bound p⟩

theorem of_entry {h : AsymptoticVector3 → Matrix ι κ X} (hh : ∀ i j, Band r (fun p => h p i j) A) :
    Band r h A :=
  show Band r (fun p i j => h p i j) A from pi fun i => pi (hh i)

end

/-! ## Regularity and band calculus -/

theorem of_discMap (hr : 0 < r)
    (hp : Function.Periodic f (asymptoticUnitVec 2)) (hn : NearlyInternal f)
    (hd : DiscMap 𝓡 univ {v | ‖v‖ ≤ r} f A) : Band r f A :=
  ⟨hr, hp, hn, fun _ _ hv => (hd trivial hv).disc,
    fun _ => hd.norm_le (.univ_norm hr) trivial⟩

variable [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀]

theorem periodic_int (hf : Band r f A) {k : 𝓡} (hk : k ∈ cInt) :
    Function.Periodic f (k • asymptoticUnitVec 2) :=
  periodic_cInt_smul hf.ni hf.periodic hk

theorem reg (hf : Band r f A) : Regular f :=
  hf.discMap.regOn hf.region hf.ni

theorem cjet (hf : Band r f A) (p : AsymptoticVector3) : JetBound {v | ‖v‖ ≤ r} f p A :=
  hf.discMap.cjet hf.region hf.ni (mem_univ p)

theorem neg (hf : Band r f A) : Band r (fun p => -f p) A :=
  ⟨hf.pos, hf.periodic.comp (-·), hf.ni.neg, fun p _ hv => (hf.line p hv).neg,
    fun p => (norm_neg _).trans_le (hf.bound p)⟩

theorem add (hf : Band r f A) (hg : Band r g A) : Band r (fun p => f p + g p) A :=
  ⟨hf.pos, hf.periodic.add hg.periodic, hf.ni.add hg.ni,
    fun p _ hv => (hf.line p hv).add (hg.line p hv),
    fun p => um_add (hf.bound p) (hg.bound p)⟩

theorem sub (hf : Band r f A) (hg : Band r g A) : Band r (fun p => f p - g p) A :=
  (hf.add hg.neg).congr fun _ => (sub_eq_add_neg ..).symm

theorem smul {a : AsymptoticVector3 → 𝓡} (ha : Band r a A) (hf : Band r f B) :
    Band r (fun p => a p • f p) (A * B) :=
  ⟨ha.pos, fun p => by rw [ha.periodic, hf.periodic],
    ha.ni.smul hf.ni, fun p _ hv => (ha.line p hv).smul (hf.line p hv),
    fun p => norm_smul_le_of_le (ha.bound p) (hf.bound p)⟩

theorem mul {a b : AsymptoticVector3 → 𝓡} (ha : Band r a A) (hb : Band r b B) :
    Band r (fun p => a p * b p) (A * B) :=
  ha.smul hb

theorem smul_le (hf : Band r f A) {a : 𝓡} (ha : ‖a‖ ≤ 1) :
    Band r (fun p => a • f p) A :=
  ((const hf.pos ha).smul hf).weaken (one_mul A).le

theorem sum {ι : Type*} {s : Finset ι} {f : ι → AsymptoticVector3 → X}
    (hr : 0 < r) (ha : 0 ≤ A) (hf : ∀ i ∈ s, Band r (f i) A) :
    Band r (fun p => ∑ i ∈ s, f i p) A := by
  simpa only [← Finset.sum_apply] using Finset.sum_induction f (Band r · A)
    (fun _ _ => add) (zero hr ha) hf

theorem map [FiniteDimensional 𝓡 X] (hf : Band r f A) (L : X →L[𝓡] Y)
    (hL : ∀ p, ‖L (f p)‖ ≤ B) :
    Band r (fun p => L (f p)) B :=
  ⟨hf.pos, hf.periodic.comp L, hf.ni.clm L, fun p _ hv => (hf.line p hv).map L, hL⟩

theorem norm_sub_le (hf : Band r f A) (p q : AsymptoticVector3) :
    ‖f p - f q‖ ≤ ‖p - q‖ / r * A := by
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact hf.reg.lip_of_cjet isOpen_univ (fun _ _ => trivial) hf.pos
    (fun p _ => (hf.cjet p).mono_set (fun _ => mem_closedBall_zero_iff.mp))

theorem disc_eval (hf : Band r f A) (p : AsymptoticVector3) {v : 𝓡 → AsymptoticVector3}
    (hv : BDisc v r) : BDisc (fun z => f (p + v z)) A :=
  hf.discMap.bdisc_apply hf.region hv (mem_univ _)

/-- Varying also the field itself. -/
theorem diag {f : 𝓡 → AsymptoticVector3 → X} (hf : ∀ z : 𝓡, ‖z‖ < 1 → Band r (f z) A)
    (hd : ∀ p, Disc (fun z => f z p)) (p : AsymptoticVector3) {v : 𝓡 → AsymptoticVector3}
    (hv : BDisc v r) : BDisc (fun z => f z (p + v z)) A :=
  BDisc.diag (g := fun z t => f z (p + v t))
    (fun _ _ => (hd _).bdisc fun _ hz => (hf _ hz).bound _)
    (fun _ hz => (hf _ hz).disc_eval p hv)

theorem comp (hf : Band r f A) (hs : 0 < s) {g : AsymptoticVector3 → AsymptoticVector3}
    (hg : NearlyInternal g) (hp : Function.Periodic (fun p => f (g p)) (asymptoticUnitVec 2))
    (h : ∀ (p : AsymptoticVector3) {v : AsymptoticVector3},
      ‖v‖ ≤ s → BDisc (fun z => g (p + (z : 𝓡) • v) - g p) r) :
    Band s (fun p => f (g p)) A := by
  refine ⟨hs, hp, hf.ni.after hg, fun p v hv => ?_, fun _ => hf.bound _⟩
  simpa only [add_sub_cancel] using (hf.disc_eval (g p) (h p hv)).disc

theorem limit {f : ℕ → AsymptoticVector3 → X} {g : AsymptoticVector3 → X}
    (hf : ∀ n, Band r (f n) A) (hg : TendstoUniformly f g atTop) :
    Band r g A := by
  have hl (p : AsymptoticVector3) : Tendsto (fun n => f n p) atTop (𝓝 (g p)) := hg.tendsto_at p
  refine ⟨(hf 0).pos, fun p =>
    tendsto_nhds_unique (hl _) ((hl p).congr fun n => ((hf n).periodic p).symm),
    niOn_of_tendstoUniformlyOn (fun n => (hf n).ni) hg.tendstoUniformlyOn,
    fun p _ hv =>
      (BDisc.of_pointwise_limit (.of_forall fun n => (hf n).bdisc p hv)
        (fun _ _ => hl _)).disc,
    fun p => le_of_tendsto (hl p).norm (.of_forall fun n => (hf n).bound _)⟩

/-! ## Spatial derivatives -/

theorem dirDerivWithin_small (hf : Band r f A) {d : AsymptoticVector3} (hd : ‖d‖ ≤ r) :
    Band r (dirDerivWithin univ d f) A := by
  refine of_discMap hf.pos (dirDerivWithin_periodic hf.periodic d) ?_ ?_
  all_goals unfold dirDerivWithin; simp only [fderivWithin_univ]
  · exact hf.discMap.ni_fderiv_apply hf.region hf.ni hd
  · exact hf.discMap.fderiv_apply hf.region hd

theorem deriv_line (hf : Band r f A) (d p : AsymptoticVector3) :
    deriv (fun z : 𝓡 => f (p + z • d)) 0 = dirDerivWithin univ d f p := by
  rw [dirDerivWithin, fderivWithin_univ]
  exact (hf.discMap.differentiableAt hf.region (mem_univ p)).lineDeriv_eq_fderiv

theorem ni_dirDerivWithin {ι : Type} {ι₀ : ℕ → Type} [Model ι ι₀]
    {U : Set ι} {f : ι → AsymptoticVector3 → X}
    (hf : ∀ i ∈ U, Band r (f i) A)
    (hn : NearlyInternalOn (Function.uncurry f) (U ×ˢ univ))
    (d : AsymptoticVector3) :
    NearlyInternalOn (fun q : ι × AsymptoticVector3 => dirDerivWithin univ d (f q.1) q.2)
      (U ×ˢ univ) := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · exact hn.congr (fun _ h => h.1.elim)
  obtain ⟨t, v, rfl, _, hv⟩ := NormSurj.normalize 𝓡 (hf i hi).pos d
  have h : NearlyInternalOn (fun q : ι × AsymptoticVector3 => deriv
    (fun z : 𝓡 => f q.1 (q.2 + z • v)) 0) (U ×ˢ univ) :=
    BDisc.ni_deriv_zero (fun _ h => (hf _ h.1).bdisc _ hv) fun z _ =>
      hn.compRight (NearlyInternalOn.id.add (NearlyInternalOn.const (z • v))) (mapsTo_univ ..)
  exact ((NearlyInternalOn.const t).smul h).congr fun q hq => by
    dsimp only
    rw [(hf q.1 hq.1).deriv_line, dirDerivWithin_smul_dir]

theorem cd (hf : Band r f A) (d : AsymptoticVector3) :
    Band r (dirDerivWithin univ d f) (‖d‖ / r * A) := by
  obtain ⟨t, v, rfl, ht, hv⟩ := NormSurj.normalize 𝓡 hf.pos d
  refine ((const hf.pos ht.le).smul (hf.dirDerivWithin_small hv)).congr (fun p => ?_)
  exact (dirDerivWithin_smul_dir ..).symm

/-! ## Some matrix and vector operations -/

theorem dirDerivWithin_asymptoticUnitVec (hf : Band r f A) (i) :
    Band r (AsymptoticField.dirDerivWithin univ (asymptoticUnitVec i) f) (r⁻¹ * A) := by
  simpa only [norm_asymptoticUnitVec, one_div] using hf.cd (asymptoticUnitVec i)

variable {u v : AsymptoticVector3 → AsymptoticVector3} {M N : AsymptoticVector3 → AsymptoticMatrix3}

theorem dot (hu : Band r u A) (hv : Band r v B) :
    Band r (fun p => u p ⬝ᵥ v p) (A * B) :=
  sum hu.pos (mul_nonneg hu.nonneg hv.nonneg) (fun i _ => (hu.apply i).mul (hv.apply i))

theorem mulVec (hM : Band r M A) (hv : Band r v B) :
    Band r (fun p => M p *ᵥ v p) (A * B) :=
  pi fun i => (pi (h := fun p => M p i) (hM.entry i)).dot hv

theorem matMul (hM : Band r M A) (hN : Band r N B) :
    Band r (fun p => M p * N p) (A * B) :=
  of_entry fun i j =>
    (pi (h := fun p => M p i) (hM.entry i)).dot
      (pi (h := fun p k => N p k j) (fun k => hN.entry k j))

theorem transpose (hM : Band r M A) : Band r (fun p => (M p)ᵀ) A :=
  of_entry fun i j => hM.entry j i

theorem cjac (hu : Band r u A) : Band r (jacobianWithin univ u) (r⁻¹ * A) :=
  of_entry fun i j => (hu.dirDerivWithin_asymptoticUnitVec j).apply i

theorem ccurl (hu : Band r u A) : Band r (ccurl univ u) (r⁻¹ * A) := by
  have h (i j) := ((hu.dirDerivWithin_asymptoticUnitVec i).apply j).sub
    ((hu.dirDerivWithin_asymptoticUnitVec j).apply i)
  refine pi fun i => ?_
  fin_cases i
  · exact h 1 2
  · exact h 2 0
  · exact h 0 1

end Band

end Band


variable {r s : 𝓡}

theorem mem_tube {p} : p ∈ tube s ↔ |p 0| ≤ s ∧ |p 1| ≤ s := Iff.rfl

theorem tube_mono (h : r ≤ s) : tube r ⊆ tube s :=
  Asymptotic.Wind.strip_mono h

theorem tube_closed : IsClosed (tube s) :=
  (isClosed_le (continuous_apply 0).abs continuous_const).inter
    (isClosed_le (continuous_apply 1).abs continuous_const)

theorem tube_nhds (h : r < s) {p} (hp : p ∈ tube r) : tube s ∈ 𝓝 p := by
  have h' (i : Fin 3) (hi : |p i| ≤ r) : ∀ᶠ q in 𝓝 p, |q i| ≤ s :=
    (continuous_apply i).abs.continuousAt (ge_mem_nhds (hi.trans_lt h))
  exact (h' _ hp.1).and (h' _ hp.2)

theorem tube_shift (p : AsymptoticVector3) (k : 𝓡) :
    p + k • asymptoticUnitVec 2 ∈ tube s ↔ p ∈ tube s := by
  rw [smul_asymptoticUnitVec_two]
  exact Asymptotic.Wind.shift_mem_strip_iff k

theorem tube_uniqueDiff (hs : 0 < s) : UniqueDiffOn 𝓡 (tube s) := by
  have : tube s = Set.pi {0, 1} (fun _ => Icc (-s) s) := by
    ext p
    simp [mem_tube, abs_le]
  rw [this]
  exact UniqueDiffOn.pi fun _ _ => col_uniqueDiffOn_Icc ((neg_neg_of_pos hs).trans hs)

/-- A longitudinal window suffices for periodic fields. -/
theorem window_rep {p} (hp : p ∈ tube s) :
    ∃ q ∈ tube s, q 2 ∈ Icc (0 : 𝓡) 1 ∧ ∃ k ∈ cInt, p = q + k • asymptoticUnitVec 2 := by
  refine ⟨p - cfloor (p 2) • asymptoticUnitVec 2, (tube_shift _ (cfloor (p 2))).mp (by simpa), ?_,
    cfloor (p 2), cfloor_mem _, by rw [sub_add_cancel]⟩
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, asymptoticUnitVec, Pi.single_eq_same, mul_one]
  exact ⟨sub_nonneg.mpr (cfloor_le _),
    sub_le_iff_le_add'.mpr (lt_cfloor_add_one _).le⟩

theorem kSet_window (s a b : 𝓡) :
    KSet {p | p ∈ tube s ∧ p 2 ∈ Icc a b} := by
  let f (x : 𝓡 × 𝓡 × 𝓡) : AsymptoticVector3 := ![x.1, x.2.1, x.2.2]
  have : {p | p ∈ tube s ∧ p 2 ∈ Icc a b} =
      f '' (Icc (-s) s ×ˢ Icc (-s) s ×ˢ Icc a b) := by
    apply Subset.antisymm
    · rintro p ⟨⟨h₀, h₁⟩, h₂⟩
      exact ⟨(p 0, p 1, p 2), ⟨abs_le.mp h₀, abs_le.mp h₁, h₂⟩, mk3_hor p⟩
    · rintro _ ⟨_, ⟨h₀, h₁, h₂⟩, rfl⟩
      exact ⟨⟨abs_le.mpr h₀, abs_le.mpr h₁⟩, h₂⟩
  rw [this]
  apply (kSet_Icc.prod (kSet_Icc.prod kSet_Icc)).image
  apply NearlyInternalOn.pi
  intro i
  fin_cases i
  · exact NearlyInternalOn.id.fst
  · exact NearlyInternalOn.id.snd.fst
  · exact NearlyInternalOn.id.snd.snd

variable {E : Type}

namespace InTube

variable [Zero E] {f : AsymptoticVector3 → E}

theorem eq_zero (hf : InTube f s) {p} (hp : p ∉ tube s) : f p = 0 :=
  by_contra fun h => hp (hf h)

theorem eventually_zero (hf : InTube f s) {p} (hp : p ∉ tube s) : f =ᶠ[𝓝 p] 0 :=
  (tube_closed.isOpen_compl.eventually_mem hp).mono fun _ h => hf.eq_zero h

theorem mono (hf : InTube f s) (h : s ≤ r) : InTube f r :=
  fun _ hp => tube_mono h (hf hp)

theorem of_zero (h : ∀ p ∉ tube s, f p = 0) : InTube f s :=
  fun _ hp => by_contra fun hn => hp (h _ hn)

end InTube

theorem kSet_image_tube {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
    [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
    {f : AsymptoticVector3 → E} (hf : NearlyInternalOn f (tube s))
    (hp : ∀ k ∈ cInt, Function.Periodic f (k • asymptoticUnitVec 2)) :
    KSet (f '' tube s) := by
  have e : f '' tube s = f '' {p | p ∈ tube s ∧ p 2 ∈ Icc (0 : 𝓡) 1} := by
    refine Subset.antisymm ?_ (image_mono (fun _ h => h.1))
    rintro _ ⟨p, hp', rfl⟩
    obtain ⟨q, hq, hq', k, hk, rfl⟩ := window_rep hp'
    exact ⟨q, ⟨hq, hq'⟩, (hp k hk q).symm⟩
  rw [e]
  exact (kSet_window ..).image (hf.mono (fun _ h => h.1))

/-! ## Chart basics -/

namespace Chart

variable {Y : Bool → AsymptoticVector3 → AsymptoticVector3}

theorem periodic_int (hY : Chart Y) (b) {k : 𝓡} (hk : k ∈ cInt) :
    Function.Periodic (Y b) (k • asymptoticUnitVec 2) :=
  periodic_cInt_smul (hY.reg b).ni (hY.periodic b) hk

theorem mem_image_iff {x} : x ∈ image Y s ↔ ∃ b, ∃ p ∈ tube s, Y b p = x :=
  mem_iUnion

theorem mem_image (Y : Bool → AsymptoticVector3 → AsymptoticVector3) (b) {p} (hp : p ∈ tube s) :
    Y b p ∈ image Y s :=
  mem_image_iff.mpr ⟨b, p, hp, rfl⟩

theorem image_kSet (hY : Chart Y) (s) : KSet (image Y s) := by
  exact KSet.iUnion fun b => kSet_image_tube ((hY.reg b).ni.mono (subset_univ (tube s)))
    (fun _ hk => hY.periodic_int b hk)

theorem bounded_image (hY : Chart Y) (s) : Bornology.IsBounded (image Y s) :=
  (hY.image_kSet s).isBounded

theorem closed_image (hY : Chart Y) (s) : IsClosed (image Y s) :=
  (hY.image_kSet s).isClosed

variable [Zero E] {f : Bool → AsymptoticVector3 → E}

theorem push_at (hY : Chart Y)
    (hf : ∀ b, ∀ k ∈ cInt, Function.Periodic (f b) (k • asymptoticUnitVec 2))
    (b) {p} (hp : p ∈ tube (17 / 20)) :
    push Y f (Y b p) = f b p := by
  have h := mem_image_iff.mp (mem_image Y b hp)
  rw [push, dite_eq_left h]
  suffices ∀ b' p', p' ∈ tube (17 / 20) ∧ Y b' p' = Y b p → f b' p' = f b p from
    this _ _ h.choose_spec.choose_spec
  intro b' p' h'
  have hle : (17 : 𝓡) / 20 ≤ 9 / 10 := by norm_num
  obtain ⟨hb, k, hk, he⟩ := hY.inj (tube_mono hle hp) (tube_mono hle h'.1) h'.2.symm
  rw [he, hb]
  exact hf b' k hk p

theorem push_zero {x} (hx : x ∉ image Y (17 / 20)) : push Y f x = 0 := by
  rw [push, dite_eq_right (mt mem_image_iff.mpr hx)]

theorem supp_push' (hf : ∀ b, tube (17 / 20) ∩ Function.support (f b) ⊆ tube s) :
    Function.support (push Y f) ⊆ image Y s := by
  intro x hx
  change push Y f x ≠ 0 at hx
  unfold push at hx
  split at hx
  next h =>
    have h' := h.choose_spec.choose_spec
    exact mem_image_iff.mpr ⟨_, _, hf _ ⟨h'.1, hx⟩, h'.2⟩
  next => exact False.elim (hx rfl)

theorem supp_push (hf : ∀ b, InTube (f b) s) :
    Function.support (push Y f) ⊆ image Y s :=
  supp_push' fun b _ hp => hf b hp.2

end Chart

end VorticityPreparation.LaunchDepth

end

end OAI.MathematicalPhysics.NavierStokes
