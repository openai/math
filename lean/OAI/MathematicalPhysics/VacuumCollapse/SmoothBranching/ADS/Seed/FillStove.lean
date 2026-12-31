module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.FillFurnace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Patch.CommonPatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Change.ChangeAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Furnace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Direct.Tilt

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Kit
import Mathlib.Analysis.Matrix.PosDef

/-!
# Constraint repair in the seed

* A common step solving the constraints with residual columns for
  internal families of data. With support, parity and jet estimates.
* Repair at a bolt (input through an approximately compatible
  spacetime field).
* Ball implantation: given the infalling annular data with a prescribed
  leading tail, vary its four knobs and repair at the successful moment
  choice to get pinning data.

The moment argument itself is in `Finder`. Compare ADS seed etc.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open Ultra.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open Set Function Filter Ultra Patch Constraint
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

local notation "X" => V 3
local notation "M" => Mat 3 3

/-!
# Constraint repair in the seed, common machinery

Given an internal family of initial data through a compactum, with low derivative
control of errors and plateau-then-steady-growth bounds on high derivatives, repair
an error restricted to a patching region, smoothly supported there.

* `Repair` inputs.
* `Repair.solve` repair the data, with support, parity, residual column statements,
  and control in essentially the same sense as the inputs.

Both the Euclidean implantation and the pinned repair will fit this.
-/

section

variable {P : Type} [TopologicalSpace P]

def Clear (u : Data) (x : X) : Prop :=
  ContDiffAt ℝ ∞ u x ∧ u.ValidAt x

structure Repair (D K : Set X) (w : Data) (S : Submodule ℝ Source)
    (T σ Λ : Hy ℝ) (v : Hy (P → Data)) : Prop where
  region : Region D
  compact : IsCompact K
  sub : D ⊆ interior K
  anchor : ∀ᶠ x in 𝓝ˢ K, Clear w x
  detects : Detects 0 w D S
  high : 1 ≲ T
  tiny : σ ≺ 1
  cosmo : Λ ≺ 1
  valid (p : Hy P) (x : Hy X) : Ev (x ∈ K) → Around p x fun q y => (v q).ValidAt y
  paired (p : Hy P) (x : Hy X) : Ev (x ∈ K) → ∃ r, Paired 4500 10 T r v (fun _ => w) p x
  residual (p : Hy P) (x : Hy X) : Ev (x ∈ D) → JetAt .base 4400 σ (Res Λ (v p)) x
  seam (p : Hy P) (x : Hy X) : Ev (x ∈ D) → Around p x fun q y => y ∉ D → Res Λ (v q) y = 0

structure Repaired (D K : Set X) (w : Data) (S : Submodule ℝ Source)
    (T σ Λ : Hy ℝ) (v d : Hy (P → Data)) : Prop where
  valid (p : Hy P) (x : Hy X) : Ev (x ∈ K) → Around p x fun q y => (d q).ValidAt y
  paired (p : Hy P) (x : Hy X) : Ev (x ∈ K) → Paired 4200 4200 T σ d v p x
  exterior : Ev (∀ x ∉ D, ∀ p, d p x = v p x)
  col : Ev (∀ p, D.indicator (Res Λ (d p)) ∈ S)
  seam (p : Hy P) (x : Hy X) : Ev (x ∈ D) → Around p x fun q y => y ∉ D → Res Λ (d q) y = 0
  even : Central D → Central K → EqOn (mirror w) w K → (∀ g ∈ S, mirrorS g ∈ S) →
    Ev (∀ p, EqOn (mirror (v p)) (v p) K → mirror (d p - v p) = d p - v p)

/-! ## Pointwise prerequisites of a substitution

We mark a property "assured" when it holds through the point and also at
every shadow. This is how we apply fixed smooth operations restricted to
domains such as positive matrices.
-/

variable {p : Hy P} {x : Hy X}
variable {k l : ℕ} {T σ : Hy ℝ}

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f g : Hy (P → X → E)}

structure Assured (p : Hy P) (x : Hy X) (f : Hy (P → X → E)) (W : E → Prop) : Prop where
  around : Around p x fun q y => W (f q y)
  shadow {z} : Near (𝓝 z) (f p x) → W z

variable {W : E → Prop} {u : E → F}

theorem Hearth.assured {z : E} (h : Hearth k T f p x)
    (hz : Near (𝓝 z) (f p x)) (hw : ∀ᶠ a in 𝓝 z, W a) :
    Assured p x f W :=
  ⟨h.halo hz hw, fun hz' => hz.unique hz' ▸ hw.self_of_nhds⟩

theorem Hearth.after [FiniteDimensional ℝ E] (h : Hearth k T f p x)
    (hw : Assured p x f W) (hu : ∀ z, W z → ContDiffAt ℝ ∞ u z) :
    Hearth k T (fun q y => u (f q y)) p x := by
  let := FiniteDimensional.proper_real E
  obtain ⟨_, hz⟩ := h.exists_near
  exact h.post_of_cd hz (hu _ (hw.shadow hz)) (hw.around.mono fun _ _ => hu _)

theorem Paired.after [FiniteDimensional ℝ E] (h : Paired k l T σ f g p x)
    (hw : Assured p x f W) (hw' : Assured p x g W) (hu : ∀ z, W z → ContDiffAt ℝ ∞ u z) :
    Paired k l T σ (fun q y => u (f q y)) (fun q y => u (g q y)) p x := by
  let := FiniteDimensional.proper_real E
  obtain ⟨_, hz⟩ := h.right.exists_near
  exact h.post_of_cd hz (hu _ (hw'.shadow hz)) (hw.around.mono fun _ _ => hu _)
    (hw'.around.mono fun _ _ => hu _)

namespace Assured
omit [NormedSpace ℝ E] [NormedSpace ℝ F]
variable {v : Hy (P → X → F)}

theorem fst (h : Assured p x f W) :
    Assured p x (fun q y => (f q y, v q y)) (fun z => W z.1) :=
  ⟨h.around, fun hz => h.shadow hz.fst⟩

theorem snd (h : Assured p x f W) :
    Assured p x (fun q y => (v q y, f q y)) (fun z => W z.2) :=
  ⟨h.around, fun hz => h.shadow hz.snd⟩

end Assured

open Patch.Secant

def trace3 : (X →L[ℝ] E) →L[ℝ] (Fin 3 → E) :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.apply ℝ E (Pi.single i 1))

theorem Paired.parts3 (h : Paired (k + 1) (l + 1) T σ f g p x) :
    Paired k l T σ (fun q => CEFE.parts3 (f q)) (fun q => CEFE.parts3 (g q)) p x :=
  h.fderiv.map trace3

theorem Paired.step (h : Paired (k + 1) (l + 1) T σ f g p x) :
    Paired k l T σ f g p x :=
  h.of_le (Nat.le_succ _) (Nat.le_succ _) (Nat.le_of_succ_le_succ h.le)

theorem Paired.spJet (h : Paired (k + 1) (l + 1) T σ f g p x) :
    Paired k l T σ (fun q => j (f q)) (fun q => j (g q)) p x :=
  h.step.prodMk h.parts3

theorem Assured.spJet (h : Assured p x f W) :
    Assured p x (fun q => j (f q)) (fun z => W z.1) :=
  h.fst

end

/-! ## The residual -/

def Valid (v : M × M) : Prop := v.1.PosDef ∧ v.2.IsSymm

theorem valid_iff {d : Data} {y} : Valid (d y) ↔ d.ValidAt y :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.pos, h.symm⟩⟩

theorem good_iff {U} {d : Data} (ho : IsOpen U) :
    Good U d ↔ ∀ y ∈ U, Clear d y :=
  ⟨fun h _ hy => ⟨h.cd ho hy, h.valid _ hy⟩,
    fun h => ⟨fun y hy => (h y hy).1.contDiffWithinAt, fun y hy => (h y hy).2⟩⟩

open Patch.Secant
variable {v v' : Hy (P → Data)} {Λ : Hy ℝ}

theorem Hearth.eval [Change.API] (h : Hearth k T v p x)
    (ha : Assured p x v Valid) (Λ : Hy ℝ) :
    Around p x fun q y => Secant.eval (Λ, j (j (v q)) y) = Res Λ (v q) y := by
  around [(h.cd.and ha.around).hood] with i q y clear
  obtain ⟨_, hs, ho, hy⟩ := mem_nhds_iff.mp clear
  exact eval_j Λ ((good_iff ho).mpr (fun _ hz => ⟨(hs hz).1, valid_iff.mp (hs hz).2⟩)) ho hy

theorem Paired.res [Change.API] (h : Paired (k + 2) (l + 2) T σ v v' p x)
    (ha : Assured p x v Valid) (ha' : Assured p x v' Valid) (hl : Λ ≲ 1) :
    Paired k l T σ (fun q => Res Λ (v q)) (fun q => Res Λ (v' q)) p x := by
  have ht := h.spJet.spJet
  have hb : ‖Λ‖ ≲ 1 := by simpa using hl.abs
  exact (((Paired.refl ht.toTemper (.constant h.high hb)).prodMk ht).after
    ha.spJet.spJet.snd ha'.spJet.spJet.snd (fun z hz => eval_cd z hz.1.det_pos)).congr
    (h.left.eval ha Λ) (h.right.eval ha' Λ)

theorem Paired.transfer (h : Paired k l T σ v v' p x) (ha : Assured p x v Valid)
    (hb : Around p x fun q y => (v' q).ValidAt y) :
    Assured p x v' Valid :=
  ⟨hb.mono (fun _ _ => valid_iff.mpr), fun hz => ha.shadow (h.symm.near hz)⟩

/-! ## The repair -/

variable {D K : Set X} {w : Data} {S : Submodule ℝ Source}

theorem Around.outside {D : Set X} (hc : IsClosed D) (hx : ¬ Ev (x ∈ D)) :
    Around p x fun _ y => y ∉ D :=
  .snd ((ev_not.mpr hx).mono fun hx => hc.isOpen_compl.mem_nhds hx)

namespace Repair
variable (h : Repair D K w S T σ Λ v)
include h

theorem base {x : X} (hx : x ∈ K) : Clear w x :=
  (h.anchor.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds

theorem good : Good (interior K) w :=
  (good_iff isOpen_interior).mpr fun _ hx => h.base (interior_subset hx)

theorem into : D ⊆ K := h.sub.trans interior_subset

theorem hearth (hx : Ev (x ∈ K)) : Hearth 4500 T v p x :=
  (h.paired p x hx).choose_spec.left

theorem assured (hx : Ev (x ∈ K)) : Assured p x v Valid := by
  constructor
  · exact (h.valid p x hx).mono fun _ _ => valid_iff.mpr
  obtain ⟨a, ha, ha'⟩ := h.compact.exists_near hx
  intro z hz
  rw [((h.paired p x hx).choose_spec.near hz).unique (ha'.map_nhds (h.base ha).1.continuousAt)]
  exact valid_iff.mpr (h.base ha).2

theorem hearth_res [Change.API] (hx : Ev (x ∈ K)) :
    Hearth 4400 T (fun q => Res Λ (v q)) p x :=
  ((Paired.refl ⟨h.high, h.tiny, le_rfl⟩ ((h.hearth hx).of_le (show 4400 + 2 ≤ _ by decide))).res
    (h.assured hx) (h.assured hx) h.cosmo.bound).left

def ask (D : Set X) (Λ : ℝ) (v : Data) : Source := -(D.indicator (Res Λ v))
local notation "demand" => (fun q => ask D Λ (v q))

theorem ask_pair [Change.API] (p : Hy P) (x : Hy X) :
    Paired 4400 4400 T σ demand 0 p x := by
  have hr := Paired.refl (l := 4400) ⟨h.high, h.tiny, le_rfl⟩
    (Hearth.zero (F := ℝ × X) (p := p) (x := x) h.high)
  by_cases hx : Ev (x ∈ D)
  · have hp : Paired 4400 4400 T σ (fun q => Res Λ (v q)) 0 p x :=
      ⟨hr.toTemper, h.hearth_res (hx.mono fun hx => h.into hx), hr.right,
        by simpa using h.residual p x hx⟩
    refine (hr.sub hp).congr ?_ (.of_forall fun _ _ => sub_self _)
    around [h.seam p x hx] with i q y seam
    simp only [zero_sub, ask, Pi.neg_apply]
    congr 1
    by_cases hy : y ∈ D
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy, seam hy]
  · refine hr.congr_left ?_
    around [Around.outside h.region.compact.isClosed hx] with i q y hy
    simp [ask, hy]

variable [Change.API] {δ : ℝ} {corr : Patch.Map}

theorem ask_jet (p : Hy P) (x : Hy X) :
    JetAt .base 4400 σ (ask D Λ (v p)) x := by simpa using (h.ask_pair p x).diff

local notation "Sm" => (fun q => Small 0 w D (interior K) δ Λ (v q) (ask D Λ (v q)))

theorem small (hδ : 0 < δ) (p : Hy P) : Ev (Sm p) := by
  have low : Ev (PDE.CBall 10 univ (ask D Λ (v p)) δ) :=
    cBall_small (fun x _ => (h.ask_jet p x).of_le (.of_forall (by intro; decide)))
      (Budget.strict_base.mpr h.tiny) hδ
  have smooth : Ev (∀ x, ContDiffAt ℝ ∞ (ask D Λ (v p)) x) :=
    ev_forall.mpr fun x => (h.ask_pair p x).left.cd.center
  have near : Ev (∀ x ∈ interior K, Clear (v p) x ∧ jnorm 10 (v p - w) x ≤ δ) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    have hx' : Ev (x ∈ K) := hx.mono fun hx => interior_subset hx
    obtain ⟨_, hr⟩ := h.paired p x hx'
    filter_upwards [hr.small.lt_mul hδ, hr.left.cd.center, (h.valid p x hx').center]
      with _ h1 h2 h3
    rw [abs_one, mul_one] at h1
    exact ⟨⟨h2, h3⟩, (le_abs_self _).trans h1.le⟩
  filter_upwards [near, low, smooth, h.cosmo.lt_mul hδ] with _ near low smooth cosmo
  rw [abs_one, mul_one] at cosmo
  refine ⟨by rw [sub_zero]; exact cosmo.le,
    (good_iff isOpen_interior).mpr (fun x hx => (near x hx).1),
    ⟨hδ.le, ?_, fun x hx => (near x hx).2⟩, contDiff_iff_contDiffAt.mpr smooth, ?_, low⟩
  · exact fun x hx => ((near x hx).1.1.sub (h.good.cd isOpen_interior hx)).of_le (by decide)
  · intro x hx
    by_contra hh
    exact hx (by simp [ask, hh])

variable (hδ : 0 < δ) (hs : Solves 0 w D (interior K) S δ corr)
local notation "changeV" => (fun q => corr Λ (v q) (ask D Λ (v q)))

include hδ
theorem small_all : Ev (∀ p, Sm p) := ev_forall.mpr (h.small hδ)

include hs
theorem runs : Ev (Runs changeV univ) := by
  have hv : Ev (∀ p x, x ∈ K → TendsCAt ∞ (𝓝 p) v (v p) x) :=
    ev_forall.mpr fun p => ev_forall.mpr fun _ => ev_imp.mpr fun hx => (h.hearth hx).runs.tends
  have hf : Ev (∀ p x, TendsCAt ∞ (𝓝 p) demand (demand p) x) :=
    ev_forall.mpr fun p => ev_forall.mpr fun x => (h.ask_pair p x).left.runs.tends
  filter_upwards [hv, hf, h.small_all hδ] with i hv hf sm
  have hk := closure_minimal interior_subset h.compact.isClosed
  refine Eventually.of_forall fun x p => hs.tendsCOn le_rfl h.region.compact
    (h.compact.of_isClosed_subset isClosed_closure hk) (fun _ hy => (h.base (hk hy)).1)
    (Eventually.of_forall sm) (sm p) tendsto_const_nhds
    (fun y hy => ?_) (fun y _ => ?_) x (mem_univ x)
  · rw [show (∞ : ℕ∞ω) + 10 = ∞ by decide]
    exact hv p y (hk hy)
  · rw [show (∞ : ℕ∞ω) + 10 = ∞ by decide]
    exact hf p y

omit hδ hs [Change.API] in
theorem difference (p : Hy P) (x : Hy X) (hx : Ev (x ∈ interior K)) :
    SteadyAt 4500 T (v p - w) x := by
  obtain ⟨_, hr⟩ := h.paired p x (hx.mono fun hx => interior_subset hx)
  exact (hr.left.sub hr.right).steady

theorem steady (p : Hy P) (x : Hy X) : SteadyAt 4200 T (changeV p) x := by
  intro m
  have demand_hi (y : Hy X) :
      JetAt .base (4200 + m + 10) (T ^ m) (demand p) y :=
    ((h.ask_pair p y).left.steady m).of_le (.of_forall (by intro; omega))
  obtain ⟨C, _, hc⟩ := hs.estimate (4200 + m)
  have hq : 1 ≲[Budget.base] (T ^ m) := by
    simpa using (Budget.bound_base.mpr h.high).pow m
  simpa only [mul_one] using bound_jet (a := 1) (.of_forall hs) (.of_forall hc)
    (Budget.base.const _) (h.small hδ p) hq
    (fun y hy => (h.difference p y hy m).of_le (.of_forall (by intro; omega)))
    demand_hi
    (fun y => (h.ask_pair p y).left.jet.of_le (.of_forall (by intro; decide)))
    (by simpa using demand_hi)
    x

theorem jet (p : Hy P) (x : Hy X) : JetAt .base 4200 σ (changeV p) x :=
  hs.jet (h.small hδ p) (Budget.bound_base.mpr h.tiny.bound)
    (fun y hy => (h.difference p y hy).low.of_le (.of_forall (by intro; decide)))
    (fun y => (h.ask_jet p y).of_le (.of_forall (by intro; decide))) x

local notation "output" => (fun q => v q + changeV q)

theorem close (p : Hy P) (x : Hy X) (hx : Ev (x ∈ K)) :
    Paired 4200 4200 T σ output v p x :=
  let hd : Hearth 4200 T changeV p x :=
    ⟨h.high, .of_runs (h.runs hδ hs) (.of_forall (mem_univ _)), h.steady hδ hs p x⟩
  let hv := (h.hearth (p := p) hx).of_le (show 4200 ≤ _ by decide)
  ⟨⟨h.high, h.tiny, le_rfl⟩, hv.add hd, hv,
    by simpa only [Pi.add_apply, add_sub_cancel_left] using h.jet hδ hs p x⟩

theorem exterior : Ev (∀ x ∉ D, ∀ q, output q x = v q x) :=
  (h.small_all hδ).mono fun sm _ hx q =>
    add_eq_left.mpr (not_not.mp fun hne => hx (hs.supp (sm q) hne))

theorem col : Ev (∀ q, D.indicator (Res Λ (output q)) ∈ S) := by
  filter_upwards [h.small_all hδ] with i sm q
  have hc := hs.col (sm q)
  convert hc using 1
  ext1 y
  by_cases hy : y ∈ D
  · simp only [Pi.sub_apply, ask, Pi.neg_apply, indicator_of_mem hy, sub_neg_eq_add,
      sub_add_cancel]
  · rw [indicator_of_notMem hy]
    exact (not_not.mp fun hh =>
      hy (interior_subset ((h.detects.cols _ hc).2 (subset_tsupport _ hh)))).symm

variable [SecondAPI] [Patch.API]

section
omit h hδ hs [Change.API]
theorem even_indicator {U : Set X} (Λ : ℝ) (hc : Central D) (hu : IsOpen U)
    (hd : D ⊆ U) {d : Data} (hv : Good U d) (he : EqOn (mirror d) d U) :
    mirrorS (D.indicator (Res Λ d)) = D.indicator (Res Λ d) := by
  funext x
  by_cases hx : x ∈ D
  · have hmx := hc hx
    simp only [mirrorS, turnS, indicator_of_mem hx, indicator_of_mem hmx]
    exact (Patch.API.res_mirror Λ hu hv (x := x) (hd hmx)).symm.trans
      (res_congr Λ (he.eventuallyEq_of_mem (hu.mem_nhds (hd hx))))
  · have hmx : -x ∉ D := fun hg => hx (by simpa using hc hg)
    simp [mirrorS, turnS, hx, hmx]

theorem even_ask {U : Set X} (Λ : ℝ) (hc : Central D) (hu : IsOpen U)
    (hd : D ⊆ U) {d : Data} (hv : Good U d) (he : EqOn (mirror d) d U) :
    mirrorS (ask D Λ d) = ask D Λ d :=
  congrArg Neg.neg (even_indicator Λ hc hu hd hv he)

end

omit hδ hs
theorem solve : ∃ d, Repaired D K w S T σ Λ v d := by
  obtain ⟨δ, hδ, c, hs⟩ := Patch.API.solve h.region isOpen_interior h.sub h.good h.detects
  refine ⟨_, ?_, h.close hδ hs, h.exterior hδ hs, h.col hδ hs, ?_, ?_⟩
  · intro p x hx
    around [h.valid p x hx] using [h.small_all hδ, h.exterior hδ hs] with i q y valid sm ext
    by_cases hy : y ∈ D
    · exact (hs.good (sm q)).valid y (h.sub hy)
    · exact valid.congr (ext y hy q)
  · intro p x hx
    around [h.seam p x hx] using [h.exterior hδ hs] with i q y seam ext
    intro hy
    refine (res_congr Λ ?_).trans (seam hy)
    filter_upwards [h.region.compact.isClosed.isOpen_compl.mem_nhds hy] with z hz
      using ext z hz q
  · intro hd hk hw hS
    filter_upwards [h.small_all hδ] with i sm q he
    rw [add_sub_cancel_left]
    have he' := he.mono interior_subset
    exact hs.mirror_eq (sm q) hd hk.interior (hw.mono interior_subset) hS he'
      (even_ask Λ hd isOpen_interior h.sub (sm q).good he')

end Repair

end

/-!
# Patching seed data at a bolt

This section proves the patch step. The input satisfies the constraints
approximately, and exactly on a collar. We read ordinary Cauchy data
there and inside, use supported constraint repair, and relift in the
same gauge. A fixed adjoint pin serves for the whole operation.
-/

section
open SmoothBranching.Extensions

open CEFE
open Cartan (IsGauge)

variable {P : Type} [TopologicalSpace P] {p : Hy P} {x : Hy X}
variable {k l : ℕ} {T σ : Hy ℝ}

section
variable {u u' : Hy (P → X → RawSp)} {d d' : Hy (P → Data)}
variable [InitialAPI]

theorem Paired.select_sp (h : Paired (k + 1) (l + 1) T σ u u' p x)
    (ha : Assured p x u RawSp.Inside) (ha' : Assured p x u' RawSp.Inside) :
    Paired k l T σ (fun q => selector (u q)) (fun q => selector (u' q)) p x :=
  h.spJet.after ha.spJet ha'.spJet (fun z hz => cd_selectorSlot hz z.2)

/-- Including cosmological parameter dependence. -/
def aSlot (z : (M × M) × Sp3 M × ℝ) := admASlot z.2.2 z.1.1 z.1.2 z.2.1

theorem aSlot_cd (z) (hz : Valid z.1) : ContDiffAt ℝ ∞ aSlot z := by
  have hl := (cd_admLeg (k := ∞) hz.1).comp z contDiffAt_fst.fst
  have hg := (cd_admGamma (k := ∞) hz.1 _ _).comp z
    (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.prodMk contDiffAt_snd.fst))
  refine contDiffAt_pi.mpr fun i => ?_
  have li := contDiffAt_pi.mp hl i
  exact contDiffAt_const.prodMk (li.prodMk
    (((contDiffAt_snd.snd.div_const 2).neg.smul li).prodMk (contDiffAt_pi.mp hg i)))

def fromA (z : ℝ × SpJet (Sp3 TAlg)) := admFromA z.1 z.2.1 z.2.2

theorem fromA_cd (z) : ContDiffAt ℝ ∞ fromA z :=
  (contDiffAt_const.prodMk (contDiffAt_const.prodMk (contDiffAt_fst.div_const 2))).prodMk
    ((cd_admFromA 0).contDiffAt.comp z contDiffAt_snd).snd

variable {κ κ' : Hy ℝ}

theorem Paired.admA (h : Paired (k + 1) (l + 1) T σ d d' p x)
    (hd : Assured p x d Valid) (hd' : Assured p x d' Valid)
    (hc : Paired k l T σ (fun _ _ => κ) (fun _ _ => κ') p x) :
    Paired k l T σ (fun q => CEFE.admA κ (d q)) (fun q => CEFE.admA κ' (d' q)) p x :=
  (h.step.prodMk (((h.map (ContinuousLinearMap.fst ℝ M M)).parts3).prodMk hc)).after
    hd.fst hd'.fst aSlot_cd

omit [InitialAPI] in
theorem Assured.any {E : Type} [NormedAddCommGroup E] {f : Hy (P → X → E)} :
    Assured p x f (fun _ => True) :=
  ⟨.of_forall (fun _ _ => trivial), fun _ => trivial⟩

theorem Paired.adm (h : Paired (k + 2) (l + 2) T σ d d' p x)
    (hd : Assured p x d Valid) (hd' : Assured p x d' Valid)
    (hc : Paired (k + 1) (l + 1) T σ (fun _ _ => κ) (fun _ _ => κ') p x) :
    Paired k l T σ (fun q => CEFE.adm κ (d q)) (fun q => CEFE.adm κ' (d' q)) p x :=
  (hc.step.prodMk (h.admA hd hd' hc).spJet).after .any .any fun z _ => fromA_cd z

def gBack (z : RawSp) := (physicalGauge z)⁻¹

theorem gBack_gauge {z : RawSp} (hz : z.Inside) : IsGauge (gBack z) :=
  (physicalGauge_future hz).gauge.inv

theorem gBack_cd (z) (hz : z.Inside) : ContDiffAt ℝ ∞ gBack z :=
  (cd_physicalGauge hz).matrix_inv (physicalGauge_future hz).gauge.det_ne

def relift (κ : ℝ) (u : X → RawSp) (d : Data) : X → RawSp :=
  gaugeSp (adm κ d) fun y => gBack (u y)

theorem Paired.relift (h : Paired (k + 2) (l + 2) T σ d d' p x)
    (hd : Assured p x d Valid) (hd' : Assured p x d' Valid)
    (hu : Hearth (k + 1) T u p x) (ha : Assured p x u RawSp.Inside)
    (hc : Paired (k + 1) (l + 1) T σ (fun _ _ => κ) (fun _ _ => κ') p x) :
    Paired k l T σ (fun q => relift κ (u q) (d q)) (fun q => relift κ' (u q) (d' q)) p x := by
  have pu := Paired.refl hc.toTemper hu

  have pg := pu.after ha ha gBack_cd
  have gg : Assured p x (fun q y => gBack (u q y)) IsGauge := by
    refine ⟨ha.around.mono (fun _ _ => gBack_gauge), ?_⟩
    intro z hz
    let := FiniteDimensional.proper_real RawSp
    obtain ⟨_, hn⟩ := hu.exists_near
    rw [hz.unique (hn.map_nhds (gBack_cd _ (ha.shadow hn)).continuousAt)]
    exact gBack_gauge (ha.shadow hn)
  exact (pg.step.prodMk (pg.parts3.prodMk (h.adm hd hd' hc))).after gg.fst gg.fst
    (fun z hz => cd_gaugeSpAt _ hz z.2.1 z.2.2)

end

/-- Smallness transfer through a smooth map vanishing at zero in the last
argument. -/
theorem Hearth.feed {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Hy (P → X → E)} {r : Hy (X → F)} {W : E → Prop} {g : E × F → G}
    (h : Hearth k T f p x) (ha : Assured p x f W)
    (hr : JetAt .base k σ r x) (hs : σ ≺ 1)
    (hg : ∀ z, W z → ContDiffAt ℝ ∞ g (z, 0) ∧ g (z, 0) = 0) :
    JetAt .base k σ (fun y => g (f p y, r y)) x := by
  let := FiniteDimensional.proper_real E
  obtain ⟨z, hz⟩ := h.exists_near
  have hc := (hg z (ha.shadow hz)).1
  have hn : Near (𝓝 0) (r x) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (near_zero_iff.mpr ((Budget.bound_base.mp hr.val).trans_strict hs))
  have hp : PairAt .base k σ r (fun _ => 0) x x :=
    .of_right .zero (Budget.bound_base.mpr hs.bound) (by simpa)
  have ht := (PairAt.refl h.jet).prodMk hp
  refine ((PairAt.of_near (hc.of_le ?_) (hz.prodMk hn)
    (hz.prodMk (.const 0)) ht.val).comp (x := x) (y := x) ht).sub_jet.congr ?_
  · exact WithTop.coe_le_coe.mpr le_top
  · filter_upwards [ha.around.slice] with _ ha
    filter_upwards [ha] with y hy
    rw [(hg _ hy).2, sub_zero]

section
variable [InitialAPI] {u : Hy (P → X → RawSp)}

theorem Hearth.select_err (hu : Hearth (k + 2) T u p x) (ha : Assured p x u RawSp.Inside)
    (hr : JetAt .base k σ (selectorResidual 0 (u p)) x) (hs : σ ≺ 1) :
    JetAt .base k σ (selectorErrors 0 (u p)) x := by
  obtain ⟨g, hg, he⟩ := selector_estimate 0
  have hh := (Paired.refl ⟨hu.high, hs, le_rfl⟩ hu).spJet.spJet.left
  refine (hh.feed ha.spJet.spJet hr hs (g := g)
    (fun z hz => ⟨(hg z hz).1 _, (hg z hz).2⟩)).congr ?_
  filter_upwards [(hu.cd.and ha.around).slice] with _ h
  filter_upwards [h] with _ hy
  exact he (hy.1.of_le (by decide)) hy.2

end

open scoped _root_.Matrix

def weight (z : (M × M) × (ℝ × X)) : ℝ × X :=
  (-z.1.1.det * z.2.1, z.1.1⁻¹ *ᵥ z.2.2)

theorem weight_cd (z) (hz : Valid z) :
    ContDiffAt ℝ ∞ weight (z, 0) ∧ weight (z, 0) = 0 :=
  ⟨(contDiffAt_fst.fst.matrix_det.neg.mul contDiffAt_snd.fst).prodMk
    ((contDiffAt_fst.fst.matrix_inv hz.1.det_pos.ne').matrix_mulVec contDiffAt_snd.snd),
    by simp [weight]⟩

/-! ## At the footprint -/

namespace Footprint
open Overlay

structure Inputs (w : V 4 → Raw) (D : Deck) (B : Hy Basin) (σ T κ : Hy ℝ)
    (z : Hy (P → V 4 → Raw)) (r : ℝ) : Prop where
  bolt : Bolt w
  ink : Ink D B σ T κ z
  gate : Patchable D B σ κ z r w

def disk (r : ℝ) := {y : X | rad y ≤ r}

theorem disk_region {r : ℝ} (hr : 0 < r) : Region (disk r) := by
  have : disk r = shell 0 r :=
    ext fun y => ((and_iff_right (rad_nonneg y)).symm)
  rw [this]
  exact region_shell hr hr

theorem disk_in {r : ℝ} {y : X} (h : rad y < r) : y ∈ interior (disk r) :=
  mem_interior_iff_mem_nhds.mpr
    (continuous_rad.continuousAt.eventually (ge_mem_nhds h))

theorem foot_compact : IsCompact foot :=
  (disk_region (show 0 < 0.29 by norm_num)).compact

theorem slab_iff (y : X) : tx 0 y ∈ slab ↔ y ∈ foot := by
  norm_num [slab, R, foot]

theorem cyl_iff {B : Basin} (hb : B.Admissible) (y : X) : tx 0 y ∈ B.cyl ↔ y ∈ foot := by
  simp [Basin.cyl, slab_iff, le_trans (by norm_num : (0 : ℝ) ≤ 0.03) hb.top.1]

theorem slice : Continuous (tx 0 : X → V 4) :=
  continuous_const.tx continuous_id

namespace Inputs

variable {κ : Hy ℝ} {w : V 4 → Raw} {D : Deck} {B : Hy Basin}
variable {z : Hy (P → V 4 → Raw)} {r : ℝ} (h : Inputs w D B σ T κ z r)
include h

local notation "base" => cutSp w 0
local notation "cut" => (fun q => cutSp (z q) 0)
local notation "dataV" => (fun q => selector (cut q))
local notation "cosm" => (-3 * κ)

theorem region : Region (disk r) :=
  disk_region ((by norm_num : (0 : ℝ) < 0.1).trans_le h.gate.radius.1)

theorem sub : disk r ⊆ interior foot :=
  fun _ hy => disk_in (lt_of_le_of_lt (le_trans hy h.gate.radius.2) (by norm_num))

theorem high : 1 ≲ T := .of_le (.of_forall zero_le_one) h.ink.one_le

theorem cosmo : cosm ≲ σ := by simpa using (Bound.const (-3)).mul h.gate.cosmo

theorem const_pair (k : ℕ) :
    Paired k k T σ (fun _ _ => κ) (fun _ _ => 0) p x := by
  have hb : ‖κ‖ ≲ σ := by simpa using h.gate.cosmo.abs
  refine ⟨⟨h.high, h.ink.small, le_rfl⟩, .constant h.high (hb.trans h.ink.small.bound),
    .zero h.high, ?_⟩
  simp only [sub_zero]
  exact .const (Budget.bound_base.mpr hb)

theorem ref_good {y : X} (hy : y ∈ foot) :
    ∀ᶠ y in 𝓝 y, ContDiffAt ℝ ∞ base y ∧ (base y).Inside := by
  have hs := h.bolt.solves.filter_mono (nhds_le_nhdsSet ((slab_iff _).mpr hy))
  filter_upwards [slice.continuousAt.eventually hs,
    h.bolt.omega.filter_mono (nhds_le_nhdsSet hy)] with y hs ho
  exact ⟨cd_cutSp hs.cd, hs.thread.toTimeFrame.spacelike, ne_zero_of_eq_one ho⟩

section
variable (hx : Ev (x ∈ foot))
include hx

theorem cyl : Ev (tx 0 x ∈ B.cyl) := by
  filter_upwards [h.ink.fits, hx] with i hf hx using (cyl_iff hf.admissible _).mpr hx

theorem slice_heat : Hearth 5000 T (fun _ => tx 0) p x := by
  obtain ⟨y, _, hz⟩ := foot_compact.exists_near hx
  exact .fixed h.high hz (.of_forall fun _ => contDiffAt_const.tx contDiffAt_id)

theorem raw : Hearth 5000 T z p (tx 0 x) :=
  ⟨h.high, .of_runs (h.ink.fits.mono fun hf => hf.runs) (h.cyl hx), h.ink.steady p _ (h.cyl hx)⟩

theorem heat : Hearth 5000 T cut p x :=
  ((h.raw hx).comp (h.slice_heat hx) (by decide)).map rawSpCL

theorem near_base : ∃ r, Paired 5000 100 T r cut (fun _ => base) p x := by
  obtain ⟨y, hy, hz⟩ := foot_compact.exists_near hx
  have hr : Hearth 5000 T (fun _ => base) p x :=
    .fixed h.high hz ((h.ref_good hy).mono fun _ hy => hy.1)
  refine ⟨_, ⟨h.high, h.gate.near p _ hx, by decide⟩, h.heat hx, hr,
    ⟨?_, Budget.Bound.refl _⟩⟩
  exact (((h.heat hx).sub hr).of_le (by decide)).jet.cd

variable [InitialAPI]

theorem inside_two :
    Assured p x cut RawSp.Inside ∧ Assured p x (fun _ => base) RawSp.Inside := by
  obtain ⟨y, hy, hz⟩ := foot_compact.exists_near hx
  obtain ⟨_, hp⟩ := h.near_base (p := p) hx
  have hg := (h.ref_good hy).self_of_nhds
  have hz' := hz.map_nhds hg.1.continuousAt
  have hi : ∀ᶠ z in 𝓝 (base y), z.Inside := open_inside.mem_nhds hg.2
  exact ⟨hp.left.assured (hp.symm.near hz') hi, hp.right.assured hz' hi⟩

theorem inside : Assured p x cut RawSp.Inside := (h.inside_two hx).1

theorem valid : Around p x fun q y => (dataV q).ValidAt y := by
  around [(h.heat hx).cd, (h.inside hx).around] with i q y cd hin
  exact (cd_selector (k := ∞) (cd.of_le (by decide)) hin).valid.self_of_nhds

theorem near_v :
    ∃ r, Paired 4500 10 T r dataV (fun _ => selector base) p x := by
  obtain ⟨_, hp⟩ := h.near_base (p := p) hx
  obtain ⟨hi, hi'⟩ := h.inside_two (p := p) hx
  exact ⟨_, (hp.select_sp hi hi').of_le (by decide) (by decide) (by decide)⟩

end

theorem anchor [InitialAPI] :
    ∀ᶠ y in 𝓝ˢ foot, Clear (selector base) y := by
  refine eventually_nhdsSet_iff_forall.mpr fun y hy => ?_
  filter_upwards [h.ref_good hy] with y hg
  have hd := cd_selector (k := ∞) (hg.1.of_le (by decide)) hg.2
  exact ⟨hd.cd, hd.valid.self_of_nhds⟩

theorem detects [Patch.API] [InitialAPI] : Detects 0 (selector base) (disk r) ⊥ := by
  obtain ⟨s, ho, hn, hs, ht⟩ := h.bolt.detects
  refine Patch.API.none h.region ((good_iff isOpen_interior).mpr ?_) ho hn
    (fun _ hy => le_trans (hs hy) h.gate.radius.1) ht
  exact fun y hy => h.anchor.self_of_nhdsSet y
    (interior_subset (h.sub (interior_subset hy)))

theorem assured [InitialAPI] (hx : Ev (x ∈ foot)) : Assured p x dataV Valid := by
  refine ⟨(h.valid hx).mono (fun _ _ => valid_iff.mpr), ?_⟩
  obtain ⟨_, hp⟩ := h.near_v (p := p) hx
  obtain ⟨y, hy, hz⟩ := foot_compact.exists_near hx
  have hc := h.anchor.self_of_nhdsSet y hy
  intro z hn
  rw [(hp.near hn).unique (hz.map_nhds hc.1.continuousAt)]
  exact valid_iff.mpr hc.2

theorem footprint (hx : Ev (x ∈ disk r)) : Ev (x ∈ foot) :=
  hx.mono fun hx => interior_subset (h.sub hx)

theorem gate_in (hx : Ev (x ∈ disk r)) : Ev (tx 0 x ∈ B.inside D) := by
  filter_upwards [hx, h.cyl (h.footprint hx), h.gate.disk] with i hx hc hd using ⟨hc, (hd x hx).le⟩

/-! ## Residual smallness -/

def screen : (ℝ × CEFE.Res) →L[ℝ] (ℝ × ResSp) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => (a.1, a.2.spatial), map_add' := by intros; rfl, map_smul' := by intros; rfl }

section
variable (hx : Ev (x ∈ disk r))
include hx

theorem low :
    JetAt .base 5000 σ (fun y =>
      ((cut p y).I.dot (cut p y).I - 0, unsplitSpAt (cut p) y 0)) x := by
  have hy := h.footprint hx
  have hr := ((h.slice_heat (p := p) hy).jet.comp_left
    (h.ink.residual p _ (h.gate_in hx)) (.const _)).map screen
  have hc : JetAt .base 5000 σ (fun _ => (κ, (0 : ResSp))) x :=
    (.prodMk (.const (Budget.bound_base.mpr (by simpa using h.gate.cosmo.abs))) .zero)
  refine (hr.add hc).congr ?_
  have hi := (h.raw (p := p) hy).cd.slice
  filter_upwards [hi] with _ hi
  filter_upwards [slice.continuousAt.eventually hi] with y cd
  apply Prod.ext
  · exact (sub_zero _).trans (sub_add_cancel _ κ).symm
  · exact (unsplitSpAt_cut (cd.differentiableAt (by decide)) 0).trans (add_zero _).symm

variable [InitialAPI]

theorem small_errors : JetAt .base 4400 σ (selectorErrors 0 (cut p)) x := by
  have hy := h.footprint hx
  refine ((h.heat hy).of_le (by decide)).select_err (h.inside hy) ?_ h.ink.small
  have hh := h.low (p := p) hx
  have he : JetAt .base 5000 σ (selectorEF 0 (cut p)) x :=
    hh.fst.prodMk (hh.snd.fst.prodMk hh.snd.snd.fst)
  refine ((he.of_le (.of_forall (by intro; decide))).prodMk ?_).prodMk
    (hh.snd.snd.snd.snd.of_le (.of_forall (by intro; decide)))
  exact (JetAt.fderiv (k := 4400) (he.of_le (.of_forall (by intro; decide)))).map trace3

theorem res : JetAt .base 4400 σ (Constraint.Res cosm (dataV p)) x := by
  have he := (h.small_errors (p := p) hx).snd
  have hb : 2 * cosm ≲ σ := by simpa using (Bound.const 2).mul h.cosmo
  have hc : JetAt .base 4400 σ (fun _ => 2 * cosm) x :=
    .const (Budget.bound_base.mpr (by simpa using hb.abs))
  have hh : JetAt .base 4400 σ
      (fun y => ((dataV p).ham y - 2 * cosm, (dataV p).mom y)) x := by
    simpa [selectorErrors] using (he.fst.sub hc).prodMk he.snd
  have hy := h.footprint hx
  obtain ⟨_, hp⟩ := h.near_v (p := p) hy
  exact (hp.left.of_le (by decide)).feed (h.assured hy) hh h.ink.small weight_cd

end

/-! ## Seam -/

variable [SlabAPI]

/-- On the footprint inside the gate but off the disk we're already exact.
This works through points, even at the gate (`Fits`). -/
theorem off_exact (hx : Ev (tx 0 x ∈ B.inside D)) :
    Around p x fun q y => y ∉ disk r → ExactSp (cut q) κ y 0 := by
  have gg := h.ink.deck.geometry
  filter_upwards [hx, h.ink.fits, h.gate.exact] with i hx hf he
  rcases hx.2.lt_or_eq with hi | hi
  · have hg := (gg.continuous_gate B.k).comp slice
    have hr : rad x < 0.27 := by
      by_contra! hn
      have ho := gg.outer hx.1.1 (by simpa [R]) _ hf.admissible.k
      linarith [(abs_le.mp hf.admissible.level).1]
    have hh : ∀ᶠ y in 𝓝 x, tx 0 y ∈ B.inside D := by
      filter_upwards [hg.continuousAt.eventually (le_mem_nhds hi),
        mem_interior_iff_mem_nhds.mp (disk_in (hr.trans (by norm_num : 0.27 < (0.29 : ℝ)))) ]
        with y hy hr
      exact ⟨(cyl_iff hf.admissible _).mpr hr, hy⟩
    filter_upwards [continuousAt_snd.eventually hh] with q hq
    exact fun hne => he _ hq (lt_of_not_ge hne) _
  · have hxg : tx 0 x ∈ B.gate D := ⟨hx.1, hi.symm⟩
    have hh := slice.continuousAt.eventually
      (hf.solves.filter_mono (nhds_le_nhdsSet hxg))
    filter_upwards [continuousAt_snd.eventually hh] with q hq
    exact fun _ => (hq q.1).exact.cut ((hq q.1).cd.differentiableAt (by decide))

variable [InitialAPI]

theorem off_eq (hx : Ev (x ∈ disk r)) :
    Around p x fun q y => y ∉ disk r →
      Constraint.Res cosm (dataV q) y = 0 ∧ cut q y = back κ (cut q) y := by
  have hy := h.footprint hx
  around [(h.off_exact (h.gate_in hx)).hood, (h.heat hy).cd, (h.inside hy).around]
    with i q y he cd hin
  intro hne
  have hv : SolSp (cut q) κ y := by
    refine ⟨cd.of_le (by decide), hin, ?_⟩
    filter_upwards [he, h.region.compact.isClosed.isOpen_compl.mem_nhds hne] with _ he hn
      using ⟨_, he hn⟩
  have hh := (selector_charge hv (cd.of_le (by decide)) (he.self_of_nhds hne)).2.mpr rfl
  exact ⟨(res_zero_at cosm hh.toValidAt).mpr ⟨hh.ham, hh.mom⟩, eq_back hv⟩

theorem repair [Patch.API] :
    Repair (disk r) foot (selector base) ⊥ T σ cosm dataV where
  region := h.region
  compact := foot_compact
  sub := h.sub
  anchor := h.anchor
  detects := h.detects
  high := h.high
  tiny := h.ink.small
  cosmo := h.cosmo.trans_strict h.ink.small
  valid _ _ hx := h.valid hx
  paired _ _ hx := h.near_v hx
  residual _ _ hx := h.res hx
  seam _ _ hx := (h.off_eq hx).mono fun _ _ he hn => (he hn).1

/-! ## Relift and glue -/

variable {d : Hy (P → Data)}
  (hd : Repaired (disk r) foot (selector (cutSp w 0)) ⊥ T σ (-3 * κ)
    (fun q => selector (cutSp (z q) 0)) d)
include hd

local notation "raised" => (fun q => relift κ (cut q) (d q))

omit [SlabAPI] in
theorem lifted (hx : Ev (x ∈ disk r)) :
    Paired 3000 3000 T σ raised cut p x := by
  have hy := h.footprint hx
  have hp := hd.paired p x hy
  have ha := h.assured (p := p) hy
  have ha' := hp.symm.transfer ha (hd.valid _ _ hy)
  have hl : Paired 3000 3000 T σ raised (fun q => relift 0 (cut q) (dataV q)) p x :=
    Paired.relift (k := 3000) (l := 3000) (κ := κ) (κ' := 0) (u := cut)
      (hp.of_le (show 3002 ≤ 4200 by decide) (by decide) le_rfl) ha' ha
      ((h.heat hy).of_le (by decide)) (h.inside hy) (h.const_pair _)
  refine hl.trans (Paired.symm
    ⟨hl.toTemper, (h.heat hy).of_le (by decide), hl.right, ?_⟩)
  have hh := (h.small_errors (p := p) hx).fst
  exact hh.of_le (.of_forall (by intro; decide))

open Classical
def glue (r : ℝ) (u v : X → RawSp) : X → RawSp := (disk r).piecewise u v

local notation "joint" => (fun q => glue r (raised q) (cut q))

theorem over (hx : Ev (x ∈ disk r)) :
    Around p x fun q y => raised q y = joint q y := by
  around [h.off_eq hx] using [hd.exterior] with i q y off ext
  by_cases hy : y ∈ disk r
  · exact (piecewise_eq_of_mem _ _ _ hy).symm
  · have he : d q =ᶠ[𝓝 y] dataV q := by
      filter_upwards [h.region.compact.isClosed.isOpen_compl.mem_nhds hy] with z hz
        using ext z hz q
    refine Eq.trans ?_ ((off hy).2.symm.trans (piecewise_eq_of_notMem _ _ _ hy).symm)
    exact gaugeSp_congr (adm_congr he κ) .rfl

omit [SlabAPI] [InitialAPI] hd in
theorem off (hx : ¬ Ev (x ∈ disk r)) :
    Around p x fun q y => cut q y = joint q y :=
  (Around.outside h.region.compact.isClosed hx).mono fun _ _ hy =>
    (piecewise_eq_of_notMem _ _ _ hy).symm

theorem bounds (hx : Ev (x ∈ foot)) :
    Paired 3000 3000 T σ joint cut p x := by
  by_cases hy : Ev (x ∈ disk r)
  · exact (h.lifted hd hy).congr_left (h.over hd hy)
  · exact (Paired.refl ⟨h.high, h.ink.small, le_rfl⟩
      ((h.heat hx).of_le (by decide))).congr_left (h.off hy)

theorem solves (hx : Ev (tx 0 x ∈ B.inside D)) :
    Around p x fun q y => ExactSp (joint q) κ y 0 := by
  by_cases hy : Ev (x ∈ disk r)
  · have hm := h.footprint hy
    around [(h.over hd hy).hood, hd.seam p x hy, (hd.valid p x hm).hood,
      (hd.paired p x hm).left.cd, (h.inside hm).around.hood, (h.heat hm).cd]
      using [hd.col] with i q y he seam valid cd hin cr col
    have hz : Constraint.Res cosm (d q) y = 0 := by
      by_cases hym : y ∈ disk r
      · simpa only [indicator_of_mem hym, Pi.zero_apply] using congrFun (Submodule.mem_bot _ |>.mp (col q)) y
      exact seam hym
    have hv := valid.self_of_nhds
    obtain ⟨hh, hm⟩ := (res_zero_at cosm hv).mp hz
    have ha := exact_admGauge (show DataAt 4 (d q) y from ⟨cd.of_le (by decide), valid⟩)
      (((gBack_cd _ hin.self_of_nhds).comp y cr).of_le (by decide))
      (hin.mono fun _ h => gBack_gauge h) κ
    rw [(charge_zero_iff hv κ).mpr ⟨hv, hh, hm⟩, gaugeY_zero] at ha
    exact ha.congr he
  · around [(h.off (d := d) hy).hood, h.off_exact hx,
      Around.outside h.region.compact.isClosed hy] with i q y he hok hy
    exact (hok hy).congr he

omit [SlabAPI] [InitialAPI] hd in
theorem agrees (hx : Ev (tx 0 x ∈ B.outside D)) :
    Around p x fun q y => joint q y = cut q y := by
  refine (h.off ?_).mono (fun _ _ he => he.symm)
  refine ev_not.mp ?_
  filter_upwards [hx, h.gate.disk] with _ hx hd hy using hx.2.not_gt (hd _ hy)

theorem radius (hx : Ev (x ∈ foot)) :
    Around p x fun q y => r ≤ rad y → joint q y = cut q y := by
  around [(h.bounds hd hx).left.cd, (h.heat hx).cd] with i q y hu hv
  intro hy
  have ht : Tendsto (fun t => t • y) (𝓝[>] (1 : ℝ)) (𝓝 y) := by
    have h1 : Tendsto id (𝓝[>] (1 : ℝ)) (𝓝 1) := tendsto_id'.mpr nhdsWithin_le_nhds
    simpa using h1.smul (tendsto_const_nhds (x := y))
  refine tendsto_nhds_unique_of_eventuallyEq (hu.continuousAt.tendsto.comp ht)
    (hv.continuousAt.tendsto.comp ht) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < rad y := lt_of_lt_of_le
    ((by norm_num : (0 : ℝ) < 0.1).trans_le h.gate.radius.1) hy
  have hn : r < rad (t • y) :=
    rad_smul t y ▸ hy.trans_lt (lt_mul_of_one_lt_left hp ((show 1 < t from ht).trans_le (le_abs_self _)))
  exact piecewise_eq_of_notMem _ _ _ (show t • y ∉ disk r from not_le.mpr hn)

variable [CompactSpace P]

theorem cut_ok : Ev (Cut D B κ z joint) := by
  have hrs : Ev (Runs joint foot) :=
    ev_runs_iff.mpr (fun _ _ hx => (h.bounds hd hx).left.runs)
  filter_upwards [hrs,
    collect (s := tx 0 ⁻¹' B.inside D) (fun _ _ => h.solves hd),
    collect (s := tx 0 ⁻¹' B.outside D) (fun _ _ => h.agrees (d := d))]
    with _ hr hs ha using ⟨hr, hs, ha⟩

theorem done : PatchStep D B σ T κ z r := by
  refine ⟨joint, ⟨h.cut_ok hd, fun _ _ hx => (h.bounds hd hx).left.steady,
    fun _ _ hx => (h.bounds hd hx).diff⟩, ?_⟩
  filter_upwards [collect (fun _ _ => h.radius hd)] with _ hs
  exact hs.mono (fun _ hy hr q => hy q hr)

omit hd in
theorem patch [Patch.API] [Change.API] [SecondAPI] : PatchStep D B σ T κ z r := by
  obtain ⟨_, hd⟩ := h.repair.solve
  exact h.done hd

end Inputs
end Footprint

end

/-!
# Ball implantation

Insert even, pinning data in a ball and blend through the annulus, keeping
full control of jets in a family; repair up to the possible four moments
and choose a parameter killing them.

-/

section

namespace Furnace
local notation "flat" => Data.euclidean

theorem sound_iff {v : Data} {x} :
    Sound v x ↔ Clear v x ∧ v (-x) = v x ∧ Res 0 v x = 0 :=
  ⟨fun h => ⟨⟨h.cd, h.vac.toValidAt⟩, h.even,
    (res_zero_at _ h.vac.toValidAt).mpr ⟨h.vac.ham, h.vac.mom⟩⟩,
   fun ⟨hc, he, hz⟩ =>
     let hv := (res_zero_at _ hc.2).mp hz
     ⟨hc.1, ⟨hc.2, hv.1, hv.2⟩, he⟩⟩

def unitOpen := {y : X | rad y < 1}

structure Coal (σ : Hy ℝ) (v : Hy Data) : Prop where
  pins : Ev (∀ z, AdjKernel 0 v z unitOpen → EqOn z 0 unitOpen)
  sound : Ev (∀ y, rad y < 3 → Sound v y)
  close (y : Hy X) : Ev (rad y < 3) → AllJetAt .base σ (v - flat) y

variable {a b c : ℝ} {σ : Hy ℝ} {x : Hy X} {p : Hy Tap}

theorem exists_coal [Direct.TiltAPI] (hs : Ev (0 < σ)) : ∃ v, Coal σ v := by
  obtain ⟨m, hm⟩ := exists_near (atTop : Filter ℕ)
  obtain ⟨v, hv⟩ := ev_exists.mp (hs.mono fun hs => Direct.TiltAPI.exists_perturbation m hs)
  refine ⟨v, hv.mono (fun h => h.2.2.2.2), ?_, ?_⟩
  · filter_upwards [hv] with _ h y hy
    exact ⟨h.1.cd (isOpen_lt continuous_rad continuous_const) hy,
      Data.vacAtΛ_zero.mpr (h.2.1 y hy), congrFun h.2.2.1 y⟩
  · intro y hy n
    refine JetAt.of_le (k := m) ?_ (hm.ev (eventually_ge_atTop n))
    refine ⟨?_, Budget.bound_base.mpr (.of_le (.of_forall (jnorm_nonneg ..)) ?_)⟩
    · filter_upwards [hv, hy] with _ h hy using h.2.2.2.1.contDiffAt y hy
    · filter_upwards [hv, hy] with _ h hy using h.2.2.2.1.bound y hy

def mix (z : ℝ × (M × M) × (M × M)) := z.1 • z.2.1 + (1 - z.1) • z.2.2

theorem mix_ident (t) (g) : mix (t, g, g) = g := by
  simp [mix, ← add_smul]

theorem mix_valid {t} {g g'} (ht : t ∈ Icc (0 : ℝ) 1) (hg : Valid g) (hg' : Valid g') :
    Valid (mix (t, g, g')) := by
  rcases ht.1.eq_or_lt with he | h0
  · simpa [← he, mix]
  rcases ht.2.eq_or_lt with he | h1
  · simpa [he, mix]
  exact ⟨(hg.1.smul h0).add (hg'.1.smul (sub_pos.mpr h1)), (hg.2.smul _).add (hg'.2.smul _)⟩

variable {f : Hy (Tap → Data)}

local notation "level" => (fun _ : Tap => flat)

theorem paired_flat (hs : σ ≺ 1) (hr : RunsAround f p x)
    (hc : AllJetAt .base σ (f p - flat) x) :
    Paired 4500 4500 1 σ f level p x := by
  have eu : AllJetAt .base 1 flat x := .const (.const _)
  refine ⟨⟨.refl _, hs, le_rfl⟩, .low (.refl _) hr ?_, .constant (.refl _) (.const _), hc _⟩
  simpa using (hc.mono (Budget.bound_base.mpr hs.bound)).add eu

structure Load (a b c : ℝ) (σ : Hy ℝ) (f : Hy (Tap → Data)) (r : ℝ) (χ : X → ℝ) (v : Hy Data) :
    Prop extends Input a b c σ f where
  ar : a < r
  rb : r < b
  cd : ContDiff ℝ ∞ χ
  range (y) : χ y ∈ Icc 0 1
  core (y) : y ∈ disk a → ∀ᶠ t in 𝓝 y, χ t = 1
  rim (y) : r < rad y → χ y = 0
  central (y) : χ (-y) = χ y
  coal : Coal σ v

theorem Input.load [Direct.TiltAPI] (h : Input a b c σ f) :
    ∃ r χ v, Load a b c σ f r χ v := by
  obtain ⟨v, hv⟩ := exists_coal h.pos
  obtain ⟨r, har, hrb⟩ := exists_between h.ab
  have ha := (by norm_num : (0 : ℝ) < 1.5).trans h.inner
  obtain ⟨χ, hc, hr, _, hs, hi, he⟩ :=
    exists_even_cutoff (Footprint.disk_region ha).compact
      (isOpen_lt continuous_rad (continuous_const (y := r)))
      (fun _ hy => lt_of_le_of_lt hy har)
  refine ⟨r, χ, v, h, har, hrb, hc, hr, hi, ?_, he ?_, hv⟩
  · exact fun _ hy => not_not.mp fun hn => hy.asymm (hs (subset_tsupport _ hn))
  · intro y hy
    change rad (-y) < r
    rwa [rad_neg]

def light (χ : X → ℝ) (v f : Data) : Data := fun y => mix (χ y, v y, f y)

namespace Load
variable {r : ℝ} {χ : X → ℝ} {v : Hy Data} (h : Load a b c σ f r χ v)
include h

local notation "D" => ring 1 r
local notation "K" => disk c
local notation "lit" => (fun q => light χ v (f q))

theorem large : 1 < a := (by norm_num : (1 : ℝ) < 1.5).trans h.inner
theorem rc : r < c := h.rb.trans h.bc
theorem region : Region D :=
  region_shell (zero_lt_one.trans (h.large.trans h.ar)) (h.large.trans h.ar)

theorem compact : IsCompact K :=
  (Footprint.disk_region (zero_lt_one.trans (h.large.trans (h.ar.trans h.rc)))).compact

theorem sub : D ⊆ interior K :=
  fun _ hy => Footprint.disk_in (lt_of_le_of_lt hy.2 h.rc)

theorem warm (hx : Ev (x ∈ K)) : Ev (rad x < 3) :=
  hx.mono fun hx => lt_of_le_of_lt hx (h.outer.trans (by norm_num))

theorem warm_sound (hx : Ev (x ∈ K)) : Around p x fun _ y => Sound v y := by
  refine .snd ?_
  filter_upwards [h.warm hx, h.coal.sound] with _ hx hs
    using (continuous_rad.continuousAt.eventually (gt_mem_nhds hx)).mono hs

theorem warm_pair (hx : Ev (x ∈ K)) :
    Paired 4500 4500 1 σ (fun _ => v) level p x :=
  paired_flat h.tiny (.fixed (((h.warm_sound (p := p) hx).mono fun _ _ h => h.cd).slice))
    (h.coal.close x (h.warm hx))

omit h in
theorem above (hx : Ev (x ∈ K)) (ha : ¬Ev (x ∈ disk a)) :
    Ev (x ∈ ring a c) := by
  filter_upwards [hx, ev_not.mpr ha] with _ hx ha using ⟨(lt_of_not_ge ha).le, hx⟩

theorem center (hx : Ev (x ∈ disk a)) : Around p x fun _ y => χ y = 1 :=
  .snd (hx.mono fun hx => h.core _ hx)

theorem center_light (hx : Ev (x ∈ disk a)) : Around p x fun q y => v y = lit q y := by
  around [h.center hx] with i q y hc
  simp [light, mix, hc]

theorem paired (hx : Ev (x ∈ K)) : Paired 4500 4500 1 σ lit level p x := by
  by_cases ha : Ev (x ∈ disk a)
  · exact (h.warm_pair hx).congr_left (h.center_light ha)
  have hy := above hx ha
  have hf := paired_flat h.tiny (.of_runs h.runs hy) (h.close p x hy)
  obtain ⟨y, _, hz⟩ := h.compact.exists_near hx
  have hc := Paired.refl (p := p) hf.toTemper
    (.fixed hf.high hz (.of_forall fun _ => h.cd.contDiffAt))
  refine ((hc.prodMk ((h.warm_pair hx).prodMk hf)).after .any .any (u := mix) ?_).congr_right
    (.of_forall fun _ _ => mix_ident ..)
  exact fun _ _ => (contDiffAt_fst.smul contDiffAt_snd.fst).add
    ((contDiffAt_const.sub contDiffAt_fst).smul contDiffAt_snd.snd)

theorem valid_even (hx : Ev (x ∈ K)) :
    Around p x fun q y => Valid (lit q y) ∧ lit q (-y) = lit q y := by
  by_cases ha : Ev (x ∈ disk a)
  · around [h.warm_sound hx, h.center ha] with i q y hv hc
    simpa [light, mix, h.central, hc, hv.even] using valid_iff.mpr hv.vac.toValidAt
  · around [h.warm_sound hx, Around.localize h.sound (above hx ha)] with i q y hv hf
    exact ⟨mix_valid (h.range y) (valid_iff.mpr hv.vac.toValidAt)
      (valid_iff.mpr hf.vac.toValidAt), by simp [light, h.central, hv.even, hf.even]⟩

theorem valid (hx : Ev (x ∈ K)) : Around p x fun q y => (lit q).ValidAt y :=
  (h.valid_even hx).mono fun _ _ hv => valid_iff.mp hv.1

theorem low [Change.API] (hx : Ev (x ∈ K)) :
    JetAt .base 4498 σ (Res 0 (lit p)) x := by
  have hp := h.paired (p := p) hx
  have hf : Assured p x level Valid := by
    have hz := valid_iff.mpr (Data.validAt_euclidean 0)
    refine ⟨.of_forall fun _ _ => hz, ?_⟩
    intro z hn
    rw [hn.unique (.const (flat 0))]
    exact hz
  simpa only [res_flat, sub_zero] using (hp.res (k := 4498) (l := 4498)
    (hp.symm.transfer hf (h.valid hx)) hf (.const 0)).diff

theorem edge : Ev (∀ q y, r < rad y → lit q y = f q y) := by
  refine .of_forall ?_
  intro i q y hy
  simp [light, mix, h.rim y hy]

variable [SecondAPI]

theorem pure (hx : Ev (x ∈ K)) :
    Around p x fun q y => y ∉ D → Res 0 (lit q) y = 0 := by
  by_cases ha : Ev (x ∈ disk a)
  · around [(h.center_light ha).hood, h.warm_sound hx] with i q y he hv
    intro _
    exact (res_congr 0 (EventuallyEq.symm he)).trans (sound_iff.mp hv).2.2
  · have ho := Around.outside (p := p) (Footprint.disk_region (zero_lt_one.trans h.large)).compact.isClosed ha
    around [Around.localize h.sound (above hx ha), ho] using [h.edge] with i q y hf hy he
    intro hn
    have hlt : r < rad y :=
      lt_of_not_ge (fun hr => hn ⟨(h.large.trans (lt_of_not_ge hy)).le, hr⟩)
    exact (res_congr 0 ((continuous_rad.continuousAt.eventually
      (lt_mem_nhds hlt)).mono (he q))).trans (sound_iff.mp hf).2.2

variable {S : Submodule ℝ Source} (hs : FlatColumns (ring 1 r) S)
include hs

theorem repair [Change.API] : Repair D K flat S 1 σ 0 lit where
  region := h.region
  compact := h.compact
  sub := h.sub
  anchor := .of_forall fun _ => ⟨contDiffAt_const, Data.validAt_euclidean _⟩
  detects := hs.detection
  high := .refl _
  tiny := h.tiny
  cosmo := strict_zero_iff.mpr (.of_forall one_ne_zero)
  valid _ _ hx := h.valid hx
  paired _ _ hx := ⟨_, (h.paired hx).of_le le_rfl (by decide) (by decide)⟩

  residual _ _ hx := (h.low (hx.mono fun hx => interior_subset (h.sub hx))).of_le
    (.of_forall (by intro; decide))
  seam _ _ hx := h.pure (hx.mono fun hx => interior_subset (h.sub hx))

variable {d : Hy (Tap → Data)}
  (hd : Repaired (ring 1 r) (disk c) Data.euclidean S 1 σ 0 (fun q => light χ v (f q)) d)
include hd
omit hs

local notation "stub" => (fun q => Set.indicator D (Res 0 (d q)))

theorem equation (hx : Ev (x ∈ K)) :
    Around p x fun q y => Res 0 (d q) y = stub q y := by
  around [h.pure hx] using [hd.exterior] with i q y hp ext
  by_cases hy : y ∈ D
  · exact (indicator_of_mem hy _).symm
  have he : d q =ᶠ[𝓝 y] lit q :=
    Eventually.mono (h.region.compact.isClosed.isOpen_compl.mem_nhds hy) fun z hz => ext z hz q
  exact (res_congr 0 he).trans ((hp hy).trans (indicator_of_notMem hy _).symm)

omit [SecondAPI] in
theorem close_d (hx : Ev (x ∈ K)) : Paired 4200 4200 1 σ d level p x :=
  (hd.paired p x hx).trans ((h.paired hx).of_le (by decide) (by decide) le_rfl)

omit [SecondAPI] in
theorem agrees : Ev (∀ q, EqOn (d q) (f q) (ring b c)) := by
  filter_upwards [h.edge, hd.exterior] with i he ext q y hy
  have hn : r < rad y := h.rb.trans_le hy.1
  exact (ext y (fun hm => hn.not_ge hm.2) q).trans (he q y hn)

omit [SecondAPI] in
theorem pins : Ev (∀ q, Pins (d q)) := by
  filter_upwards [h.coal.pins, hd.exterior] with i hp ext q
  have ho : IsOpen unitOpen := isOpen_lt continuous_rad continuous_const
  have he : EqOn (d q) v unitOpen := by
    intro y hy
    rw [ext y (fun hm => not_le.mpr hy hm.1)]
    simp [light, mix, (h.core y ((show rad y < 1 from hy).trans h.large).le).self_of_nhds]
  exact ⟨unitOpen, ho, ⟨0, by simp [unitOpen]⟩, fun x hy => (show rad x < 1 from hy).le,
    fun z hz => hp z (hz.congr ho he)⟩

include hs

theorem clean : Ev (∀ᶠ y in 𝓝ˢ K, ∀ q,
    Clear (d q) y ∧ d q (-y) = d q y ∧ Res 0 (d q) y = stub q y) := by
  have he : Ev (∀ᶠ y in 𝓝ˢ K, ∀ q, lit q (-y) = lit q y) :=
    collect fun _ _ hx => (h.valid_even hx).mono (fun _ _ h => h.2)
  have hc : Central D := central_shell _ _
  have hk : Central K := by intro x hx; change rad (-x) ≤ c; rwa [rad_neg]
  refine collect fun p x hx => ?_
  around [(hd.paired p x hx).left.cd, hd.valid p x hx,
    h.valid_even hx, h.equation hd hx]
    using [he, hd.even hc hk (fun _ _ => rfl) (hs.parity hc)] with i q y cd hv he' eq he h
  refine ⟨⟨cd, hv⟩, ?_, eq⟩
  have hy := congrFun (h q (fun _ hx => he.self_of_nhdsSet _ hx q)) y
  simpa [mirror, he'.2] using hy

variable [Patch.API]

theorem prospect : Prospect b c σ f d stub := by
  refine ⟨?_, h.agrees hd, fun _ _ hx => (h.close_d hd hx).diff.of_le
    (.of_forall (by intro; decide))⟩
  have hr : Ev (Runs d K) := ev_runs_iff.mpr fun p x hx => (hd.paired p x hx).left.runs
  filter_upwards [hr, h.clean hs hd] with i hr hc
  have hh (q y) (hy : y ∈ interior K) := hc.self_of_nhdsSet y (interior_subset hy) q
  have hg (q) := (good_iff isOpen_interior).mpr (fun y hy => (hh q y hy).1)
  refine ⟨hr, hg, fun q y hy => (hh q y hy).2.2, ?_, ?_⟩
  · intro q y hy
    have hn : y ∈ D := by
      by_contra hk
      exact hy (indicator_of_notMem hk _)
    exact hn.2.trans h.rb.le
  · intro q
    exact Repair.even_indicator _ (central_shell _ _) isOpen_interior h.sub (hg q)
      (fun y hy => (hh q y hy).2.1)

theorem finish (hunt : Finder) : ∃ p : Hy Tap, Output b c σ (f p) (d p) := by
  obtain ⟨p, hp⟩ := hunt h.toInput (h.prospect hs hd)
  refine ⟨p, ?_, (h.pins hd).mono (fun e => e p), (h.agrees hd).mono (fun e => e p),
    fun _ hx => (h.close_d hd hx).diff.of_le (.of_forall (by intro; decide)), ?_⟩
  · filter_upwards [hp, h.clean hs hd, hd.col] with i hp hc hs'
    filter_upwards [hc] with y hy
    have he := hs.separates _ (hs' p) hp
    obtain ⟨hc, hv, hr⟩ := hy p
    exact sound_iff.mpr ⟨hc, hv, hr.trans (congrFun he y)⟩
  · intro x hx n
    have ht := (hd.paired p x hx).left.steady n
    simp only [one_pow] at ht
    exact ht.of_le (.of_forall (by intro; omega))

end Load
end Furnace

variable [Change.API] [Patch.API] [SecondAPI] [SlabAPI] [CEFE.InitialAPI] [Direct.TiltAPI]

public theorem Furnace.provide : FurnaceAPI where
  patch hw hz hp := Footprint.Inputs.patch ⟨hw, hz, hp⟩
  implant h := by
    obtain ⟨_, _, _, l⟩ := h.load
    obtain ⟨_, hs⟩ := Patch.API.flat l.region
    obtain ⟨_, hd⟩ := (l.repair hs).solve
    obtain ⟨_, hp⟩ := l.finish hs hd Furnace.finder
    exact ⟨_, _, hp⟩

end

end
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Seed.Furnace.provide

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed
