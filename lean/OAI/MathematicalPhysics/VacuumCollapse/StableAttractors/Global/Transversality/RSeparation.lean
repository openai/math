module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRContinuation
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Control.Trial

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Control.Flight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Mycielski
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Transversality.RProjection
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Simultaneous separation in tidal trials

* Compare trials at 44 distinct times, allowing a **different pair of labels
  per time**. A meagre incidence by two independent variations per reading:
  84 auxiliary parameters (two initial scenes + times), rank ≥ 88.
* Impose all these avoidances in a Cantor family.
* Special case comparing in one trial from a single fixed scene: before any
  member runs out of time, there are at most 43 times when *any* two labels
  have equal readings. So at all sufficiently small positive times **each
  single** reading distinguishes the whole family.
* Also retain the original comparison judging 44 readings versus 44 taken
  from anywhere in a second trial or a background metric.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Transversality

set_option autoImplicit false
noncomputable section
open scoped Accelerate FastAdditive

open Set Filter Topology Control Continuation

variable {Λ : ℝ} {J : ℕ}
open Function

@[expose] public section

abbrev Record := Fin 44 → Mat 4

/-- A record realizable in a chart family. -/
def Sample (B : Family) (q : B.P) (δ : ℝ) (r : Record) (x : X 4) (G : Mat 4) : Prop :=
  (∀ i, B.Goes q x G (tick δ i)) ∧ (∀ i, B.readout q x G (tick δ i) = r i)

/-- Sampled from anywhere; we needn't impose causality, orientation etc. -/
def Seen (B : Family) (q : B.P) (δ : ℝ) (r : Record) : Prop :=
  ∃ x G, Sample B q δ r x G

def Ready (A : Trial Λ J) (u : A.P) (x : X 4) (G : Mat 4) : Prop :=
  x ∈ A.W ∧ A.d x = 0 ∧ OrthoFrame (A.g u x) G ∧ Timelike (A.g u x) dtCov (G.col 0)

/-- Sampled from a trial, from depth zero with a future unit velocity
and orthonormal rest frame. Exactly the setting of the rank hypothesis. -/
def Tested (A : Trial Λ J) (u : A.P) (δ : ℝ) (r : Record) : Prop :=
  ∃ x G, Sample A.toFamily u δ r x G ∧ Ready A u x G

lemma Tested.seen {A : Trial Λ J} {u : A.P} {δ : ℝ} {r : Record} :
    Tested A u δ r → Seen A.toFamily u δ r :=
  fun ⟨_, _, h, _⟩ => ⟨_, _, h⟩

/-- Separation of readings, first experiment at a horizon point vs. a
second test starting anywhere. -/
def Apart (A : Trial Λ J) (p : A.P) (B : Family) (q : B.P) : Prop :=
  ∀ ⦃δ r⦄, 0 < δ → Tested A p δ r → ¬ Seen B q δ r

abbrev Label : Type := Icc (0 : ℝ) 1

def Early (A : Trial Λ J) (p : Label → A.P) : Prop :=
  ∀ x F, (∀ c, Ready A (p c) x F) → ∀ᶠ t in 𝓝[>] (0 : ℝ),
    (∀ c, A.Goes (p c) x F t) → Injective (fun c => A.readout (p c) x F t)

/-- Trial parameters distinguishing all pairs.
`B` indexes extra background tests, each run at a fixed parameter. -/
structure Distinct {ι κ : Type} (A : ι → Trial Λ J) (B : κ → Family)
    (q : ∀ k, (B k).P) (p : ∀ i, Label → (A i).P) : Prop where
  mem : ∀ i c, p i c ∈ (A i).U
  compact : ∀ i, IsCompact (range (p i))
  early : ∀ i, Early (A i) (p i)
  apart : ∀ i j c d, c ≠ d → Apart (A i) (p i c) (A j).toFamily (p j d)
  background : ∀ i k c, Apart (A i) (p i c) (B k) (q k)

end

/-- Point, frame. -/
abbrev Scene := X 4 × Mat 4
/-- Times and the two scenes to compare. -/
abbrev Test := (Fin 44 → ℝ) × Scene × Scene

theorem test_dim : Module.finrank ℝ Test < 44 * 2 := by
  simp [Test, Scene, X, Mat, Module.finrank_pi_fintype]

theorem tick_positive {δ : ℝ} (h : 0 < δ) (i : Fin 44) : 0 < tick δ i := by
  unfold tick
  positivity

theorem tick_inj {δ : ℝ} (h : 0 < δ) : Function.Injective (tick δ) := by
  intro i j h'
  exact Fin.ext (Nat.cast_injective (R := ℝ)
    (add_right_cancel (mul_left_cancel₀ h.ne' h')))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An affine choice of local controls from a joint control space.
Zero shift lets us also test a fixed background family. -/
structure Script (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (A : Family) where
  center : A.P
  shift : E →L[ℝ] A.P

namespace Script

variable {A : Family} (a : Script E A)

def play (e : E) : A.P := a.center + a.shift e

def Good (u : Scene) (t : ℝ) (e : E) : Prop :=
  a.play e ∈ A.U ∧ A.Goes (a.play e) u.1 u.2 t

def obs (u : Scene) (t : ℝ) (e : E) : Mat 4 :=
  A.readout (a.play e) u.1 u.2 t

def D (u : Scene) (t : ℝ) (e : E) := fderiv ℝ (a.obs u t) e

variable {a}

theorem regular {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {e : H → E} {u : H → Scene} {t : H → ℝ} {z : H}
    (hu : ContDiffAt ℝ 1 u z) (ht : ContDiffAt ℝ 1 t z) (he : ContDiffAt ℝ 1 e z)
    (h : a.Good (u z) (t z) (e z)) :
    ContDiffAt ℝ 1 (fun x => a.obs (u x) (t x) (e x)) z := by
  let f (x : H) := (a.play (e x), (u x).1, (u x).2, t x)
  have hf : ContDiffAt ℝ 1 f z := by unfold f play; fun_prop
  exact ContDiffAt.comp (f := f) z (A.regular_readout (f z) h) hf

theorem derivative {u : Scene} {t : ℝ} {e : E} (h : a.Good u t e) :
    HasFDerivAt (a.obs u t) (a.D u t e) e :=
  ((regular (u := fun _ => u) (t := fun _ => t)
    contDiffAt_const contDiffAt_const contDiffAt_id h).differentiableAt one_ne_zero).hasFDerivAt

theorem D_apply {u : Scene} {t : ℝ} {e : E} (h : a.Good u t e) (w : E) :
    a.D u t e w =
      fderiv ℝ (fun p => A.readout p u.1 u.2 t) (a.play e) (a.shift w) := by
  let g (p : A.P) := A.readout p u.1 u.2 t
  let f (p : A.P) := (p, u.1, u.2, t)
  have hf : ContDiffAt ℝ 1 f (a.play e) := contDiffAt_id.prodMk contDiffAt_const
  have hg : ContDiffAt ℝ 1 g (a.play e) :=
    ContDiffAt.comp (f := f) _ (A.regular_readout (f _) h) hf
  have hp : HasFDerivAt a.play a.shift e := a.shift.hasFDerivAt.const_add _
  have hd : a.D u t e = _ :=
    ((hg.differentiableAt one_ne_zero).hasFDerivAt.comp e hp).fderiv
  rw [hd]
  rfl

end Script

section Pair

variable {A : Trial Λ J} {B : Family}
  (a : Script E A.toFamily) (b : Script E B)
  {L : Type}

/-- Bad coincidence of readings at 44 arbitrary distinct times. Compare
a trial (on the left) to another trial or background test (on the right).
If a label on the left is also used on the right in some other reading,
require it's the same test there. -/
structure Hit (e : L → E) (l r : Fin 44 → L)
    (t : Fin 44 → ℝ) (u v : Scene) : Prop where
  inj : Injective t
  pos : ∀ i, 0 < t i
  ne : ∀ i, l i ≠ r i
  fst : ∀ i j, a.Good u (t j) (e (l i))
  snd : ∀ i, b.Good v (t i) (e (r i))
  ready : ∀ i, Ready A (a.play (e (l i))) u.1 u.2
  overlap : ∀ i j, l i = r j → b.obs v (t j) = a.obs u (t j)
  eq : ∀ i, a.obs u (t i) (e (l i)) = b.obs v (t i) (e (r i))

def Avoid (e : L → E) : Prop :=
  ∀ l r t u v, ¬ Hit a b e l r t u v

variable (l r : Fin 44 → L)

def diff (i : Fin 44) (z : (L → E) × Test) : Mat 4 :=
  a.obs z.2.2.1 (z.2.1 i) (z.1 (l i)) - b.obs z.2.2.2 (z.2.1 i) (z.1 (r i))

def incident : Set ((L → E) × Test) :=
  {z | Hit a b z.1 l r z.2.1 z.2.2.1 z.2.2.2}

theorem meagre_hits [Fintype L] (hsur : Surjective a.shift) :
    IsMeagre (Prod.fst '' incident a b l r) := by
  classical
  refine projection_diagonal (f := diff a b l r) test_dim
    (fun _ h i => sub_eq_zero.mpr (Hit.eq h i)) ?_ ?_
  · intro z h i
    have hid : ContDiffAt ℝ 1 id z := contDiffAt_id
    have ht := contDiffAt_pi.mp hid.snd.fst i
    have he := contDiffAt_pi.mp hid.fst
    exact (Script.regular hid.snd.snd.fst ht (he (l i)) (Hit.fst h i i)).sub
      (Script.regular hid.snd.snd.snd ht (he (r i)) (Hit.snd h i))
  rintro e ⟨t, u, v⟩ (h : Hit a b e l r t u v) i
  -- Isolate sample i. Use two independent variations in the left label,
  -- chosen to leave that trial's readings at all other t j stationary.
  obtain ⟨hx, hd, hF, ht⟩ := h.ready i
  let D j := fderiv ℝ (fun p => A.readout p u.1 u.2 (t j)) (a.play (e (l i)))
  obtain ⟨p, hi, hj⟩ := A.rank₂ (h.fst i i).1 hx hd hF ht h.inj h.pos
    (fun j => (h.fst i j).2) i
  choose w hw using fun k => hsur (p k)
  have dw j k : a.D u (t j) (e (l i)) (w k) = D j (p k) := by
    rw [Script.D_apply (h.fst i j), hw]
  let y (k : Fin 2) : L → E := Pi.single (l i) (w k)
  have dy j k : fderiv ℝ (fun x => diff a b l r j (x, t, u, v)) e (y k) = D j (p k) := by
    have hh :=
      ((Script.derivative (h.fst j j)).comp (f := fun x => x (l j)) e
        (hasFDerivAt_apply (l j) e)).sub
        ((Script.derivative (h.snd j)).comp (f := fun x => x (r j)) e
          (hasFDerivAt_apply (r j) e))
    change HasFDerivAt (fun x => diff a b l r j (x, t, u, v)) _ e at hh
    rw [hh.fderiv]
    have ha : a.D u (t j) (e (l j)) (y k (l j)) = D j (p k) := by
      unfold y
      by_cases he : l j = l i
      · rw [he, Pi.single_eq_same, dw]
      · rw [Pi.single_eq_of_ne he, map_zero]
        exact (hj j (ne_of_apply_ne _ he) k).symm
    have hb : b.D v (t j) (e (r j)) (y k (r j)) = 0 := by
      unfold y
      by_cases he : r j = l i
      · have hn : j ≠ i := by rintro rfl; exact h.ne j he.symm
        rw [he, Pi.single_eq_same, Script.D, h.overlap _ _ he.symm]
        exact (dw j k).trans (hj j hn k)
      · rw [Pi.single_eq_of_ne he, map_zero]
    exact (congrArg₂ (· - ·) ha hb).trans (sub_zero _)
  exact ⟨y, (funext (dy i)).symm ▸ hi, fun j hn k => (dy j k).trans (hj j hn k)⟩

theorem generic_finite [Fintype L] (hsur : Surjective a.shift) :
    ∀ᶠ e : L → E in residual _, Avoid a b e := by
  refine eventually_countable_forall.mpr fun l => eventually_countable_forall.mpr fun r => ?_
  have h : ∀ᶠ e in residual _, e ∉ Prod.fst '' incident a b l r :=
    meagre_hits a b l r hsur
  exact h.mono fun e he t u v bad => he ⟨(e, t, u, v), bad, rfl⟩

abbrev Bits := ℕ → Bool

/-- Generic continuous families avoid every comparison, since each bad
event involves only finitely many labels. -/
theorem generic {σ : L → Bits} (hσ : Injective σ) (hsur : Surjective a.shift) :
    ∀ᶠ f : C(Bits, E) in residual _, Avoid a b (f ∘ σ) := by
  apply (eventually_countable_forall.mpr fun n =>
    Mycielski.generic_family (generic_finite (L := Fin n) a b hsur)).mono
  intro f hf l r t u v h
  let s := range l ∪ range r
  have : Finite s := ((finite_range _).union (finite_range _)).to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin s
  let g (i : Fin n) : L := (e.symm i).val
  have hg : Injective g := Subtype.val_injective.comp e.symm.injective
  let L' i := e ⟨l i, Or.inl (mem_range_self _)⟩
  let R' i := e ⟨r i, Or.inr (mem_range_self _)⟩
  have el : g ∘ L' = l := funext fun i => congrArg Subtype.val (e.symm_apply_apply _)
  have er : g ∘ R' = r := funext fun i => congrArg Subtype.val (e.symm_apply_apply _)
  rw [← el, ← er] at h
  exact hf n (σ ∘ g) (hσ.comp hg) L' R' t u v
    ⟨h.inj, h.pos, fun i => mt (congrArg g) (h.ne i), h.fst, h.snd, h.ready,
      fun i j he => h.overlap i j (congrArg g he), h.eq⟩

variable {a b}

/-- No hits in a single trial ⇒ single-reading distinction
for each scene and all sufficiently early times. -/
theorem Avoid.early {e : Label → E} (hav : Avoid a a e)
    (hm : ∀ c, a.play (e c) ∈ A.U) : Early A (a.play ∘ e) := by
  intro x F hr
  let bad := {t | 0 < t ∧ (∀ c, A.Goes (a.play (e c)) x F t) ∧
    ¬ Injective (a.obs (x, F) t ∘ e)}
  have hf : bad.Finite := by
    by_contra hinf
    let s := Set.Infinite.natEmbedding bad hinf
    let t (i : Fin 44) := (s i).val
    have ht i : t i ∈ bad := (s i).property
    have hg c i : a.Good (x, F) (t i) (e c) := ⟨hm c, (ht i).2.1 c⟩
    choose l r he hn using fun i => not_injective_iff.mp (ht i).2.2
    exact hav l r t (x, F) (x, F)
      ⟨Subtype.val_injective.comp (s.injective.comp Fin.val_injective),
        fun i => (ht i).1, hn, fun i => hg (l i), fun i => hg (r i) i,
        fun i => hr (l i), fun _ _ _ => rfl, he⟩
  have hb : (0 : ℝ) ∈ badᶜ := fun h => lt_irrefl _ h.1
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hf.isClosed.isOpen_compl.mem_nhds hb),
    self_mem_nhdsWithin] with t ht pos hg
  exact not_not.mp fun h => ht ⟨pos, hg, h⟩

theorem Avoid.apart {e : L → E} (hav : Avoid a b e)
    {c d} (hn : c ≠ d) (hc : a.play (e c) ∈ A.U) (hd : b.play (e d) ∈ B.U) :
    Apart A (a.play (e c)) B (b.play (e d)) := by
  rintro δ r hδ ⟨x, F, ⟨hu, hf⟩, hr⟩ ⟨y, G, hv, hg⟩
  exact hav (fun _ => c) (fun _ => d) (tick δ) (x, F) (y, G)
    ⟨tick_inj hδ, tick_positive hδ, fun _ => hn, fun _ i => ⟨hc, hu i⟩,
      fun i => ⟨hd, hv i⟩, fun _ => hr, fun _ _ h => (hn h).elim,
      fun i => (hf i).trans (hg i).symm⟩

end Pair

open Cardinal in
lemma label_size : Nonempty (Label ≃ Bits) :=
  Cardinal.eq.mp (by rw [mk_Icc_real zero_lt_one, mk_arrow]; simp)

section System

variable {ι κ : Type} [Countable ι] [Countable κ]
    (A : ι → Trial Λ J) (B : κ → Family) (q : ∀ k, (B k).P)

/-- Assemble the countably many pairwise constraints. -/
theorem of_scripts [CompleteSpace E]
    (s : ∀ i, Script E (A i).toFamily)
    (hsur : ∀ i, Function.Surjective (s i).shift)
    (hq : ∀ k, q k ∈ (B k).U)
    (hu : ∀ i w, ‖w‖ < 1 → (s i).play w ∈ (A i).U) :
    ∃ p, Distinct A B q p := by
  obtain ⟨σ⟩ := label_size
  have both := eventually_countable_forall.mpr fun i =>
    eventually_countable_forall.mpr fun j => generic (s i) (s j) σ.injective (hsur i)
  let t (k : κ) : Script E (B k) := ⟨q k, 0⟩
  have old := eventually_countable_forall.mpr fun i =>
    eventually_countable_forall.mpr fun k => generic (s i) (t k) σ.injective (hsur i)
  have hu' : IsOpen {f : C(Bits, E) | range f ⊆ {w | ‖w‖ < 1}} :=
    ContinuousMap.isOpen_setOfPred_range_subset (isOpen_lt continuous_norm continuous_const)
  obtain ⟨f, hf, he, ho⟩ := (dense_of_mem_residual (both.and old)).inter_open_nonempty _ hu'
    ⟨.const _ 0, range_subset_iff.mpr fun _ => by simp⟩
  have hm i c := hu i (f (σ c)) (hf (mem_range_self _))
  refine ⟨fun i => (s i).play ∘ (f ∘ σ), hm, ?_, fun i => (he i i).early (hm i), ?_, ?_⟩
  · intro i
    rw [range_comp, σ.surjective.range_comp]
    exact (isCompact_range f.continuous).image (by unfold Script.play; fun_prop)
  · exact fun i j c d hn => (he i j).apart hn (hm i c) (hm j d)
  · intro i k c
    obtain ⟨d, hn⟩ := exists_ne c
    have hz : (t k).play ((f ∘ σ) d) = q k := add_zero _
    exact hz ▸ (ho i k).apart hn.symm (hm i c) (hz.symm ▸ hq k)

open scoped ENNReal

abbrev Controls := lp (fun i => (A i).P) ∞

omit [Countable ι] in
/-- Elementary script in the space of bounded controls. -/
theorem exists_script (i : ι) :
    ∃ s : Script (Controls A) (A i).toFamily,
      Function.Surjective s.shift ∧
      ∀ w, ‖w‖ < 1 → s.center + s.shift w ∈ (A i).U := by
  classical
  obtain ⟨z, hz⟩ := (A i).nonempty
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp (A i).openU z hz
  refine ⟨⟨z, r • lp.evalCLM ℝ _ ∞ i⟩, ?_, ?_⟩
  · intro p
    let v : Controls A := lp.single ∞ i (r⁻¹ • p)
    refine ⟨v, ?_⟩
    have hv : v.1 i = r⁻¹ • p := lp.single_apply_self _ _ _
    change r • (v.1 i) = p
    rw [hv, smul_inv_smul₀ hr.ne']
  · intro w hw
    have hwi : ‖w.1 i‖ < 1 := (lp.norm_apply_le_norm (by simp) w i).trans_lt hw
    apply hrU
    change dist (z + r • w.1 i) z < r
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr hwi

/-- Choose one system of controls for simultaneous distinction. -/
public theorem separate (hq : ∀ k, q k ∈ (B k).U) :
    ∃ p, Distinct A B q p := by
  choose s hs h using exists_script A
  exact of_scripts A B q s hs hq h

end System

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Transversality
