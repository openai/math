module

public import OAI.NumberTheory.Langlands.Calibration.Euler
public import OAI.NumberTheory.Langlands.ModuleSlide
import OAI.NumberTheory.Langlands.Law.LinearEval

/-!
# Operations on probes

Pullback, positive linear combinations and limits, with a boundedness
hypothesis on the putative limit.
-/

public section

namespace OAI.NumberTheory.Langlands.Calibration

open _root_.CategoryTheory Law

variable {C D : TriCat.{0}} {A : Ac.{0}} [Tensor A] [Abel A] [Measured A]
  {S : ActionA C.ac A} {T : ActionA D.ac A}

theorem chi_add {u v : C → ℝ} (hu : Bounded u) (hv : Bounded v) :
    chi (u + v) = chi u + chi v := funext fun X => alt_add (hu X) (hv X)

theorem chi_smul (w : C → ℝ) (c : ℝ) :
    chi (c • w) = c • chi w := funext fun _ => alt_mul c _

namespace Probe

theorem add {u v} (h : Probe S u) (k : Probe S v) : Probe S (u + v) := by
  obtain ⟨L, a⟩ := h.exists_witness
  obtain ⟨M, b⟩ := k.exists_witness
  refine ⟨fun X => finite_add (h.bounded X) (k.bounded X), L+M,
    ⟨a.compatible.realizable.closed_add b.compatible.realizable, fun t =>
      congrArg₂ (· + ·) (a.compatible.balanced t) (b.compatible.balanced t)⟩,
    ?_, fun X => congrArg₂ (· + ·) (a.mass X) (b.mass X)⟩
  intro _ _ _ _ _ t
  exact (add_add_add_comm _ _ _ _).trans
    (congrArg₂ (· + ·) (a.cohom t) (b.cohom t))

variable [TensorMeasured A]

theorem smul [AllLengths A] {w} (h : Probe S w) {c : ℝ} (hc : 0 ≤ c) :
    Probe S (c • w) := by
  obtain ⟨L, a⟩ := h.exists_witness
  refine ⟨fun X => (h.bounded X).subset (Function.support_mul_subset_right (fun _ => c) _),
    c • L, ⟨a.compatible.realizable.closed_smul hc, fun t =>
      congrArg (c * ·) (a.compatible.balanced t)⟩,
    ?_, fun X => congrArg (c * ·) (a.mass X)⟩
  intro _ _ _ _ _ t
  exact (mul_add ..).symm.trans (congrArg (c * ·) (a.cohom t))

variable [Calc] {F : C ⥤ D} {w : D → ℝ}

theorem pull (h : Probe T w) (e : TriCat.Exact F) (m : S.Slide T e.af) :
    Probe S (w ∘ F.obj) := by
  obtain ⟨L, a⟩ := h.exists_witness
  refine ⟨?_, L.pull e.af, a.compatible.pull e.af m.some, ?_, fun X => by
    rw [TLaw.pull_mass]; exact a.mass (F.obj X)⟩
  · intro X
    apply (h.bounded (F.obj X)).subset
    intro n hn z
    exact hn ((h.iso (e.shift X n).some).trans z)
  · intro _ _ _ _ _ t
    rw [TLaw.pull_rk, TLaw.pull_rk, TLaw.pull_mass]
    exact a.cohom (e t)

theorem chi_pull (h : Probe T w) (e : TriCat.Exact F) :
    chi (w ∘ F.obj) = chi w ∘ F.obj :=
  funext fun X => congrArg alt (funext fun n => h.iso (e.shift X n).some)

end Probe

open Filter Topology

variable [TensorMeasured A] [Calc] {ι : Type*}

/-- Pointwise limit of cohomological laws on weights. -/
theorem witness_limit {F : Filter ι} [F.NeBot] {v : ι → C → ℝ} {w : C → ℝ}
    (h : ∀ i, ∃ L, Witness S (v i) L)
    (t : ∀ X, Tendsto (fun i => v i X) F (𝓝 (w X))) :
    ∃ L, Witness S w L := by
  choose L q using h
  let U := Ultrafilter.of F
  have wt (X : C) : Tendsto (fun i => (L i).mass (C.pack X)) U (𝓝 (w X)) :=
    Tendsto.congr' (.of_forall fun i => ((q i).mass X).symm)
      ((t X).mono_left (Ultrafilter.of_le _))
  have cv (a : Test C.ac A) : ∃ x, Tendsto (fun i => L i a) U (𝓝 x) := by
    let z := w (C.unpack a.left.src) * len A a.right.src
    have c : Tendsto (fun i => (L i).mass a.left.src * len A a.right.src) U (𝓝 z) :=
      (wt _).mul_const _
    have e : ∀ᶠ i in (U : Filter ι), L i a ∈ Set.Icc 0 (z+1) := by
      filter_upwards [c.eventually (ge_mem_nhds (lt_add_one z))] with i hi
      have r := (q i).compatible.realizable
      exact ⟨r.nonneg _, (r.le_src _).trans hi⟩
    obtain ⟨x, _, t⟩ := isCompact_Icc.ultrafilter_le_nhds'
      (U.map (fun i => L i a)) e
    exact ⟨x, t⟩
  choose R c using cv
  have lim : Tendsto L U (𝓝 R) := tendsto_pi_nhds.mpr c

  refine ⟨R, (isClosed_compatible S).mem_of_tendsto lim
    (.of_forall fun i => (q i).compatible), ?_, fun X => tendsto_nhds_unique (c _) (wt X)⟩
  intro _ _ _ _ _ t
  exact tendsto_nhds_unique_of_eventuallyEq ((c _).add (c _)) (c _)
    (.of_forall fun i => (q i).cohom t)

theorem Probe.limit {F : Filter ι} [F.NeBot] {v : ι → C → ℝ} {w : C → ℝ}
    (h : ∀ i, Probe S (v i)) (bw : Bounded w)
    (t : ∀ X, Tendsto (fun i => v i X) F (𝓝 (w X))) :
    Probe S w :=
  ⟨bw, witness_limit (fun i => (h i).exists_witness) t⟩

end OAI.NumberTheory.Langlands.Calibration
