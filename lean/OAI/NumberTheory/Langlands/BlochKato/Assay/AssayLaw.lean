module

public import OAI.NumberTheory.Langlands.BlochKato.Assay
import OAI.NumberTheory.Langlands.BlochKato.AssayBackground
import OAI.NumberTheory.Langlands.BlochKato.HS.TraceBasic
import OAI.NumberTheory.Langlands.BlochKato.HS.TraceSlice
import OAI.NumberTheory.Langlands.BlochKato.HS.X8

/-!
# The flat assay law via the Hilbert–Schmidt tube inequality
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Assay

open EN Lab Filter
open scoped Topology RealInnerProductSpace

variable {I V : Type} {G : I → Type}
  [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [∀ i, CompactSpace (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  {B : ∀ i, Surface (G i)} {A : I → Lab finiteKit}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {U : UFrame I} {E : ∀ i, Engine (B i)}
  {P : ∀ i, Plan (E i).remote (A i)} {c : ∀ i, Chart (E i).X (A i) V}
  {F : Fan} {T : ∀ i, Tilts (G i) F (P i).both (A i)}
  {lam rate : ℝ} {g : Bool → V} {net : ℝ}

private lemma columns (h : Loaded U E P c lam rate) (a : Aim U E P c T g net)
    {n} (hn : n < net)
    {ι : Type} [Fintype ι] {s : ι → _} {w : ι → V} {q : ι → ℝ}
    (hs : ∀ j, AimSensor U E P c T (s j) (w j) (q j)) :
    ∃ r h, Tube U E P c lam g r h ∧ ∀ b : OrthonormalBasis ι ℝ V,
      n ≤ budget lam rate g h - ∑ j, (⟪w j, b j⟫ - q j / 2) := by
  let := HS.x8
  let D (p : ℝ × I) := (E p.2).obj (P p.2)
  let f (p : ℝ × I) (x : V) := (c p.2).pt (p.1 • x)
  let out (p : ℝ × I) j x := (E p.2).background (s j p.2) x +
    (E p.2).signal (P p.2) (T p.2) (s j p.2) x
  let fee (p : ℝ × I) j := (s j p.2).charge (B p.2)
  have f₀ (p) : f p 0 = (c p.2).pt 0 := by simp only [f, smul_zero]

  refine (show _ → _ from ?_) (HS.campaign
    (D := D) (f := f) (rate := rate) (v := lam • g false + g true) (g := g false) (c := n)
    (out := out) (fee := fee) (response := w) (q := q)
    h.pos (zoom_pos U) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rintro ⟨r,k,hk,hr,hb⟩
    refine ⟨r,k,⟨hk.congr (fun p => ?_),hr⟩,fun b => le_sub_comm.mp ?_⟩
    · unfold cost; rw [← f₀ p]; rfl
    · have e : lam • g false + g true - (2*lam) • g false = g true - lam • g false := by
        rw [two_mul, add_smul]; abel
      simpa only [e, budget] using hb b
  · obtain ⟨S,hS⟩ := h.uniform a
    exact ⟨S, fun x => small.eventually_prod.mpr (Eventually.of_forall fun t => hS (t • x))⟩
  · obtain ⟨b,hb,hs⟩ := h.slope
    refine ⟨_,hb.comp (zoom_snd U),?_⟩
    simp only [f₀]
    exact (zoom_snd U).eventually hs
  · intro x y; simp only [f, Chart.pt, dist_push, dist_tens_tens_left]; exact h.flat.metric x y
  · intro x; simp only [f₀]; exact h.mixed a x
  · intro x; simp only [f₀]; exact h.hor a x
  · intro j x; simp only [f₀]; exact h.reading a (hs j) x
  · intro j r hr; exact (zoom_snd U).eventually ((hs j).charge _ hr)

  · refine small.eventually_prod.mpr (Eventually.of_forall fun t => ?_)
    filter_upwards [h.sound, h.valid, a.allows, a.lower _ hn,
      eventually_all.mpr fun j => (hs j).valid] with i hi hp ht hn hv
    obtain ⟨_,_,_,_,tr,read⟩ := hi.energy.field _ hp _ ht
    exact ⟨_,_,_,_,tr.mono hn, fun j => read _ (hv j)⟩

public theorem law : Law where
  assay {I V G _ _ _ _ _ _ B A _ _ U E P c F T lam rate g net} h a := by
    obtain ⟨r,k,hk,-⟩ := columns h a (sub_one_lt _) (s := Empty.elim)
      (w := Empty.elim) (q := Empty.elim) (fun j => j.elim)
    refine ⟨r,k,hk,?_⟩
    intro ι _ b s w q hs
    refine (le_sub_iff_add_le.mp (le_of_forall_lt_imp_le_of_dense fun n hn => ?_))
    obtain ⟨_,z,hz,hb⟩ := columns h a hn hs
    rw [tendsto_nhds_unique hk.cost hz.cost]
    exact hb b

end OAI.NumberTheory.Langlands.BlochKato.Assay
