module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Tender
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.PlainShows
import OAI.NumberTheory.Langlands.Digit.MovesGraph
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Mist.Clearing

import OAI.NumberTheory.Langlands.BLine.DiskBasic

/-!
# From one residue branch to cofinite branches
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues

open BLine Study Filter Set Topology
open Digit

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Tilt p (Cp p)
variable {S : Study (Tilt p (Cp p))} {V : Set (BLine (Tilt p (Cp p)))}

variable {D : Type} [AddCommGroup D] [Finite D] [PPower p D]
variable {U : Tilt p (Cp p) → DShell p D} {w : ℝ} {e : Digit.End}

section
variable {X : Type} [Lattice X] (G : Geometry X) [G.Laws]
variable {x y : X}

private theorem by_inf (hx : G.valid x) (hy : G.valid y) :
    G.cost (y ⊓ x) - G.cost x + (G.cost (y ⊓ x) - G.cost y) = G.rank x y := by
  have h := G.valid_inf hy hx
  rw [← G.gap_eq_cost_sub h hx (G.gap_of_le h hx inf_le_right),
    ← G.gap_eq_cost_sub h hy (G.gap_of_le h hy inf_le_left),
    G.gap_inf hy hx, inf_comm, G.gap_inf hx hy]
  rfl

private theorem by_sup (hx : G.valid x) (hy : G.valid y) :
    G.cost y - G.cost (y ⊔ x) + (G.cost x - G.cost (y ⊔ x)) = G.rank x y := by
  have h := G.valid_sup hy hx
  rw [← G.gap_eq_cost_sub hy h (G.gap_of_le hy h le_sup_left),
    ← G.gap_eq_cost_sub hx h (G.gap_of_le hx h le_sup_right),
    G.gap_sup hy hx, sup_comm, G.gap_sup hx hy]
  rfl

end

lemma Tender.rank [ShellAPI] (h : Tender S V) (hv : IsOpen V)
    (hu : Plain S V U w e) (hw : 0 ≤ w) {W} (hy : (physical p D).valid W)
    {x : BLine K} (hx : x ∈ V) :
    ∃ c, Tendsto (fun z ↦ (physical p D).rank (U z) W) x.cn (𝓝 c) := by
  have hp := (hu.shows hw).showsOn.presented
  obtain ⟨_,tu⟩ := h hp _ hx
  have ev : ∀ᶠ z in x.cn, (physical p D).valid (U z) :=
    ((tendsto_pt_cn x).eventually (hv.eventually_mem hx)).mono fun _ hz ↦ hp.isShell hz
  have tw := tendsto_const_nhds (x := (physical p D).cost W) (f := x.cn)
  cases hu with
  | rows a b m e =>
    have hm : PresentedOn S V (fun z ↦ W ⊓ U z) :=
      .rows _ _ _ ((physical p D).valid_inf hy a.valid) b.valid m.step m.ink (fun z hz u hsu ↦ by
        rw [Pi.inf_apply, Pi.inf_apply, e z hz u hsu, inf_assoc])
    obtain ⟨_,t⟩ := h hm _ hx
    exact ⟨_, ((t.sub tu).add (t.sub tw)).congr' (ev.mono fun _ hz ↦ by_inf (physical p D) hz hy)⟩
  | draws a b m e =>
    have hm : PresentedOn S V (fun z ↦ W ⊔ U z) :=
      .images _ _ _ a.valid ((physical p D).valid_sup hy b.valid) m.step m.ink (fun z hz u hsu ↦ by
        rw [Pi.sup_apply, Pi.sup_apply, e z hz u hsu, sup_assoc])
    obtain ⟨_,t⟩ := h hm _ hx
    exact ⟨_, ((tw.sub t).add (tu.sub t)).congr' (ev.mono fun _ hz ↦ by_sup (physical p D) hz hy)⟩

variable [IsAlgClosed (Tilt p (Cp p))]

lemma branch_frequent (d : Disk K) {a} (ha : a ∈ Metric.closedBall d.c d.r) :
    ∃ᶠ z in d.g.cn, z ∈ Metric.ball a d.r := by
  let b := {d with c := a}
  have eg : b.g = d.g := gauss_congr ha
  apply frequently_comap.mpr
  rw [← eg]
  intro h
  obtain ⟨x,hx,hh⟩ :=
    ((mem_closure_iff_frequently.mp b.g_mem_closure_opened).and_eventually
      (eventually_eventually_nhds.mpr h)).exists
  obtain ⟨_, ⟨z,rfl⟩, hz, no⟩ :=
    ((mem_closure_iff_frequently.mp (denseRange_pt x)).and_eventually
      ((b.isOpen_opened.eventually_mem hx).and hh)).exists
  exact no ⟨z,rfl,hz⟩

/-- Discharge the last hypothesis in `Theory.ordinary_pages` using one branch per index.
In fact the estimate may choose the branch for each ε. -/
theorem Tender.one_branch [ShellAPI] (h : Tender S V) (hv : IsOpen V) {s : Scale}
    {L : ℕ → Type} [∀ i, AddCommGroup (L i)] [∀ i, Finite (L i)] [∀ i, PPower p (L i)]
    {U : K → OShell p L} (hw : 0 ≤ w)
    (hu : ∀ᶠ i in s.l, Printed S V (fun z => U z i) (s.n i * w) e)
    (hb : ∀ z, pt z ∈ V → ∀ᶠ d in buds z, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in s.l,
      ∃ a ∈ Metric.closedBall d.c d.r, ∀ y ∈ Metric.ball a d.r,
        (physical p (L i)).rank (U y i) (U z i) / ((s.n i : ℝ)^2 * s.M i) ≤ ε) :
    ∀ z, pt z ∈ V → ∀ᶠ d in buds z, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in s.l,
      ∀ᶠ y in d.fronds, (physical p (L i)).rank (U y i) (U z i) /
        ((s.n i : ℝ)^2 * s.M i) ≤ ε := by
  intro z hz
  filter_upwards [hb z hz, buds_closed (hv.mem_nhds hz)] with d hd hc ε he
  filter_upwards [hd _ (half_pos he), hu] with i hi hu
  obtain ⟨a,ha,hs⟩ := hi
  have hw' := mul_nonneg (Nat.cast_nonneg (s.n i)) hw
  have hp := hu.plain hw'
  obtain ⟨c,t⟩ := h.rank hv hp hw' (hp.shell hw' hz) (hc d.g_mem_closed)
  let r := (s.n i : ℝ)^2 * s.M i
  have le : c / r ≤ ε / 2 :=
    le_of_tendsto_of_frequently (t.div_const r) ((branch_frequent d ha).mono hs)
  exact ((t.div_const r).mono_left (Mist.fronds_cn d)).eventually
    (eventually_le_nhds (le.trans_lt (half_lt_self he)))
