module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Stem.SecondTailRibbon
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.SecondBoxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenueAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.Sound
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.SecondTailStrip
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra

/-!
# The lower quiet sector

The cove in the punctured wedge lies away from the venue cores.
On `below` (through the lower boundary of the strip) we're also off
the thin tubes. We often infer agreement there with a simpler field
(no fast waves, no focused terms), which supplies the regular part
of a wedge-smooth estimate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Stem

set_option autoImplicit false

public section
noncomputable section
open scoped EvRW

open Set ER Veil Wedge
variable {c : Source.Config} {j : Job c} (hg : Ground j) {v : j.Venue}
include hg

lemma cove_exterior (hv : v.Sound) : cove j ∩ j.arena ⊆ v.exterior := by
  rintro x ⟨hc, hx⟩
  exact ⟨hx, fun hb => (hv.cores_subset hg.deck (interior_subset
    (hv.boxes_cores hg.deck (by linarith only [hv.half_pos]) (subset_closure hb)))).2 hc⟩

lemma free_tubes (hv : v.Sound) {x : Pt} (hc : x ∈ cove j) (hz : freeSide j x) :
    x ∉ j.tubes (j.w / 2) := by
  intro hin
  obtain ⟨i, n, hx⟩ := Job.tubes_mono (show j.w / 2 ≤ 32 * j.w by linarith only [hv.pos]) hin
  have hp := hv.cove i _ ⟨hx, (j.echo_cove _).mpr hc⟩
  rw [j.echo_rel] at hp
  rcases hz with hlo | hhi
  · exact hlo.not_ge ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (hg.deck.sound.ρ_nonneg x)).trans hp.2.1)
  · exact hhi.not_ge hp.2.2

lemma below_dense {x : Pt} (hc : x ∈ cove j)
    (hx : j.D.v x ≤ j.D.lo (j.D.θ x)) :
    x ∈ closure (interior (below j)) := by
  let hd := hg.deck.sound
  refine closure_mono (interior_mono ?_) (hd.core_thick_punct ⟨hc, (hd.core_cove hc).mpr hx⟩)
  rintro y ⟨⟨c, h⟩, p⟩
  exact ⟨⟨c, p⟩, (hd.core_cove c).mp h⟩

/-- Criterion using a regular part defined even beyond the cove:
suffices to have equality below, and the costed difference estimate
on the punctured wedge (no need to split into regions). -/
lemma split_full {G : Gauge} {I : Set ℝ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f a : ℋ (Pt → E)} {s : ℋ ℝ} {b : ℝ}
    (reg : ∀ x : ℋ Pt, Ev (x 0 ∈ I) → bounded x → G.Sym ⊤ a x 1 s)
    (lower : ∀ x : ℋ Pt, Ev (x ∈ below j) → Ev (f x = a x))
    (bound : ∀ x : ℋ Pt, Ev (x 0 ∈ I) → Point j x →
      G.Sym ⊤ (f - a) x (j.cost x) (s * j.ρ x ^ b)) :
    Tail.WSmooth G j.D I (fun _ => s) b f := by
  refine ⟨⟨a, fun x h => reg x (h.mono And.left) (cove_bounded hg (h.mono And.right)),
    ?_, ?_, ?_⟩, ?_⟩
  · have e : Ev (∀ x ∈ below j, f x = a x) :=
      Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr (lower x)
    exact e.mono fun e x _ hc hp h => sub_eq_zero.mpr (e x ⟨⟨hc, hp⟩, h⟩)
  · intro x hx
    exact (bound x (hx.mono And.left) ⟨hg, hx.mono fun e =>
      ⟨(wedge_cove hg e.2.1).mpr e.2.2.2, e.2.2.1⟩⟩).uc
  · intro x hx
    have hs := hx.mono And.right
    have u := bound x (hx.mono And.left) (Point.of_band hg hs)
    evrw [Point.cost (hs.mono And.left), Point.rho (hs.mono And.left)] at u
    exact u
  · intro x hx
    have p : Point j x := by
      refine ⟨hg, hx.mono fun e => ⟨e.2.1, fun h => e.2.2 ?_⟩⟩
      have eq : x = j.D.axis (x 0) := by simp [Drum.axis, ← h]
      exact eq.symm ▸ hg.deck.sound.axis_mem_strip _
    have e := Point.plain (Ev.not_iff.mp (hx.mono fun e => e.2.2))
    have t := hx.mono And.left
    have w := bound x t p
    evrw [e.mono And.left, e.mono And.right] at w
    simp only [Real.one_rpow, mul_one] at w
    simpa using w.add (reg x t p.bd)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Stem
