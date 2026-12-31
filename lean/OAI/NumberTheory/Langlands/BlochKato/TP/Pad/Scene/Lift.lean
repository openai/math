module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Scene.Budget
import OAI.NumberTheory.Langlands.BlochKato.TP.Band.LipBound.Short

/-!
# Ribbon transfer formula
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pad

variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]

namespace Scene
variable {A : Chart P} {w : Widths} {l : Script P} (S : Scene A w l)
variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P]
variable {I : Band} {s d : Cost P} {x : S.R} {ε : ℝ}

def lift (I : Band) (s d : Cost P) (ε : ℝ) : AddSubgroup S.R :=
  S.group (fun i => (S.X i).pool S.K I s d ε)

theorem mem_lift :
    x ∈ S.lift I s d ε ↔ ∀ᶠ ω in S.T.env, S.rep x ω ∈ (S.src ω).pool S.K I s d ε :=
  Iff.rfl

theorem lift_band {J : Band} (h : I ≤ J) :
    S.lift I s d ε ≤ S.lift J s d ε := by
  intro x hx
  exact S.mem_lift.mpr ((S.mem_lift.mp hx).mono fun ω hx => (S.src ω).pool_band S.K h hx)

theorem ribbon_le_lift (hε : 0 < ε) : S.B.ribbon I s d ≤ S.lift I s d ε := by
  obtain ⟨e, he⟩ := I.lip_affine s d
  obtain ⟨δ, hδ, hp⟩ := S.K.absorb e hε
  refine I.induction_small (fun J => S.B.ribbon J s d ≤ S.lift J s d ε) (half_pos hδ) ?_ ?_
  · intro J hj hsp x hx
    obtain ⟨c, lo, hi⟩ := (he.mono hj).upper hsp
    have w : x ∈ S.B.wire J c := S.B.layer.family_le_level lo hx
    refine S.mem_lift.mpr ?_
    filter_upwards [S.part.mp w.1, S.mem_box.mp w.2 _ (half_pos hε)] with ω h1 h2
    exact (S.src ω).part_room_to_pool S.K h1 h2
      (fun r hr => (S.K.pad_mono (hi r hr) _).trans (hp _ _))
  · intro J _ L H spl hL hH
    exact (S.B.layer.family_split spl _).trans_le (sup_le
      (hL.trans (S.lift_band spl.left)) (hH.trans (S.lift_band spl.right)))

theorem mem_ribbon :
    x ∈ S.B.ribbon I s d ↔ ∀ ε : ℝ, 0 < ε → x ∈ S.lift I s d ε := by
  refine ⟨fun hx ε hε => S.ribbon_le_lift hε hx, fun hx => ?_⟩
  refine S.B.mem_family.mpr ⟨?_, fun J _ c hc => S.mem_box.mpr fun ε hε => ?_⟩
  · exact S.part.mpr ((S.mem_lift.mp (hx 1 one_pos)).mono fun ω h =>
      (S.src ω).pool_le_part S.K h)
  · change ∀ᶠ ω in S.T.env, S.rep (S.spectrum.slice J x) ω ∈ (S.src ω).room S.K c ε
    filter_upwards [S.mem_lift.mp (hx ε hε), S.slice J x] with ω h e
    rw [e]
    exact (S.src ω).pool_test S.K h hc

theorem lift_zero_le : S.lift I s d 0 ≤ S.B.ribbon I s d := by
  intro x hx
  exact S.mem_ribbon.mpr fun ε hε => S.mem_lift.mpr
    ((S.mem_lift.mp hx).mono fun ω h => (S.src ω).pool_mono S.K hε.le h)

end Scene

end OAI.NumberTheory.Langlands.BlochKato.TP.Pad
