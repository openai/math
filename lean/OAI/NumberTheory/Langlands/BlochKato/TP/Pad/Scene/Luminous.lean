module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Scene.Mass
import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Stage.PoolLight
import OAI.NumberTheory.Langlands.BlochKato.TP.RayOps

/-!
# High lifts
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

private def graph (s : Cost P) (i : ℕ) : Set ((S.X i).R × (S.X i).R) :=
  {p | p.2 ∈ (S.X i).pool S.K .unit s 0 0 ∧ (S.X i).B.cut 1 (p.2*p.2) = p.2 ∧
    (S.X i).B.slice .high p.2 = p.1}

private theorem stable (s : Cost P) (i : ℕ) : (S.X i).E.Stable (S.graph s i) := by
  rintro m ⟨x,y⟩ ⟨hy : y ∈ _, he : (S.X i).B.cut 1 (y*y) = y,
    hs : (S.X i).B.slice .high y = x⟩
  refine ⟨(S.X i).pool_stable S.K m hy, ?_, ?_⟩
  · change (S.X i).B.cut 1 ((m • y) * (m • y)) = m • y
    rw [← (S.X i).B.smul_mul _ m, (S.X i).B.equiv_cut _ 1 m, he]
  · change (S.X i).B.slice .high (m • y) = m • x
    rw [(S.X i).B.equiv_slice _ _ m, hs]

private theorem seek {s : Cost P} {x : S.R} (hx : x ∈ S.lift .high s 0 0) :
    ∃ y : S.R, ∀ᶠ ω in S.T.env, (S.rep x ω, S.rep y ω) ∈ S.graph s (S.T.idx ω) :=
  S.T.solve (S.graph s) (.of_forall (S.stable s)) x
    ((S.mem_lift.mp hx).mono (fun ω h => (S.src ω).pool_light S.K h))

theorem luminous : S.B.Luminous := by
  intro s x hx
  rw [← S.B.ribbon_zero, S.ribbon_positive (show Band.high.Pos from one_half_pos)] at hx
  obtain ⟨y, hy⟩ := S.seek hx
  have hu : y ∈ S.B.ribbon .unit s 0 :=
    S.lift_zero_le (S.mem_lift.mpr (hy.mono fun _ h => h.1))
  rw [S.B.ribbon_zero] at hu
  refine ⟨⟨y, hu.1⟩, Spectrum.Trunc.ext ?_, hu, ?_⟩
  · change S.spectrum.cut 1 (y*y) = y
    apply S.eq
    filter_upwards [hy, S.mul y y, S.cut 1 (y*y)] with ω h e f
    rw [f, e]
    exact h.2.1
  · change S.spectrum.slice .high y = x
    apply S.eq
    filter_upwards [hy, S.slice .high y] with ω h e
    exact e.trans h.2.2

end Scene

end OAI.NumberTheory.Langlands.BlochKato.TP.Pad
