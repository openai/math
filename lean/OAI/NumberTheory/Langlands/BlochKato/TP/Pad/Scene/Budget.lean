module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Scene.Spectrum
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Scene.FormationTransfer
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Stage.Pool

/-!
# Global budget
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

def box (d : Cost P) : AddSubgroup S.R :=
  ⨅ (ε : ℝ) (_ : 0 < ε), S.group (fun i => (S.X i).room S.K d ε)

theorem mem_box {x : S.R} {d : Cost P} :
    x ∈ S.box d ↔ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ ω in S.T.env, S.rep x ω ∈ (S.src ω).room S.K d ε := by
  simp only [box, AddSubgroup.mem_iInf]
  rfl

def B : Budget S.R (Cost P) where
  toSpectrum := S.spectrum
  box := S.box
  box_inf c d := by
    ext x
    simp only [AddSubgroup.mem_inf, mem_box, Stage.room_inf, eventually_and, forall_and]
  one_mem := by
    refine S.mem_box.mpr fun ε hε => ?_
    filter_upwards [S.one] with ω e
    rw [e]
    exact (S.src ω).room_one S.K hε.le
  cut_mem a hx := by
    refine S.mem_box.mpr fun ε hε => ?_
    rename_i d x
    filter_upwards [S.mem_box.mp hx ε hε, S.cut a x] with ω h e
    rw [e]
    exact (S.src ω).room_cut S.K a h
  mul_mem {c d x y} hx hy := by
    refine S.mem_box.mpr fun ε hε => ?_
    filter_upwards [S.mem_box.mp hx _ (half_pos hε), S.mem_box.mp hy _ (half_pos hε),
      S.mul x y] with ω hx hy e
    rw [e]
    simpa only [add_halves] using (S.src ω).room_mul S.K hx hy

instance : S.B.toSpectrum.Resonates S.E :=
  inferInstanceAs (S.spectrum.Resonates S.E)

theorem box_closed {x : S.R} {c d : Cost P}
    (h : ∀ δ : ℝ, 0 < δ → x ∈ S.B.box (d + δ • c)) : x ∈ S.B.box d := by
  refine S.mem_box.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hp⟩ := S.K.absorb c hε
  exact (S.mem_box.mp (h δ hδ) _ (half_pos hε)).mono fun ω hx =>
    (S.src ω).room_le S.K (hp _ d) hx

theorem closed : S.B.Closed :=
  fun _ _ _ _ _ h => ⟨(h 1 one_pos).1, S.box_closed fun δ hδ => (h δ hδ).2⟩

end Scene

end OAI.NumberTheory.Langlands.BlochKato.TP.Pad
