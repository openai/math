module

public import OAI.NumberTheory.Langlands.Fr.Analytic
public import OAI.NumberTheory.Langlands.Fr.FramedAPI
public import OAI.NumberTheory.Langlands.Digit.Moves
public import OAI.NumberTheory.Langlands.Digit.ShellAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Period.PPower
import OAI.NumberTheory.Langlands.Digit.MovesGenerators
import OAI.NumberTheory.Langlands.Study.StudyWittModule
import OAI.NumberTheory.Langlands.BLine.HarmBasic
import OAI.NumberTheory.Langlands.Fr.Bridge

/-!
# Moving lattice presentations from analytic frames
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Fr

open Matrix Set Digit LatticeModifications.Period BLine

variable {p : ℕ} [Fact p.Prime]
  {S : Study (Tilt p (Cp p))} {V : Set (BLine (Tilt p (Cp p)))}
  {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "A" => AinfC p
local notation "K" => Tilt p (Cp p)

theorem Charts.showsOn [ShapeAPI p] [ShellAPI]
    {M : K → ℝ → Fr p ι} {g b : GL ι ℚ_[p]} {T : ℝ}
    (h : Charts S V M g b T) (ht : 0 ≤ T) :
    ShowsOn S V (fun z => path g b (M z) T) 0 T := by
  obtain ⟨m, hm⟩ := PPower.exists_kill (p := p) (D := DA p (Rel g b))
  obtain ⟨C, hc, hh⟩ := h.charts m
  refine .columns _ (hc.map fun c z i => present g b ((c z).col i)) ?_ ht ?_
  · intro u hu i
    apply Study.MRegOn.map
    exact Study.mRegOn_pi fun j => (hh u hu j i).1.mRegOn
  intro z _ u hu
  choose e he using fun i j => (hh u hu i j).2 z
  let N := Matrix.of (fun i j => C u z i j + (p : A)^m * e i j)
  rw [path, raw_lift _ _ (by positivity) N he, range_mulVecLin, sup_comm,
    Submodule.map_span, ← range_comp]
  have : dp g b ∘ N.col =
      fun i => inc p _ (present g b ((C u z).col i)) := by
    funext i
    change inc p _ (present g b (N.col i)) = _
    have col : N.col i = (C u z).col i + (p^m : ℕ) • (fun j => e j i) := by
      ext j
      rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow]
      rfl
    rw [col, map_add, map_nsmul, hm, add_zero]
  rw [this]

theorem Charts.movesOn [API p] [ShellAPI]
    {M : K → ℝ → Fr p ι} {g b : GL ι ℚ_[p]} {T : ℝ}
    (h : Charts S V M g b T) (ht : 0 ≤ T) :
    MovesOn S V (fun z => path g b (M z) T) := by
  refine ⟨⟨_, _, h.showsOn ht⟩, ?_⟩
  have cost (z) : (physical p (Rel g b)).cost (path g b (M z) T) = T * rate g (M 0) := by
    rw [(path_ray (h.bounds z)).cost ⟨ht, le_rfl⟩, rate, h.ht z 0]
    rfl
  simp_rw [cost]
  exact harmOn_const _

end OAI.NumberTheory.Langlands.Fr
