module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Heart

/-!
# An unparameterized slice as chord model

Using a regular metric on a segment when there is no auxiliary dependence.
There can still be auxiliary variables via the stage displacement
(`once_profile`), or take a trivial meter for just scalar estimates
(`SliceModel`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Chord

set_option autoImplicit false

public section

open scoped Accelerate

noncomputable section

open Cyl Source Meter Chord Gauge

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
variable {M : Meter E ι}

variable {U : ℋ (E → Stage)} {c : Config} {b : Rates} {R A B C : ℋ ℝ}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] in
theorem stop_fst {t : ℋ ℝ} (ht : UnitSeg t) :
    Ev ((stop U t M.x).1 ∈ segment ℝ focus (U M.x).1) := by
  evt [ht] with h
  rw [segment_eq_image']
  exact ⟨t, h, rfl⟩

theorem once_profile [Fintype ι] (hu : Range M c U R A B C)
    (ur : UCAt (M.k + ↑(c.N+2 : ℕ)) U M.x) {m : ℋ Slice}
    (along : ∀ x : ℋ (X 3), Ev (x ∈ segment ℝ focus (U M.x).1) →
      M.G.Sym (M.k + ↑(c.N+2 : ℕ)) m x 1 1 ∧ AtTemp (m x))
    (ha : Ev (skew c b m = 0)) :
    Profile M b 1 U 1 (fun _ _ => m) R A B C := by
  refine Model.profile ?_ hu
  constructor
  · intro t ht
    obtain ⟨s, a⟩ := along _ (stop_fst ht)
    have w := hu.stop ht
    refine ⟨uc_stop ur _, w, ⟨fun _ => Pack.once w.fst s, ?_⟩, fun _ => a⟩
    simp only [sub_self]
    exact Pack.once w.fst Sym.zero
  · intro i
    exact Sym.const (Dom.of_le (by evt [ha] with h; simp [h]))

/-! ## Scalar bounds only -/

variable {G : Gauge}

/-- Slice input. -/
structure SliceModel (G : Gauge) (c : Config) (b : Rates) (x : ℋ (X 3)) (m : ℋ Slice) :
    Prop where
  along : ∀ y : ℋ (X 3), Ev (y ∈ segment ℝ focus x) →
    G.Sym (c.N + 2) m y 1 1 ∧ AtTemp (m y)
  axis : Ev (skew c b m = 0)

abbrev scalar (G : Gauge) : Meter ℝ Unit := ⟨G, 0, 0, 1, ⊤⟩

abbrev PointRange (G : Gauge) (c : Config) (x : ℋ (X 3)) (p : ℋ (X 2)) :=
  Range (scalar G) c (fun _ => (x, p))

variable {x : ℋ (X 3)} {p : ℋ (X 2)} {m : ℋ Slice}

namespace SliceModel

variable (hm : SliceModel G c b x m) (hw : PointRange G c x p R A B C)
include hm hw

private theorem echo :
    Profile (scalar G) b 1 (fun _ => (x, p)) 1 (fun _ _ => m) R A B C := by
  refine once_profile hw (.const _) ?_ hm.axis
  intro y hy
  simpa [scalar] using hm.along y hy

theorem value : G.Dom (res b m (x, p)) R :=
  ((hm.echo hw).val.single false).val

theorem dq (i : Ix) : G.Dom (pd i (res b m) (x, p)) (cost A B C i) :=
  (((hm.echo hw).deriv le_rfl i).single false).val

omit hw in
theorem slip (hw : PointRange G c x 0 R A B C) :
    G.Dom (slipV b m x 0) R ∧ G.Dom (slipV b m x) B :=
  ⟨(((hm.echo hw).slip_zero (fun _ => rfl)).single false).val,
    (((hm.echo hw).slip (fun _ => rfl)).single false).val⟩

end SliceModel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Chord
