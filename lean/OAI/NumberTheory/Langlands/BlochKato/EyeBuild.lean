module

public import OAI.NumberTheory.Langlands.BlochKato.Views
public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.SunAPI
public import OAI.NumberTheory.Langlands.BlochKato.Window
public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.MeasAPI
import OAI.NumberTheory.Langlands.Mark.Exists
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import OAI.NumberTheory.Langlands.BlochKato.Eye.Readings

/-!
# Stage optics from solar specialization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato


open Section ArithmeticIntersections.Packet Mark Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]


open _root_.Filter _root_.Topology _root_.MeasureTheory

namespace Cart

variable [Fam.SweepAPI] [StabilizeAPI]
  {W : Type} [Lattice W] [MulAction Sym W] [MulAction Circuit W]
  {C : Cart F} (v : C.Valid) {A : Lab finiteKit}
include v

section

variable {R : Scope F.Generic W}

namespace Beam

theorem dist_eq (b : C.Beam R) (p : Place A) (x y) :
    dist (R.sun (C.draw p x)) (R.sun (C.draw p y)) = (C.shade R).D x y := by
  have e : ∃ d, ∀ q : Place A, dist (R.sun (C.draw q x)) (R.sun (C.draw q y)) = d := by
    refine ⟨dist (R.sun (C.draw p x)) (R.sun (C.draw p y)), fun q => ?_⟩
    obtain ⟨c, h⟩ := p.exists_sends q
    rw [← v.draw_sends h, ← v.draw_sends h, b.gate.sun, b.gate.sun]
    exact R.liftAction_dist _ c ..
  exact Classical.epsilon_spec e p

variable [Scope.SunAPI]

theorem j_eq (b : C.Beam R) (p : Place A) (x y) :
    R.J (C.draw p x) (R.sun (C.draw p y)) = (C.shade R).j x y := by
  rw [b.valid.sf.J_eq, Shade.j]
  refine (Tendsto.limUnder_eq ?_).symm
  refine ((Tits.tendsto_Q _ _ _).neg).congr (fun t => ?_)
  simp only [Tits.Q, b.valid.sf.dir_norm, b.valid.sf.dir_ray,
    ← v.draw_dilate]
  rw [dist_comm (R.sun _), b.dist_eq v, ← v.draw_zero p, v.dist_draw]
  ring

theorem shade_law (b : C.Beam R) : (C.shade R).Law where
  exists_image A := by
    obtain ⟨p⟩ : Nonempty (Place A) := inferInstance
    exact ⟨{ Space := R.Room, pt := R.sun ∘ C.draw p, dist_pt := b.dist_eq v p }⟩
  le {A} x y := by
    obtain ⟨p⟩ : Nonempty (Place A) := inferInstance
    rw [← b.dist_eq v p, ← v.dist_draw p]
    exact b.valid.sf.sun_dist ..
  norm {A} x := by
    obtain ⟨p⟩ : Nonempty (Place A) := inferInstance
    rw [← b.dist_eq v p, ← v.dist_draw p, v.draw_zero, b.valid.sf.sun_zero, b.valid.sf.sun_norm]
  gate {A B} e x y := by
    obtain ⟨p⟩ : Nonempty (Place B) := inferInstance
    rw [← b.dist_eq v p, v.draw_push, v.draw_push, b.dist_eq v]
  pad {A} B x y := by
    obtain ⟨q⟩ : Nonempty (Place B) := inferInstance
    obtain ⟨p, d⟩ := Place.exists_disjoint A (.of_finite q.finite)
    rw [← b.dist_eq v (A := A.prod B) (p.prod q d), v.draw_tens, v.draw_tens, v.draw_zero,
      add_zero, add_zero, b.dist_eq v]
  line A s t := by
    obtain ⟨p⟩ : Nonempty (Place A) := inferInstance
    rw [← b.dist_eq v p, ← v.dist_draw p, v.draw_anchor, v.draw_anchor]
    let x := C.heat.line p.wires s
    let y := C.heat.line p.wires t
    refine (b.sun_ext.dist_eq x.val y.val).trans ?_
    change dist x y = dist (C.hom.mapCentered x) (C.hom.mapCentered y)
    simp [RankHom.dist_mapCentered]

end Beam

theorem Window.prismatic (b : C.Window R) : (C.shade R).Prismatic where
  sector {A B} x y := by
    obtain ⟨q⟩ : Nonempty (Place B) := inferInstance
    obtain ⟨p, d⟩ := Place.exists_disjoint A (.of_finite q.finite)
    rw [← b.dist_eq v (A := A.prod B) (p.prod q d),
      ← v.dist_draw (A := A.prod B) (p.prod q d), v.draw_tens, v.draw_tens,
      v.draw_zero, v.draw_zero, add_zero, zero_add]
    exact b.sun_apart ⟨_, _, .of_finite p.finite, .of_finite q.finite,
      (v.draw_on p x).2.1, (v.draw_on q y).2.1, d⟩

end

variable {Ω : Type} {R : Ω → Scope F.Generic W}

theorem eye_prismatic (w : ∀ z, C.Window (R z)) : (C.eye R).Prismatic :=
  letI := v.cone
  Eye.prismatic_ofShade _ fun z => (w z).prismatic v

variable [Scope.SunAPI] (b : ∀ z, C.Beam (R z))
include b

theorem sees : C.Sees (C.eye R) R := by
  have := v.cone
  unfold eye
  exact {
    dist := by rw [Eye.shade_ofShade]; exact fun p _ _ z => (b z).dist_eq v p ..
    j := by rw [Eye.shade_ofShade]; exact fun p _ _ z => (b z).j_eq v p ..
    δ := by
      intros
      rw [← v.draw_dilate, ← v.draw_dilate]
      exact (b _).dist_eq v _ _ _
    J p _ _ z := (b z).j_eq v p ..
  }

theorem eye_law [Scope.MeasAPI] [MeasurableSpace Ω] {μ : Measure Ω}
    (r : Scope.Recorded R μ) : (C.eye R).Law μ := by
  have := v.cone
  refine Eye.Law.ofShade (fun z => (b z).shade_law v) ?_
  intro A x y
  obtain ⟨p⟩ : Nonempty (Place A) := inferInstance
  exact (r.obs.dist_sun (C.draw p x) (C.draw p y)).congr
    (Eventually.of_forall fun z => (b z).dist_eq v p x y)

end Cart

theorem Eye.of_dist (X : Geo finiteKit) [IsCone X] {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) :
    let e : Eye X Ω := ofShade (fun _ => ⟨dist⟩)
    e.Law μ ∧ e.Prismatic := by
  have l : Shade.Law (⟨dist⟩ : Shade X) := {
    exists_image A := ⟨{ Space := State X A, pt := id, dist_pt := fun _ _ => rfl }⟩
    le _ _ := le_rfl
    norm _ := rfl
    gate := EN.dist_push
    pad _ _ _ := EN.dist_tens_tens_right ..
    line _ _ _ := rfl
  }
  exact ⟨Law.ofShade (fun _ => l) (fun _ _ _ => aemeasurable_const),
    prismatic_ofShade _ (fun _ => ⟨fun _ _ => rfl⟩)⟩

end OAI.NumberTheory.Langlands.BlochKato
