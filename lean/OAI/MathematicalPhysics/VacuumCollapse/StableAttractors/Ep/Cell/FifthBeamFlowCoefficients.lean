module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamTransfer
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamTraceAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamFlow -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Hamel

-- internal

/-!
# Linearity in data of a given key

For `Mixed`. In the integral step take a linear extension
of the Duhamel formula at a given point; mixed coefficients commute
exactly with such extension; it maps null fields to negligible
values.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell

set_option autoImplicit false
noncomputable section
public section

open Fifth ER
open MeasureTheory -- internal

variable [Epoch]

theorem liftIn_linear [Cur] (c : Cell) : IsLinearMap ℂ c.liftIn := /-impl-/ by
  constructor
  · intro u v
    funext q x
    cases q with
    | harm =>
      simp only [Pi.add_apply, liftIn]
      split
      · rw [Matrix.mulVec_add, smul_add]
      · rw [add_zero]
    | lf | mixed => exact (add_zero 0).symm
  · intro s u
    funext q x
    cases q with
    | harm =>
      simp only [Pi.smul_apply, liftIn]
      split
      · rw [Matrix.mulVec_smul, smul_comm]
      · rw [smul_zero]
    | lf | mixed => exact (smul_zero s).symm

variable [BeamOK] {c : ℋ Cell} {v : ℋ Entry} {u : ℋ Feed}
  {i : ℋ Addr} {n : ℋ ℤ} {q : ℋ Far.Charge} {x : ℋ (X 4)}

/-- If a key is negligible, so are outgoing profiles with that key. -/
theorem give_negl (hc : Ev c.Ok) (hi : Ev (i ∈ c.slots))
    (hv : ∀ q : ℋ Far.Charge, Ev (q ∈ carrier.charges) →
      Ev (c.key q = (book.recipe c.vertex).proj (Far.single i n)) →
      ∀ x : ℋ (X 4), (view c).has x → K.Negl (v q x)) :
    K.Vanish (c.give v i n) := /-impl-/ by
  simp only [give_grab]
  intro Y
  have h := has_outCut (slot_has hc hi)
  refine h.grab_negl fun hr => hv _ hr.mem ?_ _ (h.at_view hr.op)
  evt [hc, hi, cellNet]
  rw [(outCut_eqs _ _).1]
  change (book.recipe c.vertex).proj (Far.single (c.slot (c.port i)) n) = _
  rw [hc.slot hi]

/-- If all incoming profiles with a key are negligible,
so are all charges with that key in the lift. -/
theorem liftIn_negl (hx : (view c).has x)
    (hu : ∀ i : ℋ Addr, Ev (i ∈ c.inputs) → ∀ n : ℋ ℤ,
      Ev (c.key q = (book.recipe c.vertex).proj (Far.single i n)) →
      K.Vanish (u i n)) :
    K.Negl (c.liftIn u q x) := /-impl-/ by
  simp only [lift_write]
  rcases write_cases hx q with h | ⟨p, n, hq, h⟩
  · refine Scale.Negl.zero.congr ?_
    evt [h]; exact (h _).eq_of_nhds.symm
  have hn : K.Negl (c.incoming u p n ((c.tube p).time x, (c.tube p).labels x)) := by
    refine h.incoming_negl fun hl => ?_
    exact hu _ hl n (by evt [hq]; rw [hq]; rfl) _
  refine (belt_negl ((c.tube p).labels x) hn).congr ?_
  evt [hq, h.port] with hq hp
  simp only [hq, writeOut, ite_eq_left hp]

-- begin internal

omit [BeamOK] in
private theorem linear_collect [Cur] (c : Cell) (p : Port) (t : ℝ) (y : X 3) :
    ∃ L : CTenF →ₗ[ℂ] Ten ℂ, ∀ g : CTenF,
      IntervalIntegrable (c.pushAlong p g t y) volume c.lo t → c.collect p g t y = L g := by
  let P : CTenF →ₗ[ℂ] ℝ → Ten ℂ :=
    { toFun := fun g => c.pushAlong p g t y
      map_add' := by intros; funext s; exact Matrix.mulVec_add ..
      map_smul' := by
        intros; funext s
        simp only [pushAlong, Pi.smul_apply, Matrix.mulVec_smul, RingHom.id_apply] }
  obtain ⟨A, hA⟩ := Hamel.exists_integral (E := Ten ℂ) ℂ (volume.restrict (Set.Ioc c.lo t))
  obtain ⟨B, hB⟩ := Hamel.exists_integral (E := Ten ℂ) ℂ (volume.restrict (Set.Ioc t c.lo))
  exact ⟨(A - B).comp P, fun g h =>
    (congrArg₂ (· - ·) (hA (P g) h.1) (hB (P g) h.2)).symm⟩

-- end internal

/-- At a charge and point the harmonic primitive agrees on data obeying
a `Band` estimate with an internal linear function of that charge alone,
mapping null fields to negligible values. -/
theorem primitive_linear (hx : (view c).has x) (q : ℋ Far.Charge) :
    ∃ L : ℋ (CTenF →ₗ[ℂ] Ten ℂ),
      (∀ (v : ℋ Entry) (e b : ℝ), (view c).Band 0 e b (v q) →
        Ev (c.primitive v q x = L (v q))) ∧
      (∀ g : ℋ CTenF, (view c).Null g → K.Negl (L g)) := /-impl-/ by
  rcases write_cases hx q with h | ⟨p, n, hq, h⟩
  · refine ⟨0, fun _ _ _ _ => ?_, fun _ _ => .zero⟩
    evt [h]; rw [primitive_write]; exact (h _).eq_of_nhds
  let t : ℋ ℝ := (c.tube p).time x
  let y : ℋ (X 3) := (c.tube p).labels x
  let P : ℋ (CTenF →ₗ[ℂ] Ten ℂ) := (linear_collect c p t y).choose
  have hPass (g : ℋ CTenF) (e b : ℝ) (hg : (view c).Band 0 e b g) :
      Ev (c.collect p g t y = P g) := by
    evt [h.pass_int (band_cont hg)] with hi
    exact (linear_collect c p t y).choose_spec g hi
  refine ⟨rayBelt y • P, ?_, ?_⟩
  · intro v e b hv
    evt [h.port, hq, hPass _ _ _ hv] with hp hq he
    rw [LinearMap.smul_apply, ← he, hq, primitive_write]
    simp only [writeOut, ite_eq_left hp]
    rfl
  · intro g hg
    have hz := h.collect_negl (view c) hg (fun _ hs => (h.shorter hs).at_view)
    exact belt_negl y (hz.congr (hPass g 0 0 hg.band))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell
