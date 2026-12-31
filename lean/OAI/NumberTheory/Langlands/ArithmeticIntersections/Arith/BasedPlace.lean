module

public import OAI.NumberTheory.Langlands.Based
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Place
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Roof
import OAI.NumberTheory.Langlands.AFExact

/-! # Places lift to the based subsystem -/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith} [NeutralTensor R]

public theorem Bundle.Integral.based_iff {A B : R.Bundle} {f : Mor A.gen B.gen}
    (h : A.Integral B f) (iso : f.IsIso) : Based A.obj ↔ Based B.obj := by
  let g : Mor A.inRat B.inRat := ⟨f,h.rat⟩
  have i : g.IsIso := rat_faithful.of_map_isIso iso
  rw [Based.bundle_iff,Based.bundle_iff]
  exact ⟨fun h => h.of_epi i.epic, fun h => h.of_mono i.monic⟩

public theorem Place.path_based (v : R.Place) (a : ℝ) : Based (v.path a).rep.obj := by
  let A := (v.path a).rep
  rcases le_total a 0 with h|h
  · have k : A.Integral R.unit (aid _) := by
      apply (A.integral_form _ _).mp
      apply (Form.le_iff (P := tUnit R.G) ..).mp
      rw [Form.form_rep,← v.path_zero]
      exact v.path_mono h
    exact (k.based_iff (.aid _)).mpr .unit
  · have k : R.unit.Integral A (aid _) := by
      apply (R.unit.integral_form _ _).mp
      apply (Form.le_iff (P := tUnit R.G) ..).mp
      rw [Form.form_rep,← v.path_zero]
      exact v.path_mono h
    exact (k.based_iff (.aid _)).mp .unit

private theorem lift_le {P : R.based.G} {L M : Form P}
    (h : R.unbase.form L ≤ R.unbase.form M) : L ≤ M := by
  obtain ⟨f,hf⟩ := (Bundle.integral_form (R.unbase.bundle L.rep) (R.unbase.bundle M.rep)
    (aid _)).mp ((Form.le_iff ..).mp h)
  refine (Form.le_iff ..).mpr ⟨f,?_⟩
  exact (R.unbase.bundle_map L.rep M.rep f).symm.trans hf

private theorem lift_eq {P : R.based.G} {L M : Form P}
    (h : R.unbase.form L = R.unbase.form M) : L = M :=
  le_antisymm (lift_le h.le) (lift_le h.ge)

private theorem lift_bundle (A : R.Bundle) (h : Based A.obj) :
    R.unbase.form (A.basedLift h).form = A.form := by
  rw [R.unbase.form_bundle]
  -- dependent form
  have aux (B C : R.Bundle) (e : B = C) : HEq B.form C.form := by cases e; rfl
  exact eq_of_heq (aux _ _ (A.unbase_basedLift h))

public theorem unbase_place_surjective : Function.Surjective R.unbase.place := by
  intro v
  let p : ℝ → Form (tUnit R.based.G) :=
    fun a => ((v.path a).rep.basedLift (v.path_based a)).form
  have hp (a) : R.unbase.form (p a) = v.path a := (lift_bundle ..).trans (Form.form_rep _)
  let w : R.based.Place := {
    path := p
    weight := v.weight
    weight_pos := v.weight_pos
    path_mono := by
      intro a b h
      apply lift_le
      rw [hp,hp]
      exact v.path_mono h
    path_zero := lift_eq (by
      rw [hp,v.path_zero,R.unbase.form_unit]
      exact (Form.reframe_refl _).symm)
    path_add := fun a b => lift_eq (by
      rw [hp,v.path_add,R.unbase.form_reframe,R.unbase.form_tensor,hp,hp]
      have k := ((v.path a).tensor (v.path b)).reframe_refl
      exact congrArg (fun z => z.reframe (tLUnit (tUnit R.G))) k.symm)
    path_deg := fun a => (Bundle.deg_form _).trans (v.path_deg a) }
  refine ⟨w, ?_⟩
  have aux {x y : R.Place} (d : x.weight = y.weight) (p : x.path = y.path) : x = y := by
    cases x; cases y
    congr
  refine aux rfl (funext fun a => ?_)
  rw [R.unbase.path_place]
  exact (Form.reframe_refl _).trans (hp a)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
