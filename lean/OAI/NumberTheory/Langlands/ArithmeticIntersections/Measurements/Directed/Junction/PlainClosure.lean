module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction.PlainAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction.Rig.Clock
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction.Raw
import OAI.NumberTheory.Langlands.Length.LengthBipro

/-!
# Unsliced junctions
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction

open scoped Ac

namespace Plain

variable {C : Ac.{0}} [Tensor C] (k : Kit C)

inductive Trivial {C : Ac} : {U V : C} → Mor U V → Prop where
  | refl (X : C) : Trivial (aid X)

def rig : Rig where
  B := C
  caps := {
    rank := k.rank
    tight := fun _ _ => True
    good := Trivial
  }

set_option backward.isDefEq.respectTransparency.types false in
theorem law [Abel C] [Measured C] (hr : ∀ X, k.rank X = len C X) :
    (rig k).caps.Law where
  tensor := k.rank_tensor
  total X := by
    change k.rank (bipro X) = ∑ i, k.rank (X i)
    simp_rw [hr]
    exact (len C).apply_bipro X
  mono _ _ := trivial
  tight_copies _ _ _ := trivial
  good := by
    rintro ⟨U,V,q⟩ I _ h
    change Trivial q at h
    cases h
    change Trivial _
    simp [Bath.repeat]
    exact .refl _

private theorem template (W : C) (hw : 0 < k.rank W) (x : Micro) (r : ℝ) :
    ∃ t : Template W x, t.Valid (rig k).caps r := by
  let z := bip (tUnit C) (tUnit C)
  have h (m) : k.rank (pile W z m) = 2 * k.rank W ^ m := by
    induction m with
    | zero => simp [pile,z,k.rank_bip,k.rank_unit]; norm_num
    | succ m ih => rw [pile, k.rank_tensor, ih, pow_succ, mul_assoc]
  obtain ⟨s, hs⟩ := slots W z x.n
  choose g f e using fun ij : x.Holes => hs _ _ (Micro.Holes.ne ij)
  let t : Template W x := {
    b := ⟨pile W z (x.n+1), _, aid _⟩
    M := fun o => cond o (pile W z x.n) (pile W z (x.n+2))
    insert := s.ins
    emit := s.emit
    leave := g
    fill := f
    square ij := by rw [pair_true]; exact (e ij).symm
    diag i := by
      change s.ins i ≫ₐ s.emit i = aid _ ⊗ₐ aid W
      rw [tMap_aid, s.diag]
  }
  refine ⟨t, ⟨?_, rfl, trivial, trivial, Trivial.refl _⟩, fun _ => trivial, h _, h _, h _⟩
  change 0 < k.rank (pile W z (x.n+1))
  rw [h]
  positivity

theorem templates : HasTemplates (rig k).caps :=
  fun _ _ => ⟨0, Filter.Eventually.of_forall fun _ W hw x => template k W hw.pos x _⟩

variable (fit : ∀ X, k.fits X 0) (free : ∀ {X Y} (f : Mor X Y), k.Free f)

def harness (fit : ∀ X, k.fits X 0) (free : ∀ {X Y} (f : Mor X Y), k.Free f) :
    Rig.Harness (rig k) (Tensor.onStamp C) k where
  map f := f
  map_id _ := rfl
  map_add _ _ := rfl
  map_seq _ _ := rfl
  map_tensor _ _ := rfl
  map_assoc _ _ _ := rfl
  map_braid _ _ := rfl
  rank_caps _ := rfl
  fits_caps X _ h := iff_of_true (k.fits_mono (fit X) h) trivial
  free f := free f

open MeasureTheory

theorem reads {s : Scroll C} (hs : s.Law k) : (harness k fit free).Reads s where
  half {X Y q} h c := by
    change Trivial q at h
    cases h
    have ho : Dress.Valid k (.leaf X c) := ⟨0, fit _⟩
    change k.rank X / 2 ≤ (s.law (.leaf X c) (.leaf X c) (aid _)).real {0}
    rw [hs.id ho]
    have hp := k.rank_nonneg X
    simp [Measure.real, Dress.obj, hp]

end Plain

public theorem plainTheorem : PlainTheorem := by
  intro C _ _ _ k I t o hr fit free ho
  exact Rig.duels_of_templates (R := Plain.rig k) (C := Tensor.onStamp C) (k := k)
    (Plain.law k hr) (Plain.templates k)
    ⟨Plain.harness k fit free, fun j => Plain.reads k fit free (ho.reads j)⟩ ho

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction
