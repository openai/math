module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts.Stack
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorGeneric
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Saturation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Subobject

/-!
# Arithmetic direct sum frames
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory

namespace BSD.SharedCat.Parts

open BSD.P2 BSD.P2.H

variable {I : Type*} {A : Arith} {X Y : I → A.C} {B C : A.C}
  (p : Parts X B) (q : Parts Y C)

/-- Frame on the generic fibre. -/
def gen : Parts (fun i => A.η.obj (X i)) (A.η.obj B) := p.map A.η

/-- Frame tensored on the right. -/
def right (Z : A.C) : Parts (fun i => X i ⊗ Z) (B ⊗ Z) :=
  p.map (tensorRight Z)

/-- Frame on a reduction. -/
def red (d : Depth A) : Parts (fun i => d.red (X i)) (d.red B) := p.map d.R

lemma gen_ι (i) : p.gen.ι i = A.η.map (p.ι i) := rfl
lemma gen_π (i) : p.gen.π i = A.η.map (p.π i) := rfl
lemma right_ι (Z) (i) : (p.right Z).ι i = p.ι i ▷ Z := rfl
lemma right_π (Z) (i) : (p.right Z).π i = p.π i ▷ Z := rfl
lemma red_ι (d) (i) : (p.red d).ι i = d.redMap (p.ι i) := rfl
lemma red_π (d) (i) : (p.red d).π i = d.redMap (p.π i) := rfl

variable (s : ∀ i, Subobject (X i)) (u : ∀ i, Cut (X i))

lemma liftCut_stack :
    liftCut (p.stack s) = p.gen.stack (fun i => liftCut (s i)) :=
  p.fmap_stack s _

lemma rational_stack (hu : ∀ i, Rational (u i)) :
    Rational (p.gen.stack u) := by
  refine ⟨p.stack (fun i => sat (u i)), ?_⟩
  simp [p.liftCut_stack, fun i => (hu i).liftCut_sat]

lemma sat_stack (hu : ∀ i, Rational (u i)) :
    sat (p.gen.stack u) = p.stack (fun i => sat (u i)) := by
  apply eq_of_forall_le_iff
  intro v
  rw [(p.rational_stack u hu).le_sat_iff, p.gen.le_stack, p.le_stack]
  refine forall_congr' fun i => ?_
  rw [(hu i).le_sat_iff, liftCut_push]
  rfl

lemma pushCut_π_stack (i) : pushCut (p.π i) (p.gen.stack u) = u i :=
  p.gen.push_π_stack u i

lemma push_π_stack_red (d : Depth A) :
    (p.stack s).push (d.π B) =
      (p.red d).stack (fun i => (s i).push (d.π _)) :=
  p.push_stack _ _ _ _ (fun _ => (d.π_redMap _).symm)

lemma tensorCut_stack (v : Cut C) :
    p.gen.stack u ⊗ₖ v =
      (p.right C).gen.stack (fun i => u i ⊗ₖ v) := by
  apply le_antisymm
  · rw [le_stack]
    intro i
    rw [gen_π, right_π, ← tensorHom_id,
      ← pushCut, pushCut_tensor, pushCut_π_stack, pushCut_id]
  · rw [stack_le]
    intro i
    rw [gen_ι, right_ι, ← tensorHom_id, ← pushCut, pushCut_tensor, pushCut_id]
    exact tensorCut_mono (p.gen.push_ι_le_stack u i) le_rfl

lemma tensor_stack (v : Subobject C) :
    (p.stack s).tensor v = (p.right C).stack (fun i => (s i).tensor v) := by
  apply le_antisymm
  · rw [le_stack]
    intro i
    rw [right_π, ← tensorHom_id, Subobject.push_tensor, push_π_stack, Subobject.push_id]
  · rw [stack_le]
    intro i
    rw [right_ι, ← tensorHom_id, Subobject.push_tensor, Subobject.push_id]
    exact Subobject.tensor_mono (p.push_ι_le_stack s i) le_rfl

section length

variable [Fintype I]

include p in
lemma mass_eq_sum : mass B = ∑ i, mass (X i) :=
  p.len_eq_sum A.massLen

include p in
lemma deg_eq_sum : deg B = ∑ i, deg (X i) :=
  (deg_iso (p.diagIso (ofBiproduct X) (fun _ => Iso.refl _))).trans (deg_biproduct X)

lemma mass_stack : mass (p.stack s : A.C) = ∑ i, mass (s i : A.C) :=
  (p.stacked s).mass_eq_sum

lemma subdeg_stack : subdeg (p.stack s) = ∑ i, subdeg (s i) :=
  (p.stacked s).deg_eq_sum

lemma size_stack_gen : size (p.gen.stack u) = ∑ i, size (u i) :=
  p.gen.len_stack u (Length.std _)

lemma size_stack_torsion [∀ i, Torsion (X i)] [Torsion B] :
    size (p.stack s) = ∑ i, size (s i) :=
  p.subdeg_stack s

lemma cutDeg_stack (hu : ∀ i, Rational (u i)) :
    cutDeg (p.gen.stack u) = ∑ i, cutDeg (u i) := by
  change subdeg (sat _) = _
  rw [p.sat_stack u hu,subdeg_stack]; rfl

lemma dist_stack_gen (v : ∀ i, Cut (X i)) :
    dist (p.gen.stack u) (p.gen.stack v) = ∑ i, dist (u i) (v i) := by
  simp only [LengthLattice.dist_eq,← stack_sup,← stack_inf,size_stack_gen,Finset.sum_sub_distrib]

lemma dist_stack_torsion [∀ i, Torsion (X i)] [Torsion B]
    (t : ∀ i, Subobject (X i)) :
    dist (p.stack s) (p.stack t) = ∑ i, dist (s i) (t i) := by
  simp only [LengthLattice.dist_eq,← stack_sup,← stack_inf,size_stack_torsion,
    Finset.sum_sub_distrib]

end length

lemma onSub_stack (d : Depth A) :
    d.onSub (p.stack s) = p.stack (fun i => d.onSub (s i)) := by
  apply le_antisymm
  · rw [le_stack]
    intro i
    rw [← d.onSub_push, push_π_stack]
  · rw [stack_le]
    intro i
    rw [← d.onSub_push]
    exact d.onSub_mono (p.push_ι_le_stack s i)

lemma down_stack (d : Depth A) :
    d.down B = p.stack (fun i => d.down (X i)) := by
  simpa using p.onSub_stack ⊤ d

include p in
lemma kills_iff (d : Depth A) : d.Kills B ↔ ∀ i, d.Kills (X i) := by
  simp only [Depth.kills_iff_down, p.down_stack d]
  rw [← p.stack_bot, p.stack_injective.eq_iff, funext_iff]
  rfl

lemma pushCut_stack (f : B ⟶ C) (g : ∀ i, X i ⟶ Y i)
    (h : ∀ i, p.ι i ≫ f = g i ≫ q.ι i) :
    pushCut f (p.gen.stack u) = q.gen.stack (fun i => pushCut (g i) (u i)) :=
  p.gen.push_stack _ _ _ (fun i => A.η.map (g i)) (by
    intro i
    rw [gen_ι, gen_ι, ← A.η.map_comp, ← A.η.map_comp, h])

lemma pullCut_stack (f : C ⟶ B) (g : ∀ i, Y i ⟶ X i)
    (h : ∀ i, f ≫ p.π i = q.π i ≫ g i) :
    pullCut f (p.gen.stack u) = q.gen.stack (fun i => pullCut (g i) (u i)) :=
  p.gen.pull_stack _ _ _ (fun i => A.η.map (g i)) (by
    intro i
    rw [gen_π, gen_π, ← A.η.map_comp, ← A.η.map_comp, h])

include p in
lemma bundle [h : ∀ i, Bundle (X i)] : Bundle B := by
  rw [bundle_iff_hom]
  intro _ ht f
  refine p.π_ext (fun i => ?_)
  rw [zero_comp]
  exact (h i).eq_zero_of_torsion ht _

end BSD.SharedCat.Parts

end OAI.NumberTheory.BirchSwinnertonDyer
