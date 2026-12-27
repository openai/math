module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.Push
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.Tensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Neutral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Gap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorGeneric

/-!
Maps of arithmetic simple scores.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Set Filter Topology _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory BSD.SharedCat BSD.P2.H MeasureTheory

variable {A : Arith} {X Y Z : A.C}

variable {p : X ⟶ Y}

section
variable {f f' : SimpleScore (Subobject X)} {g g' : SimpleScore (Subobject Y)}

section
variable (f f' g g') [Torsion X] [Torsion Y]

theorem d₁_push_le_torsion (p : X ⟶ Y) [Epi p] : (f.push p).d₁ (f'.push p) ≤ f.d₁ f' :=
  integral_mono (integrable_d₁ ..) (integrable_d₁ ..) fun _ => Torsion.dist_push_le ..

theorem d₁_pull_le_torsion (p : X ⟶ Y) [Mono p] : (g.pull p).d₁ (g'.pull p) ≤ g.d₁ g' :=
  integral_mono (integrable_d₁ ..) (integrable_d₁ ..) fun _ => Torsion.dist_pull_le ..

variable [Epi p] [Mono p]

theorem d₁_push_torsion : (f.push p).d₁ (f'.push p) = f.d₁ f' := by
  refine le_antisymm (d₁_push_le_torsion ..) ?_
  simpa using d₁_pull_le_torsion (f.push p) (f'.push p) p

theorem d₁_pull_torsion : (g.pull p).d₁ (g'.pull p) = g.d₁ g' := by
  rw [← d₁_push_torsion (p := p),push_pull,push_pull]

theorem trace_push_torsion : (f.push p).trace = f.trace := lovasz_congr fun _ => subdeg_push_mono ..

theorem trace_pull_torsion : (g.pull p).trace = g.trace := by rw [← trace_push_torsion (p := p),push_pull]

@[simp] theorem d₁_move_torsion (e : X ≅ Y) : (f.move e).d₁ (f'.move e) = f.d₁ f' := d₁_push_torsion ..

@[simp] theorem trace_move_torsion (e : X ≅ Y) : (f.move e).trace = f.trace := trace_push_torsion ..

end

end

variable {f f' : SimpleScore (Cut X)} {g g' : SimpleScore (Cut Y)}

protected abbrev pushCut (f : SimpleScore (Cut X)) (p : X ⟶ Y) [Epi (A.η.map p)] :
    SimpleScore (Cut Y) := f.push (A.η.map p)

protected abbrev pullCut (g : SimpleScore (Cut Y)) (p : X ⟶ Y) [Mono (A.η.map p)] :
    SimpleScore (Cut X) := g.pull (A.η.map p)

section
variable (p : X ⟶ Y) [Epi (A.η.map p)] (f : SimpleScore (Cut X))

@[simp] theorem level_pushCut (t) : (f.pushCut p).level t = pushCut p (f.level t) := rfl

@[simp] theorem strict_pushCut (t) : (f.pushCut p).strict t = pushCut p (f.strict t) :=
  strict_push ..

@[simp] protected theorem pushCut_id : f.pushCut (𝟙 X) = f := ext fun _ => H.pushCut_id _

protected theorem pushCut_comp (q : Y ⟶ Z) [Epi (A.η.map q)] [Epi (A.η.map (p ≫ q))] :
    f.pushCut (p ≫ q) = (f.pushCut p).pushCut q :=
  ext fun _ => H.pushCut_comp ..

variable {f}

theorem Rational.pushCut (hf : f.Rational) : (f.pushCut p).Rational :=
  fun t => (hf t).push _

theorem Clear.pushCut [Neutral X] [Neutral Y] (hf : f.Clear) : (f.pushCut p).Clear :=
  fun t => (hf t).push _

end

section
variable (p : Y ⟶ X) [Mono (A.η.map p)] (f : SimpleScore (Cut X))

@[simp] theorem level_pullCut (t) : (f.pullCut p).level t = pullCut p (f.level t) := rfl

@[simp] theorem strict_pullCut (t) : (f.pullCut p).strict t = pullCut p (f.strict t) :=
  strict_pull ..

@[simp] protected theorem pullCut_id : f.pullCut (𝟙 X) = f := ext fun _ => H.pullCut_id _

protected theorem pullCut_comp (q : Z ⟶ Y) [Mono (A.η.map q)] [Mono (A.η.map (q ≫ p))] :
    f.pullCut (q ≫ p) = (f.pullCut p).pullCut q :=
  ext fun _ => H.pullCut_comp ..

variable {f}

theorem Rational.pullCut (hf : f.Rational) : (f.pullCut p).Rational :=
  fun t => (hf t).pull _

theorem Clear.pullCut [Neutral X] [Neutral Y] (hf : f.Clear) : (f.pullCut p).Clear :=
  fun t => (hf t).pull _

end

theorem slideIso_eq_push (e : X ≅ Y) : e ▶ₐ f = f.pushCut e.hom := rfl

theorem slideIso_eq_pull (e : X ≅ Y) : e ▶ₐ f = f.pullCut e.inv :=
  move_eq_pull f (A.η.mapIso e)

variable {a : SimpleScore (Subobject X)} {b : SimpleScore (Subobject Y)}

theorem Maps.generic (h : a.Maps p b) : a.generic.Maps (A.η.map p) b.generic := by
  intro t
  change pushCut _ _ ≤ _
  rw [level_generic,level_generic,← liftCut_push]
  exact liftCut_mono (h t)

@[simp] theorem generic_push [Epi p] : (a.push p).generic = a.generic.pushCut p :=
  ext fun _ => liftCut_push ..

@[simp] theorem generic_pull [Mono p] : (b.pull p).generic = b.generic.pullCut p :=
  ext fun _ => liftCut_pull ..

@[simp] theorem generic_move (e : X ≅ Y) : (a.move e).generic = e ▶ₐ a.generic :=
  generic_push

theorem maps_sat_iff [Bundle Y] (hg : g.Rational) :
    a.Maps p (g.sat hg) ↔ a.generic.Maps (A.η.map p) g := by
  refine forall_congr' fun t => ?_
  rw [level_sat,(hg t).le_sat_iff,liftCut_push]; rfl

section
variable [Bundle X] [Bundle Y]

@[simp] theorem maps_sat_sat (hf : f.Rational) (hg : g.Rational) :
    (f.sat hf).Maps p (g.sat hg) ↔ f.Maps (A.η.map p) g := by rw [maps_sat_iff,generic_sat]

theorem Maps.sat (h : f.Maps (A.η.map p) g) (hf : f.Rational) (hg : g.Rational) :
    (f.sat hf).Maps p (g.sat hg) := (maps_sat_sat ..).mpr h

theorem sat_pullCut (p : X ⟶ Y) [Mono p] (hg : g.Rational) :
    (g.pullCut p).sat (hg.pullCut p) = (g.sat hg).pull p :=
  ext fun t => (hg t).sat_pull _

theorem sat_slideIso (e : X ≅ Y) (hf : f.Rational) :
    (e ▶ₐ f).sat (hf.slideIso e) = (f.sat hf).move e :=
  ext fun t => (hf t).sat_push_iso _

theorem push_le_sat (p : X ⟶ Y) [Epi p] (hf : f.Rational) :
    (f.sat hf).push p ≤ (f.pushCut p).sat (hf.pushCut p) := by
  rw [le_sat_iff,generic_push,generic_sat]

end

theorem Clear.sat_pushCut [Neutral X] [Neutral Y] (p : X ⟶ Y) [Epi p] (hf : f.Clear) :
    (f.pushCut p).sat (hf.pushCut p).rational = (f.sat hf.rational).push p :=
  ext fun t => (hf t).sat_push _

section
open CategoryTheory.Functor.Monoidal
variable {X' Y' : A.C} {k : SimpleScore (Cut X')} {l : SimpleScore (Cut Y')}

/-- Also applies definitionally to `genTensor`. -/
def IsTensorMap (u : A.η.obj X ⟶ A.η.obj X') (v : A.η.obj Y ⟶ A.η.obj Y')
    (m : A.η.obj (X ⊗ Y) ⟶ A.η.obj (X' ⊗ Y')) : Prop :=
  m = (μIso A.η _ _).inv ≫ (u ⊗ₘ v) ≫ (μIso A.η _ _).hom

theorem isTensorMap (p : X ⟶ X') (q : Y ⟶ Y') :
    IsTensorMap (A.η.map p) (A.η.map q) (A.η.map (p ⊗ₘ q)) := map_tensor ..

variable {u : A.η.obj X ⟶ A.η.obj X'} {v : A.η.obj Y ⟶ A.η.obj Y'}
  {m : A.η.obj (X ⊗ Y) ⟶ A.η.obj (X' ⊗ Y')}

theorem IsTensorMap.epi (h : IsTensorMap u v m) [Epi u] [Epi v] : Epi m := by
  rw [h]
  infer_instance

theorem IsTensorMap.mono (h : IsTensorMap u v m) [Mono u] [Mono v] : Mono m := by
  rw [h]
  infer_instance

private theorem tensorCut_push (U : Cut X) (V : Cut Y) :
    U ⊗ₖ V = (U.tensor V).push (μIso A.η _ _).hom := tensorCut_eq_push ..

theorem IsTensorMap.push (h : IsTensorMap u v m) (U : Cut X) (V : Cut Y) :
    (U ⊗ₖ V).push m = U.push u ⊗ₖ V.push v := by
  rw [tensorCut_push,← Subobject.push_comp,h,Iso.hom_inv_id_assoc,Subobject.push_comp,
    Subobject.push_tensor,← tensorCut_push]

theorem IsTensorMap.pull_sup (h : IsTensorMap u v m) (U : Cut X') (V : Cut Y') :
    (U ⊗ₖ ⊤ ⊔ ⊤ ⊗ₖ V).pull m = U.pull u ⊗ₖ ⊤ ⊔ ⊤ ⊗ₖ V.pull v := by
  simp only [tensorCut_push,← Subobject.push_sup]
  rw [h,Subobject.pull_comp,Subobject.pull_comp,Subobject.pull_push_of_mono,
    ← Subobject.push_iso]
  congr 1
  have e : U.tensor ⊤ ⊔ (⊤ : Cut X').tensor V = kernelSubobject (U.proj ⊗ₘ V.proj) := by
    rw [Subobject.kernel_tensor,← Subobject.pull_bot,← Subobject.pull_bot,
      Subobject.pull_proj_bot,Subobject.pull_proj_bot]
  rw [e,← Subobject.kernel_comp,tensorHom_comp_tensorHom,Subobject.kernel_tensor,
    Subobject.kernel_comp,Subobject.kernel_comp,← Subobject.pull_bot,← Subobject.pull_bot,
    Subobject.pull_proj_bot,Subobject.pull_proj_bot]

theorem Maps.tensor (hu : f.Maps u k) (hv : g.Maps v l) (h : IsTensorMap u v m) :
    (f ⊠ₐ g).Maps m (k ⊠ₐ l) := by
  refine maps_iff.mpr fun t => level_tensor_le_iff.mpr fun a b hab => ?_
  rw [← Subobject.push_le_iff_le_pull,h.push]
  exact (tensorCut_mono (hu a) (hv b)).trans (le_level_tensor hab)

theorem IsTensorMap.push_tensor (h : IsTensorMap u v m) [Epi u] [Epi v] [Epi m] :
    (f ⊠ₐ g).push m = f.push u ⊠ₐ g.push v := by
  refine le_antisymm ((maps_push f u).tensor (maps_push g v) h) (tensor_le_iff.mpr fun s t => ?_)
  rw [level_push,level_push,← h.push,level_push]
  exact Subobject.push_mono _ (le_level_tensor le_rfl)

theorem IsTensorMap.pull_tensor (h : IsTensorMap u v m) [Mono u] [Mono v] [Mono m] :
    (k ⊠ₐ l).pull m = k.pull u ⊠ₐ l.pull v := by
  refine le_antisymm (le_tensor_iff.mpr fun s t => ?_)
    ((le_pull_iff _).mpr ((maps_pull k u).tensor (maps_pull l v) h))
  rw [level_pull,level_pull,level_pull,← h.pull_sup]
  exact Subobject.pull_mono _ (le_tensor_iff.mp le_rfl s t)

variable (p : X ⟶ X') (q : Y ⟶ Y')

theorem pushCut_tensor_scores [Epi (A.η.map p)] [Epi (A.η.map q)] [Epi (A.η.map (p ⊗ₘ q))] :
    (f ⊠ₐ g).pushCut (p ⊗ₘ q) = f.pushCut p ⊠ₐ g.pushCut q :=
  (isTensorMap p q).push_tensor

theorem pullCut_tensor_scores [Mono (A.η.map p)] [Mono (A.η.map q)] [Mono (A.η.map (p ⊗ₘ q))] :
    (k ⊠ₐ l).pullCut (p ⊗ₘ q) = k.pullCut p ⊠ₐ l.pullCut q :=
  (isTensorMap p q).pull_tensor

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore
