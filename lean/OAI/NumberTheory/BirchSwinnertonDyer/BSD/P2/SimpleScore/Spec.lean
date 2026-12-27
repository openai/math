module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.Box
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Length
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Tensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Neutral

/-!
Reduction and specialization of simple scores.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Set Filter Topology _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory BSD.SharedCat BSD.P2.H MeasureTheory

variable {A : Arith} {X Y Z : A.C}
variable {f f' : SimpleScore (Cut X)} {g g' : SimpleScore (Cut Y)}
variable {a : SimpleScore (Subobject X)} {b : SimpleScore (Subobject Y)}
variable (d : Depth A)

def reduce (a : SimpleScore (Subobject X)) := a.push (d.π X)

@[simp] theorem level_reduce (t) : (a.reduce d).level t = (a.level t).push (d.π X) := rfl

theorem reduce_push (p : X ⟶ Y) [Epi p] :
    (a.push p).reduce d = (a.reduce d).push (d.redMap p) := by
  refine ext fun t => ?_
  rw [level_reduce,level_push,level_push,level_reduce,
    ← Subobject.push_comp,← Subobject.push_comp,Depth.π_redMap]

theorem Maps.reduce {p : X ⟶ Y} (h : a.Maps p b) :
    (a.reduce d).Maps (d.redMap p) (b.reduce d) := by
  intro t
  rw [level_reduce,level_reduce,← Subobject.push_comp,Depth.π_redMap,Subobject.push_comp]
  exact Subobject.push_mono _ (h t)

theorem reduce_move (e : X ≅ Y) :
    (a.move e).reduce d = (a.reduce d).move (d.R.mapIso e) :=
  reduce_push d e.hom

theorem reduce_proj {d d' : Depth A} (h : d ≤ d') :
    (a.reduce d').push (Depth.proj h X) = a.reduce d :=
  ext fun t => by rw [level_push,level_reduce,level_reduce,← Subobject.push_comp,Depth.π_proj]

section
variable (a b)

theorem reduce_boxInt :
    ((a ⊠ᵢ b).reduce d).move (d.redTensor X Y) = a.reduce d ⊠ᵢ b.reduce d := by
  rw [reduce,reduce,reduce,← push_boxInt]
  exact ext fun t => by
    rw [level_move,level_push,level_push,← Subobject.push_comp,Depth.π_redTensor_hom]

theorem reduce_boxInt_left :
    ((a ⊠ᵢ b).reduce d).move (d.redLeft X Y) = a.reduce d ⊠ᵢ b := by
  have h := push_boxInt a b (d.π X) (𝟙 Y)
  rw [push_id] at h
  rw [reduce,reduce,← h]
  exact ext fun t => by
    rw [level_move,level_push,level_push,← Subobject.push_comp,Depth.π_redLeft_hom,tensorHom_id]

theorem reduce_boxInt_right :
    ((a ⊠ᵢ b).reduce d).move (d.redRight X Y) = a ⊠ᵢ b.reduce d := by
  have h := push_boxInt a b (𝟙 X) (d.π Y)
  rw [push_id] at h
  rw [reduce,reduce,← h]
  exact ext fun t => by
    rw [level_move,level_push,level_push,← Subobject.push_comp,Depth.π_redRight_hom,id_tensorHom]

end

section
variable [Bundle X]

protected def spec (f : SimpleScore (Cut X)) (d : Depth A) (hf : f.Rational) :=
  (f.sat hf).reduce d

variable (hf : f.Rational) (hf' : f'.Rational)

@[simp] theorem level_spec (t) : (f.spec d hf).level t = d.spec (f.level t) := rfl

@[simp] theorem strict_spec (t) : (f.spec d hf).strict t = d.spec (f.strict t) := by
  rw [SimpleScore.spec,reduce,strict_push,strict_sat]
  rfl

theorem Grid.spec {s} (hs : f.Grid s) : (f.spec d hf).Grid s :=
  (hs.sat hf).push _

theorem Saturated.spec_generic (ha : a.Saturated) :
    a.generic.spec d a.rational_generic = a.reduce d := by
  rw [SimpleScore.spec,ha.sat_generic]

theorem Maps.spec [Bundle Y] {p : X ⟶ Y} (h : f.Maps (A.η.map p) g) (hg : g.Rational) :
    (f.spec d hf).Maps (d.redMap p) (g.spec d hg) :=
  (h.sat hf hg).reduce d

theorem spec_slideIso [Bundle Y] (e : X ≅ Y) :
    (e ▶ₐ f).spec d (hf.slideIso e) = (f.spec d hf).move (d.R.mapIso e) := by
  rw [SimpleScore.spec,sat_slideIso e hf,reduce_move]
  rfl

theorem push_spec_le [Bundle Y] (p : X ⟶ Y) [Epi p] :
    (f.spec d hf).push (d.redMap p) ≤ (f.pushCut p).spec d (hf.pushCut p) :=
  (maps_push f (A.η.map p)).spec d hf _

@[simp] theorem spec_const (t) :
    (const t : SimpleScore (Cut X)).spec d (rational_const _) = const t := by
  rw [SimpleScore.spec,sat_const,reduce,push_const]

@[simp] theorem spec_zero : (0 : SimpleScore (Cut X)).spec d rational_zero = 0 := spec_const ..

theorem spec_shift (t) :
    (f.shift t).spec d (hf.shift t) = (f.spec d hf).shift t := rfl

theorem spec_scale (t) :
    (f.scale t).spec d (hf.scale t) = (f.spec d hf).scale t := by
  rw [SimpleScore.spec,sat_scale hf,reduce,push_scale]
  rfl

@[gcongr] theorem spec_mono (h : f ≤ f') : f.spec d hf ≤ f'.spec d hf' :=
  fun t => d.spec_mono (hf t) (hf' t) (h t)

theorem spec_const_le {t} (h : const t ≤ f) : const t ≤ f.spec d hf := by
  simpa using spec_mono d (rational_const _) hf h

theorem spec_le_const {t} (h : f ≤ const t) : f.spec d hf ≤ const t := by
  simpa using spec_mono d hf (rational_const _) h

theorem trace_spec : (f.spec d hf).trace = d.cost * f.trace := by
  rw [trace,trace,← lovasz_mul_fn]
  exact lovasz_congr fun t => (d.size_spec (hf t)).trans (mul_comm ..)

theorem d₁_spec_le :
    (f.spec d hf).d₁ (f'.spec d hf') ≤ d.cost * f.d₁ f' :=
  d₁_le_of_level fun t => d.dist_spec_le (hf t) (hf' t)

theorem spec_proj {e : Depth A} (h : d ≤ e) :
    (f.spec e hf).push (Depth.proj h X) = f.spec d hf := reduce_proj h

theorem spec_add_of (h : (f + f').sat (hf.add hf') = f.sat hf + f'.sat hf') :
    (f + f').spec d (hf.add hf') = f.spec d hf + f'.spec d hf' := by
  refine eq_of_le_of_trace_le ?_ ?_
  · unfold SimpleScore.spec reduce
    rw [h]; exact push_add_le _
  · rw [trace_add,trace_spec,trace_spec,trace_spec,trace_add,mul_add]

variable [Bundle Y] (hg : g.Rational)

theorem spec_tensor_add :
    (f ⊠ₐ g).spec d (hf.tensor hg) =
      (f.cylL Y).spec d (hf.cylL _) + (g.cylR X).spec d (hg.cylR _) :=
  spec_add_of d _ _ (sat_tensor_add hf hg)

theorem spec_tensor :
    ((f ⊠ₐ g).spec d (hf.tensor hg)).move (d.redTensor X Y) =
      f.spec d hf ⊠ᵢ g.spec d hg := by
  unfold SimpleScore.spec
  rw [sat_tensor hf hg,reduce_boxInt]

theorem spec_tensor_left :
    ((f ⊠ₐ g).spec d (hf.tensor hg)).move (d.redLeft X Y) = (f.spec d hf).box g hg := by
  unfold SimpleScore.spec box
  rw [sat_tensor hf hg,reduce_boxInt_left]

theorem spec_tensor_right :
    ((f ⊠ₐ g).spec d (hf.tensor hg)).move (d.redRight X Y) = f.sat hf ⊠ᵢ g.spec d hg := by
  unfold SimpleScore.spec
  rw [sat_tensor hf hg,reduce_boxInt_right]

end

section
variable [Bundle Y] (hg : g.Rational)

theorem push_box_π :
    (a.box g hg).push (X ◁ d.π Y) = a ⊠ᵢ g.spec d hg := by
  refine ext fun t => ?_
  rw [level_push,← id_tensorHom,← level_push,box,push_boxInt,push_id]
  rfl

variable {X' Y' : A.C} [Bundle Y'] {g' : SimpleScore (Cut Y')} (hg' : g'.Rational)
variable {a' : SimpleScore (Subobject X')}

theorem maps_box_of_spec {p : X ⟶ X'} {q : d.red Y ⟶ d.red Y'}
    (ha : a.Maps p a') (h : (g.spec d hg).Maps q (g'.spec d hg'))
    (hk : d.Kills X') {m : X ⊗ Y ⟶ X' ⊗ Y'}
    (hm : m ≫ X' ◁ d.π Y' = (X ◁ d.π Y) ≫ (p ⊗ₘ q)) :
    (a.box g hg).Maps m (a'.box g' hg') := by
  have := hk.isIso_whiskerLeft_π Y'
  intro t
  rw [← Subobject.push_le_push_iff (X' ◁ d.π Y'),← Subobject.push_comp,hm,
    Subobject.push_comp,← level_push _ (X ◁ d.π Y),← level_push _ (X' ◁ d.π Y'),
    push_box_π,push_box_π]
  exact ha.boxInt h t

theorem push_box_of_spec (p : X ⟶ X') (q : d.red Y ⟶ d.red Y') [Epi p] [Epi q]
    (h : (g.spec d hg).push q = g'.spec d hg') (hk : d.Kills X')
    (m : X ⊗ Y ⟶ X' ⊗ Y') [Epi m]
    (hm : m ≫ X' ◁ d.π Y' = (X ◁ d.π Y) ≫ (p ⊗ₘ q)) :
    (a.box g hg).push m = (a.push p).box g' hg' := by
  have := hk.isIso_whiskerLeft_π Y'
  refine ext fun t => Subobject.push_injective (X' ◁ d.π Y') ?_
  rw [level_push,← Subobject.push_comp,hm,Subobject.push_comp,← level_push _ (X ◁ d.π Y),
    ← level_push _ (X' ◁ d.π Y'),push_box_π,push_box_π,← level_push,push_boxInt,h]
end

section
variable [Neutral X] (hf : f.Clear) (hf' : f'.Clear)

theorem Clear.spec_add :
    (f + f').spec d (hf.add hf').rational =
      f.spec d hf.rational + f'.spec d hf'.rational :=
  spec_add_of d _ _ (hf.sat_add hf')

theorem Clear.spec_pushCut [Neutral Y] (p : X ⟶ Y) [Epi p] :
    (f.pushCut p).spec d (hf.pushCut p).rational =
      (f.spec d hf.rational).push (d.redMap p) := by
  unfold SimpleScore.spec
  rw [hf.sat_pushCut p,reduce_push]

theorem Clear.spec_sup :
    (f ⊔ f').spec d (hf.sup hf').rational =
      f.spec d hf.rational ⊔ f'.spec d hf'.rational := by
  refine ext fun t => ?_
  rw [level_spec,level_sup,Depth.spec,(hf t).sat_sup (hf' t),Subobject.push_sup]
  rfl

theorem Clear.spec_inf :
    (f ⊓ f').spec d (hf.inf hf').rational =
      f.spec d hf.rational ⊓ f'.spec d hf'.rational := by
  refine eq_of_le_of_trace_le
    (le_inf (spec_mono d _ _ inf_le_left) (spec_mono d _ _ inf_le_right)) ?_
  have h := trace_modular (f.spec d hf.rational) (f'.spec d hf'.rational)
  rw [← Clear.spec_sup d hf hf'] at h
  simp only [trace_spec] at h ⊢
  linarith [congrArg (d.cost * ·) (trace_modular f f')]

theorem Clear.d₁_spec :
    (f.spec d hf.rational).d₁ (f'.spec d hf'.rational) = d.cost * f.d₁ f' := by
  rw [d₁_trace,d₁_trace,← Clear.spec_sup d hf hf',← Clear.spec_inf d hf hf',
    trace_spec,trace_spec,mul_sub]

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore
