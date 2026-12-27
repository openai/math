module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Station
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Bundle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parse
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Model.FullValid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOpAxes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpsAvail
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Derived
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Macros
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Transfer

/-!
# Availability of unary operations

Implementation of `UnaryCtrl`. Includes composition, weave, geo,
dualities and cutoff changes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open BSD.Bound
open scoped _root_.Matrix Kronecker

variable {I J L M : Type} {C : Context}

namespace WX

/-- Leaf-relabel a unary word family. -/
abbrev unary (W : WX C) (a : W.I) (x : W.α → Wrd Unit) (i) :=
  (x i).reaxis (fun _ => a)

lemma unary_valid (W : WX C) (a : W.I) {x} (h : WrdCtrl W.b.u x)
    (k : W.b.Light ∨ ∀ i, (x i).length = 0) :
    W.Valid (W.unary a x) :=
  ⟨W.allows,h.reaxis _,fun _ => C.model.accepts _,by simpa [unary] using k⟩

end WX

namespace Wrd

def Baton (u : I → ℝ) (x y : I → Wrd Unit) (f : ∀ i, Matrix (y i).ι (x i).ι ℤ) : Prop :=
  WrdCtrl u x ∧ WrdCtrl u y ∧
    ∀ {C : Context} (W : WX C), W.b.Light →
      ∀ r : W.α → I, Lin W.b.u (u ∘ r) → ∀ a : W.I,
        W.station.WorksCoeff (W.unary a (x ∘ r)) (W.unary a (y ∘ r)) (fun i => f (r i))

namespace Baton

variable {u c d : I → ℝ} {x y z x' y' : I → Wrd Unit}
variable {f : ∀ i, Matrix (y i).ι (x i).ι ℤ}

lemma reindex (h : Baton u x y f) (r : J → I) {v} (hr : Lin v (u ∘ r)) :
    Baton v (x ∘ r) (y ∘ r) (fun i => f (r i)) :=
  ⟨(h.1.comp r).mono hr,(h.2.1.comp r).mono hr,
   fun W l s hs => h.2.2 W l (r ∘ s) (hs.trans (hr.comp s))⟩

lemma one (hx : WrdCtrl u x) : Baton u x x (fun _ => 1) :=
  ⟨hx,hx,fun W l r hr a => Station.WorksCoeff.one (S := W.station)
    (W.unary_valid a ((hx.comp r).mono hr) (.inl l))⟩

lemma mul {k} (h : Baton u x y f) (j : Baton u y z k) :
    Baton u x z (fun i => k i * f i) :=
  ⟨h.1,j.2.1,fun W l r hr a => (j.2.2 W l r hr a).mul (h.2.2 W l r hr a)⟩

lemma tensor {k} (h : Baton u x y f) (j : Baton u x' y' k) :
    Baton u (fun i => x i * x' i) (fun i => y i * y' i) (fun i => f i ⊗ₖ k i) :=
  ⟨h.1.mul j.1,h.2.1.mul j.2.1,fun W l r hr a => (h.2.2 W l r hr a).kron (j.2.2 W l r hr a)⟩

lemma weave (hx : WrdCtrl u x) (hy : WrdCtrl u y)
    (w : ∀ i, WW.Weave (x i) (y i)) :
    Baton u x y (fun i => (w i).mat) :=
  ⟨hx,hy,fun W l r hr a => W.station.weave
    (W.unary_valid a ((hx.comp r).mono hr) (.inl l))
    (W.unary_valid a ((hy.comp r).mono hr) (.inl l))
    (fun _ => (w _).reaxis _)⟩

lemma cutoff {a : Letter} (hc : Lin u c) (hd : Lin u d)
    (h : ∀ i, a.Before (c i) (d i)) :
    Baton u (fun i => .ins a () (c i)) (fun i => .ins a () (d i)) (fun _ => 1) :=
  ⟨.ins _ _ hc, .ins _ _ hd,fun W l r hr j =>
    Station.Ports.cutoff (S := W.station) a j (c ∘ r) (d ∘ r) (fun _ => h _)
      (Model.valid _ l W.allows (.ins _ _ (hr.trans (hc.comp r))))
      (Model.valid _ l W.allows (.ins _ _ (hr.trans (hd.comp r))))⟩

lemma reverse {a : Letter} (hc : Lin u c) (hd : Lin u d)
    (h : ∀ i, a.Before (c i) (d i)) :
    Baton u (fun i => .ins a () (d i) * a.ballast.focus () (d i))
      (fun i => .ins a () (c i) * a.ballast.focus () (c i)) (fun _ => 1) := by
  refine ⟨.mul (.ins _ _ hd) (.focus _ _ hd), .mul (.ins _ _ hc) (.focus _ _ hc),?_⟩
  intro C W l r hr j
  have c' := hr.trans (hc.comp r)
  have d' := hr.trans (hd.comp r)
  refine Station.Works.of_box_eq (Station.Ports.reverse (S := W.station) a j
    (c ∘ r) (d ∘ r) (fun _ => h _)
      (C.model.valid l W.allows (.mul (.ins _ _ c') (.focus _ _ c')))
      (C.model.valid l W.allows (.mul (.ins _ _ d') (.focus _ _ d')))) ?_
  intro i
  exact WOp.atom_box_eq
    (WW.reaxis_focus (u := WW.atom a () * a.ballast) ..)
    (WW.reaxis_focus (u := WW.atom a () * a.ballast) ..)
    rfl rfl (by rfl)

lemma geo {x : WW L} {y : WW M} (g : Coeff.GeoMap x.coeff y.coeff) (h : Lin u c) :
    Baton u (fun i => x.focus () (c i)) (fun i => y.focus () (c i)) (fun _ => g.matrix) := by
  refine ⟨.focus _ _ h,.focus _ _ h,?_⟩
  intro C W l r hr a
  have hc := hr.trans (h.comp r)
  refine Station.Works.of_box_eq (Station.Basic.geo (S := W.station) x y a hc g
    (C.model.valid l W.allows (.focus _ _ hc))
    (C.model.valid l W.allows (.focus _ _ hc))) ?_
  intro i
  exact WOp.atom_box_eq (WW.reaxis_focus ..) (WW.reaxis_focus ..) rfl rfl (by rfl)

lemma cover (hx : WrdCtrl u x) (hy : WrdCtrl u y) [Finite J] (A : J → Set I)
    (hc : ∀ i, ∃ j, i ∈ A j)
    (h : ∀ j, Baton (fun i : A j => u i) (fun i => x i) (fun i => y i) (fun i => f i)) :
    Baton u x y f := by
  refine ⟨hx,hy,?_⟩
  intro C W l r hr a
  let B j := r ⁻¹' A j
  refine W.works_cover B (fun i => hc (r i)) Gate.wf_glob
    (W.unary_valid a ((hx.comp r).mono hr) (.inl l))
    (W.unary_valid a ((hy.comp r).mono hr) (.inl l)) ?_
  intro j
  have s := (h j).2.2 (W.rc (B j)) (l.comp _)
    (fun i => ⟨r i.val,i.2⟩) (hr.comp (Subtype.val : B j → _)) a
  have : W.rcT (B j) 0 = 0 := by rfl
  rw [this]
  exact s

lemma congr (h : Baton u x y f) {g} (e : ∀ i, f i = g i) : Baton u x y g := funext e ▸ h

section Pair
open WW.Weave

/-- Evaluation available. -/
abbrev Ev (u : I → ℝ) (x : I → Wrd Unit) :=
  Baton u (fun i => (x i).dual * x i) (fun _ => 1) (fun _ => Matrix.evalMat ℤ _)

/-- Coevaluation available. -/
abbrev Co (u : I → ℝ) (x : I → Wrd Unit) :=
  Baton u (fun _ => 1) (fun i => x i * (x i).dual) (fun _ => Matrix.coevalMat ℤ _)

lemma ev_mul (hx : WrdCtrl u x) (hy : WrdCtrl u y)
    (ex : Ev u x) (ey : Ev u y) :
    Ev u (fun i => x i * y i) := by
  have a := tensor ex ey
  refine congr (Baton.mul (Baton.mul
    (weave ((hx.mul hy).dual.mul (hx.mul hy)) a.1
      (fun i => interchange (x i).dual (y i).dual (x i) (y i))) a)
    (weave a.2.1 (.const ..) (fun _ => rUnit _))) ?_
  intro i
  rw [mat_mul]
  refine (congrArg (Matrix.submatrix · _ _) (mul_mat _ _)).trans ?_
  ext _ ⟨⟨a,b⟩,c,d⟩
  change (if a = c then (1 : ℤ) else 0) * (if b = d then 1 else 0) =
    if (a,b) = (c,d) then 1 else 0
  simp [← ite_and, and_comm]

lemma co_mul (hx : WrdCtrl u x) (hy : WrdCtrl u y)
    (ex : Co u x) (ey : Co u y) :
    Co u (fun i => x i * y i) := by
  have a := tensor ex ey
  refine congr (Baton.mul (Baton.mul
    (weave (.const ..) a.1 (fun _ => (rUnit _).symm)) a)
    (weave a.2.1 ((hx.mul hy).mul (hx.mul hy).dual)
      (fun i => interchange (x i) (x i).dual (y i) (y i).dual))) ?_
  intro i
  rw [mat_mul]
  refine (congrArg (Matrix.submatrix · _ _) (mul_mat _ _)).trans ?_
  ext ⟨⟨a,b⟩,c,d⟩ _
  change (if a = c then (1 : ℤ) else 0) * (if b = d then 1 else 0) =
    if (a,b) = (c,d) then 1 else 0
  simp [← ite_and, and_comm]

lemma pair_script (hx : WrdCtrl.Script u x) :
    Ev u x ∧ Co u x := by
  induction hx with
  | base s =>
    let w : WW Unit := .base s
    exact ⟨geo (x := w.dual*w) (y := (1 : WW Unit)) w.evCoeff.geo (.const u 0),
      geo (x := (1 : WW Unit)) (y := w*w.dual) w.coevCoeff.geo (.const u 0)⟩
  | ins a _ hc =>
    let w : WW Unit := .atom a ()
    exact ⟨geo (x := w.dual*w) (y := (1 : WW Unit)) w.evCoeff.geo hc,
      geo (x := (1 : WW Unit)) (y := w*w.dual) w.coevCoeff.geo hc⟩
  | mul hx hy i j =>
    exact ⟨ev_mul hx.ctrl hy.ctrl i.1 j.1,co_mul hx.ctrl hy.ctrl i.2 j.2⟩

lemma ev (hx : WrdCtrl u x) : Ev u x :=
  let ⟨_,_,_,c,h⟩ := hx.cover_script
  cover (hx.dual.mul hx) (.const ..) _ c (fun j => (pair_script (h j)).1)

lemma coev (hx : WrdCtrl u x) : Co u x :=
  let ⟨_,_,_,c,h⟩ := hx.cover_script
  cover (.const ..) (hx.mul hx.dual) _ c (fun j => (pair_script (h j)).2)

lemma mate (h : Baton u x y f) :
    Baton u (fun i => (y i).dual) (fun i => (x i).dual) (fun i => (f i)ᵀ) := by
  refine ⟨h.2.1.dual,h.1.dual,?_⟩
  intro C W l r hr a
  have wx := h.2.2 W l r hr a

  refine Station.Works.of_box_eq (wx.transpose
    (C.model.valid l W.allows (((h.1.comp r).mono hr).reaxis _).dual)
    (C.model.valid l W.allows (((h.2.1.comp r).mono hr).reaxis _).dual)
    (Station.Works.of_box_eq ((coev h.1).2.2 W l r hr a) ?_)
    (Station.Works.of_box_eq ((ev h.2.1).2.2 W l r hr a) ?_)) ?_
  · intro i
    exact WOp.atom_box_eq rfl (congrArg (W.unary a (x ∘ r) i * ·) (WW.reaxis_dual ..).symm) rfl rfl (by rfl)
  · intro i
    exact WOp.atom_box_eq (congrArg (· * W.unary a (y ∘ r) i) (WW.reaxis_dual ..).symm) rfl rfl rfl (by rfl)
  · intro i
    exact WOp.atom_box_eq (WW.reaxis_dual ..) (WW.reaxis_dual ..) rfl rfl (by rfl)

end Pair
end Baton
end Wrd
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
