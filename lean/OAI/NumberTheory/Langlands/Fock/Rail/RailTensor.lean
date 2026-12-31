module

public import OAI.NumberTheory.Langlands.Fock.Rail
public import OAI.CategoryTheory.Langlands.TensorBifunctor
import Mathlib.Tactic.Choose

/-!
Tensor and action on sequences.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Fock.Rail

open CategoryTheory.Langlands

open scoped Ac

variable {C D E : ℕ → Ac.{0}} [∀ n, Abel (C n)] [∀ n, Abel (D n)] [∀ n, Abel (E n)]
  (r : Rail C) (s : Rail D) (t : Rail E)

section

variable (m : ∀ n, BiAF (C n) (D n) (E n))

def FitsBi : Prop :=
  ∀ (X : r.cat) (Y : s.cat), t.slow (fun n => m n (X.1 n) (Y.1 n))

abbrev bi (h : r.FitsBi s t m) : BiAF r.cat s.cat t.cat where
  obj X Y := t.obj _ (h X Y)
  map f g := t.arr (fun n => (m n).map ((r.ev n).map f) ((s.ev n).map g))
  map_aid X Y := t.ext (fun n => (m n).map_aid (X.1 n) (Y.1 n))
  map_seq f f' g g' := t.ext (fun n => (m n).map_seq ((r.ev n).map f)
    ((r.ev n).map f') ((s.ev n).map g) ((s.ev n).map g'))
  add_map f f' g := t.ext (fun n => (m n).add_map ((r.ev n).map f)
    ((r.ev n).map f') ((s.ev n).map g))
  map_add f g g' := t.ext (fun n => (m n).map_add ((r.ev n).map f)
    ((s.ev n).map g) ((s.ev n).map g'))

variable {m} in
lemma bi_exact (h : r.FitsBi s t m) (e : ∀ n, (m n).Exact) : (r.bi s t m h).Exact where
  left X := by
    intro _ _ _ _ _ a
    exact t.short.mpr (fun n => (e n).left (X.1 n) (s.short.mp a n))
  right Y := by
    intro _ _ _ _ _ a
    exact t.short.mpr (fun n => (e n).right (Y.1 n) (r.short.mp a n))

end

variable [∀ n, Tensor (C n)]

class Closed : Prop where
  prod : r.FitsBi r r (fun n => tensorBi (C n))
  unit : r.slow (fun n => tUnit (C n))

variable [r.Closed]

abbrev prod := r.bi r r _ (Closed.prod (r := r))

@[instance_reducible] def tensor : Tensor r.cat where
  tObj := r.prod
  tMap := r.prod.map
  tMap_aid := r.prod.map_aid
  tMap_seq := r.prod.map_seq
  add_tMap := r.prod.add_map
  tMap_add := r.prod.map_add
  tUnit := r.obj _ Closed.unit
  tAssoc X Y Z := r.iso (fun n => tAssoc (X.1 n) (Y.1 n) (Z.1 n))
  tBraid X Y := r.iso (fun n => tBraid (X.1 n) (Y.1 n))
  tLUnit X := r.iso (fun n => tLUnit (X.1 n))
  tRUnit X := r.iso (fun n => tRUnit (X.1 n))
  tAssoc_nat f g h := r.ext (fun n =>
    tAssoc_nat ((r.ev n).map f) ((r.ev n).map g) ((r.ev n).map h))
  tBraid_nat f g := r.ext (fun n =>
    tBraid_nat ((r.ev n).map f) ((r.ev n).map g))
  tLUnit_nat f := r.ext (fun n =>
    tLUnit_nat ((r.ev n).map f))
  tRUnit_nat f := r.ext (fun n =>
    tRUnit_nat ((r.ev n).map f))
  tPentagon W X Y Z := r.ext (fun n =>
    tPentagon (W.1 n) (X.1 n) (Y.1 n) (Z.1 n))
  tHexagon X Y Z := r.ext (fun n =>
    tHexagon (X.1 n) (Y.1 n) (Z.1 n))
  tTriangle X Y := r.ext (fun n =>
    tTriangle (X.1 n) (Y.1 n))
  tSymmetry X Y := r.ext (fun n =>
    tSymmetry (X.1 n) (Y.1 n))

attribute [local instance] tensor

lemma tensor_exact [∀ n, TensorExact (C n)] : TensorExact r.cat :=
  have e : r.prod.Exact := r.bi_exact r r _ (fun _ => ⟨tLeft_exact, tRight_exact⟩)
  ⟨e.left, e.right⟩

variable (W : ∀ n, Backstage (C n) (D n))

structure FitsBack : Prop where
  see : r.Fits (fun n => (s.ev n).seq (W n).see)
  act : r.FitsBi s s (fun n => (W n).act)

@[instance_reducible] def back (h : r.FitsBack s W) : Backstage r.cat s.cat where
  see := r.functor _ h.see
  act := r.bi s s _ h.act
  over X Y := r.iso (fun n => (W n).over (X.1 n) (Y.1 n))

lemma good (h : r.FitsBack s W) (g : ∀ n, (W n).Good) : (r.back s W h).Good where
  see_exact := r.exact h.see (fun n => by
    intro _ _ _ _ _ p; exact (g n).see_exact (s.ev_exact n p))
  act_exact := r.bi_exact s s h.act (fun n => (g n).act_exact)
  natural f p := r.ext (fun n => (g n).natural ((r.ev n).map f) ((s.ev n).map p))
  assoc X Y Z := by
    choose e he using fun n => (g n).assoc (X.1 n) (Y.1 n) (Z.1 n)
    exact ⟨s.iso e, r.ext he⟩
  unit X := by
    choose e he using fun n => (g n).unit (X.1 n)
    exact ⟨s.iso e, r.ext he⟩

variable {W}
variable {A B : Ac.{0}} {m : BiAF A B B}
  {F : ∀ n, AF A (C n)} {G H : ∀ n, AF B (D n)}

def pairIso (h : r.FitsBack s W) (a : r.Fits F) (b : s.Fits G) (c : s.Fits H)
    (i : ∀ n, BiAI ((W n).act.pre (F n) (G n)) (m.post (H n))) :
    BiAI ((r.back s W h).act.pre (r.functor F a) (s.functor G b)) (m.post (s.functor H c)) where
  app X Y := s.iso (fun n => (i n).app X Y)
  natural f g := s.ext (fun n => (i n).natural f g)

end OAI.NumberTheory.Langlands.Fock.Rail
