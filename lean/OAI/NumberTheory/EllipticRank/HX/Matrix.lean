module
public import OAI.NumberTheory.RankCircuits.HX.SumHom

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX

open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {I J K : NSA.Obj.{0}}

namespace Obj

abbrev pow (X : C.Obj) (I : NSA.Obj.{0}) [G.Small I] : C.Obj := Πₕ _ : I, X

@[legal] theorem legal_pow : Legal (@pow G kx C) := by unfold pow; legal

abbrev Sub.pow {X : C.Obj} (U : X.Sub) (I : NSA.Obj.{0}) [G.Small I] : (X.pow I).Sub :=
  .pi fun _ => U

@[legal] theorem Sub.legal_pow : Legal (@Sub.pow G kx C) := by unfold Sub.pow; legal

end Obj

namespace Hom
open Obj

variable {X Y Z : C.Obj}

def pow (f : X ⟶ₕ Y) (I : NSA.Obj.{0}) [G.Small I] : X.pow I ⟶ₕ Y.pow I :=
  block fun _ => f

@[legal] theorem legal_pow : Legal (@pow G kx C) := by unfold pow; legal

variable [G.Small I] [G.Small J] [G.Small K] {A : I → C.Obj} {B : J → C.Obj} {D : K → C.Obj}

@[simp] theorem eval_pow (f : X ⟶ₕ Y) (x : (X.pow I).El s) (i : I) :
    (f.pow I x).eval i = f (x.eval i) := eval_block ..

@[simp] theorem pow_single (f : X ⟶ₕ Y) (x : X.El s) (i : I) :
    f.pow I (single (fun _ => X) i x) = single (fun _ => Y) i (f x) := block_single ..

theorem pow_comp (g : Y ⟶ₕ Z) (f : X ⟶ₕ Y) :
    (g.pow I).comp (f.pow I) = (g.comp f).pow I := by ext; simp

@[simp] theorem pow_id : (id X).pow I = id _ := by ext; simp
@[simp] theorem pow_zero : (0 : X ⟶ₕ Y).pow I = 0 := by ext; simp

theorem pow_add (f g : X ⟶ₕ Y) : (f+g).pow I = f.pow I + g.pow I := by ext; simp
theorem pow_neg (f : X ⟶ₕ Y) : (-f).pow I = -(f.pow I) := by ext; simp
theorem pow_sub (f g : X ⟶ₕ Y) : (f-g).pow I = f.pow I - g.pow I := by ext; simp

@[simp] theorem pow_preimage (f : X ⟶ₕ Y) (V : Y.Sub) :
    (f.pow I).preimage (V.pow I) = (f.preimage V).pow I := preimage_block_pi ..

@[simp] theorem pow_image (f : X ⟶ₕ Y) (U : X.Sub) :
    (f.pow I).image (U.pow I) = (f.image U).pow I := image_block_pi ..

@[simp] theorem pow_ker (f : X ⟶ₕ Y) : (f.pow I).ker = f.ker.pow I := ker_block ..
@[simp] theorem pow_range (f : X ⟶ₕ Y) : (f.pow I).range = f.range.pow I := range_block ..

/-- Matrix with rows indexed by target, columns by source. -/
def matrix (m : ∀ j i, A i ⟶ₕ B j) : (Obj.pi A) ⟶ₕ (Obj.pi B) :=
  pi fun j => copi (m j)

@[legal] theorem legal_matrix : Legal (@matrix G kx C) := by unfold matrix; legal

/-- Extract a matrix entry (target first). `matrix_entry`, `entry_matrix`:
  matrix calculus is exact on legal families. -/
def entry (f : (Obj.pi A) ⟶ₕ (Obj.pi B)) (j : J) (i : I) : A i ⟶ₕ B j :=
  (eval B j).comp (f.comp (single A i))

@[legal] theorem legal_entry : Legal (@entry G kx C) := by unfold entry; legal

variable {m : ∀ j i, A i ⟶ₕ B j}

theorem eval_matrix [s.q.Small I] {x : (Obj.pi A).El s} {j : J}
    (hA : Legal A := by legal) (hB : Legal B := by legal) (hm : Legal m := by legal) :
    (matrix m x).eval j = ∑ₑ i, m j i (x.eval i) := by rw [matrix, eval_pi, copi_apply]

@[simp] theorem eval_matrix_single {j : J} {i : I} {x : (A i).El s}
    (hA : Legal A := by legal) (hB : Legal B := by legal) (hm : Legal m := by legal) :
    (matrix m (single A i x)).eval j = m j i x := by rw [matrix, eval_pi, copi_single]

variable (f g : (Obj.pi A) ⟶ₕ (Obj.pi B)) (j : J) (i : I)

theorem entry_apply (x : (A i).El s) :
    f.entry j i x = (f (single A i x)).eval j := by simp [entry]

@[simp] theorem entry_zero : (0 : Obj.pi A ⟶ₕ Obj.pi B).entry j i = 0 := by
  ext; simp [entry_apply]

@[simp] theorem entry_add : (f+g).entry j i = f.entry j i + g.entry j i := by
  ext; simp [entry_apply]

@[simp] theorem entry_neg : (-f).entry j i = -(f.entry j i) := by
  ext; simp [entry_apply]

@[simp] theorem entry_sub : (f-g).entry j i = f.entry j i - g.entry j i := by
  ext; simp [entry_apply]

@[simp] theorem entry_id_self (hA : Legal A := by legal) :
    (id (Obj.pi A)).entry i i = id _ := by ext; rw [entry_apply, id_apply, eval_single_self, id_apply]

@[simp] theorem entry_id_of_ne {i' i : I} (h : i' ≠ i) (hA : Legal A := by legal) :
    (id (Obj.pi A)).entry i' i = 0 := by ext; rw [entry_apply, id_apply, eval_single_of_ne h, zero_apply]

theorem entry_id [DecidableEq I] {i' i : I} :
    (id (X.pow I)).entry i' i = if i' = i then id X else 0 := by
  split
  · subst i'; rw [entry_id_self]
  · rw [entry_id_of_ne ‹_›]

theorem entry_ext {f g : (Obj.pi A) ⟶ₕ (Obj.pi B)}
    (h : ∀ j i, f.entry j i = g.entry j i) (hA : Legal A := by legal) : f = g :=
  pi_left_ext fun i => pi_ext (fun j => h j i)

@[simp] theorem entry_matrix {j : J} {i : I}
    (hA : Legal A := by legal) (hB : Legal B := by legal) (hm : Legal m := by legal) :
    (matrix m).entry j i = m j i := by ext; rw [entry_apply, eval_matrix_single]

@[simp] theorem matrix_entry {f : (Obj.pi A) ⟶ₕ (Obj.pi B)}
    (hA : Legal A := by legal) (hB : Legal B := by legal) : matrix f.entry = f :=
  entry_ext fun _ _ => entry_matrix ..

/-- Elementwise matrix calculus where even the observation supports the arity. -/
theorem eval_eq [s.q.Small I] (x : (Obj.pi A).El s)
    (hA : Legal A := by legal) (hB : Legal B := by legal) :
    (f x).eval j = ∑ₑ i, f.entry j i (x.eval i) := by rw [← eval_matrix, matrix_entry]

theorem entry_comp {g : Obj.pi B ⟶ₕ Obj.pi D} {f : Obj.pi A ⟶ₕ Obj.pi B} {k : K} {i : I}
    (hA : Legal A := by legal) (hB : Legal B := by legal) (hD : Legal D := by legal) :
    (g.comp f).entry k i = ∑ₕ j, (g.entry k j).comp (f.entry j i) := by
  ext x
  rw [entry_apply, comp_apply, g.eval_eq, sum_apply]
  simp [entry_apply]

theorem matrix_comp {n : ∀ k j, B j ⟶ₕ D k}
    (hA : Legal A := by legal) (hB : Legal B := by legal) (hD : Legal D := by legal)
    (hm : Legal m := by legal) (hn : Legal n := by legal) :
    (matrix n).comp (matrix m) = matrix fun k i => ∑ₕ j, (n k j).comp (m j i) := by
  refine entry_ext fun k i => ?_
  rw [entry_comp, entry_matrix]
  simp (disch := licit)

@[simp] theorem entry_pow_comp (g : Y ⟶ₕ Z) (f : Obj.pi A ⟶ₕ Y.pow J) :
    ((g.pow J).comp f).entry j i = g.comp (f.entry j i) := by ext; simp [entry_apply]

@[simp] theorem entry_comp_pow (g : Y.pow I ⟶ₕ Obj.pi B) (f : X ⟶ₕ Y) :
    (g.comp (f.pow I)).entry j i = (g.entry j i).comp f := by ext; simp [entry_apply]

theorem entry_pow [DecidableEq I] (f : X ⟶ₕ Y) {i' i : I} :
    (f.pow I).entry i' i = if i' = i then f else 0 := by
  ext; rw [entry_apply, pow_single, eval_single]; split <;> simp

@[simp] theorem entry_block_comp {D : J → C.Obj} {g : ∀ j, B j ⟶ₕ D j} {f : Obj.pi A ⟶ₕ Obj.pi B}
    {j : J} {i : I}
    (hB : Legal B := by legal) (hD : Legal D := by legal) (hg : Legal g := by legal) :
    ((block g).comp f).entry j i = (g j).comp (f.entry j i) := by
  ext; simp (disch := licit) [entry_apply]

@[simp] theorem entry_comp_block {D : I → C.Obj} {g : Obj.pi D ⟶ₕ Obj.pi B} {f : ∀ i, A i ⟶ₕ D i}
    {j : J} {i : I}
    (hA : Legal A := by legal) (hD : Legal D := by legal) (hf : Legal f := by legal) :
    (g.comp (block f)).entry j i = (g.entry j i).comp (f i) := by
  ext; simp (disch := licit) [entry_apply]

end Hom

end OAI.NumberTheory.RankCircuits.HX
