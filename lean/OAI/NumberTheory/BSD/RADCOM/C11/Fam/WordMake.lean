module
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.WordOps
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.WordEnd
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Hull
import OAI.NumberTheory.BSD.RADCOM.Cat.Conjugate

/-!
# Construct word operators from actor data

Given a unary gauge operator on a letter:

* `RowActor`: a word actor with maps from the letter actor for each row
  (and singleton compatibility).
  Produces `point`, the word gauge operator.
* `RowActor.Map`: compatible maps of actors for a change of row set.
* `WordActor`: such data with rename and product maps.
  Produces `WordOps` and the singleton rule.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet WordEnd C11EC AG
open CategoryTheory

variable {C : Sheet} [C.Tensor] [C.Linear KB] {W : C.Ob}

structure RowActor (P : GaugeOp W (Fin 2)) (I : Type) [Fintype I]
    extends Actor (W.word I) where
  row : I → (P.A →ₐ[KB] A)
  single [Subsingleton I] (i : I) (a : P.A) :
    (act (row i a)).arr = (P.act a).arr

variable {P : GaugeOp W (Fin 2)}
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

namespace RowActor
variable (r : RowActor P I) (s : RowActor P J)

structure Map (e : I → J) (f : (W.word I).End →ₐ[KB] (W.word J).End) where
  φ : r.A →ₐ[KB] s.A
  act (a) : s.act (φ a) = f (r.act a)
  row (i) : φ.comp (r.row i) = s.row (e i)

def op : Op (W.word I) (mp (I × Fin 2)) :=
  r.toActor.op (axes fun (i,j) => Spec.map (r.row i) ≫ P.y ≫ axis j)

def rowMap (i : I) :
    P.Map r.op.toSpot (rename (Prod.mk i)) where
  φ := r.row i
  compat := rfl

def entry (i : I) (t : Fin 2 → Γ) : r.op.aff.Fn :=
  (r.rowMap i).comap (P.base t)

def base (t : I × Fin 2 → Γ) : r.op.aff.Fn :=
  ∏ i, r.entry i (t ∘ Prod.mk i)

private theorem line_prod {X : Space KB} {L : I → Line X} {a : I → X.Fn}
    (h : ∀ i, (L i).Frame (a i)) :
    (∑ i, L i).Frame (∏ i, a i) := by
  classical
  induction (Finset.univ : Finset I) using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.prod_empty]; exact .one
  | insert _ _ hn ih =>
    rw [Finset.sum_insert hn, Finset.prod_insert hn]
    exact (h _).mul ih

theorem base_spec (t : I × Fin 2 → Γ) :
    r.op.LFrame (torLine t) (r.base t) := by
  have h : torLine t =
      ∑ i, (torLine (t ∘ Prod.mk i)).pull (rename (Prod.mk i)) := by
    simp only [pull_torLine]
    rw [torLine, Psum, Fintype.sum_prod_type]
    rfl
  rw [h, Spot.LFrame, line_pull_sum]
  exact line_prod fun i => (r.rowMap i).lframe (P.base_spec _)

def point : GaugeOp (W.word I) (I × Fin 2) where
  toOp := r.op
  base := r.base
  base_spec := r.base_spec
  gauge t := diagUnit (fun i => P.gauge (t ∘ Prod.mk i))

theorem arrow (t : I × Fin 2 → Γ) :
    r.point.arrow t =
      (diag (fun i => (P.gauge (t ∘ Prod.mk i)).val)).arr :=
  congrArg Ob.Hom.arr (val_diagUnit (fun i => P.gauge (t ∘ Prod.mk i)))

theorem arrow_on (t : I × Fin 2 → Γ) :
    r.point.arrow t :ₒ W.word I ⟶ W.word I :=
  (r.point.gauge t).val.on

def unique [Unique I] :
    P.Reindex r.point (Equiv.uniqueProd _ I).symm W.id where
  toMap := r.rowMap default
  on := ⟨rfl, (W.word_unique I).symm⟩
  iso := by wt
  natural a := by
    change _ = (r.act (r.row default a)).arr ⊚ _
    rw [r.single, Arr.id_comp (P.act a).on.tgt, Arr.comp_id (P.act a).on.src]
  base _ := Fintype.prod_unique _
  gauge _ := by
    rw [arrow, diag_unique _ default]
    rw [Arr.id_comp (P.gauge _).val.on.tgt, Arr.comp_id (P.gauge _).val.on.src]
    rfl

namespace Map
variable {r s} {e : I → J} {f : (W.word I).End →ₐ[KB] (W.word J).End}
variable (m : r.Map s e f)

def map :
    r.point.Map s.point.toSpot (rename (fun p => (e p.1, p.2))) where
  φ := m.φ
  compat := by
    refine axes_ext ?_
    rintro ⟨i,j⟩
    change Spec.map (m.φ.comp (r.row i)) ≫ P.y ≫ axis j = _
    rw [m.row]
    rfl

theorem entry (i : I) (t : Fin 2 → Γ) :
    m.map.comap (r.entry i t) = s.entry (e i) t := by
  change (Spec.map (m.φ.comp (r.row i))).comap (P.base t) = _
  rw [m.row]
  rfl

theorem base (t : I × Fin 2 → Γ) :
    m.map.comap (r.point.base t) =
      ∏ i, s.entry (e i) (t ∘ Prod.mk i) := by
  change m.map.comap (∏ i, r.entry i (t ∘ Prod.mk i)) = _
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => m.entry i _

end Map

omit [C.Tensor] [C.Linear KB] in
theorem turn {X Y : C.Ob} {f a b : C.Arr} (hf : f :ₒ X ⟶ Y) (hi : f.Iso)
    (ha : a :ₒ X ⟶ X) (hb : b :ₒ Y ⟶ Y) (eq : f ⊚ a = b ⊚ f) :
    f.inv ⊚ b = a ⊚ f.inv :=
  (Arr.Conj.of_eq eq (ha.tgt.trans hf.src.symm) (hf.tgt.trans hb.src.symm) hi hi).symm.eq

def reindex (e : I ≃ J) (m : r.Map s e (renameAlg KB e)) :
    r.point.Reindex s.point (Word.renameCoord e _) (W.wordRename e).inv where
  toMap := m.map
  on := by have h := W.wordRename_on e; wt
  iso := (W.wordRename_iso e).inv
  natural a :=
    turn (W.wordRename_on e) (W.wordRename_iso e)
      (s.act (m.φ a)).on (r.act a).on
      ((renameAlg_iff KB e).mp (m.act a))
  base t := by
    rw [m.base]
    exact (e.prod_comp (fun j => s.entry j (t ∘ Prod.mk j))).symm
  gauge t := by
    apply turn (W.wordRename_on e) (W.wordRename_iso e)
      (s.arrow_on _) (r.arrow_on _)
    rw [s.arrow, r.arrow]
    exact rename_diag e _

variable [C.Compatible KB]

def product (v : RowActor P K) (e : I ⊕ J ≃ K)
    (m : r.Map v (e ∘ Sum.inl) (leftAlg KB e))
    (n : s.Map v (e ∘ Sum.inr) (rightAlg KB e)) :
    r.point.Product s.point v.point (Word.splitCoord e _) (W.wordSplit e).inv where
  left := m.map
  right := n.map
  on := by have h := W.wordSplit_on e; wt
  iso := (W.wordSplit_iso e).inv
  natural_left a :=
    turn (W.wordSplit_on e) (W.wordSplit_iso e)
      (v.act (m.φ a)).on ((r.act a).on.mul ⟨rfl,rfl⟩)
      ((leftAlg_iff KB e).mp (m.act a))
  natural_right a :=
    turn (W.wordSplit_on e) (W.wordSplit_iso e)
      (v.act (n.φ a)).on (Arr.On.mul ⟨rfl,rfl⟩ (s.act a).on)
      ((rightAlg_iff KB e).mp (n.act a))
  base t := by
    rw [m.base, n.base]
    change (∏ k, v.entry k (t ∘ Prod.mk k)) = _
    rw [← e.prod_comp, Fintype.prod_sum_type]
    rfl
  gauge t := by
    apply turn (W.wordSplit_on e) (W.wordSplit_iso e)
      (v.arrow_on _) ((r.arrow_on _).mul (s.arrow_on _))
    rw [v.arrow, r.arrow, s.arrow]
    exact split_diag e _

end RowActor

def WordOps.Extends (Q : WordOps W) (P : GaugeOp W (Fin 2)) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] [Unique I],
    Nonempty (P.Reindex (Q.point I) (Equiv.uniqueProd _ I).symm W.id)

variable [C.Compatible KB]

structure WordActor (P : GaugeOp W (Fin 2)) where
  rows (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    RowActor P I
  rename {I J : Type}
    [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype J] [DecidableEq J] [Nonempty J]
    (e : I ≃ J) : (rows I).Map (rows J) e (renameAlg KB e)
  left {I J K : Type}
    [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype J] [DecidableEq J] [Nonempty J]
    [Fintype K] [DecidableEq K] [Nonempty K]
    (e : I ⊕ J ≃ K) : (rows I).Map (rows K) (e ∘ Sum.inl) (leftAlg KB e)
  right {I J K : Type}
    [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype J] [DecidableEq J] [Nonempty J]
    [Fintype K] [DecidableEq K] [Nonempty K]
    (e : I ⊕ J ≃ K) : (rows J).Map (rows K) (e ∘ Sum.inr) (rightAlg KB e)

namespace WordActor
variable (r : WordActor P)

def ops : WordOps W where
  point I := (r.rows I).point
  reindex e := (r.rows _).reindex _ e (r.rename e)
  product e := (r.rows _).product _ _ e (r.left e) (r.right e)

theorem extends_ops : r.ops.Extends P := by
  intro I _ _ _
  exact ⟨(r.rows I).unique⟩

end WordActor
end OAI.NumberTheory.BSD.RADCOM.C11
