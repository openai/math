module

public import OAI.NumberTheory.Langlands.DG.Tw
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.EquivFin

/-!
# Generation of twisted complexes

Each nonempty complex is directly the tip of a triangle obtained by
peeling a cell of maximal level, leaving a smaller subcomplex.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.tw

open CategoryTheory.Langlands

open _root_.CategoryTheory Limits
universe u
variable {D : DGCat.{u}}

namespace Peel

variable (A : (tw D).Obj)

private lemma mc (i j) :
    sign (A.shift j) • (D.hom _ _).d (A.δ i j) +
      ∑ k, D.comp (A.δ k j) (A.δ i k) = 0 :=
  (good_iff.mp A.good).2.1 i j

variable (x : A.idx) (hx : ∀ i, A.δ i x = 0)
  {I : Fidx} (e : I ≃ {i : A.idx // i ≠ x})

private lemma sum_split {G : Type*} [AddCommMonoid G] (f : A.idx → G) :
    f x + (∑ k, f (e k)) = ∑ i, f i := by
  classical
  rw [e.sum_comp (fun i => f i)]
  exact (Fintype.sum_eq_add_sum_subtype_ne f x).symm

include hx in
private lemma mc' (i j) :
    sign (A.shift j) • (D.hom _ _).d (A.δ i j) +
      ∑ k, D.comp (A.δ (e k) j) (A.δ i (e k)) = 0 := by
  have h := mc A i j
  rwa [← sum_split A x e, hx, map_zero, zero_add] at h

private abbrev cell : (tw D).Obj :=
  sh (single D (A.term x)) (A.shift x - 1)

private lemma cell_mul (B : (tw D).Obj) (f : Arr (cell A x) B) :
    mul f (cell A x).δ = 0 := by
  funext i j
  rw [mul]
  exact Finset.sum_eq_zero fun k _ => by
    have h : (cell A x).δ i k = 0 := smul_zero _
    rw [h, map_zero]

private abbrev rest : (tw D).Obj :=
  ⟨⟨I, fun i => A.term (e i), fun i => A.shift (e i)⟩,
    fun i j => A.δ (e i) (e j), by
      obtain ⟨l,hl⟩ := A.good.tri
      exact good_iff.mpr ⟨fun _ _ => A.good.deg .., fun i j => mc' A x hx e _ _,
        fun i => l (e i), fun _ _ => hl _ _⟩⟩

private def f : (tw D).Z (cell A x) (rest A x hx e) :=
  z _ _ (fun _ j => A.δ x (e j)) <| by
    constructor
    · intro i j
      change Deg (0 + A.shift (e j) - (0 + (A.shift x - 1))) _
      rw [show _ - _ = 1 + A.shift (e j) - A.shift x by omega]
      exact A.good.deg ..
    · rw [cell_mul]
      funext i j
      exact mc' A x hx e _ _

include hx in
private lemma delta (i j) :
    sign (A.shift j) • (D.hom _ _).d (ident A.toFrame i j) +
      ∑ k, D.comp (A.δ k j) (ident A.toFrame i k) =
    ∑ k, D.comp (ident A.toFrame (e k) j) (A.δ i (e k)) := by
  rw [diff_ident, smul_zero, zero_add, apply_ident]
  have h := ident_apply A.toFrame j (A.δ i)
  rw [← sum_split A x e, hx, map_zero, zero_add] at h
  exact h.symm

private def inc : (tw D).Z (rest A x hx e) A :=
  z _ _ (fun i j => ident A.toFrame (e i) j)
    ⟨fun _ _ => MDeg.ident _ _ _, funext fun _ => funext fun _ => delta A x hx e _ _⟩

private def j : (tw D).hom (cell A x) A :=
  fun _ j => ident A.toFrame x j

private lemma j_deg : Deg (-1) (j A x) := by
  refine deg.mpr fun _ k => ?_
  change Deg (-1 + A.shift k - (0 + (A.shift x - 1))) _
  rw [show _ - _ = 0 + A.shift k - A.shift x by omega]
  exact MDeg.ident ..

private lemma d_j :
    ((tw D).hom _ _).d (j A x) = (tw D).comp (inc A x hx e).1 (f A x hx e).1 := by
  rw [d_eq_diff (j_deg ..), diff, cell_mul, smul_zero, sub_zero]
  funext _ k
  exact delta A x hx e _ _

private lemma id_id (i j) :
    ∑ k, D.comp (ident A.toFrame k j) (ident A.toFrame i k) = ident A.toFrame i j :=
  ident_apply ..

private def cone : (tw D).Cone (f A x hx e) where
  obj := A
  i := inc A x hx e
  p i j := ident A.toFrame i (e j)
  j := j A x
  q i _ := ident A.toFrame i x
  p_deg := deg.mpr fun _ _ => MDeg.ident _ _ _
  j_deg := j_deg A x
  q_deg := deg.mpr fun i _ => by
    change Deg (1 + (0 + (A.shift x - 1)) - A.shift i) _
    rw [show _ - _ = 0 + A.shift x - A.shift i by omega]
    exact MDeg.ident ..
  d_j := d_j ..
  pi := by
    funext i j
    refine (id_id A (e i) (e j)).trans ?_
    obtain rfl | w := eq_or_ne i j
    · exact (ident_diag ..).trans (ident_diag (rest A x hx e).toFrame i).symm
    · exact (ident_off _ (Subtype.val_injective.ne (e.injective.ne w))).trans
        (ident_off (rest A x hx e).toFrame w).symm
  qj := by
    funext i j
    cases i; cases j
    exact (id_id A x x).trans ((ident_diag ..).trans (ident_diag (cell A x).toFrame ()).symm)
  pj := by funext _ i; exact (id_id A x (e i)).trans (ident_off _ (e i).property.symm)
  qi := by funext i _; exact (id_id A (e i) x).trans (ident_off _ (e i).property)
  total := by
    funext i j
    let w := fun k => D.comp (ident A.toFrame k j) (ident A.toFrame i k)
    change (∑ k, w (e k)) + (∑ _ : Unit, w x) = _
    rw [add_comm, Fintype.sum_unique, sum_split]
    exact id_id ..

end Peel

theorem isZero_of_empty (A : (tw D).Obj) [IsEmpty A.idx] : IsZero A := by
  rw [IsZero.iff_id_eq_zero, ← DGCat.π_zid]
  have : (tw D).zid A = 0 := Subtype.ext (funext isEmptyElim)
  rw [this, map_zero]

/-- Peel off a specified cell with no incoming differential. -/
theorem peel_at (A : (tw D).Obj) (x : A.idx) (z : ∀ i, A.δ i x = 0) :
    ∃ (B : (tw D).Obj) (e : B.idx ≃ {i : A.idx // i ≠ x}),
      (∀ i, B.term i = A.term (e i)) ∧ (∀ i, B.shift i = A.shift (e i)) ∧
      ∃ (f : (tw D).Z (sh (single D (A.term x)) (A.shift x - 1)) B)
        (c : (tw D).Cone f), c.obj = A := by
  classical
  let I := Fidx.fin (Fintype.card {i : A.idx // i ≠ x})
  let e : I ≃ {i : A.idx // i ≠ x} := (Fintype.equivFin _).symm
  exact ⟨Peel.rest A x z e, e, fun _ => rfl, fun _ => rfl, _, Peel.cone A x z e, rfl⟩

/-- Peel off one cell as (shifted) first term of a triangle. -/
theorem peel (A : (tw D).Obj) [Nonempty A.idx] :
    ∃ (x : A.idx) (B : (tw D).Obj) (e : B.idx ≃ {i : A.idx // i ≠ x}),
      (∀ i, B.term i = A.term (e i)) ∧ (∀ i, B.shift i = A.shift (e i)) ∧
      ∃ (f : (tw D).Z (sh (single D (A.term x)) (A.shift x - 1)) B)
        (c : (tw D).Cone f), c.obj = A := by
  classical
  obtain ⟨l,hl⟩ := A.good.tri
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image Finset.univ l Finset.univ_nonempty
  exact ⟨x, peel_at A x (fun i => hl i x (hx i (Finset.mem_univ i)))⟩

/-- Twisted complexes are built from their (shifted) cells using triangles. -/
theorem induction (P : (tw D).Obj → Prop)
    (zero : ∀ A, IsZero A → P A)
    (tri : ∀ {X Y Z : (tw D).Obj} {f : X ⟶ Y} {g : Y ⟶ Z},
      (tw D).Tri f g → P X → P Y → P Z)
    (A : (tw D).Obj)
    (cell : ∀ i, P (sh (single D (A.term i)) (A.shift i - 1))) : P A := by
  classical
  induction A using (measure (fun B : (tw D).Obj => Fintype.card B.idx)).wf.induction with
  | h A ih =>
    rcases isEmpty_or_nonempty A.idx with h|h
    · exact zero _ (isZero_of_empty _)
    obtain ⟨x,B,e,t,s,f,c,hc⟩ := peel A
    have lt : Fintype.card B.idx < Fintype.card A.idx := by
      rw [Fintype.card_congr e]
      exact Fintype.card_subtype_lt (x := x) (fun h => h rfl)
    have pb := ih B lt fun i => by rw [t,s]; exact cell _
    exact hc ▸ tri c.tri (cell x) pb

end OAI.NumberTheory.Langlands.DG.tw
