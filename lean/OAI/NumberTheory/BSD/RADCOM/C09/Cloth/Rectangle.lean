module

public import OAI.NumberTheory.BSD.RADCOM.C09.Cloth.Clear
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.RectTask

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09

namespace Weaver
open Sheet Ob Arr Cut Filter Topology OAI.NumberTheory.HeckeWeil.AR
open scoped Classical Function

variable {W : Coh} [W.Strict] {G : QGroup} {L : Weaver W G}
variable {ι J K : Type} {f : J ↪ ι} {g : K ↪ ι}


namespace Cloth
variable (c : L.Cloth ι)

variable [Finite ι]

theorem cross_cyl_slot (X : W.G.Ob) (U) (i V) :
    X.cross c.baseOb U (c.cyl i V) =
      X.cross (c.fiber i) U V * (c.erase i).full := by
  unfold Ob.cross
  rw [c.base_peel (removesSubtype i), full_mul, sup_mul_cut, mul_assoc, mul_assoc]; rfl

variable [Finite J] [W.Metric] [L.Ready]

/-- Transfer pair-by-pair to a single cross with the opposite block.
Allows retaining an additional opposite condition M. -/
theorem le_cross_all (b : Bool) [L.Mode b] {X : W.G.Ob} {U} (hu : U ≤ X.full)
    {M} (hm : M ≤ c.full) {H} {Y} (hy : Y ≤ X.full * M)
    (h : ∀ i, Y ≤ X.cross (c.fiber i) U (c.needle b i (H i)) * (c.erase i).full) :
    Y ≤ X.cross c.baseOb U (M ⊓ c.kAll b H) := by
  rw [cross_inf_right hu hm (c.kAll_le ..), kAll_meets,
    cross_meets_right hu (show c.full ≤ c.baseOb.full from le_rfl) (fun i => c.kAt_le b i (H i))]
  refine le_inf (hy.trans le_sup_right) (le_meets_iff.2 ⟨?_,?_⟩)
  · exact (hy.trans <| mul_le_mul' le_rfl hm).trans le_sup_right
  intro i
  rw [kAt, c.cross_cyl_slot]
  exact h i

variable {i : ι} {E : Edges ι (Profile G)}

omit [Finite ι] [L.Ready] in
theorem diag_rect (b : Bool) [L.Mode b] (i j) {P F H} (h : Profile.Rect P F H) :
    (c.slot i).diag (c.slot j) P ≤
      (c.fiber i).cross (c.fiber j) (c.needle b i F) (c.needle b j H) := by
  cases b with
  | false => exact (c.slot i).diag_le_rect (c.slot j) h
  | true =>
    have : L.Shaded := Mode.shaded (b := true) rfl
    exact (Shaded.diag_shade ..).ge.trans ((c.shade i).diag_le_rect (c.shade j) h)

theorem sec_rect_aux (d : Removes i f) (b : Bool) [L.Mode b]
    {F H} (h : ∀ j, (E i (f j)).Rect F (H j))
    {Y M} (hy : Y ≤ c.sec E) (hm : M ≤ (c.pull f).full)
    (hy' : Y ≤ (c.fiber i).full * M) :
    Y ≤ (c.fiber i).cross (c.pull f).baseOb (c.needle b i F)
      (M ⊓ (c.pull f).kAll b H) := by
  apply (c.pull f).le_cross_all b (c.needle_le ..) hm hy'
  intro j
  refine (hy.trans (c.sec_le_edge E (d.ne j).symm)).trans ?_
  rw [c.edge_peel d]
  exact mul_le_mul' (c.diag_rect b i (f j) (h j)) le_rfl

/-- Rectangle containment for either generation of slots. -/
theorem sec_rect (d : Removes i f) (b : Bool) [L.Mode b]
    {F H} (h : ∀ j, (E i (f j)).Rect F (H j)) :
    c.sec E ≤ (c.fiber i).cross (c.pull f).baseOb (c.needle b i F)
      ((c.pull f).sec (E.submatrix f) ⊓ (c.pull f).kAll b H) :=
  c.sec_rect_aux d b h le_rfl ((c.pull f).sec_le _) (c.sec_le_peel d E)

/-- When already in slots, use the stronger rectangle property on
ordinary slots to put the increments on top of existing profiles. -/
theorem sec_increment {R : Rotor W G} (spec : R.RectangleSpec) (hN : L.Normal R)
    (d : Removes i f) {F H} (h : ∀ j, (E i (f j)).Rect F (H j)) (P Q)
    {Y} (hy : Y ≤ c.sec E)
    (hy' : Y ≤ (c.slot i).ker P * (c.pull f).kernels Q) :
    Y ≤ (c.fiber i).cross (c.pull f).baseOb ((c.slot i).ker (P + F))
      ((c.pull f).sec (E.submatrix f) ⊓ (c.pull f).kernels (Q + H)) := by
  apply (c.pull f).le_cross_all false ((c.basic i).ker_le _) ((c.pull f).sec_le _)
    (hy.trans (c.sec_le_peel d E))
  intro j
  have sub : Y ≤ ((c.slot i).diag (c.slot (f j)) (E i (f j)) ⊓
      ((c.slot i).ker P * (c.slot (f j)).ker (Q j))) * ((c.pull f).erase j).full := by
    rw [inf_mul_cut (c.diag_le ..)
      (mul_le_full ((c.basic i).ker_le _) ((c.basic (f j)).ker_le _))
      (show ((c.pull f).erase j).full ≤ ((c.pull f).erase j).baseOb.full from le_rfl)]
    apply le_inf
    · exact (hy.trans (c.sec_le_edge E (d.ne j).symm)).trans_eq (c.edge_peel d j _)
    rw [mul_assoc]
    exact hy'.trans (mul_le_mul' le_rfl ((c.pull f).kAll_le_kAt false Q j))
  exact sub.trans (mul_le_mul' (spec.increment (c.normal hN i).toInput
    (c.normal hN (f j)).toInput (h j) P (Q j)) le_rfl)

end Cloth
end Weaver
end OAI.NumberTheory.BSD.RADCOM.C09
