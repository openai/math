module

public import OAI.NumberTheory.Langlands.AG.Cup.Slim
public import OAI.NumberTheory.Langlands.AG.Cup.Stage
public import OAI.NumberTheory.Langlands.AG.ECy.Push
import OAI.NumberTheory.Langlands.AG.DimensionBasic

/-!
# Top component summation
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG
namespace Cup.Atom

open Space

variable {k : Type} [Field k] {X : Space k} {H : GD X} {x : X.Pt} {n : ℤ}

abbrev obj (x : X.Pt) := (X.red (closure {x})).space
abbrev gd (H : GD X) (x : X.Pt) : GD (obj x) := Cup.red H (closure {x})
abbrev inc (x : X.Pt) : obj x ⟶ X := (X.red (closure {x})).ι
abbrev map (H : GD X) (x : X.Pt) : GD.Map (gd H x) H (inc x) := redMap H (closure {x})

open scoped Classical in
def tops (X : Space k) (n : ℤ) : Finset X.Pt :=
  if h : Set.Finite {x : X.Pt | HasDim x n} then h.toFinset else ∅

variable [ChartDimAPI k] (hx : Charted X) (hd : DimLE X n)

include hx

lemma charted (x : X.Pt) : Charted (obj x) :=
  hx.red isClosed_closure.isLocallyClosed

lemma closed (x : X.Pt) : ClosedImm (inc x) :=
  hx.red_closed isClosed_closure

include hd

lemma dim (x : X.Pt) : DimLE (obj x) n :=
  (Slim.of_dim hd _).dim_red hx isClosed_closure

lemma mem_tops : x ∈ tops X n ↔ HasDim x n := by
  rw [tops, dite_eq_left (hx.finite_hasDim hd), Set.Finite.mem_toFinset]
  exact Set.mem_ofPred

lemma cart (hf : H.Fresh) (hxd : HasDim x n) : Cart (map H x) := by
  have := hx.quasiSober
  apply cart_red hx hf.toAiry isClosed_closure
  exact stable_of_imp (hf.stable_component hx (pt_isMin_iff.mp (top_min hd hxd)))

lemma partition (x : X.Pt) (hxd : HasDim x n) :
    ∃! y, y ∈ tops X n ∧ x ∈ Set.range (ptMap (inc y)) := by
  simp only [inc,range_red]
  refine ⟨x, ⟨(mem_tops hx hd).mpr hxd, subset_closure (Set.mem_singleton _)⟩, ?_⟩
  have := hx.t0
  rintro y ⟨_,hy⟩
  have l : y ≤ x := pt_le_iff.mpr hy
  exact l.antisymm (top_min hd hxd l)

variable [BM (Space k)] [Biv (Space k)] [ChartChow k] [ECyAPI k]

lemma sum_iff (w : ∀ x : X.Pt, ECy (obj x) n) (z : ECy X n) :
    (∑ x ∈ tops X n, ECy.push (inc x) (w x)) = z ↔
      ∀ x ∈ tops X n, w x = ECy.part (inc x) z :=
  ECy.sum_push_iff hx hd _ (fun x _ => charted hx x) (fun x _ => closed hx x)
    (partition hx hd) w z

lemma sum_parts (z : ECy X n) :
    (∑ x ∈ tops X n, ECy.push (inc x) (ECy.part (inc x) z)) = z :=
  (sum_iff hx hd _ z).mpr (fun _ _ => rfl)

lemma part_push_other (hxd : HasDim x n) (w : ECy (obj x) n)
    (y) (hyd : HasDim y n) (hne : y ≠ x) :
    ECy.part (inc y) (ECy.push (inc x) w) = 0 := by
  classical
  let u (y : X.Pt) : ECy (obj y) n := if h : y = x then h.symm ▸ w else 0
  have e : (∑ y ∈ tops X n, ECy.push (inc y) (u y)) = ECy.push (inc x) w := by
    rw [Finset.sum_eq_single_of_mem x ((mem_tops hx hd).mpr hxd)]
    · simp [u]
    · intro b hb h
      simp [u,h]
  rw [← (sum_iff hx hd _ _).mp e y ((mem_tops hx hd).mpr hyd)]
  exact dite_eq_right hne

lemma inductionOn (z : ECy X n) {P : ECy X n → Prop} (zero : P 0)
    (add : ∀ a b, P a → P b → P (a+b))
    (top : ∀ (x : X.Pt), HasDim x n → ∀ w, P (ECy.push (inc x) w)) : P z := by
  rw [← sum_parts hx hd z]
  exact Finset.sum_induction _ P add zero (fun x h => top x ((mem_tops hx hd).mp h) _)

/-- Induct on top cycles using irreducible invariant closed subsets. -/
lemma whole_induction (hf : H.Fresh) (z : ECy X n) {P : ECy X n → Prop} (zero : P 0)
    (add : ∀ a b, P a → P b → P (a+b))
    (whole : ∀ ⦃Y : Space k⦄ ⦃I : GD Y⦄ ⦃j : Y ⟶ X⦄, Charted Y → DimLE Y n →
      Whole Y n → ClosedImm j → ∀ F : GD.Map I H j, Cart F → ∀ w, P (ECy.push j w)) : P z :=
  inductionOn hx hd z zero add (fun x h => whole (charted hx x) (dim hx hd x) (whole_red hx h)
    (closed hx x) (map H x) (cart hx hd hf h))

end Cup.Atom
end OAI.NumberTheory.Langlands.AG
