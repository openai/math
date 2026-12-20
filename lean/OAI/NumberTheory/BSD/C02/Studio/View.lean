module

public import OAI.NumberTheory.BSD.C02.PriceSpace.RowModelApi
public import OAI.NumberTheory.BSD.C02.Studio.PaintMore

public noncomputable section

namespace OAI.NumberTheory.BSD.C02.Studio

variable {I : Type 1} {K Z : Type} [Field K] {a : Atmos I K} {cat : Catalog Z}
variable {P : Panel a cat} {N : Paint P}
variable {R S T : Rack cat} {A B C D E : Row I}

/-- One linear model at one layout. -/
structure View (P : Panel a cat) (R : Rack cat) where
  F : RowModel a
  see {A : Row I} : P.T R A → F.Sub A
  respects {A B : Row I} (m : Mat a B A) {x : P.T R A} {y : P.T R B} :
    P.post m x ≤ y → F.im m (see x) ≤ see y

namespace View

variable (M : View P R)

theorem see_mono : Monotone (M.see : P.T R A → _) := by
  intro x _ h
  rw [← M.F.im_one (M.see x)]
  exact M.respects _ ((P.post_one _).trans_le h)

theorem see_stable (x : P.T R A) : M.F.Stable (M.see x) :=
  fun h => M.respects _ (P.post_scalar h x)

theorem see_act (g : Change a A B) (x : P.T R A) :
    M.see (P.act g x) = M.F.act g (M.see x) := by
  apply le_antisymm _ (M.respects _ le_rfl)
  rw [← M.F.act_symm g (M.see _)]
  exact M.F.act_mono g (M.respects _ (P.act_symm_act g x).le)

theorem see_sum (x : P.T R A) (y : P.T R B) :
    M.see (P.sum x y) = M.F.sum (M.see x) (M.see y) := by
  apply le_antisymm
  · exact le_inf (M.F.im_le_iff.mp (M.respects _ (P.post_fst_sum x y).le))
      (M.F.im_le_iff.mp (M.respects _ (P.post_snd_sum x y).le))
  · rw [M.F.sum_eq_sup]
    exact sup_le (M.respects _ le_sup_left) (M.respects _ le_sup_right)

/-- Change of layout (pull back assignment). -/
@[expose] def back (r : Rack.Iso S R) : View P S where
  F := M.F
  see x := M.see (P.via r x)
  respects m _ _ h := M.respects _ (by rw [← P.via_post]; exact P.via_mono r h)

end View

@[expose] def Onto (m : Mat a B A) : Prop := ∃ n : Mat a A B, m * n = 1

namespace Onto

theorem one : Onto (1 : Mat a A A) := ⟨1, Mat.one_mul _⟩
theorem fst : Onto (Mat.fst a A B) := ⟨_, Mat.fst_mul_inl⟩
theorem hom (g : Change a A B) : Onto g.hom := ⟨_, g.hom_inv⟩

theorem mul {m : Mat a C B} {n : Mat a B A} (h : Onto m) (k : Onto n) : Onto (m*n) := by
  obtain ⟨s,hs⟩ := h; obtain ⟨t,ht⟩ := k
  refine ⟨t*s, ?_⟩
  rw [← Mat.mul_assoc, Mat.mul_assoc m, ht, Mat.mul_one, hs]

theorem block {m : Mat a C A} {n : Mat a D B} (h : Onto m) (k : Onto n) :
    Onto (m.block n) := by
  obtain ⟨s,hs⟩ := h; obtain ⟨t,ht⟩ := k
  refine ⟨s.block t, ?_⟩
  rw [Mat.block_mul_block, hs, ht, Mat.block_one]

theorem good [CharZero K] [a.Air] [N.Valid] {m : Mat a B A}
    (h : Onto m) (k : Row.Match a.U A B) {x : P.T R A} (hx : N.Good x) :
    N.Good (P.post m x) := by
  obtain ⟨n,hn⟩ := h
  exact N.good_post k.symm m n hn hx

end Onto

/-- Normal-form presentation. All three rows are of comparable size. -/
structure Sheet (N : Paint P) (R : Rack cat) (A : Row I) where
  E : Row I
  D : Row I
  ea : Row.Match a.U E A
  da : Row.Match a.U D A
  x : P.T R D
  gen : N.Gen x
  π : Mat a (E+A) D
  onto : Onto π

/-- Evaluating a presentation in a model. -/
@[expose] def Sheet.oval (s : Sheet N R A) (M : View P R) : M.F.Sub A :=
  M.F.res (M.F.im s.π (M.see s.x))

/-- Classifying presentations by their semantics only. -/
def Dot (N : Paint P) (R : Rack cat) (A : Row I) : Type 1 :=
  Quotient (Setoid.ker Sheet.oval : Setoid (Sheet N R A))

namespace Dot

def mk (s : Sheet N R A) : Dot N R A := Quotient.mk _ s

theorem exists_sheet (x : Dot N R A) : ∃ s, x = mk s := by
  obtain ⟨s,rfl⟩ := Quotient.exists_rep x
  exact ⟨s,rfl⟩

def eval (x : Dot N R A) (M : View P R) : M.F.Sub A :=
  Quotient.lift Sheet.oval (fun _ _ h => h) x M

theorem eval_mk (s : Sheet N R A) (M : View P R) :
    (mk s).eval M = s.oval M := by rfl

theorem ext {x y : Dot N R A} (h : ∀ M, x.eval M = y.eval M) : x = y := by
  obtain ⟨s,rfl⟩ := x.exists_sheet
  obtain ⟨t,rfl⟩ := y.exists_sheet
  exact Quotient.sound (show s.oval = t.oval from funext h)

instance : PartialOrder (Dot N R A) := PartialOrder.lift eval (fun _ _ h => ext (congrFun h))

theorem le_iff {x y : Dot N R A} : x ≤ y ↔ ∀ M, x.eval M ≤ y.eval M := by rfl

theorem stable (x : Dot N R A) (M : View P R) : M.F.Stable (x.eval M) := by
  obtain ⟨s,rfl⟩ := x.exists_sheet
  rw [eval_mk]
  exact RowModel.Stable.pre (RowModel.Stable.im (M.see_stable _) _) _

/-!
Transfer lemmas for model morphisms. These will considerably simplify
coherence proofs for tensor products.
-/

theorem carry (x : Dot N R A) (M M' : View P R) (l : ∀ B, M.F.V B →+ M'.F.V B)
    (nat : ∀ {B C : Row I} (m : Mat a C B) v,
      l C (M.F.map m v) = M'.F.map m (l B v))
    (pos : ∀ {B : Row I} (u : P.T R B), (M.see u).map (l B) ≤ M'.see u) :
    (x.eval M).map (l A) ≤ x.eval M' := by
  obtain ⟨s,rfl⟩ := x.exists_sheet
  rw [eval_mk, eval_mk]
  rintro _ ⟨v,⟨w,hw,e⟩,rfl⟩
  exact ⟨l _ w, pos _ ⟨w,hw,rfl⟩, by rw [← nat, ← nat, e]⟩

theorem carry_eq (x : Dot N R A) (M M' : View P R) (l : ∀ B, M.F.V B →+ M'.F.V B)
    (inj : ∀ B, Function.Injective (l B))
    (nat : ∀ {B C : Row I} (m : Mat a C B) v,
      l C (M.F.map m v) = M'.F.map m (l B v))
    (pos : ∀ {B : Row I} (u : P.T R B), (M.see u).map (l B) = M'.see u) :
    (x.eval M).map (l A) = x.eval M' := by
  refine le_antisymm (x.carry M M' l nat (fun u => (pos u).le)) ?_
  obtain ⟨s,rfl⟩ := x.exists_sheet
  rw [eval_mk, eval_mk]
  rintro v' ⟨w',hw',e⟩
  rw [← pos] at hw'
  obtain ⟨w,hw,rfl⟩ := hw'
  let v := M.F.snd (M.F.map s.π w)
  have hv : l A v = v' := by rw [nat, nat, e, M'.F.snd_inr]
  exact ⟨v, ⟨w, hw, inj _ (by rw [nat, nat, hv, e])⟩, hv⟩

end Dot

end OAI.NumberTheory.BSD.C02.Studio
