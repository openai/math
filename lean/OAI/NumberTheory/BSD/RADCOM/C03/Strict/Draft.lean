module
public import OAI.NumberTheory.BSD.RADCOM.C03.Strict.Labels
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Reflection
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Wt

/-!
# Strictification: intermediate interface

`Draft W D` is an equivalence from D back to W's category, and data
for a strictification on D except sub/quotient choices, tagging, and
the transported Coh axioms. This intermediate interface lets us forget
the details of the relabeling.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.SF
open Sheet Sheet.Ob Sheet.Arr

structure Draft (W : Coh) (D : Sheet) [D.Tensor] where
  J : D.Map W.C
  [J_total : J.Total]
  [J_pp : J.PP]
  [J_sym : J.Sym]
  [J_equiv : J.IsEquiv]
  eta : D.Map W.G
  [eta_total : eta.Total]
  [eta_pp : eta.PP]
  [eta_sym : eta.Sym]
  [eta_add : eta.StrictAdd]
  [eta_mul : eta.StrictMul]
  bridge : (W.η.comp J).Trans eta
  bridge_iso : bridge.IsIso
  /- monoidality of the bridge is a later hypothesis -/

  roof : D.Ob → D.Arr
  roof_tgt (A) : (roof A).tgt = A
  roof_src (A) : W.Bundle (J.ob (roof A).src)
  roof_epi (A) : (roof A).Epi
  roof_id {A} : W.Bundle (J.ob A) → roof A = A.id
  rename {p : D.Arr} {i : W.G.Arr} :
    p.Epi → W.Bundle (J.ob p.src) → i.Iso → i.src = eta.ob p.tgt →
    ∃ f : D.Arr, f.src = p.tgt ∧ f.Iso ∧ eta.arr f = i ∧
      (¬ W.Bundle (J.ob p.tgt) → f ⊚ p = roof f.tgt)
  compare {f : D.Arr} :
    f.Iso → eta.arr f = (eta.ob f.src).id →
    (¬ W.Bundle (J.ob f.src) → f ⊚ roof f.src = roof f.tgt) →
    f = f.src.id
  roof_mul {A B} :
    ¬ W.Bundle (J.ob (A * B)) → roof (A * B) = roof A * roof B
  roof_plus (A B) : roof (A ⊞ B) = roof A ⊞ roof B

namespace Draft

attribute [instance] J_total J_pp J_sym J_equiv eta_total eta_pp eta_sym eta_add eta_mul
attribute [wt] roof_tgt roof_epi

variable {W : Coh} {D : Sheet} [D.Tensor] (R : Draft W D)

def Good (X : D.Ob) : Prop := W.Bundle (R.J.ob X)

theorem roof_good (X : D.Ob) : R.Good (R.roof X).src := R.roof_src X

variable {X Y : D.Ob} [Std W]


theorem sub_good {f : D.Arr} (t : f :ₒ X ⟶ Y) (m : f.Mono) :
    R.Good Y → R.Good X :=
  Std.sub (f := R.J.arr f) (by wt) (by wt)

theorem good_iso {f : D.Arr} (t : f :ₒ X ⟶ Y) (i : f.Iso) :
    R.Good X ↔ R.Good Y :=
  bundle_iso (f := R.J.arr f) (by wt) (by wt)

theorem good_mul (x : R.Good X) (y : R.Good Y) : R.Good (X * Y) :=
  (bundle_iso (R.J.splits.split_on X Y) (R.J.splits.split_iso X Y (by wt) (by wt))).mpr
    (Bundle.mul x y)

include R in
theorem eq_zero (h : X.full = ⊥) : X = 0 := by
  have i : (X.zero 0).Iso := ⟨by simp [Mono,h], by simp [Epi]⟩
  have b : R.Good X := Std.of_zero (by rwₒ [← Map.cut_full, h, Map.cut_bot])
  have z : R.eta.ob X = 0 := StrictZero.eq_zero _ (by rwₒ [← Map.cut_full, h, Map.cut_bot])
  have j : R.eta.arr (X.zero 0) = (R.eta.ob (X.zero 0).src).id := by
    rwₒ [Map.arr_zero,Map.ob_zero,src_zero,z]
    refine Arr.ext rfl rfl (fun x => ?_)
    symm
    simpa using (0 : W.G.Ob).id_mem x
  simpa using congrArg Arr.tgt (R.compare i j (fun nb => (nb b).elim)).symm


omit [Std W] in
theorem rename_iso {X : D.Ob} {i : W.G.Arr}
    (s : i.src = R.eta.ob X) (hi : i.Iso) :
    ∃ f : D.Arr, f.src = X ∧ f.Iso ∧ R.eta.arr f = i := by
  obtain ⟨f,t,g,h,_⟩ := R.rename (R.roof_epi X) (R.roof_src X) hi (by wt)
  exact ⟨f,t.trans (R.roof_tgt _),g,h⟩

theorem good_unique {f g : D.Arr}
    (s : f.src = g.src) (i : f.Iso) (j : g.Iso)
    (h : R.eta.arr f = R.eta.arr g) (b : R.Good f.src) :
    f = g := by
  have k : R.eta.arr (g ⊚ f.inv) = (R.eta.ob (g ⊚ f.inv).src).id := by
    rwₒ [Map.arr_comp, Map.arr_inv, ← h, Iso.comp_inv, src_comp, src_inv, Map.tgt_arr]
  have b' : R.Good (g ⊚ f.inv).src := by
    rw [src_comp, src_inv]
    exact (R.good_iso (by wt) i).mp b
  have e := R.compare (by wt) k (fun nb => (nb b').elim)
  calc
    f = (g ⊚ f.inv) ⊚ f := by rwₒ [e, id_comp]
    _ = g := by rwₒ [comp_assoc, i.inv_comp, comp_id]

end Draft
end OAI.NumberTheory.BSD.RADCOM.Coh.SF
