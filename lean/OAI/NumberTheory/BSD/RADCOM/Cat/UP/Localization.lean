module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Defs
import OAI.NumberTheory.BSD.RADCOM.Cat.Wt

/-!
# Elementary localization lemma

For a subcategory satisfying one-sided denominator clearing.
Used in descent through the rank ultraproduct.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.UP

/-- Extension problem for an additive functor on a wide subcategory `Good`. -/
public structure ExtensionData (C D : Sheet) where
  Good : C.Arr → Prop
  id (x) : Good (Ob.id x)
  add {f g} : Good f → Good g → f.Par g → Good (f + g)
  comp {g f} : Good g → Good f → f.tgt = g.src → Good (g ⊚ f)
  clear (f : C.Arr) :
    ∃ s, Good s ∧ s.Iso ∧ s.tgt = f.src ∧ Good (f ⊚ s)
  ob : C.Ob → D.Ob
  arr : C.Arr → D.Arr
  src_arr {f} : Good f → (arr f).src = ob f.src
  tgt_arr {f} : Good f → (arr f).tgt = ob f.tgt
  arr_id (x) : arr (Ob.id x) = (ob x).id
  arr_add {f g} : Good f → Good g → f.Par g → arr (f + g) = arr f + arr g
  arr_comp {g f} : Good g → Good f → f.tgt = g.src → arr (g ⊚ f) = arr g ⊚ arr f
  arr_iso {f} : Good f → f.Iso → (arr f).Iso

namespace ExtensionData

open Sheet.Arr
variable {C D : Sheet} (p : ExtensionData C D) {f g : C.Arr}

attribute [local wt] src_arr tgt_arr comp arr_iso

theorem exists_send (f : C.Arr) :
    ∃ b : D.Arr, (b :ₒ p.ob f.src ⟶ p.ob f.tgt) ∧
      ∀ r, p.Good r → p.Good (f ⊚ r) → r.tgt = f.src →
        b ⊚ p.arr r = p.arr (f ⊚ r) := by
  obtain ⟨s, hs, his, ms, hfs⟩ := p.clear f
  let b := p.arr (f ⊚ s) ⊚ (p.arr s).inv
  have hb : b :ₒ p.ob f.src ⟶ p.ob f.tgt := by unfold b; wt
  have he : b ⊚ p.arr s = p.arr (f ⊚ s) := by
    unfold b
    rwₒ [comp_assoc, Iso.inv_comp, comp_id]
  refine ⟨b, hb, ?_⟩
  intro r hr hfr mr
  obtain ⟨u, hu, hiu, mu, hru⟩ := p.clear (s.inv ⊚ r)
  change u.tgt = r.src at mu
  let v := (s.inv ⊚ r) ⊚ u
  have hv : p.Good v := hru
  have tv : v.tgt = s.src := tgt_inv s
  have e : r ⊚ u = s ⊚ v := by
    unfold v
    rwₒ [← comp_assoc, ← comp_assoc, his.comp_inv, id_comp]
  apply (p.arr_iso hu hiu).epi.cancel
  · wt
  · wt
  rwₒ [comp_assoc, ← arr_comp, ← arr_comp, comp_assoc f, e, p.arr_comp hs,
    ← comp_assoc, he, ← comp_assoc f, ← arr_comp]

def send (f : C.Arr) : D.Arr := (p.exists_send f).choose

theorem src_send (f : C.Arr) : (p.send f).src = p.ob f.src :=
  (p.exists_send f).choose_spec.1.src
theorem tgt_send (f : C.Arr) : (p.send f).tgt = p.ob f.tgt :=
  (p.exists_send f).choose_spec.1.tgt

attribute [local wt] src_send tgt_send

theorem send_comp_arr {r} (hr : p.Good r) (hfr : p.Good (f ⊚ r))
    (mr : r.tgt = f.src) :
    p.send f ⊚ p.arr r = p.arr (f ⊚ r) :=
  (p.exists_send f).choose_spec.2 _ hr hfr mr

theorem send_of (h : p.Good f) : p.send f = p.arr f := by
  have e := p.send_comp_arr (p.id f.src) (p.comp h (p.id _) rfl) rfl
  rwₒ [p.arr_id, comp_id, comp_id] at e
  exact e

theorem clear_two (f g : C.Arr) :
    ∃ s, p.Good s ∧ s.Iso ∧ s.tgt = f.src ∧ p.Good (f ⊚ s) ∧ p.Good (g ⊚ s) := by
  obtain ⟨s, hs, his, ms, hfs⟩ := p.clear f
  obtain ⟨t, ht, hit, mt, hgst⟩ := p.clear (g ⊚ s)
  change t.tgt = s.src at mt
  exact ⟨s ⊚ t, p.comp hs ht mt, by wt, ms, (show p.Good ((f ⊚ s) ⊚ t) from p.comp hfs ht mt), hgst⟩

theorem send_comp (h : f.tgt = g.src) :
    p.send (g ⊚ f) = p.send g ⊚ p.send f := by
  obtain ⟨s, hs, his, ms, hfs, hgfs⟩ := p.clear_two f (g ⊚ f)
  apply (p.arr_iso hs his).epi.cancel
  · wt
  · wt
  rwₒ [comp_assoc, send_comp_arr, send_comp_arr]
  exact (p.send_comp_arr (f := g) hfs (by exact hgfs) (by exact h)).symm

theorem send_add (h : f.Par g) :
    p.send (f + g) = p.send f + p.send g := by
  obtain ⟨s, hs, his, ms, hfs, hgs⟩ := p.clear_two f g
  have hfg : p.Good ((f + g) ⊚ s) := by
    rw [add_comp h]
    exact p.add hfs hgs (by wt)
  apply (p.arr_iso hs his).epi.cancel
  · wt
  · wt
  rwₒ [add_comp, send_comp_arr, send_comp_arr, send_comp_arr, add_comp h, arr_add]

public theorem extend :
    ∃ F : C.Map D, F.Total ∧ F.ob = p.ob ∧ ∀ f, p.Good f → F.arr f = p.arr f := by
  let F : C.Map D :=
    { Dom := fun _ => True
      dom_zero := trivial
      dom_plus := by intros; trivial
      dom_iso := by intros; trivial
      ob := p.ob
      arr := p.send
      src_arr := p.src_send
      tgt_arr := p.tgt_send
      arr_id' := fun x _ => (p.send_of (p.id x)).trans (p.arr_id x)
      arr_add' := fun _ _ h _ _ => p.send_add h
      arr_comp' := fun _ _ h _ _ _ => p.send_comp h }
  exact ⟨F, ⟨fun _ => trivial⟩, rfl, fun _ => p.send_of⟩

end ExtensionData
end OAI.NumberTheory.BSD.RADCOM.Sheet.UP
