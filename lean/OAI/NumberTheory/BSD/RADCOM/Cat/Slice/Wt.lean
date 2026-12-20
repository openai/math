module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Plus
public import OAI.NumberTheory.BSD.RADCOM.Cat.Wt

/-!
Typing rules for slices.

* `Valid` is inferred, not expanded. It gives i/p endpoint rewrites and bounds.
* `Over`, `Span` are expanded to expose validity and typing.
* `Flatten`, `Same` NOT expanded (to limit interfering object equations).
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Slice
variable {C : Sheet} {X Y Z : C.Ob} {s t u : C.Slice} {f g : C.Arr}
  {U V : C.Cut} {x y : C.El}

namespace Valid

@[wt] theorem src_i (h : s.Valid) : s.i.src = s.mid := h.i.src
@[wt] theorem tgt_i (h : s.Valid) : s.i.tgt = s.host := h.i.tgt
@[wt] theorem src_p (h : s.Valid) : s.p.src = s.mid := h.p.src
@[wt] theorem tgt_p (h : s.Valid) : s.p.tgt = s.obj := h.p.tgt

attribute [wt] mono epi plus hi_le push_le

@[wt] theorem thenDo_valid [C.Reg] (hs : s.Valid) (ht : t.Valid) (mid : s.obj = t.host) :
    (s.thenDo t).Valid := (hs.flatten ht mid).tot

end Valid

attribute [wt] lo_le_hi pull_le_hi
  host_plus mid_plus obj_plus
  host_thenDo obj_thenDo
  Ob.valid_whole Ob.host_whole Ob.mid_whole Ob.obj_whole
  Ob.valid_slice Ob.host_slice Ob.mid_slice Ob.obj_slice
  Ob.valid_subSlice Ob.host_subSlice Ob.mid_subSlice Ob.obj_subSlice
  Ob.valid_quotSlice Ob.host_quotSlice Ob.mid_quotSlice Ob.obj_quotSlice

@[wt] theorem span_iff :
    Span s t f ↔ s.Valid ∧ t.Valid ∧ (f :ₒ s.host ⟶ t.host) ∧
      f.map s.lo ≤ t.lo ∧ f.map s.hi ≤ t.hi := by
  constructor
  · exact fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩
  · exact fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩

@[wt] theorem over_iff :
    Over s t f g ↔ (s.Valid ∧ t.Valid) ∧
      ((f :ₒ s.host ⟶ t.host) ∧ (g :ₒ s.obj ⟶ t.obj)) ∧
      ∃ h : C.Arr, (h :ₒ s.mid ⟶ t.mid) ∧ f ⊚ s.i = t.i ⊚ h ∧ g ⊚ s.p = t.p ⊚ h := by
  constructor
  · exact fun ⟨a,b,c,d,e⟩ => ⟨⟨a,b⟩,⟨c,d⟩,e⟩
  · exact fun ⟨⟨a,b⟩,⟨c,d⟩,e⟩ => ⟨a,b,c,d,e⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet.Slice
