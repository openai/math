module
public import OAI.NumberTheory.BSD.C06.Lex.WidthAct

/-!
# Pencils

If f,g form a generating pencil (here of equal width),
g induces isomorphism between consecutive kernels of f.
-/

public section
namespace OAI.NumberTheory.BSD.LexMod

open RankCircuits.EC (Geo)
open ShaFiniteness Stage Function AG

private theorem lift_ker {C : Stage} {X Y Z : C.Obj}
    {f g : X ⟶ₒ Y} {f' g' : Y ⟶ₒ Z}
    (h : (f.prod g).LExact (g'.desc f'))
    {y : Y} (hy : f' y = 0) :
    ∃ x, f x = 0 ∧ g x = y := by
  have hm : (0,y) ∈ (f.prod g).range := by
    rw [h.2, Obj.Hom.mem_ker]
    change g' 0 + f' y = 0
    rw [hy, add_zero, _root_.map_zero]
  obtain ⟨x,hx⟩ := Obj.Hom.mem_range.mp hm
  exact ⟨x, Prod.ext_iff.mp hx⟩

variable [EncodeAPI] [stage.GradeAPI]
variable {E : Geo} {J : Scope} {C : Stage}
variable (F : LexMod (widthChart E J) C)
variable (W : Width) {d : Width}

/-- Injectivity of f propagates forward one step. -/
theorem act_injective_next (hd : GoodWidthIn J d)
    {f g : MarkVal} (hf : f ∈ marks E d) (hg : g ∈ marks E d) (hn : NoBase f g)
    (h : Injective (F.act W (W+d) f)) :
    Injective (F.act (W+d) (W+d+d) f) := by
  refine (injective_iff_map_eq_zero _).mpr (fun y hy => ?_)
  obtain ⟨x,hx,rfl⟩ := lift_ker (F.lExact_pencil W hd hd hf hg hn) hy
  have : x = 0 := h (hx.trans (_root_.map_zero _).symm)
  rw [this, _root_.map_zero]

/-- If f acts as zero at both widths, g acts by bijection. -/
theorem act_bijective_of_zero (hd : GoodWidthIn J d)
    {f g : MarkVal} (hf : f ∈ marks E d) (hg : g ∈ marks E d) (hn : NoBase f g)
    (h : ∀ x, F.act W (W+d) f x = 0)
    (h' : ∀ y, F.act (W+d) (W+d+d) f y = 0) :
    Bijective (F.act W (W+d) g) := by
  have he := F.lExact_pencil W hd hd hf hg hn
  constructor
  · intro x y e
    exact he.1 (Prod.ext ((h x).trans (h y).symm) e)
  · intro y
    obtain ⟨x,_,e⟩ := lift_ker he (h' y)
    exact ⟨x,e⟩

end OAI.NumberTheory.BSD.LexMod
