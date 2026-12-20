module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.WireTests

/-!
# Wire actions
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Builder

open Sheet Ob Arr
namespace Wires
variable {C D : Sheet} (w : Wires C)
variable {f g a b : C.Arr} {U V : C.Cut} {X Y Z : C.Ob}

namespace Action
variable {w} (A : w.Action D)

theorem src_arr (wf : w.Has f) : (A.arr f).src = A.ob f.src := (A.laws.arr_on wf).src

theorem tgt_arr (wf : w.Has f) : (A.arr f).tgt = A.ob f.tgt := (A.laws.arr_on wf).tgt

theorem arr_par (p : f.Par g) (wf : w.Has f) (wg : w.Has g) :
    (A.arr f).Par (A.arr g) := by
  constructor
  · rw [A.src_arr wf, A.src_arr wg, p.src]
  · rw [A.tgt_arr wf, A.tgt_arr wg, p.tgt]

theorem cut_mono (h : U ≤ V) (hv : V ≤ X.full) : A.cut X U ≤ A.cut X V :=
  inf_eq_left.mp (by rw [← A.laws.cut_inf (h.trans hv) hv, inf_eq_left.mpr h])

theorem cut_le (hu : U ≤ X.full) : A.cut X U ≤ (A.ob X).full :=
  (A.cut_mono hu le_rfl).trans (A.laws.cut_full _).le

theorem cut_le_src (wf : w.Has f) (hu : U ≤ f.src.full) :
    A.cut f.src U ≤ (A.arr f).src.full := by
  rw [A.src_arr wf]; exact A.cut_le hu

theorem cut_ker (wf : w.Has f) : A.cut f.src f.ker = (A.arr f).ker := by
  rw [Arr.ker, A.laws.cut_comap wf bot_le, A.laws.cut_bot]; rfl

/-- Preservation of the coverage condition. -/
theorem surj (wf : w.Has f) (hu : U ≤ f.src.full) (hs : f.map U = f.tgt.full) :
    (A.arr f).map (A.cut f.src U) = (A.arr f).tgt.full := by
  rw [← A.laws.cut_map wf hu, hs, A.laws.cut_full, A.tgt_arr wf]

/-- Tests still have a unique solution after transport. -/
theorem exists_cover (wa : w.Has a) (wb : w.Has b) (h : Cover f U a b) :
    ∃ g, Cover g (A.cut a.src U) (A.arr a) (A.arr b) := by
  apply Cover.exists_of_ker _ (A.cut_le_src wa h.full)
    (A.surj wa h.full (by rw [h.surj, h.src]))
  · rw [← A.cut_ker wa, ← A.laws.cut_inf h.full a.ker_le_full, ← A.cut_ker wb, h.mid]
    exact A.cut_mono h.ker b.ker_le_full
  · rw [A.src_arr wa, A.src_arr wb, h.mid]

theorem cut_sup (hu : U ≤ X.full) (hv : V ≤ X.full) :
    A.cut X (U ⊔ V) = A.cut X U ⊔ A.cut X V := by
  have huv := sup_le hu hv
  refine le_antisymm ?_ (sup_le (A.cut_mono le_sup_left huv) (A.cut_mono le_sup_right huv))
  let p := X.fst X
  let q := X.snd X
  have wp : w.Has p := w.fst ..
  have wq : w.Has q := w.snd ..
  have par : p.Par q := ⟨rfl,rfl⟩
  have le : U ⊔ V ≤ (p + q).map (p.comap U ⊓ q.comap V) := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Cut.mem_sup.mp hz
    rw [mem_map]
    refine ⟨X.zip X x y, ?_⟩
    simpa [Cut.mem_inf, mem_comap, p, q, id_apply (hu hx), id_apply (hv hy)] using And.intro hx hy
  refine (A.cut_mono le (map_le_full ..)).trans ?_
  rw [A.laws.cut_map (w.add par wp wq) (inf_le_left.trans (p.comap_le_full _)),
    A.laws.arr_add par wp wq, src_add, A.laws.cut_inf (p.comap_le_full _) (q.comap_le_full _),
    A.laws.cut_comap wp hu, par.src, A.laws.cut_comap wq hv]
  rintro _ ⟨z,hz,rfl⟩
  rw [add_apply (A.arr_par par wp wq)]
  exact Cut.add_mem_sup hz.1.2 hz.2.2

end Action
end Wires

end OAI.NumberTheory.BSD.RADCOM.Builder
