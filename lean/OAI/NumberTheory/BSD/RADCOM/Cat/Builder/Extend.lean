module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.WireAction
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.PP

/-!
# Extending a wire action to a PP map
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

/-- The extended arrow: solving the transported graph cover. -/
def extArr (f : C.Arr) : D.Arr :=
  (A.exists_cover (w.fst ..) (w.snd ..) (Cover.graph f)).choose

theorem graph (f : C.Arr) : Cover (A.extArr f) (A.cut (f.src ⊞ f.tgt) f.graph)
    (A.arr (f.src.fst f.tgt)) (A.arr (f.src.snd f.tgt)) :=
  (A.exists_cover (w.fst ..) (w.snd ..) (Cover.graph f)).choose_spec

@[simp] theorem src_extArr (f : C.Arr) : (A.extArr f).src = A.ob f.src :=
  (A.graph f).src.symm.trans (A.tgt_arr (w.fst ..))

@[simp] theorem tgt_extArr (f : C.Arr) : (A.extArr f).tgt = A.ob f.tgt :=
  (A.graph f).tgt.symm.trans (A.tgt_arr (w.snd ..))

theorem test (wa : w.Has a) (wb : w.Has b) (h : Test f U a b) :
    Test (A.extArr f) (A.cut a.src U) (A.arr a) (A.arr b) := by
  refine ⟨?_, ?_, ?_, A.cut_le_src wa h.full, ?_⟩
  · rw [A.src_arr wa, A.src_arr wb, h.mid]
  · rw [A.tgt_arr wa, h.src, src_extArr]
  · rw [A.tgt_arr wb, h.tgt, tgt_extArr]
  have wp := w.pair h.mid wa wb
  have tgt : (a.pair b).tgt = f.src ⊞ f.tgt := by rw [tgt_pair, h.src, h.tgt]
  have map : (A.arr (a.pair b)).map (A.cut (a.pair b).src U) ≤
      A.cut (f.src ⊞ f.tgt) f.graph := by
    rw [← A.laws.cut_map wp h.full, tgt]
    exact A.cut_mono h.graph f.graph_le_full
  intro x hx
  have e := (A.graph f).eq _ (map ⟨x,hx,rfl⟩)
  rw [← comp_apply (A.arr _) _ x, ← comp_apply (A.arr _) _ x,
    ← A.laws.arr_comp _ (w.fst ..) wp, ← A.laws.arr_comp _ (w.snd ..) wp,
    fst_comp_pair h.src h.tgt, snd_comp_pair h.src h.tgt h.mid] at e
  · exact e
  all_goals exact tgt

theorem cover (wa : w.Has a) (wb : w.Has b) (h : Cover f U a b) :
    Cover (A.extArr f) (A.cut a.src U) (A.arr a) (A.arr b) := by
  have t := A.test wa wb h.toTest
  refine ⟨t, ?_⟩
  rw [← t.src]
  exact A.surj wa h.full (by rw [h.surj, h.src])

theorem agrees (wf : w.Has f) : A.extArr f = A.arr f := by
  have h : Cover (A.extArr f) (A.cut f.src f.src.full)
      (A.arr f.src.id) (A.arr f) :=
    A.cover (w.id _) wf (Cover.self f)
  rw [A.laws.cut_full, A.laws.arr_id, ← A.src_arr wf] at h
  exact h.unique (Cover.self _).toTest

theorem extArr_par (p : f.Par g) : (A.extArr f).Par (A.extArr g) := by
  simp [p.src, p.tgt]

theorem extArr_add (p : f.Par g) :
    A.extArr (f + g) = A.extArr f + A.extArr g := by
  obtain ⟨U,a,b,c,wa,wb,wc,q,h,k,L⟩ := w.add_cover p
  refine (A.cover wa (w.add q wb wc) L).ext (by simp) ?_
  intro x hx
  rw [add_apply (A.extArr_par p),
    (A.cover wa wb h).eq x hx, (A.cover wa wc k).eq x hx,
    A.laws.arr_add q wb wc, add_apply (A.arr_par q wb wc)]

theorem extArr_comp (mid : f.tgt = g.src) :
    A.extArr (g ⊚ f) = A.extArr g ⊚ A.extArr f := by
  obtain ⟨U,a,b,c,wa,wb,wc,h,k,L⟩ := w.comp_cover mid
  refine (A.cover wa wc L).ext (by simp) ?_
  intro x hx
  rw [comp_apply, (A.cover wa wb h).eq x hx]
  exact (A.test wb wc k).eq x (h.mid ▸ hx)

def extend : C.Map D where
  Dom _ := True
  dom_zero := trivial
  dom_plus _ _ := trivial
  dom_iso _ _ := trivial
  ob := A.ob
  arr := A.extArr
  src_arr := A.src_extArr
  tgt_arr := A.tgt_extArr
  arr_id' X _ := (A.agrees (w.id X)).trans (A.laws.arr_id X)
  arr_add' _ _ p _ _ := A.extArr_add p
  arr_comp' _ _ mid _ _ _ := A.extArr_comp mid

instance : A.extend.Total := ⟨fun _ => trivial⟩

theorem cut_map_all (hu : U ≤ f.src.full) :
    A.cut f.tgt (f.map U) = (A.extArr f).map (A.cut f.src U) := by
  obtain ⟨V,a,b,wa,wb,h⟩ := w.exists_cover f
  have le : A.cut f.src U ≤ (A.extArr f).src.full := by
    rw [src_extArr]; exact A.cut_le hu
  rw [h.map hu, (A.cover wa wb h).map le, ← h.tgt,
    A.laws.cut_map wb (inf_le_left.trans (h.mid ▸ h.full)), ← h.mid,
    A.laws.cut_inf h.full (a.comap_le_full _),
    A.laws.cut_comap wa (h.src.symm ▸ hu), h.src]

theorem cut_comap_all (hu : U ≤ f.tgt.full) :
    A.cut f.src (f.comap U) = (A.extArr f).comap (A.cut f.tgt U) := by
  obtain ⟨V,a,b,wa,wb,h⟩ := w.exists_cover f
  rw [h.comap, (A.cover wa wb h).comap, ← h.src,
    A.laws.cut_map wa (inf_le_left.trans h.full),
    A.laws.cut_inf h.full (h.mid.symm ▸ b.comap_le_full U), h.mid,
    A.laws.cut_comap wb (h.tgt.symm ▸ hu), h.tgt]

def data : A.extend.PPData where
  cut := A.cut
  bot _ := A.laws.cut_bot _
  full _ := A.laws.cut_full _
  sup _ := A.cut_sup
  inf _ := A.laws.cut_inf
  map _ _ := A.cut_map_all
  comap _ _ := A.cut_comap_all

instance : A.extend.PP := A.data.pp

theorem extends_extend : A.Extends A.extend where
  ob _ := rfl
  arr := A.agrees
  cut hu := A.data.cut_eq trivial hu

end Action
end Wires

end OAI.NumberTheory.BSD.RADCOM.Builder
