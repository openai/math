module
public import OAI.NumberTheory.BSD.C14.Dual.Basic
public import OAI.NumberTheory.BSD.Cat.ScaleDefs
public import OAI.NumberTheory.BSD.Cat.LinkCut

/-!
# Transport dual cuts along an additive functor
-/

@[expose] public noncomputable section
open OAI.NumberTheory.HeckeWeil.AR OrderDual
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link
open Obj

variable {C D : Stage} {F : AddFun C D} {X Y : C.Obj} {x y : D.Obj}
  (l : F.Link X x) {m : F.Link Y y}

def relDCut (U : X.DCut) (u : x.DCut) : Prop :=
  l.dcut U = u

theorem rel_dcut (U : X.DCut) : l.relDCut U (l.dcut U) := rfl

@[xfer] theorem rel_dtop : l.relDCut ⊤ ⊤ := l.rel_bot

@[xfer] theorem rel_dbot : l.relDCut ⊥ ⊥ := l.rel_top

variable {l} {U U' : X.DCut} {u u' : x.DCut} {V : Y.DCut} {v : y.DCut}

@[xfer] theorem relDCut.of_dual (h : l.relDCut U u) :
    l.relCut (ofDual U) (ofDual u) := h

@[xfer] theorem relCut.to_dual {U : X.Cut} {u : x.Cut} (h : l.relCut U u) :
    l.relDCut (toDual U) (toDual u) := h

namespace relDCut

theorem eq (h : l.relDCut U u) : l.dcut U = u := h

theorem unique (h : l.relDCut U u) (h' : l.relDCut U u') : u = u' :=
  h.eq.symm.trans h'.eq

theorem congr_eq (h : l.relDCut U u) (h' : l.relDCut U' u') (e : U = U') : u = u' :=
  h.unique (e.symm ▸ h')

theorem le (h : l.relDCut U u) (h' : l.relDCut U' u') (e : U ≤ U') : u ≤ u' :=
  h'.of_dual.le h.of_dual e

theorem le_iff [F.Faithful] (h : l.relDCut U u) (h' : l.relDCut U' u') :
    u ≤ u' ↔ U ≤ U' :=
  h'.of_dual.le_iff h.of_dual

theorem eq_iff [F.Faithful] (h : l.relDCut U u) (h' : l.relDCut U' u') :
    u = u' ↔ U = U' :=
  h.of_dual.eq_iff h'.of_dual

@[xfer] theorem inf [F.RExact] (h : l.relDCut U u) (h' : l.relDCut U' u') :
    l.relDCut (U ⊓ U') (u ⊓ u') :=
  h.of_dual.sup h'.of_dual

@[xfer] theorem sup [F.LExact] (h : l.relDCut U u) (h' : l.relDCut U' u') :
    l.relDCut (U ⊔ U') (u ⊔ u') :=
  h.of_dual.inf h'.of_dual

variable {ι : Type*} {p : ι → X.DCut} {q : ι → x.DCut}

@[xfer] theorem finset_sup [F.LExact] {s : Finset ι}
    (h : ∀ i ∈ s, l.relDCut (p i) (q i)) :
    l.relDCut (s.sup p) (s.sup q) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty, Finset.sup_empty]; exact l.rel_dbot
  | insert _ _ _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact (h _ (Finset.mem_insert_self ..)).sup (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

@[xfer] theorem finset_inf [F.RExact] {s : Finset ι}
    (h : ∀ i ∈ s, l.relDCut (p i) (q i)) :
    l.relDCut (s.inf p) (s.inf q) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.inf_empty, Finset.inf_empty]; exact l.rel_dtop
  | insert _ _ _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert]
    exact (h _ (Finset.mem_insert_self ..)).inf (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

@[xfer] theorem iSup_fin [C.Full] [D.Full] [F.LExact] [Finite ι]
    (h : ∀ i, l.relDCut (p i) (q i)) :
    l.relDCut (⨆ i, p i) (⨆ i, q i) := by
  cases nonempty_fintype ι
  simpa [Finset.sup_eq_iSup] using finset_sup (s := Finset.univ) fun i _ => h i

@[xfer] theorem iInf_fin [C.Full] [D.Full] [F.RExact] [Finite ι]
    (h : ∀ i, l.relDCut (p i) (q i)) :
    l.relDCut (⨅ i, p i) (⨅ i, q i) := by
  cases nonempty_fintype ι
  simpa [Finset.inf_eq_iInf] using finset_inf (s := Finset.univ) fun i _ => h i

theorem root_eq {u : (F.obj X).DCut}
    (h : (F.root X).relDCut U u) : F.dcut U = u :=
  h.of_dual.root_eq

variable [F.RExact] {c : ℝ}

theorem len_of_scales (h : l.relDCut U u) (hf : F.Scales c) :
    len u = c * len U := by
  rw [DCut.len_def, DCut.len_def, ← h.of_dual.eq, l.len_cut_of_scales hf, l.vol_of_scales hf, mul_sub]

theorem gap_of_scales (h : l.relDCut U u) (h' : l.relDCut U' u') (hf : F.Scales c) :
    gap u u' = c * gap U U' := by
  rw [gap, gap, h.len_of_scales hf, (h.inf h').len_of_scales hf, mul_sub]

variable [F.Vol]

theorem len (h : l.relDCut U u) : len u = len U := by
  simpa using h.len_of_scales F.scales_one

theorem gap (h : l.relDCut U u) (h' : l.relDCut U' u') : gap u u' = gap U U' := by
  simpa using h.gap_of_scales h' F.scales_one

end relDCut

namespace relHom

variable {f : X ⟶ₒ Y} {f' : x ⟶ₒ y}

@[xfer] theorem dmap [F.LExact] (hf : l.relHom m f f') (hv : m.relDCut V v) :
    l.relDCut (f.dmap V) (f'.dmap v) := hf.comap hv.of_dual

@[xfer] theorem dcomap [F.RExact] (hf : l.relHom m f f') (hu : l.relDCut U u) :
    m.relDCut (f.dcomap U) (f'.dcomap u) := hf.map hu.of_dual

@[xfer] theorem dker [F.RExact] (hf : l.relHom m f f') : m.relDCut f.dker f'.dker :=
  hf.range

@[xfer] theorem drange [F.LExact] (hf : l.relHom m f f') : l.relDCut f.drange f'.drange :=
  hf.ker

theorem dmap_le (hf : l.relHom m f f')
    (hv : m.relDCut V v) (hu : l.relDCut U u) (h : f.dmap V ≤ U) : f'.dmap v ≤ u :=
  (f'.gc ..).mp (hf.map_le hu.of_dual hv.of_dual ((f.gc ..).mpr h))

end relHom

theorem _root_.OAI.NumberTheory.ShaFiniteness.Stage.AddFun.root_rel_dcut (F : AddFun C D) (U : X.DCut) :
    (F.root X).relDCut U (F.dcut U) :=
  F.root_rel_cut (ofDual U)

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link
