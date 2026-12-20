module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.ProductDefs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Product
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Extend

/-!
# Comparing cuts in a product

For `H.Product F G`, the split domain is both cofinal (if the domain
is inhabited) and coinitial. We can test inclusions stable ≤ lex
and flat ≤ stable there. In particular we can test component monicity
of an outgoing natural transformation (H separated), and component
epicity of an incoming transformation (H exact).

Also: lifting a `LexBoxCut` result for products to arbitrary joints,
via `Joint.overHull` and `Joint.lexBoxCut`.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Pen
open Sheet

variable {T : Tower} {C : Sheet} {F G H K : Pen T C}
variable {X Y : HMat ℕ → C.Cut} {R : HMat ℕ → HMat ℕ → C.Cut}
variable [C.Tensor]

namespace Product

lemma exists_split_le (p : H.Product F G) {w} (hw : w ∈ H.dom) :
    ∃ u ∈ F.dom, ∃ v ∈ G.dom, u+v ≤ w := by
  rw [p.dom] at hw
  obtain ⟨_,_,⟨u,hu,v,hv,rfl⟩,h⟩ := hw
  exact ⟨_,hu,_,hv,h⟩

variable (p : H.Product F G) (df : Domain F.supp F.dom) (dg : Domain G.supp G.dom)
include p df dg

lemma cofinal_split (hn : H.dom.Nonempty) :
    Cofinal H.supp (boxDom F.dom G.dom) :=
  p.cofinal (df.cofinal (p.nonempty_iff.mp hn).1) (dg.cofinal (p.nonempty_iff.mp hn).2)

variable [T.Laws] [Steps]

lemma le_of_split (hx : H.Stable X) (hy : H.LexCut Y)
    (h : ∀ ⦃u v⦄, u ∈ F.dom → v ∈ G.dom → X (u+v) ≤ Y (u+v)) :
    ∀ w ∈ H.dom, X w ≤ Y w :=
  fun w hw => hx.le_cofinal hy (p.domain df dg) p.subset (p.cofinal_split df dg ⟨_,hw⟩)
    (by rintro _ ⟨_,hu,_,hv,rfl⟩; exact h hu hv) w hw

lemma le_of_split' (hx : H.FlatCut X) (hy : H.Stable Y)
    (h : ∀ ⦃u v⦄, u ∈ F.dom → v ∈ G.dom → X (u+v) ≤ Y (u+v)) :
    ∀ w ∈ H.dom, X w ≤ Y w := by
  intro w hw
  obtain ⟨_,hu,_,hv,hle⟩ := p.exists_split_le hw
  exact hx.le_up hy (p.domain df dg) (p.mem hu hv) hw hle (h hu hv)

lemma cut_eq_of_split (hx : H.LexCut X) (hy : H.LexCut Y)
    (h : ∀ ⦃u v⦄, u ∈ F.dom → v ∈ G.dom → X (u+v) = Y (u+v)) :
    Set.EqOn X Y H.dom :=
  fun _ hw => (p.le_of_split df dg hx.toStable hy (fun _ _ hu hv => (h hu hv).le) _ hw).antisymm
    (p.le_of_split df dg hy.toStable hx (fun _ _ hu hv => (h hu hv).ge) _ hw)

/-- A stable cut agreeing with a flat cut on split widths agrees everywhere. -/
lemma cut_eq_of_split' (hx : H.Stable X) (hy : H.FlatCut Y)
    (h : ∀ ⦃u v⦄, u ∈ F.dom → v ∈ G.dom → X (u+v) = Y (u+v)) :
    Set.EqOn X Y H.dom :=
  fun _ hw => (p.le_of_split df dg hx hy.toLexCut (fun _ _ hu hv => (h hu hv).le) _ hw).antisymm
    (p.le_of_split' df dg hy hx (fun _ _ hu hv => (h hu hv).ge) _ hw)

variable {a : HMat ℕ → C.Arr}

lemma mono_of_split (hh : H.Separated) (ha : H.HomOn K a H.dom)
    (h : ∀ ⦃u v⦄, u ∈ F.dom → v ∈ G.dom → (a (u+v)).Mono) :
    ∀ w ∈ H.dom, (a w).Mono :=
  fun _ hw => bot_unique (p.le_of_split df dg ha.stable_ker hh.lexCut_bot
    (fun _ _ hu hv => (h hu hv).ker.le) _ hw)

lemma epi_of_split (hh : H.Ex) (ha : K.HomOn H a H.dom)
    (h : ∀ ⦃u v⦄, u ∈ F.dom → v ∈ G.dom → (a (u+v)).Epi) :
    ∀ w ∈ H.dom, (a w).Epi := by
  intro w hw
  unfold Arr.Epi
  apply (Arr.im_le_full _).antisymm
  rw [ha.tgt hw]
  refine p.le_of_split' df dg hh.flatCut_full ha.stable_im ?_ _ hw
  intro _ _ hu hv
  rw [full, ← ha.tgt (p.mem hu hv)]
  exact (h hu hv).im.ge

lemma boxCut_eq (hh : H.Act) (h : H.LexBoxCut F.dom G.dom X R) :
    Set.EqOn (H.boxCut F.dom G.dom R) X H.dom := by
  intro w hw
  refine h.closeCut_eq (p.domain df dg) hh p.subset (p.cofinal_split df dg ⟨_,hw⟩) ?_ hw
  rintro _ ⟨u,hu,v,hv,rfl⟩
  rw [h.split hu hv]
  exact uncurryBox_add df.toWidths dg.toWidths p.disjoint _ hu hv

lemma lex_boxCut (hh : H.Act) (h : H.LexBoxCut F.dom G.dom X R) :
    H.LexBoxCut F.dom G.dom (H.boxCut F.dom G.dom R) R :=
  ⟨h.congr (p.boxCut_eq df dg hh h).symm,
    fun hu hv => (p.boxCut_eq df dg hh h (p.mem hu hv)).trans (h.split hu hv)⟩

lemma flat_boxCut (hh : H.Act) (h : H.FlatBoxCut F.dom G.dom X R) :
    H.FlatBoxCut F.dom G.dom (H.boxCut F.dom G.dom R) R :=
  ⟨h.congr (p.boxCut_eq df dg hh h.lex).symm, (p.lex_boxCut df dg hh h.lex).split⟩

end Product

namespace Joint

variable (j : H.Joint F G) (df : Domain F.supp F.dom) (dg : Domain G.supp G.dom)
include j df dg

lemma overHull : (H.over (F.prod G).dom).Product F G where
  supp := j.supp
  disjoint := j.disjoint
  obj := j.obj
  map := j.map
  mem hu hv :=
    (df.toWidths.boxDom dg.toWidths).subset_hull (mem_boxDom hu hv)
  dom := rfl

lemma overHull_lex (hh : H.Lex) : (H.over (F.prod G).dom).Lex :=
  hh.over (j.prod_dom_subset hh.toDomain) ((j.overHull df dg).domain df dg)

lemma overHull_ex (hh : H.Ex) : (H.over (F.prod G).dom).Ex :=
  hh.over (j.prod_dom_subset hh.toDomain) ((j.overHull df dg).domain df dg)

variable [T.Laws] [Laws] [C.Reg]

lemma lexBoxCut (hh : H.Lex)
    (h : (H.over (F.prod G).dom).LexBoxCut F.dom G.dom X R) :
    H.LexBoxCut F.dom G.dom (H.boxCut F.dom G.dom R) R := by
  refine ⟨?_, ((j.overHull df dg).lex_boxCut df dg (j.overHull_lex df dg hh).toAct h).split⟩
  have hg : Grid H.supp (boxDom F.dom G.dom) :=
    j.supp.symm ▸ df.grid.boxDom dg.grid j.disjoint
  refine RawLexCut.closeCut (LexCut.rawLexCut ?_ hg) hh j.subset hg
  refine (h.over (j.overHull df dg).subset).congr ?_
  rintro _ ⟨u,hu,v,hv,rfl⟩
  rw [h.split hu hv]
  exact (uncurryBox_add df.toWidths dg.toWidths j.disjoint _ hu hv).symm

end Joint

end OAI.NumberTheory.BSD.RADCOM.Pen
