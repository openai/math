module
public import OAI.NumberTheory.BSD.RADCOM.C06.Euler.System
public import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Transform
public import OAI.NumberTheory.BSD.RADCOM.C06.QGram.Tools
import OAI.NumberTheory.BSD.RADCOM.Pencil.ProdMap
import OAI.NumberTheory.BSD.RADCOM.Pencil.JointPull
import OAI.NumberTheory.BSD.RADCOM.Pencil.Pull
import OAI.NumberTheory.BSD.RADCOM.Pencil.Ren.Basic
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.RenWidth

/-!
# Gram transformations

With tuned tests and `[GramTheory]`, Gram transforms by

* real pullbacks
* slice, renaming

We also give Euler system transformations and convenience wrappers on
`Tuned`: Gram positivity, real contraction.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Eul

/-! ## Transfer of quaternionic Gram along a real matrix -/

namespace Eul.Tensorial
open QMat
variable {s t : Finset ℕ} {P J R : PSys} {Q : QMat ℕ ℕ} {W b : HMat ℕ}

lemma gram_transfer [GramTheory]
    (h : Tensorial J s P) (k : Tensorial J t R) (ht : Test J)
    (hq : Q.Tint) (hre : Q.EntriesIn qReal) (hr : Q.Rows s) (hc : Q.Cols t)
    (hl : ∀ e : Edge, Disjoint (s ∪ t) e.supp → ∀ V : HMat ℕ, V.On (s ∪ e.supp) →
      P {e} V = R {e} (V.pull (Q + diagId e.supp) + b))
    (hw : W.On s) (hwb : (W.pull Q + b).On t) :
    gram s P W = (gram t R (W.pull Q + b)).push Q := by
  apply HMat.ext_on (gram_on ..) (HMat.on_push _ hr)
  intro i hi j hj
  apply edge_probe (s ∪ t) (color i) (color j)
  intro e he ha hb
  obtain ⟨es,et⟩ := Finset.disjoint_union_left.mp he
  have e₁ {l} (hl : l ∈ s) : unitRow l * (Q + diagId e.supp) = unitRow l * Q := by
    rw [QMat.mul_add,
      mul_eq_zero_of_disjoint_support (cols_unitRow hl) (rows_diagId _) es, add_zero]
  have e₂ {l} (hl : l ∈ e.supp) : unitRow l * (Q + diagId e.supp) = unitRow l := by
    rw [QMat.mul_add,
      mul_eq_zero_of_disjoint_support (cols_unitRow hl) hr es.symm, zero_add,
      (cols_unitRow hl).mul_diagId]
  have e₃ : W.pull (Q + diagId e.supp) = W.pull Q := by
    rw [← hw.pull_diagId, ← HMat.pull_mul, ← HMat.pull_mul, QMat.mul_add,
      mul_eq_zero_of_disjoint_support (cols_diagId _) (rows_diagId _) es, add_zero]
  have e₄ : (br i e.a * br j e.b).On (s ∪ e.supp) :=
    (br_on (Finset.mem_union_left _ hi) (Finset.mem_union_right _ e.a_mem)).mul
    (br_on (Finset.mem_union_left _ hj) (Finset.mem_union_right _ e.b_mem))
  rw [← h.gram_entry ht hw hi hj es ha hb,
    Poly.op_eq_pull_on _ _ (hl e he) e₄ (hw.mono Finset.subset_union_left),
    e₃, map_mul, br, br, DiffOp.via_bra, DiffOp.via_bra,
    e₁ hi, e₁ hj, e₂ e.a_mem, e₂ e.b_mem, ← HMat.rowPair_unitRow, HMat.push_rowPair]
  exact k.gram_single ht hwb et
    ((RealRay.unit' hi ha).mul hq hre hc)
    ((RealRay.unit' hj hb).mul hq hre hc)

end Eul.Tensorial

namespace Tests.Tuned

variable {T : Tower} {C : Sheet} [T.Laws] [Pen.Laws]
  [C.Tensor] [C.Reg] [C.Linear KB] [C.Compatible KB]
variable {Y : Tests T C} {P : C.Ob → Prop} {ν : C.Ob → ℝ} {J : PSys}
  {F G : Pen T C} {W U : HMat ℕ} {S : Finset Edge}
variable (h : Y.Tuned J P ν) (hf : F.Sound P)
include h hf

lemma ext_joint (hs : Fresh F.supp S) (j : G.Joint F (Y S)) (hg : G.Sound P) :
    F.extSys Y ν S = G.ep ν := by
  have p := h.prod_sound hf hs
  have pj := h.prod_joint hf.fine hs
  obtain ⟨_, hi, -⟩ := pj.compare j p.lex hg.lex hf.board (h.fine hs.batch).board
  exact p.iso_ep h.additiveOn hg (pj.supp.trans j.supp.symm) hi

section
variable [GramTheory]
open scoped RealInnerProductSpace

lemma gram_deriv (hw : W.On F.supp) (hu : U.On F.supp) (hc : U.Tint) (hr : U.EntriesIn qReal) :
    (d U • F.ep ν) W = ⟪U, F.gram Y ν W⟫ := by
  rw [← h.ext_empty hf]
  exact (h.tensorial hf).gram_deriv h.test hw hu hc hr

lemma gram_nonneg (hn : ∀ X, P X → 0 ≤ ν X) (hw : W ∈ F.dom) : 0 ≤ F.gram Y ν W :=
  (h.tensorial hf).gram_nonneg h.test (h.positive hf hn hw)

lemma gram_mono (hn : ∀ X, P X → 0 ≤ ν X) (hw : W ∈ F.dom) (hu : U.On F.supp) (hle : W ≤ U) :
    F.gram Y ν W ≤ F.gram Y ν U :=
  (h.tensorial hf).gram_mono h.test (h.positive hf hn hw) hu hle

end

open QMat
variable {s : Finset ℕ} {b : HMat ℕ} {Q : QMat ℕ ℕ}

lemma ext_pull (hq : Q.Allowed) (hr : Q.Rows s) (hc : Q.Cols F.supp)
    (hne : (F.pull s Q b).dom.Nonempty)
    (hs : Fresh (s ∪ F.supp) S) (hw : W.On (s ∪ footprint S)) :
    (F.pull s Q b).extSys Y ν S W =
      F.extSys Y ν S (W.pull (Q + diagId (footprint S)) + b) := by
  have sf := hs.mono Finset.subset_union_right
  have ss := hs.mono Finset.subset_union_left
  have j := h.prod_joint hf.fine sf
  have y := h.fine hs.batch
  have k := j.vary_pull (h.disjoint ss) y.toWidths hq hr b
  have fits : Pen.FitsPull (s ∪ (Y S).supp) (F.prod (Y S)).supp (Q + diagId (Y S).supp) := by
    rw [j.supp]
    exact .of_cols (hq.add (.diagId _)) ((hc.mono Finset.subset_union_left).add
      ((cols_diagId _).mono Finset.subset_union_right))
  have p := h.prod_sound hf sf
  have n := k.nonempty hne y.nonempty
  rw [h.ext_joint (hf.pull (.of_cols hq hc) hne) ss k (p.pull fits n),
    ← h.supp hs.batch]
  exact p.ep_pull h.additiveOn fits n (by rwa [h.supp hs.batch])

lemma gram_pull [GramTheory] (hq : Q.Allowed) (hre : Q.EntriesIn qReal)
    (hr : Q.Rows s) (hc : Q.Cols F.supp)
    (hne : (F.pull s Q b).dom.Nonempty) (hw : W.On s) :
    (F.pull s Q b).gram Y ν W = (F.gram Y ν (W.pull Q + b)).push Q := by
  have g := hf.pull (.of_cols hq hc) hne
  have hb : b.On F.supp := by
    obtain ⟨V,hv⟩ := hne
    simpa using (hf.width hv.2).on.sub (V.on_pull hc)
  refine (h.tensorial g).gram_transfer (h.tensorial hf) h.test
    hq.tint hre hr hc ?_ hw ((W.on_pull hc).add hb)
  intro e he V hv
  rw [← footprint_singleton]
  exact h.ext_pull hf hq hr hc hne (Fresh.singleton.mpr he) (by simpa)

lemma ext_slice (hs : s ⊆ F.supp) (hne : (F.slice s b).dom.Nonempty)
    (ha : Fresh F.supp S) (hw : W.On (s ∪ footprint S)) :
    (F.slice s b).extSys Y ν S W = F.extSys Y ν S (W+b) := by
  have j := h.prod_joint hf.fine ha
  have y := h.fine ha.batch
  have k := j.vary_slice (j.disjoint.mono_left hs) y.toWidths b
  have n := k.nonempty hne y.nonempty
  have ss : s ∪ (Y S).supp ⊆ (F.prod (Y S)).supp := Finset.union_subset_union_left hs
  have p := h.prod_sound hf ha
  rw [h.ext_joint (hf.slice hs hne) (ha.mono hs) k (p.slice ss n)]
  exact p.ep_slice h.additiveOn ss n (by rwa [h.supp ha.batch])

lemma gram_slice [GramTheory] (hs : s ⊆ F.supp) (hne : (F.slice s b).dom.Nonempty)
    (hw : W.On s) :
    (F.slice s b).gram Y ν W = (F.gram Y ν (W + b)).onSet s := by
  have n : (F.pull s (diagId s) b).dom.Nonempty := by rwa [F.pull_diagId_dom (by rfl)]
  have hc := (cols_diagId _).mono hs
  rw [← h.gram_iso (hf.pull (.of_cols (.diagId _) hc) n) (hf.slice hs hne) rfl
      ((F.eqOn_pull_diagId (by rfl) b).isoOn.iso (fun _ h => h.1.1)),
    h.gram_pull hf (.diagId _) (entriesIn_diagId _ _) (rows_diagId _) hc n hw,
    hw.pull_diagId, HMat.onSet_coe]
  simp [HMat.push, HMat.pull]

lemma gram_shift [GramTheory] (hb : b.Width F.supp) (hw : W.On F.supp) :
    (F.shift b).gram Y ν W = F.gram Y ν (W + b) :=
  (h.gram_slice hf (by rfl) (hf.shift hb).nonempty hw).trans
    (F.gram_on Y ν _).onSet_eq

lemma gram_over {D} (hs : D ⊆ F.dom) (hd : Pen.Domain F.supp D) (hne : D.Nonempty)
    (W) : (F.over D).gram Y ν W = F.gram Y ν W :=
  h.gram_iso (hf.over hs hd hne) hf rfl (show (F.over D).Iso F F.id from
    Pen.EqOn.isoOn ⟨fun _ => rfl, fun _ _ _ => rfl⟩) _

lemma gram_renAdd [GramTheory] {f : ℕ → ℕ}
    (hc : ∀ i ∈ s, color (f i) = color i) (hm : Set.MapsTo f s F.supp)
    (hne : (F.renAdd s f b).dom.Nonempty) (hw : W.On s) :
    (F.renAdd s f b).gram Y ν W = (F.gram Y ν (W.ren f + b)).push (selectOn s f) := by
  rw [hw.ren_eq]
  have n : (F.pull s (selectOn s f) b).dom.Nonempty := by rwa [← F.renAdd_dom_eq_pull]
  rw [h.gram_iso (hf.renAdd hc hm hne)
    (hf.pull (.of_cols (.selectOn hc) (cols_selectOn hm)) n) rfl
    ((F.eqOn_renAdd_pull hc b).isoOn.iso Set.inter_subset_left)]
  refine h.gram_pull hf (.selectOn hc) ?_ (rows_selectOn _ _) (cols_selectOn hm) n hw
  intro i j
  rw [selectOn_apply]
  split <;> simp

lemma gram_ren [GramTheory] {f : ℕ → ℕ}
    (hc : ∀ i ∈ s, color (f i) = color i) (hm : Set.MapsTo f s F.supp)
    (hne : (F.ren s f).dom.Nonempty) (hw : W.On s) :
    (F.ren s f).gram Y ν W = (F.gram Y ν (W.ren f)).push (selectOn s f) := by
  simpa using h.gram_renAdd hf hc hm (b := 0) (by simpa) hw

lemma gram_ren_entry [GramTheory] {f : ℕ → ℕ}
    (hc : ∀ i ∈ s, color (f i) = color i) (hm : Set.MapsTo f s F.supp)
    (hne : (F.ren s f).dom.Nonempty) (hw : W.On s) {i j} (hi : i ∈ s) (hj : j ∈ s) :
    (F.ren s f).gram Y ν W i j = F.gram Y ν (W.ren f) (f i) (f j) := by
  rw [h.gram_ren hf hc hm hne hw, ← HMat.rowPair_unitRow, HMat.push_rowPair,
    unitRow_mul_selectOn hi, unitRow_mul_selectOn hj, HMat.rowPair_unitRow]

end Tests.Tuned
end OAI.NumberTheory.BSD.RADCOM
