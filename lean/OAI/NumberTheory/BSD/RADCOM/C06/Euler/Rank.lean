module
public import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Scale
import OAI.NumberTheory.BSD.RADCOM.Pencil.Assoc
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product

/-!
# Rank Gram

With good tests in a product length category. As in `Gram`,
formulas computed via fresh tests need `[GramTheory]`.

* Convenience wrappers: `Good.gram_ses`, `gram_iso`, `gram_nonneg`,
  `gram_mono`, `gram_tensL`, `gram_pull`, ...
* `Good.blocks` splitting formula on arbitrary joint
* `gram_left` and `gram_right` restriction formulas, for all widths
* `casimir_entry` inner product read as four-bracket derivative
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Eul
open scoped RealInnerProductSpace

namespace Eul.Blocks
variable {s t : Finset ℕ} {P L R J : PSys} (b : Blocks s t P L R)
include b

lemma symm : Blocks t s P R L := by
  intro S T hs ht hd W U hw hu
  rw [Finset.union_comm t] at hs ht
  rw [Finset.union_comm S, add_comm, b ht hs hd.symm hu hw, mul_comm]

lemma split_left {S} (hs : Fresh (s ∪ t) S) {W U : HMat ℕ}
    (hw : W.On (s ∪ footprint S)) (hu : U.On t) :
    P S (W+U) = L S W * R ∅ U := by
  simpa using b hs (.empty _) (by simp) hw (by simpa using hu)

variable [GramTheory] (h : Tensorial J (s ∪ t) P) (hj : Test J)
  {W U : HMat ℕ} (hw : W.On s) (hu : U.On t)
include h hj hw hu

lemma gram_left (hl : Tensorial J s L) :
    (gram (s ∪ t) P (W+U)).onSet s = R ∅ U • gram s L W := by
  apply HMat.ext_on (HMat.on_onSet_coe ..) ((gram_on ..).smul _)
  intro i hi j hj'
  rw [HMat.onSet_apply, ite_eq_left ⟨hi, hj'⟩, HMat.mat_smul, QMat.smul_apply]
  apply edge_probe (s ∪ t) (color i) (color j)
  intro e he ha hb
  have ho : (br i e.a * br j e.b).On (s ∪ footprint {e}) := by
    rw [footprint_singleton]
    exact (br_on (Finset.mem_union_left _ hi) (Finset.mem_union_right _ e.a_mem)).mul
      (br_on (Finset.mem_union_left _ hj') (Finset.mem_union_right _ e.b_mem))
  rw [← h.gram_entry hj ((hw.mono Finset.subset_union_left).add (hu.mono Finset.subset_union_right))
      (Finset.mem_union_left _ hi) (Finset.mem_union_left _ hj') he ha hb,
    Poly.split_left (fun _ _ => b.split_left (Fresh.singleton.mpr he)) ho
      (hw.mono Finset.subset_union_left) hu,
    hl.gram_entry hj hw hi hj' (he.mono_left Finset.subset_union_left) ha hb,
    mul_smul_comm, Quaternion.re_smul, smul_eq_mul]
  ring

lemma gram_right (hr : Tensorial J t R) :
    (gram (s ∪ t) P (W+U)).onSet t = L ∅ W • gram t R U := by
  rw [Finset.union_comm, add_comm]
  exact b.symm.gram_left (by rwa [Finset.union_comm]) hj hu hw hr

end Eul.Blocks

variable {T : Tower} {C : Sheet} [C.Tensor] [C.Length] [C.Biexact] [C.Rectangle] [C.ProductLength]

lemma Pen.scaler_rank (X : C.Ob) : Scaler (fun _ => True) Ob.rk X X.rk :=
  .of_flat X.flat (fun _ _ => trivial) (fun _ _ => Ob.rk_mul ..)

namespace Tests.Good
variable [T.Laws] [Pen.Laws] [C.Reg] [C.Linear KB] [C.Compatible KB]
variable {F G H : Pen T C} {W U : HMat ℕ} {s : Finset ℕ}
variable {Y : Tests T C} (h : Y.Good)
include h

section
variable (hf : F.Fine)
include hf

lemma gram_iso (hg : G.Fine) (he : F.supp = G.supp) {a} (hi : F.Iso G a) (W) :
    F.gram Y Ob.rk W = G.gram Y Ob.rk W :=
  h.tuned.gram_iso hf.sound_true hg.sound_true he hi W

lemma gram_ses (hg : G.Fine) (hh : H.Fine)
    (ef : F.supp = G.supp) (eh : H.supp = G.supp)
    {a b : HMat ℕ → C.Arr} (ha : F.Hom G a) (hb : G.Hom H b)
    (se : ∀ ⦃w⦄, w ∈ F.dom → w ∈ G.dom → w ∈ H.dom → ShortExact (a w) (b w)) (W) :
    G.gram Y Ob.rk W = F.gram Y Ob.rk W + H.gram Y Ob.rk W :=
  h.tuned.gram_ses hf.sound_true hg.sound_true hh.sound_true ef eh ha hb se W

lemma gram_tensL (X : C.Ob) (W) : (F.tensL X).gram Y Ob.rk W = X.rk • F.gram Y Ob.rk W :=
  h.tuned.gram_tensL hf.sound_true (Pen.scaler_rank X) W

lemma gram_tensR (X : C.Ob) (W) : (F.tensR X).gram Y Ob.rk W = X.rk • F.gram Y Ob.rk W :=
  h.tuned.gram_tensR hf.sound_true (Pen.scaler_rank X) W

lemma ext_empty : F.extSys Y Ob.rk ∅ = F.ep Ob.rk := h.tuned.ext_empty hf.sound_true

lemma rank_tensorial : Tensorial Y.J F.supp (F.extSys Y Ob.rk) :=
  h.tuned.tensorial hf.sound_true

lemma rank_positive (hw : W ∈ F.dom) : PositiveAt F.supp (F.extSys Y Ob.rk) W :=
  h.tuned.positive hf.sound_true (fun _ _ => Ob.rk_nonneg _) hw

lemma gram_over {D} (hs : D ⊆ F.dom) (hd : Pen.Domain F.supp D) (hne : D.Nonempty) (W) :
    (F.over D).gram Y Ob.rk W = F.gram Y Ob.rk W :=
  h.tuned.gram_over hf.sound_true hs hd hne W

variable [GramTheory]

lemma gram_nonneg (hw : W ∈ F.dom) : 0 ≤ F.gram Y Ob.rk W :=
  (h.rank_tensorial hf).gram_nonneg h.test (h.rank_positive hf hw)

lemma gram_mono (hw : W ∈ F.dom) (hu : U.On F.supp) (hle : W ≤ U) :
    F.gram Y Ob.rk W ≤ F.gram Y Ob.rk U :=
  (h.rank_tensorial hf).gram_mono h.test (h.rank_positive hf hw) hu hle

open QMat
variable {b : HMat ℕ} {Q : QMat ℕ ℕ}

lemma gram_deriv (hw : W.On F.supp) (hu : U.On F.supp) (hc : U.Tint) (hr : U.EntriesIn qReal) :
    (d U • F.ep Ob.rk) W = ⟪U, F.gram Y Ob.rk W⟫ :=
  h.tuned.gram_deriv hf.sound_true hw hu hc hr

lemma gram_pull (hq : Q.Allowed) (hre : Q.EntriesIn qReal)
    (hr : Q.Rows s) (hc : Q.Cols F.supp)
    (hne : (F.pull s Q b).dom.Nonempty) (hw : W.On s) :
    (F.pull s Q b).gram Y Ob.rk W = (F.gram Y Ob.rk (W.pull Q + b)).push Q :=
  h.tuned.gram_pull hf.sound_true hq hre hr hc hne hw

lemma gram_slice (hs : s ⊆ F.supp) (hne : (F.slice s b).dom.Nonempty)
    (hw : W.On s) :
    (F.slice s b).gram Y Ob.rk W = (F.gram Y Ob.rk (W + b)).onSet s :=
  h.tuned.gram_slice hf.sound_true hs hne hw

lemma gram_shift (hb : b.Width F.supp) (hw : W.On F.supp) :
    (F.shift b).gram Y Ob.rk W = F.gram Y Ob.rk (W + b) :=
  h.tuned.gram_shift hf.sound_true hb hw

lemma gram_renAdd {f : ℕ → ℕ}
    (hc : ∀ i ∈ s, color (f i) = color i) (hm : Set.MapsTo f s F.supp)
    (hne : (F.renAdd s f b).dom.Nonempty) (hw : W.On s) :
    (F.renAdd s f b).gram Y Ob.rk W = (F.gram Y Ob.rk (W.ren f + b)).push (selectOn s f) :=
  h.tuned.gram_renAdd hf.sound_true hc hm hne hw

lemma gram_ren {f : ℕ → ℕ}
    (hc : ∀ i ∈ s, color (f i) = color i) (hm : Set.MapsTo f s F.supp)
    (hne : (F.ren s f).dom.Nonempty) (hw : W.On s) :
    (F.ren s f).gram Y Ob.rk W = (F.gram Y Ob.rk (W.ren f)).push (selectOn s f) :=
  h.tuned.gram_ren hf.sound_true hc hm hne hw

lemma gram_ren_entry {f : ℕ → ℕ}
    (hc : ∀ i ∈ s, color (f i) = color i) (hm : Set.MapsTo f s F.supp)
    (hne : (F.ren s f).dom.Nonempty) (hw : W.On s) {i j} (hi : i ∈ s) (hj : j ∈ s) :
    (F.ren s f).gram Y Ob.rk W i j = F.gram Y Ob.rk (W.ren f) (f i) (f j) :=
  h.tuned.gram_ren_entry hf.sound_true hc hm hne hw hi hj

end

variable (j : H.Joint F G) (hf : F.Fine) (hg : G.Fine) (hh : H.Fine)
include j hf hg hh

lemma blocks :
    Blocks F.supp G.supp (H.extSys Y Ob.rk) (F.extSys Y Ob.rk) (G.extSys Y Ob.rk) := by
  intro S A hs ha hd W U hw hu
  have hsa : Fresh H.supp (S ∪ A) := by rw [j.supp]; exact hs.union ha hd
  have sf := hs.mono Finset.subset_union_left
  have ag := ha.mono Finset.subset_union_right
  have p := h.tuned.prod_fine hh hsa
  have l := h.tuned.prod_fine hf sf
  have r := h.tuned.prod_fine hg ag
  have d : Disjoint (F.prod (Y S)).supp (G.prod (Y A)).supp := by
    rw [h.tuned.prod_supp sf, h.tuned.prod_supp ag, Finset.disjoint_union_left,
      Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨j.disjoint, ha.disjoint.mono_left Finset.subset_union_left⟩,
      (hs.disjoint.mono_left Finset.subset_union_right).symm, hd⟩
  have ready := Pen.Ready.of_biexact d l.lex r.lex l.linear r.linear
  have jq := ready.product.toJoint
  have q := Pen.Fine.mk (ready.ex l.ex r.ex) ready.linear (jq.nonempty l.nonempty r.nonempty)
  have jp := h.tuned.prod_joint hh hsa
  have jl := h.tuned.prod_joint hf sf
  have jr := h.tuned.prod_joint hg ag
  have jy := (h.product hs.batch ha.batch hd).toJoint
  obtain ⟨_, i, -⟩ := jp.middle j jy jq jl jr p.lex q.lex hf.board hg.board
    (h.fine hs.batch).board (h.fine ha.batch).board
  unfold Pen.extSys
  rw [p.sound_true.iso_ep h.tuned.additiveOn q.sound_true (jp.middle_supp j jy jq jl jr) i]
  exact jq.ep_split_rank l r q W U (by rwa [h.tuned.prod_supp sf])
    (by rwa [h.tuned.prod_supp ag])

variable [GramTheory] (hw : W.On F.supp) (hu : U.On G.supp)
include hw hu

lemma gram_left :
    (H.gram Y Ob.rk (W+U)).onSet F.supp = G.ep Ob.rk U • F.gram Y Ob.rk W := by
  rw [Pen.gram, j.supp, ← h.ext_empty hg]
  exact (h.blocks j hf hg hh).gram_left (j.supp ▸ h.rank_tensorial hh) h.test hw hu
    (h.rank_tensorial hf)

lemma gram_right :
    (H.gram Y Ob.rk (W+U)).onSet G.supp = F.ep Ob.rk W • G.gram Y Ob.rk U := by
  rw [Pen.gram, j.supp, ← h.ext_empty hf]
  exact (h.blocks j hf hg hh).gram_right (j.supp ▸ h.rank_tensorial hh) h.test hw hu
    (h.rank_tensorial hg)

lemma casimir {a b : Color} {x x' y y' : QRow ℕ}
    (hx : x.RealRay a F.supp) (hx' : x'.RealRay a G.supp)
    (hy : y.RealRay b F.supp) (hy' : y'.RealRay b G.supp) :
    (-1/2) * ((bra x x' * bra y y') • H.ep Ob.rk) (W+U) =
      ⟪(F.gram Y Ob.rk W).rowPair x y, (G.gram Y Ob.rk U).rowPair x' y'⟫ := by
  rw [← h.ext_empty hh]
  exact Tensorial.casimir_split (j.supp ▸ h.rank_tensorial hh) h.test
    (h.rank_tensorial hf) (h.rank_tensorial hg)
    (h.blocks j hf hg hh) hw hu hx hx' hy hy'

lemma casimir_entry {i i' k k'}
    (hi : i ∈ F.supp) (hi' : i' ∈ G.supp)
    (hk : k ∈ F.supp) (hk' : k' ∈ G.supp)
    (ca : color i = color i') (cb : color k = color k') :
    (-1/2) * ((br i i' * br k k') • H.ep Ob.rk) (W+U) =
      ⟪F.gram Y Ob.rk W i k, G.gram Y Ob.rk U i' k'⟫ := by
  simpa using h.casimir j hf hg hh hw hu (.unit' hi ca) (.unit hi')
    (.unit' hk cb) (.unit hk')

end Tests.Good
end OAI.NumberTheory.BSD.RADCOM
