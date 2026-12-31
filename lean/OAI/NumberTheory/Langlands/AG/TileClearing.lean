module
import OAI.NumberTheory.Langlands.AG.Separated

public import OAI.NumberTheory.Langlands.AG.GD.TileTransfer
public import OAI.NumberTheory.Langlands.AG.SectionTools
import OAI.NumberTheory.Langlands.AG.FpqcDesc
import OAI.NumberTheory.Langlands.AG.QC.PullComm
import OAI.NumberTheory.Langlands.AG.Smooth

/-!
# Clearing invariant sections on charted spaces
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Set Function Filter _root_.CategoryTheory Space QC

variable {k : Type} [Field k] {X Y : Space k} {G : GD X} {H : GD Y}

variable {f : Y ⟶ X} {M : QC X}

lemma FpqcSurj.glue_reduced (hf : FpqcSurj f) (hr : Reduced (pb f f))
    (hm : M.IsBundle) (s : ((pull f).obj M).Sec)
    (hs : ∀ W : Set (pb f f).Pt, IsOpen W → W.Nonempty →
      ∃ A, ∃ x : (pb f f) A, ∃ p, point x p ∈ W ∧
        M.move x.prop (s.eval x.val.1) = s.eval x.val.2) :
    ∃ u : M.Sec, u.pull f = s := by
  let e := pullComm (pb.isPullback f f).toCommSq M
  let d := ((s.pull (pb.fst f f)).map e.hom) - (s.pull (pb.snd f f))
  have iff (A) (x : (pb f f) A) :
      d.eval x = 0 ↔ M.move x.prop (s.eval x.val.1) = s.eval x.val.2 := by
    unfold d e
    erw [Sec.eval_sub, sub_eq_zero, Sec.eval_map, pullComm_hom_app]
    rfl
  have hd : d = 0 := by
    refine d.zero_of_dense_zero ((hm.pull f).pull _) hr (dense_iff_inter_open.mpr ?_)
    intro W ho hn
    obtain ⟨A, x, p, hx, h⟩ := hs W ho hn
    exact ⟨_, hx, d.mem_zeroSet ((iff A x).mpr h) p⟩
  obtain ⟨u, hu⟩ := hf.joint.exists_sec (fun _ => s) (by
    intro _ _ A x y he
    exact (iff A ⟨(x, y), he⟩).mp (by erw [hd, Sec.eval_zero]))
  exact ⟨u, hu ()⟩

namespace ClearAux

variable {U : Set X.Pt}

def onPre (f : Y ⟶ X) (U : Set X.Pt) :
    (Y.onSet (ptMap f ⁻¹' U)).space ⟶ (X.onSet U).space :=
  (X.onSet U).lift ((Y.onSet _).ι ≫ f) (fun y => y.prop)

lemma cover_pre (hf : FpqcSurj f) (U : Set X.Pt) : FpqcSurj (onPre f U) := by
  intro A x
  refine (hf x.val).mono ?_
  rintro B φ ⟨y, e⟩
  refine ⟨⟨y, ?_⟩, Subtype.ext e⟩
  intro p
  change point (f.app y) p ∈ U
  rw [e, point_map]
  exact x.prop _

lemma extend_glue (hf : FpqcSurj f) (hr : Reduced (pb f f)) (hm : M.IsBundle)
    (s : ((pull (X.onSet U).ι).obj M).Sec) (t : ((pull f).obj M).Sec)
    (e : t.pull (Y.onSet (ptMap f ⁻¹' U)).ι = s.pull (onPre f U))
    (ht : t.nonvanishing ⊆ ptMap f ⁻¹' U) :
    ∃ u : M.Sec, u.pull (X.onSet U).ι = s ∧ u.nonvanishing ⊆ U := by
  obtain ⟨u, rfl⟩ := hf.glue_reduced hr hm t (by
    rintro W _ ⟨p, hp⟩
    induction p using Pt.inductionField with | point K x =>
      refine ⟨_, x, ⊥, hp, ?_⟩
      let A := CommAlgCat.of k K
      obtain ⟨⟨a, b⟩, he⟩ := x
      change f.app a = f.app b at he
      change M.move he (t.eval a) = t.eval b
      by_cases h : point (f.app a) ⊥ ∈ U
      · let a' : (Y.onSet (ptMap f ⁻¹' U)).space A :=
          ⟨a, fun p => by rw [Subsingleton.elim p ⊥]; exact h⟩
        rw [he] at h
        let b' : (Y.onSet (ptMap f ⁻¹' U)).space A :=
          ⟨b, fun p => by rw [Subsingleton.elim p ⊥]; exact h⟩
        have ee : (onPre f U).app a' = (onPre f U).app b' := Subtype.ext he
        have H := s.move_eval ee
        erw [pull_move] at H
        change M.move he ((t.pull (Y.onSet (ptMap f ⁻¹' U)).ι).eval a') =
          (t.pull (Y.onSet (ptMap f ⁻¹' U)).ι).eval b'
        rw [e]
        exact H
      · have zero (a : Y A) (h : point (f.app a) ⊥ ∉ U) : t.eval a = 0 := by
          by_contra hh
          exact h (ht ((t.nonvanishing_field a).mpr hh))
        rw [zero _ h, zero b (by rwa [← he])]
        exact M.move_zero _)
  rw [u.nonvanishing_pull hm] at ht
  refine ⟨u, (cover_pre hf U).joint.sec_ext (fun _ => e), ?_⟩
  intro x
  obtain ⟨y, rfl⟩ := hf.pt x
  exact fun h => ht (mem_preimage.mpr h)

end ClearAux

lemma Charted.atlas_fpqc (hx : Charted X) :
    ∃ Y : Space k, ∃ f : Y ⟶ X, PQPChart f ∧ FpqcSurj f := by
  obtain ⟨Y, f, ha, ho⟩ := hx.atlas
  have h : FpqcJoint (fun _ : Unit => f) :=
    .of_flat_lfp (fun _ => (etale_iff.mp ha.etale).1) (fun _ => (etale_iff.mp ha.etale).2.2)
      (fun x => ⟨(), ho x⟩)
  exact ⟨Y, f, ha, fun _ x => (h x).mono (by rintro _ _ ⟨_, hy⟩; exact hy)⟩

namespace GD
open ClearAux

variable {U : Set X.Pt}

private lemma nv_step (L N : ELine G) {s : L.sheaf.val.Sec} (hU : s.nonvanishing = U)
    (u : (N.pull (G.onSetMap U)).sheaf.val.Sec) :
    (u.tensor (s.pull (X.onSet U).ι)).nonvanishing = u.nonvanishing := by
  have hi : ptMap (X.onSet U).ι ⁻¹' U = univ := preimage_eq_univ_iff.mpr (range_ptMap_onSet U).subset
  rw [Sec.nonvanishing_tensor _ _ (L.isLine.isBundle.pull _), s.nonvanishing_pull L.isLine.isBundle,
    hU, hi, inter_univ]

lemma inv_mul_pull (F : Map H G f) (N L : ELine G)
    {u : (N.pull F).sheaf.val.Sec} {s : (L.pull F).sheaf.val.Sec}
    (hu : (N.pull F).sheaf.Inv u) (hs : (L.pull F).sheaf.Inv s) :
    ((N.mul L).pull F).sheaf.Inv (u.tensor s) := by
  intro _ _ _ _ e
  exact hu.tensor hs e

private lemma last_cut (hb : G.TileBase) (hf : FpqcSurj f) (hr : Reduced (pb f f))
    (L N : ELine G) {s : L.sheaf.val.Sec} (hs : L.sheaf.Inv s) (hU : s.nonvanishing = U)
    {u : (N.pull (G.onSetMap U)).sheaf.val.Sec} (hu : (N.pull (G.onSetMap U)).sheaf.Inv u)
    (v : ((pull f).obj N.sheaf.val).Sec)
    (ev : v.pull (Y.onSet (ptMap f ⁻¹' U)).ι = u.pull (onPre f U)) :
    EPic.Cut (N.cls + L.cls) (ptMap (X.onSet U).ι '' u.nonvanishing) := by
  let i := (X.onSet U).ι
  let j := (Y.onSet (ptMap f ⁻¹' U)).ι
  have hst : G.Stable U := hU ▸ hs.stable L.isLine.isBundle
  obtain ⟨w, ew, hw⟩ := extend_glue hf hr (N.mul L).isLine.isBundle
    (U := U) (u.tensor (s.pull i)) (v.tensor (s.pull f))
    (congrArg (·.tensor ((s.pull f).pull j)) ev)
    (by
      change (v.tensor (s.pull f)).nonvanishing ⊆ _
      rw [Sec.nonvanishing_tensor _ _ (L.isLine.isBundle.pull f),
          s.nonvanishing_pull L.isLine.isBundle, hU]
      exact inter_subset_right)
  refine (N.mul L).cut_supported hst.cart_onSet hb.arr (s := w) ?_ ?_ (by rwa [range_ptMap_onSet])
  · rw [ew]
    exact inv_mul_pull _ N L hu (hs.pull (G.onSetMap U))
  · rw [ew]
    exact nv_step L N hU u

section

variable [ChartedAPI k] [ExtensionAPI]

lemma clear_integral (hb : G.TileBase)
    (L N : ELine G) {s : L.sheaf.val.Sec} (hs : L.sheaf.Inv s) (hU : s.nonvanishing = U)
    {u : (N.pull (G.onSetMap U)).sheaf.val.Sec} (hu : (N.pull (G.onSetMap U)).sheaf.Inv u) :
    ∃ n : ℕ, EPic.Cut (N.cls + n • L.cls) (ptMap (X.onSet U).ι '' u.nonvanishing) := by
  let i := (X.onSet U).ι
  have ho : IsOpen U := hU ▸ s.isOpen_nonvanishing L.isLine.isBundle
  obtain ⟨Y, f, ha, hf⟩ := hb.obj.atlas_fpqc
  let j := (Y.onSet (ptMap f ⁻¹' U)).ι
  have := ha.domain.qcSepScheme
  have : QcqsScheme Y :=
    ⟨inferInstance, (QcSepScheme.sep Y).quasiSeparated⟩
  have hy := ha.domain.charted
  have hw := (hy.pb hy hb.obj f f).reduced
  let g := onPre f U
  obtain ⟨n, hn, v, ev⟩ := ((eventually_gt_atTop (0:ℕ)).and (ExtensionAPI.extend
    (L := L.val.pull f) (M := (pull f).obj N.sheaf.val)
    (s.pull f) (openImm_onSet (ho.preimage (continuous_ptMap f)))
    (by
      change _ = (s.pull f).nonvanishing
      rw [range_ptMap_onSet, s.nonvanishing_pull L.isLine.isBundle, hU])
    (u.pull g))).exists
  rw [← QC.Line.pull_powSec] at ev
  let P := L.pow n
  let t : P.sheaf.val.Sec := L.val.powSec s n
  have ht : t.nonvanishing = U := (L.val.nonvanishing_powSec s hn).trans hU
  refine ⟨n+1, ?_⟩
  rw [← nv_step P N ht u, show N.cls + (n+1) • L.cls = (N.mul P).cls + L.cls by
    simp [P, add_smul, add_assoc]]
  exact last_cut hb hf hw L (N.mul P) hs hU (u := u.tensor (t.pull i))
    (inv_mul_pull _ N P hu ((L.inv_powSec hs n).pull (G.onSetMap U))) v ev

end

theorem clear (k : Type) [Field k] [ChartedAPI k] [ExtensionAPI] : Clear k where
  shade := by
    intro X G hb r U hu L V hv
    obtain ⟨b, _, _, e, P, rfl, s, hs, hU⟩ := _root_.id hu
    -- obtain multiple
    obtain ⟨m, hm, hv⟩ := EPicR.shade_cls.mp hv
    rw [← ELine.pull_pow] at hv
    obtain ⟨v, hv, hV⟩ := hv
    obtain ⟨n, hn⟩ := clear_integral hb P (L.pow m) hs hU hv
    rw [hV] at hn
    have h := hn.shade
    rw [ELine.cls_pow, natCast_zsmul, map_add, map_nsmul, map_nsmul, ← e, ← mul_smul] at h
    -- add arbitrarily large multiples
    filter_upwards [eventually_gt_atTop (n*b)] with a ha
    apply (EPicR.Shade.nsmul_iff hm).mp
    have ha' : n*b < m*a := lt_of_lt_of_le ha (Nat.le_mul_of_pos_left _ hm)
    have h' := h.add ((EPicR.Shade.nsmul_iff (Nat.sub_pos_of_lt ha')).mpr hu)
    rw [add_assoc, ← add_smul, Nat.add_sub_of_le ha'.le, mul_smul, ← smul_add,
      inter_eq_left.mpr ((image_subset_range _ _).trans (range_ptMap_onSet U).subset)] at h'
    exact h'

end GD
end OAI.NumberTheory.Langlands.AG
