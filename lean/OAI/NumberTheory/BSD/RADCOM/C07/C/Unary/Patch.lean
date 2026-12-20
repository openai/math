module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Unary.Coupon
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Patch
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Stack
import OAI.NumberTheory.BSD.RADCOM.Pencil.SoundProduct
import OAI.NumberTheory.BSD.RADCOM.Pencil.ProdMap
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Functors

/-!
# Patching single-rotation resets

For one partition `j`, patch together actions by the idempotents,
compute the charge rule by stacking quotient presentations.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rot

open Sheet Pen Filter Topology
open scoped Quaternion

set_option maxHeartbeats 60000

variable {T : Tower} {N G : Sheet} {r : Recipe}

lemma _root_.OAI.NumberTheory.BSD.RADCOM.Pen.pushT_homOn (η : N.Map G) [η.Total] [η.Faithful]
    {F F' : Pen T N} {a} {D}
    (ha : ∀ d ∈ D, a d :ₒ F.obj d ⟶ F'.obj d) :
    (F.push η).HomOn (F'.push η) (fun d => η.arr (a d)) D ↔ F.HomOn F' a D := by
  refine ⟨fun h => ⟨fun hd => ha _ hd, ?_⟩, fun h => h.pushT η⟩
  intro u v s hu hv hs
  have := ha u hu
  have := ha v hv
  refine (η.arr_inj (by wt) (η.dom_all _) (η.dom_all _)).mp ?_
  rwₒ [η.arr_compT, η.arr_compT]
  exact h.natural hu hv hs

variable [G.Tensor] [G.Linear KB] {c : Coupon T G} {v w : Voter T N r}
variable {η : N.Map G}

namespace Coupon

variable [G.Ab] [G.Biexact] [G.Compatible KB] [T.Laws] [Laws]

lemma Stage.hom_pair {F F' : Pen T G} (h : c.Stage F) (h' : c.Stage F')
    (hs : F.supp = F'.supp) (hd : F.dom = F'.dom) {a b}
    (ha : F.Hom F' a)
    (hb : ∀ u ∈ c.Z.dom, ∀ d ∈ F.dom, b (u+d) = (c.Z.obj u).id * a d) :
    (c.pair F).HomOn (c.pair F') b c.D := by
  obtain ⟨hp, he⟩ := Hom.prodMap (Hom.refl c.Z) ha
    (h.left.ready h.right h.disjoint) (h'.left.ready h'.right h'.disjoint) rfl hs
  refine ((hp.mono (Set.subset_inter h.subset_prod h'.subset_prod)).over ..).congr ?_
  intro d hd'
  obtain ⟨u, hu, d, hd₀, rfl⟩ := h.subset hd'
  exact (he ⟨hu,hu⟩ ⟨hd₀,hd ▸ hd₀⟩).trans (hb u hu d hd₀).symm

variable [N.Linear KB] [η.Total] [η.Linear KB] [η.ExactOn]

omit [G.Ab] [G.Biexact] [G.Compatible KB] [T.Laws] [Laws] in
lemma Valid.pieceMap_add (hc : c.Valid η v) (hv : v.Valid) (j i)
    {u d} (hu : u ∈ c.Z.dom) (hd : d ∈ v.pen.dom) :
    c.pieceMap η v j i (u+d) = (c.Z.obj u).id * η.arr (v.proj j i d) :=
  uncurryBox_add hc.fine.toWidths hv.toWidths (hc.loose hv).stage.disjoint _ hu hd

lemma Valid.part (hc : c.Valid η v) (hv : v.Valid) (j)
    {d} (hd' : d ∈ c.D) :
    PointPart ((c.pair (v.pen.push η)).obj d) (fun i => c.pieceMap η v j i d) := by
  obtain ⟨u, hu, d, hd, rfl⟩ := hc.subset hd'
  simp only [(hc.loose hv).stage.obj hu hd, hc.pieceMap_add hv _ _ hu hd]
  exact (PointPart.pushT (hv.part j hd) η).pushT (c.Z.obj u).tensorLeft

lemma Valid.loose_piece (hc : c.Valid η v) (hv : v.Valid) (j i) :
    (c.piece η v j i).Loose η v := by
  have h := (hc.loose hv).stage
  have hp := h.hom_pair h rfl rfl ((hv.hom j i).pushT η)
    (fun _ hu _ hd => hc.pieceMap_add hv _ _ hu hd)
  exact ⟨h.piece .., hc.card, hc.axes,
    hc.flat.flatCut.comap_idem h.rawEx hp (fun _ hd => (hc.part hv j hd).idem i)
      (fun _ hd => hc.stable j i hd)⟩

end Coupon

namespace Reset

variable [N.Tensor] {j : ℕ} {U : N.Ob}

@[expose]
def patch (R : Fin (r.size j) → Reset T r U) : Reset T r U where
  apply v := Pen.patch v.pen.supp v.pen.dom (fun d => v.pen.obj d * U)
    (fun i => (R i).apply v) (fun i d => v.proj j i d * U.id)
  supp _ := rfl
  dom _ := rfl
  obj _ _ := rfl

variable [N.Linear KB]

/-- Inputs needed at a voter for patching. -/
structure Ready (η : N.Map G) (R : Fin (r.size j) → Reset T r U)
    (v : Voter T N r) : Prop where
  valid : v.Valid
  finePiece (i) : ((R i).apply v).Fine
  proj (i) : (R i).Natural η v v (fun d => η.arr (v.proj j i d))

namespace Ready

variable [η.Total] [η.Sym] [η.StrictMul] [η.Faithful]
  {R : Fin (r.size j) → Reset T r U} (h : Ready η R v)
include h

section
omit [G.Linear KB]

lemma hom (i) :
    ((R i).apply v).HomOn ((R i).apply v) (fun d => v.proj j i d * U.id) v.pen.dom := by
  refine (pushT_homOn η ?_).mp ?_
  · intro d hd
    rw [(R i).obj]
    exact ((h.valid.hom j i).on ⟨hd,hd⟩).mul (by wt)
  · exact ((h.proj i).mono (by rw [g_dom, push_dom, Set.inter_self])).congr
      (fun _ _ => by rw [η.arr_mulT, η.arr_idT])

lemma patched :
    ((patch R).apply v).Patched (fun i => (R i).apply v)
      (fun i d => v.proj j i d * U.id) :=
  patched_patch (fun _ hd => PointPart.pushT (h.valid.part j hd) U.tensorRight) h.hom

lemma fine [T.Laws] [Laws] [N.Ab] : ((patch R).apply v).Fine :=
  h.patched.fine h.valid.toDomain h.valid.nonempty h.finePiece
    (fun i => (R i).supp v) (fun i => (R i).dom v) h.hom

lemma gepatched :
    ((patch R).g η v).Patched (fun i => (R i).g η v)
      (fun i d => η.arr (v.proj j i d) * (η.ob U).id) := by
  simpa only [η.arr_mulT, η.arr_idT] using h.patched.pushT η

lemma natural (k : Ready η R w) {f} (hf : v.Hom w η f)
    (hr : ∀ i, (R i).Natural η v w f) :
    (patch R).Natural η v w f := by
  refine h.gepatched.natural k.gepatched (fun d hd => ?_)
    (fun i d hd => ?_) (fun i => (hr i).mono (by rw [g_dom, g_dom, g_dom, g_dom]))
  · rw [g_obj, g_obj]
    exact (hf.hom.on hd).mul (by wt)
  · have := hf.hom.on hd
    have := (h.valid.hom j i).on ⟨hd.1,hd.1⟩
    have := (k.valid.hom j i).on ⟨hd.2,hd.2⟩
    rwₒ [← Arr.comp_mul_comp, ← Arr.comp_mul_comp, hf.commute j i hd.1]

end

variable [η.Linear KB] [η.ExactOn] (hc : c.Valid η v)
include hc

omit [η.Sym] [η.StrictMul] [η.Faithful] in
lemma stagePiece (i) : c.Stage ((R i).g η v) :=
  (hc.loose h.valid).stage.change ((h.finePiece i).pushT η)
    ((R i).g_supp ..) ((R i).g_dom ..)

variable [N.Ab] [T.Laws] [Laws]

lemma stage : c.Stage ((patch R).g η v) :=
  (hc.loose h.valid).stage.change (h.fine.pushT η) rfl rfl

variable [G.Ab] [G.Biexact] [G.Compatible KB]

lemma pair_patched :
    (c.pair ((patch R).g η v)).Patched (fun i => c.pair ((R i).g η v))
      (fun i d => c.pieceMap η v j i d * (η.ob U).id) where
  part hd := by
    rw [(hc.loose h.valid).stage.spect_obj (h.stage hc) rfl ((patch R).g_obj η v) hd]
    exact (hc.part h.valid j hd).pushT (η.ob U).tensorRight
  hom i :=
    (h.stage hc).hom_pair (h.stagePiece hc i)
      ((R i).g_supp ..).symm ((R i).g_dom ..).symm
      ((h.gepatched.hom i).mono Set.inter_subset_left)
      (fun _ hu _ hd => by rw [hc.pieceMap_add h.valid j i hu hd, mul_assoc])

variable [G.Rectangle]

lemma presents {Q : Fin (r.size j) → Pen T G} {K : Pen T G} {s}
    (hq : ∀ i, ((c.piece η v j i).spect (η.ob U)).Exhibits ((R i).g η v) (Q i))
    (hk : K.Stacked Q s) :
    ∃ a, (c.pair ((patch R).g η v)).Presents (c.spect (η.ob U)).cut K a := by
  have bound (d) := (hc.loose h.valid).stage.spect_le hc.flat (h.stage hc) rfl
    ((patch R).g_obj η v) (d := d)
  refine (h.pair_patched hc).presents (fun _ => subset_rfl) bound ?_ ?_ hk
  · intro i d hd
    change Arr.map _ (c.cut d * (η.ob U).full) ≤ c.cut d * (η.ob U).full
    rw [Arr.map_mul_id (((hc.part h.valid j hd).on i).src.symm ▸ hc.flat.flatCut.le hd) le_rfl]
    exact mul_le_mul' (hc.stable j i hd) le_rfl
  · intro i
    obtain ⟨_, ha⟩ := (hq i).presents
    exact ⟨_, ha.congr_cut fun _ hd => (Arr.comap_mul_id
      (((hc.part h.valid j hd).on i).tgt.symm ▸ hc.flat.flatCut.le hd) _).symm⟩

lemma owns [G.Length] {Y : Tests T G} (hy : Y.Valid)
    (hr : ∀ i, (R i).Owns η Y v (c.piece η v j i)
      ((c.piece η v j i).rotatedPrice η Y v (r.q j i))) :
    (patch R).Owns η Y v c (c.patchPrice η Y v j) := by
  let Q i := ((c.piece η v j i).spect (η.ob U)).image ((R i).g η v)
  let S := c.Z.supp ∪ v.pen.supp
  let D := hull S c.D
  let K := stackPen S D Q
  have sk := stacked_stackPen S D Q
  have ex (i) := (((h.stagePiece hc i).piece η v j i).spect (η.ob U)).exhibits_image
    (hr i).flat
  have sub : c.D ⊆ D := hc.grid.subset_hull
  have supp (i) : K.supp = (Q i).supp :=
    congrArg (c.Z.supp ∪ ·) ((R i).g_supp η v).symm
  have dom (i) : K.dom ⊆ (Q i).dom := by
    change hull (c.Z.supp ∪ v.pen.supp) c.D ⊆ hull (c.Z.supp ∪ ((R i).g η v).supp) c.D
    rw [g_supp, push_supp]
  have ek : (c.spect (η.ob U)).Exhibits ((patch R).g η v) K :=
    ⟨sk.fine (fun i => (ex i).fine) hc.grid.hull (hc.nonempty.mono sub) supp dom,
     rfl, sub, h.presents hc ex sk⟩
  apply ek.accepts ((h.stage hc).spect _) hy
  intro d hd z hz
  change K.gram Y Ob.rk d r.x z = _
  rw [sk.gram_rank hy ek.fine (fun i => (ex i).fine) supp dom, HMat.mat_sum, QMat.sum_apply]
  exact Finset.sum_congr rfl (fun i _ => (hr i).price d hd z hz)

end Ready

end Reset

end OAI.NumberTheory.BSD.RADCOM.Rot
