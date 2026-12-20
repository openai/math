module
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Unary.Pose
import OAI.NumberTheory.BSD.RADCOM.C07.C.Unary.Outer
import OAI.NumberTheory.BSD.RADCOM.C07.C.Unary.Patch
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Transport
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Functor
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map

/-!
# Transfer of pose laws

The laws are preserved and reflected by a crossing map. Only strict
splitting of **constant** pairs required, since these are sufficient
for all evaluations and actions on the coupon's split grid. For Gram
computations use the general non-strict transport on full products.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rot

open Sheet Pen Filter Topology
open scoped Quaternion

set_option maxHeartbeats 60000

section
variable {T : Tower} {G H I N : Sheet}

lemma _root_.OAI.NumberTheory.BSD.RADCOM.Pen.pushT_fine [H.Linear KB] [I.Linear KB]
    (L : H.Map I) [L.Total] [L.PP] [L.Linear KB] [L.Reflects] {F : Pen T H} :
    (F.push L).Fine ↔ F.Fine :=
  ⟨fun h => ⟨(push_ex L (F.all_dom L)).mp h.ex,
    (push_linear L (F.all_dom L)).mp h.linear, h.nonempty⟩, fun h => h.pushT L⟩

section
variable [T.Laws] [Laws] [H.Tensor] [H.Linear KB] [H.Ab] [H.Biexact] [H.Compatible KB]
  [I.Tensor] [I.Linear KB] [I.Ab] [I.Biexact] [I.Compatible KB]
  (L : H.Map I) [L.Total] [L.PP] [L.Linear KB] [L.Sym]

namespace Coupon

variable {c : Coupon T H} {F : Pen T H} (h : c.Stage F)
  (hs : ∀ u v, L.split (c.Z.obj u) (F.obj v) =
    (L.ob (c.Z.obj u) * L.ob (F.obj v)).id)
include h hs

lemma Stage.pair_push :
    ((c.pair F).push L).EqOn ((c.push L).pair (F.push L)) c.D := by
  have h' := h.push L
  obtain ⟨a, ha, he⟩ := h.product.isoOn_push L h'.product.toJoint
    (h.prod.pushT L).act h'.prod.act h.left.toWidths h.right.toWidths
  have hp : ((c.Z.prod F).push L).EqOn ((c.push L).Z.prod (F.push L)) c.D := by
    apply eqOn_iff_isoOn.mpr
    apply (ha.mono h.subset).congr
    intro d hd
    obtain ⟨u,hu,v,hv,rfl⟩ := h.subset hd
    rw [Pen.id, ← (ha.on (h.subset hd)).src, he hu hv, hs, Ob.src_id]
  exact ⟨hp.obj, hp.map⟩

lemma Exhibits.push {Q} (e : c.Exhibits F Q) :
    (c.push L).Exhibits (F.push L) (Q.push L) := by
  obtain ⟨_, ha⟩ := e.presents
  exact ⟨e.fine.pushT L, e.supp, e.subset, _,
    (ha.pushT L).of_eqOn subset_rfl (h.pair_push L hs).symm (.refl ..)⟩

lemma Stage.accepts_push [H.Length] [H.Ranked] [I.Length] [L.LengthPreserving]
    {Y : Tests T H} (hy : Y.Valid) (hy' : (Y.push L).Valid)
    (hb : ∀ d ∈ c.D, c.cut d ≤ ((c.pair F).obj d).full)
    {x p} :
    (c.push L).Accepts (Y.push L) x (F.push L) p ↔ c.Accepts Y x F p := by
  have := L.reflects_of_length
  have h' := h.push L
  have gram (f : c.Flat F) (d) :
      (c.push L).gram (Y.push L) (F.push L) d = c.gram Y F d := by
    have e := h.exhibits_image f
    exact ((e.push L h hs).gram h' hy' d).trans (hy.gram_rank_pushT L e.fine d)
  constructor
  · intro hp
    have f : c.Flat F := (push_flatCut L (all_dom ..) hb).mp
      (hp.flat.flatCut.change subset_rfl (h.pair_push L hs).symm)
    exact ⟨f, fun d hd z hz => gram f d ▸ hp.price d hd z hz⟩
  · intro hp
    exact ⟨((h.exhibits_image hp.flat).push L h hs).flat h',
      fun d hd z hz => (gram hp.flat d).symm ▸ hp.price d hd z hz⟩

end Coupon
end

variable [N.Tensor] [G.Tensor]
  {η : N.Map G} {D : G.Map H} {r : Recipe} {U : N.Ob}

variable [η.Total] [η.Sym] [η.StrictMul]

lemma Pose.arr_on (S : Pose η D T r U)
    {v w : Voter T N r} {f} (hf : (v.pen.push η).Hom (w.pen.push η) f) :
    ∀ d ∈ (S.pen v).dom ∩ (S.pen w).dom,
      D.arr (f d * (η.ob U).id) :ₒ (S.pen v).obj d ⟶ (S.pen w).obj d := by
  rw [S.dom, S.dom]
  intro d hd
  rw [S.obj, S.obj, η.ob_mulT, η.ob_mulT]
  have := hf.on hd
  wt

variable [T.Laws] [Laws] [H.Tensor]
  [G.Linear KB] [G.Ab] [G.Compatible KB] [G.Biexact] [G.Rectangle]
  [H.Linear KB] [H.Ab] [H.Compatible KB] [H.Biexact]
  [D.Total] [D.PP] [D.Sym] [D.StrictMul]

lemma Pose.bound (S : Pose η D T r U) {v : Voter T N r} {c : Coupon T G}
    (hc : c.Loose η v) (h : ((c.spect (η.ob U)).push D).Stage (S.pen v)) :
    ∀ d ∈ c.D, ((c.spect (η.ob U)).push D).cut d ≤
      ((((c.spect (η.ob U)).push D).pair (S.pen v)).obj d).full := by
  intro d hd
  have hb := D.cut_le_fullT (Cut.mul_le_full (hc.flat.flatCut.le hd)
    (le_refl (η.ob U).full))
  obtain ⟨u, hu, d', hd', rfl⟩ := hc.stage.subset hd
  rw [hc.stage.obj hu hd', push_obj, mul_assoc, ← η.ob_mulT, D.ob_mulT] at hb
  rw [h.obj hu (by rw [S.dom]; exact hd'), S.obj]
  exact hb

theorem Cross.same [H.Length] [H.Ranked] [D.Linear KB]
    [I.Tensor] [I.Linear KB] [I.Ab] [I.Biexact] [I.Compatible KB] [I.Length]
    {E : G.Map I} [E.Total] [E.PP] [E.Sym] [E.StrictMul] [E.Linear KB]
    {L : H.Map I} [L.Total] [L.PP] [L.Sym] [L.Linear KB] [L.LengthPreserving]
    (h : Cross D E L) {Y : Tests T G} (hy : Y.Valid) (S : Pose η D T r U) :
    S.Same (h.push S) Y := by
  have := L.reflects_of_length
  refine ⟨fun v => (pushT_fine L).symm, ?_, ?_⟩
  · intro v w f hf
    simpa only [Pose.Natural, Hom, Cross.push, push_dom, h.arr] using
      (pushT_homOn L (S.arr_on hf)).symm
  · intro v c p hv hc
    have st := ((hc.stage.spect (η.ob U)).push D).change hv (S.supp v) (S.dom v)
    unfold Pose.Owns
    rw [← h.coupon, ← h.tests]
    exact (st.accepts_push L (fun _ _ => by rw [S.obj]; exact h.split _ _)
      (hy.pushT D) (by rw [h.tests]; exact hy.pushT E) (S.bound hc st)).symm

end

variable {T : Tower} {G H I N B B' : Sheet} [N.Tensor]
  [H.Tensor] [I.Tensor]
  {η : N.Map G} {D : G.Map H} {E : G.Map I} {L : H.Map I}
  [D.PP] [E.PP] [L.PP] [L.Sym]
  {ηH : B.Map H} {ηI : B'.Map I} {J : N.Map B} {J' : N.Map B'}
  {r : Recipe} {U : N.Ob}

lemma Pose.Lifts.push {S : Pose η D T r U}
    (hS : S.Lifts ηH J) (h : Cross D E L)
    (hr : ∀ ⦃X Y a⦄, (a :ₒ J.ob X ⟶ J.ob Y) →
      ∃ b, (b :ₒ J'.ob X ⟶ J'.ob Y) ∧ ηI.arr b = L.arr (ηH.arr a)) :
    (h.push S).Lifts ηI J' := by
  intro v d d' s
  obtain ⟨_, ha, eq⟩ := hS v d d' s
  obtain ⟨_, hb, he⟩ := hr ha
  exact ⟨_, hb, he.trans (congrArg _ eq)⟩

omit [H.Tensor] [D.PP] in
lemma Pose.ext {S S' : Pose η D T r U} (eq : S.pen = S'.pen) : S = S' := by
  cases S; cases S'; cases eq; rfl

lemma Pose.Lifts.of_push {S' : Pose η E T r U}
    (hS : S'.Lifts ηI J') (h : Cross D E L)
    (ho : ∀ X, ηH.ob (J.ob X) = D.ob (η.ob X))
    (hr : ∀ ⦃X Y b⦄, (b :ₒ J'.ob X ⟶ J'.ob Y) →
      ∃ a, (a :ₒ J.ob X ⟶ J.ob Y) ∧ L.arr (ηH.arr a) = ηI.arr b) :
    ∃ S, h.push S = S' ∧ S.Lifts ηH J := by
  choose a ha he using show ∀ v d d' s,
      ∃ a, (a :ₒ J.ob (v.pen.obj d * U) ⟶ J.ob (v.pen.obj d' * U)) ∧
        L.arr (ηH.arr a) = (S'.pen v).map d d' s from by
    intro v d d' s
    obtain ⟨_, hb, he⟩ := hS v d d' s
    obtain ⟨_, ha, eq⟩ := hr hb
    exact ⟨_, ha, eq.trans he⟩
  let S : Pose η D T r U :=
    ⟨fun v => ⟨v.pen.supp, v.pen.dom, fun d => ηH.ob (J.ob (v.pen.obj d * U)),
      fun d d' s => ηH.arr (a v d d' s), fun d d' s => by have := ha v d d' s; wt⟩,
      fun _ => rfl, fun _ => rfl, fun _ _ => ho _⟩
  refine ⟨S, Pose.ext (funext fun v => ?_), fun v d d' s => ⟨_, ha v d d' s, rfl⟩⟩
  apply Pen.ext
  · rw [Pose.supp, Pose.supp]
  · rw [Pose.dom, Pose.dom]
  · intro; rw [Pose.obj, Pose.obj]
  · exact he v

end OAI.NumberTheory.BSD.RADCOM.Rot
