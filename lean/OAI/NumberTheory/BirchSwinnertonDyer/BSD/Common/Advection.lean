module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Ratio
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.GalRes

/-!
# Invariance under changing the prolongation

We use a little groupoid calculus: a bridge twists composition.
Arrow labels are frames between two embeddings equipped with origins;
passing to another embedding amounts to conjugation by an arrow.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory

variable {K L : Type} [Field K] [Field L]
local notation "Ω" => AlgebraicClosure

namespace Biext
open GS

variable {G H : GS K}
variable [G.LocallyFiniteType] [H.LocallyFiniteType]
    {P : Biext G H} {x : G.galPts.Z1} {y : H.galPts.Z1}

namespace Bridge

variable [Algebra K L]

local notation "Emb" => Ω K →ₐ[K] Ω L

namespace Advection

def jump (i j : Emb) := (exists_gal_precomp i j).choose
lemma jump_apply (i j : Emb) (z) : i (jump i j z) = j z :=
  (exists_gal_precomp i j).choose_spec z

lemma triangle (i j k : Emb) : jump i j * jump j k = jump i k :=
  AlgEquiv.ext fun z => i.injective
    ((jump_apply _ _ _).trans ((jump_apply _ _ _).trans (jump_apply i k z).symm))

def push (g : GalAbs L) (i : Emb) : Emb := (g.restrictScalars K).toAlgHom.comp i

lemma push_mul (g h : GalAbs L) (i : Emb) : push (g*h) i = push g (push h i) := rfl

lemma jump_push (i : Emb) (g : GalAbs L) : jump i (push g i) = GalAbs.restrict i g :=
  AlgEquiv.ext fun z => i.injective ((jump_apply ..).trans (GalAbs.restrict_apply i g z).symm)

lemma jump_both (g : GalAbs L) (i j : Emb) : jump (push g i) (push g j) = jump i j :=
  AlgEquiv.ext fun z => (push g i).injective
    ((jump_apply ..).trans (congrArg g (jump_apply i j z)).symm)

lemma toOver_jump (i j : Emb) (z) :
    G.toOver i (jump i j • z) = G.toOver j z :=
  galPtsRes_conjugate G j i _ (jump_apply i j) z

omit [G.LocallyFiniteType] [H.LocallyFiniteType] in
lemma lift_jump (i j : Emb) (e) : P.lift i (P.act (jump i j) e) = P.lift j e :=
  (P.space.mapPts_mapPts (jump i j).toAlgHom i e).trans
    (congrArg (P.space.mapPts · e) (AlgHom.ext (jump_apply i j)))

def gap (x : G.galPts.Z1) (i j : Emb) := G.toOver i (atZ x (jump i j))

lemma gap_add (x : G.galPts.Z1) (i j k : Emb) :
    gap x i j + gap x j k = gap x i k := by
  unfold gap
  rw [← triangle i j k,atZ_mul,map_add,toOver_jump]

lemma gap_g (x : G.galPts.Z1) (g : GalAbs L) (i j : Emb) :
    gap x (push g i) (push g j) = g • gap x i j := by
  unfold gap
  rw [jump_both,smul_toOver,← jump_push,toOver_jump]

lemma gap_orbit (x : G.galPts.Z1) (g : GalAbs L) (i : Emb) :
    gap x i (push g i) = atZ (G.galResZ1 i x) g := by
  rw [gap,jump_push,atZ_res]

end Advection
open Advection

variable (F : P.Bridge x y)

def wedge (i j k : Emb) := P.lift i (F.app (jump i j) (jump j k))

@[simp] lemma fst_wedge (i j k : Emb) : (P.over L).geom.fst (F.wedge i j k) = gap x i j := by
  rw [wedge,fst_lift,fst_app,gap]

@[simp] lemma snd_wedge (i j k : Emb) : (P.over L).geom.snd (F.wedge i j k) = gap y j k := by
  rw [wedge,snd_lift,snd_app,toOver_jump,gap]

lemma wedge_diff (i j k l : Emb) :
    (P.over L).geom.h.diff (F.wedge i k l) (F.wedge j k l) =
    (P.over L).geom.v.diff (F.wedge i j l) (F.wedge i j k) := by
  unfold wedge
  rw [← lift_jump i j,← triangle i j k,← triangle j k l,
    ← lift_h_diff,← lift_v_diff,F.closed] <;> simp [mul_smul]

lemma wedge_g (g : GalAbs L) (i j k : Emb) :
    (P.over L).act g (F.wedge i j k) = F.wedge (push g i) (push g j) (push g k) := by
  unfold wedge
  rw [jump_both,jump_both,act_lift,← jump_push,lift_jump]

lemma wedge_orbit (i : Emb) (g h : GalAbs L) :
    F.wedge i (push g i) (push g (push h i)) = (F.res i).app g h := by
  rw [wedge,jump_both,jump_push,jump_push,res_app]

/-- Composition. -/
def joinEdge (i j k : Emb) := (P.over L).geom.twist (F.wedge i j k)

/-- Edge predicate; indexed also by the bridge to indicate composition law. -/
structure Edge (_F : P.Bridge x y) (i j : Emb) (a b : (G.bc (algebraMap K L)).pts (Ω L))
    (u : (P.over L).geom.E) : Prop where
  matches_pts : gap x i j = a - b
  fst : (P.over L).geom.fst u = a
  snd : (P.over L).geom.snd u = gap y i j

section
variable {F} {i j k l : AlgebraicClosure K →ₐ[K] AlgebraicClosure L} {u v w : (P.over L).geom.E}
    {a b c d : (G.bc (algebraMap K L)).pts (Ω L)}
    (hu : F.Edge i j a b u) (hv : F.Edge j k b c v)

include hu

lemma Edge.act (g : GalAbs L) :
    F.Edge (push g i) (push g j) (g • a) (g • b) ((P.over L).act g u) where
  matches_pts := by rw [gap_g,hu.matches_pts,smul_sub]
  fst := by rw [fst_act,hu.fst]
  snd := by rw [snd_act,hu.snd,gap_g]

lemma Edge.smul (z : (Ω L)ˣ) : F.Edge i j a b (z • u) where
  matches_pts := hu.matches_pts
  fst := by simp [hu.fst]
  snd := by simp [hu.snd]

include hv

lemma Edge.join : F.Edge i k a c (F.joinEdge i j k u v) where
  matches_pts := by rw [← gap_add _ i j k,hu.matches_pts,hv.matches_pts,sub_add_sub_cancel]
  fst := by simp [joinEdge,FrameGrid.twist,hu.fst,hv.fst,hv.snd,hu.matches_pts]
  snd := by simp [joinEdge,FrameGrid.twist,hu.fst,hv.fst,hu.snd,hv.snd,hu.matches_pts,gap_add]

lemma Edge.assoc (hw : F.Edge k l c d w) :
    F.joinEdge i k l (F.joinEdge i j k u v) w = F.joinEdge i j l u (F.joinEdge j k l v w) := by
  have xik := (hu.join hv).matches_pts
  unfold joinEdge FrameGrid.twist
  rw [FrameGrid.Side.assoc,← (P.over L).geom.v.diff_add_cancel'
      (x := F.wedge i j l) (y := F.wedge i j k),← F.wedge_diff,
      ← FrameGrid.interchange,← (P.over L).geom.h.assoc,(P.over L).geom.h.diff_add_cancel] <;>
    simp [hu.fst,hv.fst,hv.snd,hw.fst,hw.snd,hu.matches_pts,hv.matches_pts,xik]

lemma Edge.galois (g : GalAbs L) :
    (P.over L).act g (F.joinEdge i j k u v) =
      F.joinEdge (push g i) (push g j) (push g k) ((P.over L).act g u) ((P.over L).act g v) := by
  unfold joinEdge FrameGrid.twist
  rw [act_v,act_h,wedge_g] <;> simp [hu.fst,hv.fst,hv.snd,hu.matches_pts]

lemma Edge.smul_join (z : (Ω L)ˣ) :
    F.joinEdge i j k (z • u) v = z • F.joinEdge i j k u v := by
  unfold joinEdge FrameGrid.twist
  rw [FrameGrid.smul_v]
  simp [hu.fst,hv.fst,hv.snd,hu.matches_pts]

lemma Edge.join_smul (z : (Ω L)ˣ) :
    F.joinEdge i j k u (z • v) = z • F.joinEdge i j k u v := by
  unfold joinEdge FrameGrid.twist
  rw [FrameGrid.smul_v_right, FrameGrid.smul_h_right] <;> simp [hu.fst,hv.fst,hv.snd,hu.matches_pts]

omit hu hv in
def divide (F : P.Bridge x y) (i j k : Emb) (u w) :=
  (P.over L).geom.h.diff ((P.over L).geom.v.diff w u) (F.wedge i j k)

lemma Edge.divide_join :
    F.divide i j k u (F.joinEdge i j k u v) = v := by
  unfold divide joinEdge FrameGrid.twist
  rw [FrameGrid.Side.add_diff_cancel',FrameGrid.Side.add_diff_cancel'] <;>
    simp [hu.fst,hv.fst,hv.snd,hu.matches_pts]

lemma Edge.cancel (hw : F.Edge j k b c w)
    (e : F.joinEdge i j k u v = F.joinEdge i j k u w) : v = w := by
  rw [← hu.divide_join hv,e,hu.divide_join hw]

omit hv
lemma Edge.div (hw : F.Edge i k a c w) : F.Edge j k b c (F.divide i j k u w) := by
  have hx : gap x j k = b - c :=
    add_left_cancel (a := gap x i j) (by rw [gap_add, hw.matches_pts, hu.matches_pts,
      sub_add_sub_cancel])
  have hy : gap y i k - gap y i j = gap y j k := by rw [← gap_add y i j k]; abel
  refine ⟨hx,?_,?_⟩ <;>
    simp [divide,hu.fst,hw.fst,hu.snd,hw.snd,hu.matches_pts,hy]

lemma Edge.join_divide (hw : F.Edge i k a c w) :
    F.joinEdge i j k u (F.divide i j k u w) = w := by
  unfold joinEdge FrameGrid.twist divide
  rw [FrameGrid.Side.diff_add_cancel',FrameGrid.Side.diff_add_cancel']
  · simp [hu.fst,hw.fst]
  · simp [hu.fst,hw.fst,hu.snd,hw.snd,← gap_add y i j k]

end

lemma factorsOver_iff (i : Emb) (a : (G.bc (algebraMap K L)).pts (Ω L)) (z) :
    F.FactorsOver i a z ↔
    ∃ u : GalAbs L → (P.over L).geom.E,
      IsLocallyConstant u ∧ (∀ g, F.Edge i (push g i) a (g • a) (u g)) ∧
      ∀ g h, F.joinEdge i (push g i) (push g (push h i)) (u g) ((P.over L).act g (u h)) =
        z g h • u (g*h) := by
  simp only [joinEdge,wedge_orbit]
  constructor
  · rintro ⟨ho,u,hc,hu,hs,hz⟩
    exact ⟨u,hc,fun g => ⟨(gap_orbit ..).trans (ho g),hu g,(hs g).trans (gap_orbit ..).symm⟩,hz⟩
  · rintro ⟨u,hc,hu,hz⟩
    exact ⟨fun g => (gap_orbit ..).symm.trans (hu g).matches_pts,u,hc,fun g => (hu g).fst,
      fun g => (hu g).snd.trans (gap_orbit ..),hz⟩

lemma advect (i j : Emb) {a : (G.bc (algebraMap K L)).pts (Ω L)} {z} (h : F.FactorsOver i a z) :
    ∃ b, F.FactorsOver j b z := by
  obtain ⟨u,hc,hu,hz⟩ := (F.factorsOver_iff ..).mp h
  let b := a - gap x i j
  let r := (P.over L).pick a (gap y i j)
  have hr : F.Edge i j a b r := ⟨by simp [b], by simp [r], by simp [r]⟩
  let s g := F.joinEdge i (push g i) (push g j) (u g) ((P.over L).act g r)
  let v g := F.divide i j (push g j) r (s g)
  have hv (g) : F.Edge j (push g j) b (g • b) (v g) :=
    hr.div ((hu g).join (hr.act g))
  have square (g) : F.joinEdge i j (push g j) r (v g) =
      F.joinEdge i (push g i) (push g j) (u g) ((P.over L).act g r) :=
    hr.join_divide ((hu g).join (hr.act g))
  refine ⟨b,(F.factorsOver_iff ..).mpr ⟨v,?_,hv,?_⟩⟩
  · have h1 : IsLocallyConstant (fun g => F.wedge i (push g i) (push g j)) := by
      simp only [wedge,jump_push,jump_both]
      exact (F.lc_app (GalAbs.restrict i).continuous continuous_const).comp _
    have h2 : IsLocallyConstant (fun g => F.wedge i j (push g j)) := by
      simp only [wedge,jump_push]
      exact (F.lc_app continuous_const (GalAbs.restrict j).continuous).comp _
    have hs : IsLocallyConstant s :=
      hc.eval₂ (h1.eval₂ ((P.over L).lc_act continuous_id (.const r)) _) _
    exact (hs.eval₂ (.const _) _).eval₂ h2 _
  intro g h
  have hv' := hv (g*h)
  rw [push_mul,mul_smul] at hv'
  apply hr.cancel ((hv g).join ((hv h).act g)) (hv'.smul _)
  rw [hr.join_smul hv',← hr.assoc (hv g) ((hv h).act g),square,
    (hu g).assoc (hr.act g) ((hv h).act g),← hr.galois (hv h),square h,
    (hu h).galois (hr.act h),← (hu g).assoc ((hu h).act g) ((hr.act h).act g),
    hz g h,← act_mul,← push_mul,← push_mul,
    (hu (g*h)).smul_join (hr.act (g*h)),square (g*h)]

lemma evalOver_independent (i j : Emb) : F.evalOver i = F.evalOver j := by
  unfold evalOver
  congr 1
  funext b
  apply propext
  constructor
  · rintro ⟨t,z,h,e,g⟩
    obtain ⟨u,d⟩ := F.advect i j g
    exact ⟨u,z,h,e,d⟩
  · rintro ⟨t,z,h,e,g⟩
    obtain ⟨u,d⟩ := F.advect j i g
    exact ⟨u,z,h,e,d⟩

lemma eval_congr {x' : G.galPts.Z1} {y' : H.galPts.Z1} (D : P.Bridge x' y')
    (e : ∀ σ τ, F.app σ τ = D.app σ τ) : F.eval = D.eval := by
  have hx : x = x' := by
    ext σ
    apply G.galPtsEquiv.injective
    rw [← F.fst σ 1,e,D.fst]
  have hy : y = y' := by
    ext τ
    apply H.galPtsEquiv.injective
    have h := congrArg P.geom.snd (e 1 τ)
    simpa only [F.snd,D.snd,one_smul] using h
  subst x' y'
  rw [ext e]

lemma mk_res_zero {x : G.galPts.Z1} (hx : CRep.H1.mk x = 0) (i : Emb) :
    CRep.H1.mk (G.galResZ1 i x) = 0 := by
  change G.galResH1 i (CRep.H1.mk x) = _
  rw [hx,map_zero]

lemma eval_res (i : Emb) (hx : CRep.H1.mk x = 0) (hy : CRep.H1.mk y = 0) :
    (F.res i).eval = Br.res i F.eval := by
  obtain ⟨b,hb⟩ := exists_primitive hy
  let w := RData.pick P x hb
  rw [F.eval_right w hx, (F.res i).eval_right (w.res i) (mk_res_zero hx i),← w.res_d, delta_res]

lemma res_evalOver {M : Type} [Field M] [a : Algebra K M] [Algebra L M] [IsScalarTower K L M]
    (i : Emb) (j : Ω L →ₐ[L] Ω M) (k : Ω K →ₐ[K] Ω M)
    (hx : CRep.H1.mk (G.galResZ1 i x) = 0) (hy : CRep.H1.mk (H.galResZ1 i y) = 0) :
    Br.res j (F.evalOver i) = F.evalOver k := by
  have e : a = Algebra.compHom M (algebraMap K L) := by
    apply Algebra.algebra_ext
    exact IsScalarTower.algebraMap_apply K L M
  subst a
  let := Algebra.compHom M (algebraMap K L)
  let j' := j.restrictScalars K
  rw [evalOver_eq, ← eval_res _ _ hx hy, F.evalOver_independent k (j'.comp i),evalOver_eq]
  refine eval_congr _ _ (fun σ τ => ?_)
  have h (σ) : GalAbs.restrict (j'.comp i) σ =
      GalAbs.restrict i (GalAbs.restrict j σ) :=
    AlgEquiv.ext fun z => embedding_injective (j'.comp i) (by
      rw [GalAbs.restrict_apply,AlgHom.comp_apply,AlgHom.comp_apply,GalAbs.restrict_apply]
      exact (GalAbs.restrict_apply j σ _).symm)
  rw [res_app,res_app,res_app,h,h]
  exact P.space.mapPts_mapPts i j' _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.Bridge
