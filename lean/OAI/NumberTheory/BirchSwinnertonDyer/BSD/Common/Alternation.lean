module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProjectiveSaw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RigidMorphism
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Patch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Totals
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.FramesProperties

/-!
# Alternation

A line bundle inducing the biextension along u gives a global
bridge for x against u x. Wherever x is a coboundary, it's
already a boundary bridge, so evaluates to zero.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory

namespace FrameGrid
variable {R X Y : Type} [CommRing R] [AddCommGroup X] [AddCommGroup Y]
    (p : FrameGrid R X Y)

lemma hmul_vdiff (n : ℤ) {a b} (e : p.fst a = p.fst b) :
    p.h.mul n (p.v.diff a b) = p.v.diff (p.h.mul n a) (p.h.mul n b) := by
  refine (p.v.add_diff_cancel (y := p.h.mul n b) ?_).symm.trans ?_
  · simp [e]
  rw [← p.hmul_vadd _ (by simp [e]),
    p.v.diff_add_cancel e]

lemma hneg_vdiff {a b} (e : p.fst a = p.fst b) :
    p.h.neg (p.v.diff a b) = p.v.diff (p.h.neg a) (p.h.neg b) := by
  have h x : p.h.mul (-1) x = p.h.neg x := p.h.ext (by simp) (by simp)
  simpa only [h] using p.hmul_vdiff (-1) e

end FrameGrid

namespace Biext.Patch
open GS
variable {K L : Type} [Field K] [Field L]
variable {G H : GS K} [G.IsAV] [H.IsAV]
    {P : Biext G H} {u : G ⟶ H} {M : LineBundle G.space}
    {x : G.galPts.Z1}

local notation "Ω" => AlgebraicClosure
variable (d : P.Patch u M)

omit [H.IsAV] in
open AlgebraicGeometry in
lemma lc_frame {S : Type} [TopologicalSpace S] {g : S → GalAbs K}
    {t : S → M.frames.pts (Ω K)} (hg : Continuous g) (ht : IsLocallyConstant t) :
    IsLocallyConstant fun s => g s • t s := by
  have : LocallyOfFiniteType M.frames.model.obj.hom := by
    change LocallyOfFiniteType M.frames.scheme.hom
    rw [← Over.w M.framesProj.scheme]
    infer_instance
  exact lc_orbit (M.frames.gal_eventually_smul M.frames.model) hg ht

abbrev seat (t : M.frames.pts (Ω K)) : G.pts (Ω K) := pin t

omit [G.IsAV] in
lemma seat_smul (σ : GalAbs K) (t : M.frames.pts (Ω K)) :
    seat (σ • t) = σ • seat t := rfl

omit [G.IsAV] [H.IsAV] in
lemma act_app (σ : GalAbs K) {a b c : M.frames.pts (Ω K)}
    (e : seat c = seat a + seat b) :
    P.act σ (d.app a b c) = d.app (σ • a) (σ • b) (σ • c) :=
  d.naturality _ _ e

variable {y : H.galPts.Z1}

variable (u M x y) in
structure Gear where
  app : GalAbs K → M.frames.pts (Ω K)
  seat_app (σ) : seat (app σ) = atZ x σ
  push (σ) : u.onPts (Ω K) (atZ x σ) = atZ y σ
  lc : IsLocallyConstant app

variable (u M x) in
def gear : Gear u M x (u.onGalPts.Z1 x) where
  app σ := ⟨atZ x σ,Classical.ofNonempty⟩
  seat_app _ := rfl
  push _ := rfl
  lc := (lc_atZ x).comp (fun a => (⟨a,Classical.ofNonempty⟩ : M.frames.pts (Ω K)))

variable (r : Gear u M x y)

lemma Gear.seat_mul (σ τ) :
    seat (r.app (σ*τ)) = seat (r.app σ) + seat (σ • r.app τ) := by
  rw [seat_smul,r.seat_app,r.seat_app,r.seat_app,atZ_mul]

def bridge : P.Bridge x y where
  app σ τ := d.app (r.app σ) (σ • r.app τ) (r.app (σ*τ))
  fst σ τ := (d.pt (r.seat_mul σ τ)).1.trans (r.seat_app _)
  snd σ τ := by
    refine (d.pt (r.seat_mul σ τ)).2.trans ?_
    change u.onPts _ (seat _) = σ • atZ y τ
    rw [seat_smul,r.seat_app,u.onPts_smul,r.push]
  lc := (((r.lc.comp_continuous continuous_fst).prodMk
    (lc_frame continuous_fst (r.lc.comp_continuous continuous_snd))).prodMk
      (r.lc.comp_continuous continuous_mul)).comp (fun t => d.app t.1.1 t.1.2 t.2)
  closed σ τ ρ := by
    rw [act_app d σ (r.seat_mul τ ρ), ← mul_smul, ← mul_assoc]
    refine d.assoc _ _ _ _ _ _ (r.seat_mul ..) ?_ (r.seat_mul ..)
    change seat _ = seat _ + seat _
    rw [mul_smul,seat_smul,r.seat_mul]; simp [seat_smul,smul_add]

lemma eval_bridge (hx : CRep.H1.mk x = 0) (hy : CRep.H1.mk y = 0) :
    (d.bridge r).eval = 0 := by
  obtain ⟨b,hb⟩ := exists_primitive hx
  let a : M.frames.pts (Ω K) := ⟨b, Classical.ofNonempty⟩
  have ha : seat a = b := rfl
  have h (σ) : seat (σ • a) = seat a + seat (r.app σ) := by
    rw [seat_smul,ha,r.seat_app,hb,add_sub_cancel]
  let w σ := d.app a (r.app σ) (σ • a)
  have hw σ : P.geom.fst (w σ) = b := (d.pt (h σ)).1
  have sw σ : P.geom.snd (w σ) = atZ y σ :=
    (d.pt (h σ)).2.trans ((congrArg _ (r.seat_app σ)).trans (r.push σ))
  let v : P.LData x y (-b) :=
    { app := fun σ => P.geom.h.neg (w σ)
      origin := fun σ => (hb σ).trans (by rw [smul_neg]; abel)
      lc := (r.lc.eval₂ (lc_frame continuous_id (.const a)) (d.app a)).comp _
      fst := by simp [hw]
      snd := by simp [sw] }
  rw [(d.bridge r).eval_left v hx hy]
  suffices v.d = d.bridge r from by rw [this,Bridge.delta_self]
  ext σ τ
  have e :
      P.geom.h.diff (P.act σ (w τ)) ((d.bridge r).app σ τ) =
      P.geom.v.diff (w (σ*τ)) (w σ) := by
    rw [act_app d σ (h τ),← mul_smul]
    refine d.assoc _ _ _ _ _ _ (h σ) (r.seat_mul σ τ) ?_
    change seat _ = seat _ + seat _
    rw [h,r.seat_mul,← add_assoc,h]
  rw [LData.d_app]
  dsimp only [v]
  rw [← P.geom.hneg_vdiff (by simp [hw]),← e,act_h_neg]
  apply P.geom.h.ext <;> simp [sw]

section
variable [Algebra K L] (j : Ω K →ₐ[K] Ω L)

def over : (P.over L).Patch (u.bc (algebraMap K L)) (M.bc _) where
  app := d.app
  pt := d.pt
  weight := d.weight
  naturality i h := d.naturality i (by rw [← RingHom.comp_assoc,h])

def Gear.res :
    Gear (u.bc (algebraMap K L)) (M.bc _) (G.galResZ1 j x) (H.galResZ1 j y) where
  app σ := M.frames.mapPts j (r.app (GalAbs.restrict j σ))
  seat_app σ := congrArg (G.toOver j) (r.seat_app _)
  push σ := by
    rw [atZ_res,atZ_res, ← r.push]
    exact u.naturality _ j.comp_algebraMap _
  lc := (r.lc.comp_continuous (GalAbs.restrict j).continuous).comp _

lemma res_bridge : (d.bridge r).res j = (d.over (L := L)).bridge (r.res j) := by
  ext σ τ
  refine (d.naturality _ j.comp_algebraMap
    (r.seat_mul (GalAbs.restrict j σ) (GalAbs.restrict j τ))).trans ?_
  rw [← map_mul]
  let w := r.app (GalAbs.restrict j τ)
  suffices M.frames.mapPts j (GalAbs.restrict j σ • w) =
      (σ.restrictScalars K) • M.frames.mapPts j w from
    congrArg (d.app _ · _) this
  change M.frames.mapPts j (M.frames.mapPts _ w) =
    M.frames.mapPts _ (M.frames.mapPts j w)
  rw [Sch.mapPts_mapPts,Sch.mapPts_mapPts]
  exact congrArg (M.frames.mapPts · w) (AlgHom.ext (GalAbs.restrict_apply j σ))

end

include d in
lemma hasTotal [NumberField K] [Places K] (x : G.galPts.Z1)
    (hx : CRep.H1.mk x ∈ G.sha) : P.HasTotal x (u.onGalPts.Z1 x) 0 := by
  have hy : CRep.H1.mk (u.onGalPts.Z1 x) ∈ H.sha := u.maps_sha hx
  refine ⟨hx,hy,d.bridge (gear u M x),Totals.zero fun v => ?_⟩
  rw [Bridge.cost,Bridge.evalOver_eq,d.res_bridge,
    eval_bridge _ _ (loc_zero hx v _) (loc_zero hy v _),map_zero]

end Biext.Patch

namespace Biext.Abundance
variable {K : Type} [Field K] [NumberField K] [Places K] (ok : Abundance K)
variable {A B C D : AV K} {P : Biext A.toGS B.toGS} {Q : Biext C.toGS D.toGS}

include ok

lemma alternating (P : Biext A.toGS B.toGS) (f : A.Hom B) (M : LineBundle A.space)
    (h : GS.prodPull (𝟙 A.toGS) f P.line.cl = A.crossCls M.cl) (x : A.Sha) :
    P.ct x (f.onSha x) = 0 := by
  obtain ⟨d⟩ := (P.patch_iff f M).mpr h
  rcases x with ⟨x,hx⟩
  cases x with | mk x =>
  exact (ok P).ct_eq (d.hasTotal x hx)

lemma adjoint {u : A.Hom C} {v : D.Hom B}
    (h : P.IsAdjoint Q u v) (x : A.Sha) (y : D.Sha) :
    P.ct x (v.onSha y) = Q.ct (u.onSha x) y := by
  rw [isAdjoint_iff] at h
  obtain ⟨R,a⟩ := P.exists_pull (𝟙 _) v
  obtain ⟨n⟩ : Nonempty (R.Morphism Q u (𝟙 _)) :=
    morphism_iff.mpr ((morphism_iff.mp a).trans h)
  obtain ⟨m⟩ := a
  have e := (ok.ct_push m x y).trans (ok.ct_push n x y).symm
  simpa using e

open GS GS.Var
omit ok [Places K] [NumberField K] in
lemma cross_inl_inr (P : Biext A.toGS B.toGS) :
    prodPull (prodInl A.toGS B.toGS) (prodInr A.toGS B.toGS)
      ((A.toGS.prod B.toGS).crossCls P.line.cl) = P.line.cl := by
  let a := GS.Var.fst A.toGS B.space
  let b := GS.Var.snd A.space B.toGS
  let i := push (prodInl A.toGS B.toGS) a
  let j := push (prodInr A.toGS B.toGS) b
  change pairCls i j _ = _
  rw [pair_cross,zero_pullCls_local,add_zero]
  have hi : i.pullCls P.line.cl = 0 := P.flip.biPrimitive.left.zero_pull a
  have hj : j.pullCls P.line.cl = 0 := P.biPrimitive.left.zero_pull b
  rw [hi,hj,sub_zero,sub_zero]
  have e : i + j = gen (A.toGS.prod B.toGS) := by
    ext S h f x
    exact Prod.ext (add_zero _) (zero_add _)
  rw [e]; exact gen_pullCls _

lemma skew (P : Biext A.toGS B.toGS) (y : B.Sha) (x : A.Sha) :
    P.flip.ct y x = -P.ct x y := by
  let V := A.prod B
  let i : A.Hom V := prodInl _ _
  let j : B.Hom V := prodInr _ _
  let M : LineBundle V.space := P.line
  obtain ⟨R,h⟩ := (exists_iff _).mpr (V.cubical M.cl).biPrimitive
  have hz (t : V.Sha) : R.ct t t = 0 := by
    have e : prodPull (𝟙 _) (𝟙 _) R.line.cl = V.crossCls M.cl := by
      exact (pairCls_fst_snd _).trans h
    simpa using ok.alternating R (𝟙 _) M e t
  have hp : P.line.cl = prodPull i j (V.crossCls M.cl) := (cross_inl_inr P).symm
  obtain ⟨m⟩ : Nonempty (P.Morphism R i j) :=
    morphism_iff.mpr (by rw [h]; exact hp)
  obtain ⟨n⟩ : Nonempty (P.flip.Morphism R j i) :=
    morphism_iff.mpr (by
      change swapCls _ _ P.line.cl = _
      refine (congrArg (swapCls _ _) hp).trans ?_
      rw [h, swap_prodPull, swap_cross])
  have e := hz (j.onSha y + i.onSha x)
  rw [map_add R.ct, AddMonoidHom.add_apply, map_add,map_add,hz,hz,zero_add,add_zero,
    ok.ct_push n, ok.ct_push m] at e
  exact eq_neg_of_add_eq_zero_left e

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.Abundance
