module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Half
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Ratio
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilPair

/-!
# Torsion construction of a bridge

Here we give the formulas witnessing closedness of the candidate
and computing its Brauer class. We also get vanishing of the cup
product of Kummer classes.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory

namespace Biext
open GS CRep

variable {K L : Type} [Field K] [Field L]
variable {A B : AV K}
variable (P : Biext A.toGS B.toGS) {n : ℕ}
local notation "Ω" => AlgebraicClosure

/-- Canonical frame over (a,n b). -/
def clip (a : A.torsGal n) (b : B.pts (Ω K)) : P.geom.E :=
  P.flip.split b a

@[simp] lemma fst_clip (a : A.torsGal n) (b) : P.geom.fst (P.clip a b) = A.torsVal a :=
  P.flip.snd_split ..

@[simp] lemma snd_clip (a : A.torsGal n) (b) : P.geom.snd (P.clip a b) = n • b :=
  P.flip.fst_split ..

lemma clip_add_left (a a' : A.torsGal n) (b) :
    P.clip (a+a') b = P.geom.h.add (P.clip a b) (P.clip a' b) :=
  P.flip.split_add_right ..

lemma clip_add_right (a : A.torsGal n) (b b') :
    P.clip a (b+b') = P.geom.v.add (P.clip a b) (P.clip a b') :=
  P.flip.split_add ..

lemma clip_sub_right (a : A.torsGal n) (b b') :
    P.clip a (b-b') = P.geom.v.diff (P.clip a b) (P.clip a b') := by
  nth_rw 2 [← sub_add_cancel b b']
  rw [clip_add_right,P.geom.v.add_diff_cancel (by simp)]

lemma clip_tors (a : A.torsGal n) (b : B.torsGal n) :
    P.clip a (B.torsVal b) =
      muRep.unit (-(P.torsPair n).map a b) • P.geom.v.zero (A.torsVal a) := by
  rw [← torsPair_flip,torsPair_unit]
  let a' : (A.toGS.tors n).pt (algebraMap K (Ω K)) := a
  let b' : (B.toGS.tors n).pt (algebraMap K (Ω K)) := b
  have h := P.flip.weilVal_split b' a'
  rw [weilVal_local] at h
  exact h.symm

lemma clip_shift (a : A.torsGal n) (b : B.torsGal n) (t) :
    P.clip a (B.torsVal b + t) =
      muRep.unit (-(P.torsPair n).map a b) • P.clip a t := by
  rw [clip_add_right,clip_tors]
  apply P.geom.v.ext_at (A.torsVal a) (by simp) (by simp)
  simp [P.geom.v_coord_smul]

lemma act_clip (a : A.torsGal n) (b) (σ : GalAbs K) :
    P.act σ (P.clip a b) = P.clip ((A.torsGal n).ρ σ a) (σ • b) :=
  P.flip.map_split ..

lemma lift_clip [Algebra K L] [CharZero K] [NeZero n] (j : Ω K →ₐ[K] Ω L)
    (a : A.torsGal n) (b) :
    P.lift j (P.clip a b) = (P.avOver L).clip ((A.resCtors n j).hom a) (B.toOver j b) := by
  rw [clip,split_local]
  refine (P.flip.map_splitFrame _ j.comp_algebraMap (by rw [snd_pick]; exact a.property)).trans
    ?_
  symm
  unfold clip
  apply split_eq
  · change (P.flip.obj (algebraMap K (Ω L))).fst _ = _
    rw [P.flip.fst_map,fst_pick]; rfl
  · change (P.flip.obj (algebraMap K (Ω L))).snd _ = _
    rw [P.flip.snd_map,snd_pick]; rfl

/-- The standard construction. -/
theorem bridge_standard (x : (A.torsGal n).Z1) (y : B.galPts.Z1)
    (Y : GalAbs K → B.pts (Ω K)) (hy : ∀ τ, n • Y τ = atZ y τ)
    (hY : IsLocallyConstant Y)
    (u : GalAbs K → GalAbs K → muRep K n)
    (hu : IsLocallyConstant (Function.uncurry u))
    (h : ∀ σ τ ρ, ∃ b : B.torsGal n,
      B.torsVal b = τ • Y ρ - Y (τ*ρ) + Y τ ∧
      (P.torsPair n).map (x σ) ((B.torsGal n).ρ σ b) +
        ((muRep K n).ρ σ (u τ ρ) - u (σ*τ) ρ + u σ (τ*ρ) - u σ τ) = 0) :
    ∃ F : P.Bridge ((A.galPts.ctorsIncl n).Z1 x) y,
      ∀ σ τ, F.app σ τ = muRep.unit (u σ τ) • P.clip (x σ) (σ • Y τ) := by
  refine ⟨⟨_, ?_,?_,?_,?_⟩,fun _ _ => rfl⟩
  · intro σ τ; rw [FrameGrid.fst_smul,fst_clip]; rfl
  · intro σ τ; rw [FrameGrid.snd_smul,snd_clip, smul_comm n,hy]; rfl
  · exact (hu.comp muRep.unit).eval₂
      (((IsLocallyConstant.iff_continuous _).mpr x.continuous |>.comp_continuous continuous_fst).eval₂
        (lc_orbit B.gal_eventually_smul continuous_fst (hY.comp_continuous continuous_snd)) P.clip)
      (· • ·)
  intro σ τ ρ
  obtain ⟨b,hb,he⟩ := h σ τ ρ
  have es : σ • τ • Y ρ = B.torsVal ((B.torsGal n).ρ σ b) + (σ • Y (τ*ρ) - σ • Y τ) := by
    rw [torsVal_rho,hb, smul_add, smul_sub]
    abel
  have e : u (σ*τ) ρ - (muRep K n).ρ σ (u τ ρ) +
      (-(P.torsPair n).map (x σ) ((B.torsGal n).ρ σ b)) = u σ (τ*ρ) - u σ τ := by
    symm
    rw [← sub_eq_zero,← he]
    abel
  rw [mul_smul, act_smul, act_clip, P.geom.h_diff_smul _ _ (by simp),
    P.geom.v_diff_smul _ _ (by simp), x.mul, clip_add_left, P.geom.h.add_diff_cancel (by simp),
    ← clip_sub_right, es, clip_shift, ← mul_smul]
  rw [← muRep.unit_sub, ← e]
  rfl

section
variable (x : (A.torsGal n).Z1) (y : B.galPts.Z1)
    (q : B.pts (Ω K)) (hq : ∀ σ, n • (σ • q - q) = atZ y σ)

include hq

def clipR : P.RData ((A.galPts.ctorsIncl n).Z1 x) y (n • q) where
  cob σ := by rw [← hq, smul_sub, smul_comm n]
  app σ := P.clip (x σ) (σ • q)
  lc := ((IsLocallyConstant.iff_continuous _).mpr x.continuous).eval₂
    (lc_orbit B.gal_eventually_smul continuous_id (IsLocallyConstant.const q)) P.clip
  fst _ := P.fst_clip ..
  snd σ := by rw [snd_clip, smul_comm n]

lemma clipR_d (σ τ) :
    (P.clipR x y q hq).d.app σ τ = P.clip (x σ) (σ • (τ • q - q)) := by
  rw [RData.d_app]
  dsimp only [clipR]
  rw [act_clip, x.mul, mul_smul, clip_add_left, P.geom.h.add_diff_cancel (by simp),
    smul_sub, clip_sub_right]

lemma eval_standard
    (F : P.Bridge ((A.galPts.ctorsIncl n).Z1 x) y)
    (hx : H1.mk ((A.galPts.ctorsIncl n).Z1 x) = 0)
    (Y : GalAbs K → B.pts (Ω K))
    (u : GalAbs K → GalAbs K → muRep K n)
    (hf : ∀ σ τ, F.app σ τ = muRep.unit (u σ τ) • P.clip (x σ) (σ • Y τ))
    (z : (muRep K n).cochains.X 2) (hz : (muRep K n).cochains.d 2 (2+1) z = 0)
    (he : ∀ σ τ, ∃ b : B.torsGal n,
      B.torsVal b = Y τ - (τ • q - q) ∧
      ev2 z σ τ = u σ τ - (P.torsPair n).map (x σ) ((B.torsGal n).ρ σ b)) :
    F.eval = muRep.toBr K n ((muRep K n).cochains.cls 2 z hz) := by
  rw [F.eval_right (P.clipR x y q hq) hx]
  change _ = HomologicalComplex.homologyMap (muRep.toUnits K n).cochains 2 _
  rw [CochainComplex.homologyMap_cls]
  apply F.delta_eq
  intro σ τ
  obtain ⟨b,hb,he⟩ := he σ τ
  rw [hf, clipR_d,← sub_add_cancel (Y τ) (τ • q - q), ← hb, smul_add, ← torsVal_rho,
    clip_shift, ← mul_smul, ← muRep.unit_add, ← sub_eq_add_neg, ← he]
  rfl

end

/-- Kummer images are mutually orthogonal. -/
theorem cup_kummer [CharZero K] [NeZero n]
    {x : (A.torsGal n).H1} {y : (B.torsGal n).H1}
    (hx : x ∈ (A.kummerMod n).range) (hy : y ∈ (B.kummerMod n).range) :
    (P.torsPair n).cup x y = 0 := by
  obtain ⟨x,rfl⟩ := H1.mk_surjective x
  obtain ⟨y,rfl⟩ := H1.mk_surjective y
  have hx0 := (A.kummerMod_exact n _).mpr hx
  rw [CRep.Hom.H1_mk] at hx0
  obtain ⟨q,hq⟩ := GS.exists_primitive (x := (B.galPts.ctorsIncl n).Z1 y)
    ((B.kummerMod_exact n _).mpr hy)
  change ∀ τ, B.torsVal (y τ) = _ at hq
  let d := P.clipR x 0 0 (fun σ => by rw [smul_zero,sub_self,smul_zero]; rfl)
  rw [Pair.cup_mk,← (muRep.toBr_injective K n).eq_iff, map_zero]
  refine Eq.trans ?_ ((d.d.eval_right d hx0).trans d.d.delta_self)
  symm
  apply P.eval_standard x 0 q (fun σ => by rw [← hq, GS.nsmul_torsVal]; rfl)
    d.d hx0 (fun _ => 0) (fun _ _ => 0)
  · intro σ τ
    refine (P.clipR_d ..).trans ?_
    rw [smul_zero,sub_self,muRep.unit_zero,one_smul]
  · intro σ τ
    refine ⟨-y τ, by rw [map_neg,hq,zero_sub], ?_⟩
    rw [map_neg,map_neg,sub_neg_eq_add,zero_add]
    rfl

variable [CharZero K] [Algebra K L] [NeZero n] (j : Ω K →ₐ[K] Ω L)
local notation "R" => GalAbs.restrict j
local notation "AL" => A.bc (algebraMap K L)
local notation "BL" => B.bc (algebraMap K L)
local notation "μ" => CRep.res (muRep K n) R

lemma evalOver_standard (x : (A.torsGal n).Z1) (y : B.galPts.Z1)
    (F : P.Bridge ((A.galPts.ctorsIncl n).Z1 x) y)
    (Y : GalAbs K → B.pts (Ω K)) (u : GalAbs K → GalAbs K → muRep K n)
    (hf : ∀ σ τ, F.app σ τ = muRep.unit (u σ τ) • P.clip (x σ) (σ • Y τ))
    (hx : H1.mk (A.galResZ1 j ((A.galPts.ctorsIncl n).Z1 x)) = 0)
    (q : (BL).pts (Ω L)) (hq : ∀ σ, n • (σ • q - q) = atZ (B.galResZ1 j y) σ)
    (z : (μ).cochains.X 2) (hz : (μ).cochains.d 2 (2+1) z = 0)
    (he : ∀ σ τ, ∃ b : B.torsGal n,
      B.toOver j (B.torsVal b) = B.toOver j (Y (R τ)) - (τ • q - q) ∧
      ev2 z σ τ = u (R σ) (R τ) - (P.torsPair n).map (x (R σ)) ((B.torsGal n).ρ (R σ) b)) :
    F.evalOver j = muRep.toBr L n ((muRep.along n j).H 2 ((μ).cochains.cls 2 z hz)) := by
  rw [F.evalOver_eq]
  let x' : ((AL).torsGal n).Z1 := mapZ1 R (A.resCtors n j).hom x
  let F' : (P.avOver L).Bridge (((AL).galPts.ctorsIncl n).Z1 x') (B.galResZ1 j y) := F.res j
  change F'.eval = muRep.toBr L n (HomologicalComplex.homologyMap (muRep.along n j).cochains 2 _)
  rw [CochainComplex.homologyMap_cls]
  apply (P.avOver L).eval_standard x' _ q hq F' hx
    (fun τ => B.toOver j (Y (R τ))) (fun σ τ => muRep.along n j (u (R σ) (R τ)))
  · intro σ τ
    change (F.res j).app σ τ = _
    rw [Bridge.res_app,hf,lift_smul,lift_clip,smul_toOver]
    rfl
  · intro σ τ
    obtain ⟨b,hb,he⟩ := he σ τ
    refine ⟨(B.resCtors n j).hom b,hb,?_⟩
    change muRep.along n j (ev2 z σ τ) = _ -
      ((P.avOver L).torsPair n).map ((A.resCtors n j).hom _) _
    rw [he,map_sub, ← P.torsPair_over]
    exact congrArg (fun t => _ - ((P.avOver L).torsPair n).map _ t)
      ((B.resCtors n j).hom.comm σ b)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext
