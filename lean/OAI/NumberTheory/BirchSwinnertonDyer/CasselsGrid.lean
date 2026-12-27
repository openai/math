module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.BiextSmooth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.GridMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrameGrid.Interchange

/-!
# Bridge calculus: grids and actions
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open _root_.CategoryTheory CategoryTheory

namespace FrameGrid

namespace Side
variable {E I J : Type} [AddCommGroup J] {idx : E → I} {proj : E → J}
    (s : Side idx proj) {x y z : E}

lemma idx_diff (e : idx x = idx y) : idx (s.diff x y) = idx x :=
  s.idx_add (e.trans (s.idx_neg y).symm)

lemma proj_diff (e : idx x = idx y) : proj (s.diff x y) = proj x - proj y := by
  rw [diff,s.proj_add (e.trans (s.idx_neg y).symm),s.proj_neg,sub_eq_add_neg]

@[simp] lemma coord_diff (i) (e : idx x = idx y) :
    s.coord i (s.diff x y) = s.coord i x - s.coord i y := by
  rw [diff,s.coord_add i (e.trans (s.idx_neg y).symm),s.coord_neg,sub_eq_add_neg]

lemma diff_add_cancel (e : idx x = idx y) : s.add (s.diff x y) y = x := by
  apply s.ext <;> simp [idx_add,idx_diff,e]

lemma add_diff_cancel (e : idx x = idx y) : s.diff (s.add x y) y = x := by
  apply s.ext <;> simp [idx_add,idx_diff,e]

lemma diff_add_cancel' (e : idx x = idx y) : s.add y (s.diff x y) = x := by
  apply s.ext <;> simp [idx_add,idx_diff,e]

lemma add_diff_cancel' (e : idx x = idx y) : s.diff (s.add x y) x = y := by
  apply s.ext <;> simp [idx_add,idx_diff,e]

lemma add_right_cancel (e : idx x = idx z) (f : idx y = idx z)
    (h : s.add x z = s.add y z) : x = y := by
  rw [← s.add_diff_cancel e,h,s.add_diff_cancel f]

lemma add_left_cancel (e : idx z = idx x) (f : idx z = idx y)
    (h : s.add z x = s.add z y) : x = y := by
  rw [← s.add_diff_cancel' e,h,s.add_diff_cancel' f]

lemma diff_diff (e : idx x = idx y) (f : idx y = idx z) :
    s.diff (s.diff x z) (s.diff y z) = s.diff x y := by
  apply s.ext <;> simp [idx_diff,e,f]

end Side

variable {R X Y : Type} [CommRing R] [AddCommGroup X] [AddCommGroup Y]
    (p : FrameGrid R X Y) {a b c d : p.E}

@[simp] lemma fst_h_diff (e : p.snd a = p.snd b) :
    p.fst (p.h.diff a b) = p.fst a - p.fst b := p.h.proj_diff e

@[simp] lemma snd_h_diff (e : p.snd a = p.snd b) :
    p.snd (p.h.diff a b) = p.snd a := p.h.idx_diff e

lemma h_diff_smul (r s : Rˣ) (e : p.snd a = p.snd b) :
    p.h.diff (r • a) (s • b) = (r / s) • p.h.diff a b := by
  apply p.h.ext_at (p.snd b) (by simp [e]) (by simp [e])
  simp [e,p.h_coord_smul]
  abel

lemma h_diff_smul_left (r : Rˣ) (e : p.snd a = p.snd b) :
    p.h.diff (r • a) b = r • p.h.diff a b := by
  simpa using p.h_diff_smul r 1 e

lemma h_diff_v_add (e : p.fst a = p.fst b) (f : p.fst c = p.fst d)
    (g : p.snd a = p.snd c) (k : p.snd b = p.snd d) :
    p.h.diff (p.v.add a b) (p.v.add c d) = p.v.add (p.h.diff a c) (p.h.diff b d) := by
  apply p.h.add_right_cancel (z := p.v.add c d)
    (by simp [e,f,g,k]) (by simp [e,f,g,k])
  rw [p.h.diff_add_cancel,← p.interchange,p.h.diff_add_cancel,p.h.diff_add_cancel] <;>
    simp [e,f,g,k]

@[simp] lemma snd_v_diff (e : p.fst a = p.fst b) :
    p.snd (p.v.diff a b) = p.snd a - p.snd b := p.v.proj_diff e

@[simp] lemma fst_v_diff (e : p.fst a = p.fst b) :
    p.fst (p.v.diff a b) = p.fst a := p.v.idx_diff e

lemma v_diff_smul (r s : Rˣ) (e : p.fst a = p.fst b) :
    p.v.diff (r • a) (s • b) = (r / s) • p.v.diff a b := by
  apply p.v.ext_at (p.fst b) (by simp [e]) (by simp [e])
  simp [e,p.v_coord_smul]
  abel

lemma v_diff_smul_left (r : Rˣ) (e : p.fst a = p.fst b) :
    p.v.diff (r • a) b = r • p.v.diff a b := by
  simpa using p.v_diff_smul r 1 e

lemma v_diff_h_add (e : p.snd a = p.snd b) (f : p.snd c = p.snd d)
    (g : p.fst a = p.fst c) (k : p.fst b = p.fst d) :
    p.v.diff (p.h.add a b) (p.h.add c d) = p.h.add (p.v.diff a c) (p.v.diff b d) := by
  exact p.flip.h_diff_v_add e f g k

lemma v_diff_h_diff (e : p.snd a = p.snd b) (f : p.snd c = p.snd d)
    (g : p.fst a = p.fst c) (k : p.fst b = p.fst d) :
    p.v.diff (p.h.diff a b) (p.h.diff c d) =
      p.h.diff (p.v.diff a c) (p.v.diff b d) := by
  apply p.v.add_right_cancel (z := p.h.diff c d)
    (by simp [e,f,g,k]) (by simp [e,f,g,k])
  rw [p.v.diff_add_cancel,← p.h_diff_v_add,p.v.diff_add_cancel,p.v.diff_add_cancel] <;>
    simp [e,f,g,k]

end FrameGrid

open Filter Topology

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.IsLocallyConstant.eval₂ {S X Y Z : Type*} [TopologicalSpace S]
    {x : S → X} {y : S → Y} (hx : IsLocallyConstant x) (hy : IsLocallyConstant y)
    (f : X → Y → Z) : IsLocallyConstant fun s => f (x s) (y s) :=
  (hx.prodMk hy).comp (Function.uncurry f)

variable {K L : Type} [Field K] [Field L]
local notation "Ω" => AlgebraicClosure

namespace GS

variable {G : GS K} [G.LocallyFiniteType]

/-- Value of cocycle as point. -/
def atZ (x : G.galPts.Z1) (σ : GalAbs K) := G.galPtsEquiv (x σ)

lemma atZ_mul (x : G.galPts.Z1) (σ τ : GalAbs K) :
    atZ x (σ * τ) = atZ x σ + σ • atZ x τ :=
  (congrArg G.galPtsEquiv (x.mul σ τ)).trans (map_add ..)

@[simp] lemma atZ_add (x x' : G.galPts.Z1) (σ) :
    atZ (x + x') σ = atZ x σ + atZ x' σ := rfl

lemma lc_atZ (x : G.galPts.Z1) : IsLocallyConstant (atZ x) :=
  ((IsLocallyConstant.iff_continuous _).mpr x.continuous).comp G.galPtsEquiv

/-- Map into points over the new geometric field. -/
def toOver [Algebra K L] (G : GS K) (j : Ω K →ₐ[K] Ω L) :
    G.pts (Ω K) →+ (G.bc (algebraMap K L)).pts (Ω L) :=
  G.mapPts j

omit [G.LocallyFiniteType] in
lemma smul_toOver [Algebra K L] (j : Ω K →ₐ[K] Ω L) (σ : GalAbs L) (x) :
    σ • G.toOver j x = G.toOver j (GalAbs.restrict j σ • x) :=
  (mapPts_galRestrict j G σ x).symm

lemma atZ_res [Algebra K L] (j : Ω K →ₐ[K] Ω L) (x : G.galPts.Z1) (σ : GalAbs L) :
    atZ (G.galResZ1 j x) σ = G.toOver j (atZ x (GalAbs.restrict j σ)) := rfl

lemma exists_primitive {x : G.galPts.Z1} (h : CRep.H1.mk x = 0) :
    ∃ b, ∀ σ, atZ x σ = σ • b - b := by
  obtain ⟨b,rfl⟩ := (CRep.H1.mk_eq_zero_iff x).mp h
  exact ⟨G.galPtsEquiv b, fun _ => rfl⟩

lemma exists_origin {x : G.galPts.Z1} (h : CRep.H1.mk x = 0) :
    ∃ t, G.IsOrigin x t := by
  obtain ⟨b,hb⟩ := exists_primitive h
  exact ⟨-b, fun σ => (hb σ).trans (by rw [smul_neg]; abel)⟩

end GS

lemma lc_orbit {S T : Type} [TopologicalSpace S] [MulAction (GalAbs K) T]
    (sm : ∀ t : T, ∀ᶠ g in 𝓝 (1 : GalAbs K), g • t = t)
    {g : S → GalAbs K} {t : S → T} (hg : Continuous g) (ht : IsLocallyConstant t) :
    IsLocallyConstant fun s => g s • t s := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun s => ?_
  have hc : Tendsto (fun u => (g s)⁻¹ * g u) (𝓝 s) (𝓝 1) := by
    simpa using! (continuous_const (y := (g s)⁻¹) |>.mul hg).tendsto s
  filter_upwards [ht.eventually_eq s, hc.eventually (sm (t s))] with u ht hu
  rw [ht]
  exact (inv_smul_eq_iff.mp ((mul_smul ..).symm.trans hu))

namespace Biext
open GS

variable {G H : GS K}
variable (P : Biext G H)

lemma lc_act [G.LocallyFiniteType] [H.LocallyFiniteType]
    {S : Type} [TopologicalSpace S] {g : S → GalAbs K} {t : S → P.geom.E}
    (hg : Continuous g) (ht : IsLocallyConstant t) :
    IsLocallyConstant fun s => P.act (g s) (t s) := by
  have := show AlgebraicGeometry.LocallyOfFiniteType P.space.model.obj.hom from
    inferInstanceAs (AlgebraicGeometry.LocallyOfFiniteType P.space.scheme.hom)
  exact lc_orbit (P.space.gal_eventually_smul P.space.model) hg ht

lemma act_mul (σ τ : GalAbs K) (x) : P.act (σ*τ) x = P.act σ (P.act τ x) :=
  mul_smul σ τ (show P.space.pts (Ω K) from x)

@[simp] lemma fst_act (σ x) : P.geom.fst (P.act σ x) = σ • P.geom.fst x :=
  P.fst_map ..

@[simp] lemma snd_act (σ x) : P.geom.snd (P.act σ x) = σ • P.geom.snd x :=
  P.snd_map ..

lemma act_smul (σ : GalAbs K) (r : (Ω K)ˣ) (x) :
    P.act σ (r • x) = (σ • r) • P.act σ x :=
  P.map_smul ..

lemma act_h (σ) {x y} (e : P.geom.snd x = P.geom.snd y) :
    P.act σ (P.geom.h.add x y) = P.geom.h.add (P.act σ x) (P.act σ y) :=
  P.map_h _ _ e

lemma act_h_neg (σ x) :
    P.act σ (P.geom.h.neg x) = P.geom.h.neg (P.act σ x) :=
  P.map_h_neg ..

lemma act_h_diff (σ) {x y} (e : P.geom.snd x = P.geom.snd y) :
    P.act σ (P.geom.h.diff x y) = P.geom.h.diff (P.act σ x) (P.act σ y) := by
  rw [FrameGrid.Side.diff, act_h _ _ (by simp [e]), act_h_neg]; rfl

lemma act_v (σ) {x y} (e : P.geom.fst x = P.geom.fst y) :
    P.act σ (P.geom.v.add x y) = P.geom.v.add (P.act σ x) (P.act σ y) :=
  P.map_v _ _ e

lemma act_v_neg (σ x) :
    P.act σ (P.geom.v.neg x) = P.geom.v.neg (P.act σ x) :=
  P.map_v_neg ..

lemma act_v_diff (σ) {x y} (e : P.geom.fst x = P.geom.fst y) :
    P.act σ (P.geom.v.diff x y) = P.geom.v.diff (P.act σ x) (P.act σ y) := by
  rw [FrameGrid.Side.diff, act_v _ _ (by simp [e]), act_v_neg]; rfl

variable [Algebra K L] (j : Ω K →ₐ[K] Ω L)

lemma lift_smul (r : (Ω K)ˣ) (x) :
    P.lift j (r • x) = Units.map j.toMonoidHom r • P.lift j x :=
  P.map_smul ..

lemma fst_lift (x) : (P.over L).geom.fst (P.lift j x) = G.toOver j (P.geom.fst x) :=
  P.fst_map ..

lemma snd_lift (x) : (P.over L).geom.snd (P.lift j x) = H.toOver j (P.geom.snd x) :=
  P.snd_map ..

lemma lift_h {x y} (e : P.geom.snd x = P.geom.snd y) :
    P.lift j (P.geom.h.add x y) = (P.over L).geom.h.add (P.lift j x) (P.lift j y) :=
  P.map_h _ _ e

lemma lift_h_neg (x) :
    P.lift j (P.geom.h.neg x) = (P.over L).geom.h.neg (P.lift j x) :=
  P.map_h_neg ..

lemma lift_h_diff {x y} (e : P.geom.snd x = P.geom.snd y) :
    P.lift j (P.geom.h.diff x y) = (P.over L).geom.h.diff (P.lift j x) (P.lift j y) := by
  rw [FrameGrid.Side.diff, lift_h _ _ (by simp [e]), lift_h_neg]; rfl

lemma lift_v {x y} (e : P.geom.fst x = P.geom.fst y) :
    P.lift j (P.geom.v.add x y) = (P.over L).geom.v.add (P.lift j x) (P.lift j y) :=
  P.map_v _ _ e

lemma lift_v_neg (x) :
    P.lift j (P.geom.v.neg x) = (P.over L).geom.v.neg (P.lift j x) :=
  P.map_v_neg ..

lemma lift_v_diff {x y} (e : P.geom.fst x = P.geom.fst y) :
    P.lift j (P.geom.v.diff x y) = (P.over L).geom.v.diff (P.lift j x) (P.lift j y) := by
  rw [FrameGrid.Side.diff, lift_v _ _ (by simp [e]), lift_v_neg]; rfl


lemma act_lift (σ : GalAbs L) (x) :
    (P.over L).act σ (P.lift j x) = P.lift j (P.act (GalAbs.restrict j σ) x) := by
  change P.space.mapPts (σ.restrictScalars K).toAlgHom (P.space.mapPts j x) =
    P.space.mapPts j (P.space.mapPts (GalAbs.restrict j σ).toAlgHom x)
  rw [Sch.mapPts_mapPts, Sch.mapPts_mapPts]
  exact congrArg (P.space.mapPts · x) (AlgHom.ext fun z => (GalAbs.restrict_apply j σ z).symm)
end Biext

namespace Biext
open GS

variable {G H : GS K}
namespace Bridge
variable [G.LocallyFiniteType] [H.LocallyFiniteType]
    {P : Biext G H} {x : G.galPts.Z1} {y : H.galPts.Z1}
variable (F : P.Bridge x y)

@[simp] lemma fst_app (σ τ) : P.geom.fst (F.app σ τ) = atZ x σ := F.fst ..

@[simp] lemma snd_app (σ τ) : P.geom.snd (F.app σ τ) = σ • atZ y τ := F.snd ..

lemma lc_app {S : Type*} [TopologicalSpace S] {g h : S → GalAbs K}
    (hg : Continuous g) (hh : Continuous h) :
    IsLocallyConstant fun s => F.app (g s) (h s) :=
  F.lc.comp_continuous (hg.prodMk hh)

variable [Algebra K L] (j : Ω K →ₐ[K] Ω L)

def res : (P.over L).Bridge (G.galResZ1 j x) (H.galResZ1 j y) where
  app σ τ := P.lift j (F.app (GalAbs.restrict j σ) (GalAbs.restrict j τ))
  fst := by intro σ τ; rw [fst_lift,fst_app]; rfl
  snd := by intro σ τ; rw [snd_lift,snd_app,← smul_toOver]; rfl
  lc := (F.lc_app ((GalAbs.restrict j).continuous.comp continuous_fst)
    ((GalAbs.restrict j).continuous.comp continuous_snd)).comp _
  closed := by
    intro σ τ ρ
    rw [map_mul,map_mul,act_lift,← lift_h_diff,← lift_v_diff,F.closed] <;> simp [mul_smul]

lemma res_app (σ τ) :
    (F.res j).app σ τ = P.lift j (F.app (GalAbs.restrict j σ) (GalAbs.restrict j τ)) := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.Bridge
