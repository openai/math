module

public import OAI.NumberTheory.BirchSwinnertonDyer.CasselsGrid

/-!
# Boundary bridges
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

variable (P x y) in
/-- Data trivializing x on the left. -/
structure LData (t : G.pts (Ω K)) where
  origin (σ) : atZ x σ = t - σ • t
  app : GalAbs K → P.geom.E
  lc : IsLocallyConstant app
  fst (σ) : P.geom.fst (app σ) = t
  snd (σ) : P.geom.snd (app σ) = atZ y σ

variable (P x y) in
/-- Data trivializing y on the right. -/
structure RData (b : H.pts (Ω K)) where
  cob (σ) : atZ y σ = σ • b - b
  app : GalAbs K → P.geom.E
  lc : IsLocallyConstant app
  fst (σ) : P.geom.fst (app σ) = atZ x σ
  snd (σ) : P.geom.snd (app σ) = σ • b

attribute [simp] LData.fst LData.snd RData.fst RData.snd

variable {t : G.pts (Ω K)} {b : H.pts (Ω K)}
variable (u : P.LData x y t) (v : P.RData x y b)

variable (P y) in
def LData.pick (ht : G.IsOrigin x t) : P.LData x y t where
  origin := ht
  app σ := P.pick t (atZ y σ)
  lc := (lc_atZ y).comp (P.pick t)
  fst := by simp
  snd := by simp

variable (P x) in
def RData.pick (hb : ∀ σ, atZ y σ = σ • b - b) : P.RData x y b where
  cob := hb
  app σ := P.pick (atZ x σ) (σ • b)
  lc := (lc_atZ x).eval₂
    (lc_orbit H.gal_eventually_smul continuous_id (IsLocallyConstant.const b)) P.pick
  fst := by simp
  snd := by simp

def LData.d : P.Bridge x y where
  app σ τ := P.geom.h.diff (P.geom.v.diff (u.app (σ*τ)) (u.app σ)) (P.act σ (u.app τ))
  lc := ((u.lc.comp_continuous continuous_mul).eval₂ (u.lc.comp_continuous continuous_fst) _)
    |>.eval₂ (P.lc_act continuous_fst (u.lc.comp_continuous continuous_snd)) _
  fst := by
    intro σ τ
    change _ = atZ x σ
    simp [atZ_mul,u.origin]
  snd := by
    intro σ τ
    change _ = σ • atZ y τ
    simp [atZ_mul]
  closed := by
    intro σ τ ρ
    rw [act_h_diff,act_v_diff,← act_mul,P.geom.h.diff_diff,P.geom.v_diff_h_diff,
      P.geom.v.diff_diff,mul_assoc] <;> simp [atZ_mul,mul_smul,smul_add]

def RData.d : P.Bridge x y where
  app σ τ := P.geom.v.diff (P.geom.h.diff (v.app (σ*τ)) (P.act σ (v.app τ))) (v.app σ)
  lc := ((v.lc.comp_continuous continuous_mul).eval₂
    (P.lc_act continuous_fst (v.lc.comp_continuous continuous_snd)) _)
    |>.eval₂ (v.lc.comp_continuous continuous_fst) _
  fst := by
    intro σ τ
    change _ = atZ x σ
    simp [atZ_mul,mul_smul]
  snd := by
    intro σ τ
    change _ = σ • atZ y τ
    rw [v.cob]
    simp [atZ_mul,mul_smul,smul_sub]
  closed := by
    intro σ τ ρ
    rw [act_v_diff,act_h_diff,← act_mul,← P.geom.v_diff_h_diff,P.geom.h.diff_diff,
      P.geom.v.diff_diff,mul_assoc] <;> simp [atZ_mul,mul_smul,smul_add]

lemma LData.d_app (σ τ) :
    u.d.app σ τ = P.geom.h.diff (P.geom.v.diff (u.app (σ*τ)) (u.app σ)) (P.act σ (u.app τ)) := rfl

lemma RData.d_app (σ τ) :
    v.d.app σ τ = P.geom.v.diff (P.geom.h.diff (v.app (σ*τ)) (P.act σ (v.app τ))) (v.app σ) := rfl


@[ext] lemma Bridge.ext {F F' : P.Bridge x y} (e : ∀ σ τ, F.app σ τ = F'.app σ τ) : F = F' := by
  have := funext fun σ => funext (e σ)
  cases F; cases F'; congr

/-- Agreement of boundary bridges. -/
lemma RData.same (ht : G.IsOrigin x t) : ∃ u : P.LData x y t, u.d = v.d := by
  change ∀ σ, atZ x σ = _ at ht
  let e := P.pick t b
  have he : P.geom.fst e = t := by simp [e]
  have hs : P.geom.snd e = b := by simp [e]
  let u : P.LData x y t :=
    { origin := ht
      app := fun σ => P.geom.v.diff (P.geom.h.add (v.app σ) (P.act σ e)) e
      lc := (v.lc.eval₂ (P.lc_act continuous_id (.const e)) _).eval₂ (.const _) _
      fst := by intro σ; simp [ht,he,hs]
      snd := by intro σ; simp [ht,he,hs,v.cob] }
  refine ⟨u, ?_⟩
  ext σ τ
  rw [LData.d_app,RData.d_app]
  dsimp only [u]
  rw [P.geom.v.diff_diff,act_v_diff,act_h,← act_mul,← P.geom.v_diff_h_diff,
    P.geom.h.add_diff_cancel]
  · congr 1
    apply P.geom.h.ext <;> simp [mul_smul,hs]
  all_goals simp [ht,he,hs,mul_smul,smul_sub]


lemma LData.twist_eq_iff (F : P.Bridge x y) (σ τ) (r : (Ω K)ˣ) :
    P.geom.twist (F.app σ τ) (u.app σ) (P.act σ (u.app τ)) = r • u.app (σ*τ) ↔
    F.app σ τ = r • u.d.app σ τ := by
  unfold FrameGrid.twist
  rw [LData.d_app,← P.geom.h_diff_smul_left,← P.geom.v_diff_smul_left]
  · constructor
    · intro h
      rw [← h,P.geom.v.add_diff_cancel',P.geom.h.add_diff_cancel] <;> simp [u.origin]
    · intro h
      rw [h,P.geom.h.diff_add_cancel,P.geom.v.diff_add_cancel'] <;> simp [atZ_mul]
  all_goals simp [atZ_mul]

lemma Bridge.factors_iff (F : P.Bridge x y) (z) :
    P.Factors x y F.app t z ↔
    ∃ u : P.LData x y t, ∀ σ τ, F.app σ τ = z σ τ • u.d.app σ τ := by
  constructor
  · rintro ⟨ho,u,hu,hf,hs,ht⟩
    exact ⟨⟨ho,u,hu,hf,hs⟩, fun σ τ => (LData.twist_eq_iff ..).mp (ht σ τ)⟩
  · rintro ⟨u,hu⟩
    exact ⟨u.origin,u.app,u.lc,u.fst,u.snd,fun σ τ => (u.twist_eq_iff ..).mpr (hu σ τ)⟩

section Restriction
variable [Algebra K L] (j : Ω K →ₐ[K] Ω L)

def LData.res :
    (P.over L).LData (G.galResZ1 j x) (H.galResZ1 j y) (G.toOver j t) where
  origin := by intro σ; rw [smul_toOver,atZ_res,u.origin,map_sub]
  app σ := P.lift j (u.app (GalAbs.restrict j σ))
  lc := (u.lc.comp_continuous (GalAbs.restrict j).continuous).comp _
  fst := by intro σ; rw [fst_lift,u.fst]
  snd := by intro σ; rw [snd_lift,u.snd,atZ_res]

lemma LData.res_app (σ) :
    (u.res j).app σ = P.lift j (u.app (GalAbs.restrict j σ)) := rfl

lemma LData.res_d : u.d.res j = (u.res j).d := by
  ext σ τ
  rw [Bridge.res_app,d_app,d_app,res_app,res_app,res_app,lift_h_diff,lift_v_diff,act_lift,
    map_mul] <;> simp [atZ_mul]

def RData.res :
    (P.over L).RData (G.galResZ1 j x) (H.galResZ1 j y) (H.toOver j b) where
  cob := by intro σ; rw [smul_toOver,atZ_res,v.cob,map_sub]
  app σ := P.lift j (v.app (GalAbs.restrict j σ))
  lc := (v.lc.comp_continuous (GalAbs.restrict j).continuous).comp _
  fst := by intro σ; rw [fst_lift,v.fst,atZ_res]
  snd := by intro σ; rw [snd_lift,v.snd,smul_toOver]

lemma RData.res_app (σ) :
    (v.res j).app σ = P.lift j (v.app (GalAbs.restrict j σ)) := rfl

lemma RData.res_d : v.d.res j = (v.res j).d := by
  ext σ τ
  rw [Bridge.res_app,d_app,d_app,res_app,res_app,res_app,lift_v_diff,lift_h_diff,act_lift,
    map_mul] <;> simp [atZ_mul,mul_smul]

end Restriction

section Add

variable {x' : G.galPts.Z1} {y' : H.galPts.Z1} {t' : G.pts (Ω K)}

private lemma diff_add_add {E I J : Type} [AddCommGroup J] {idx : E → I} {proj : E → J}
    (s : FrameGrid.Side idx proj) {a b c d : E} (e : idx a = idx b) (f : idx b = idx c)
    (g : idx c = idx d) :
    s.diff (s.add a b) (s.add c d) = s.add (s.diff a c) (s.diff b d) := by
  apply s.ext <;> simp [s.idx_diff, s.idx_add, e, f, g]
  intros
  abel

namespace Bridge
variable (F : P.Bridge x y)

def hadd (F' : P.Bridge x' y) : P.Bridge (x + x') y where
  app σ τ := P.geom.h.add (F.app σ τ) (F'.app σ τ)
  fst := by intro σ τ; change _ = atZ (x+x') σ; simp
  snd := by intro σ τ; change _ = σ • atZ y τ; simp
  lc := F.lc.eval₂ F'.lc _
  closed := by
    intro σ τ ρ
    rw [act_h,diff_add_add,P.geom.v_diff_h_add,F.closed,F'.closed] <;> simp [mul_smul]

lemma hadd_app (F' : P.Bridge x' y) (σ τ) :
    (F.hadd F').app σ τ = P.geom.h.add (F.app σ τ) (F'.app σ τ) := rfl

def vadd (F' : P.Bridge x y') : P.Bridge x (y + y') where
  app σ τ := P.geom.v.add (F.app σ τ) (F'.app σ τ)
  fst := by intro σ τ; change _ = atZ x σ; simp
  snd := by intro σ τ; change _ = σ • atZ (y+y') τ; simp [smul_add]
  lc := F.lc.eval₂ F'.lc _
  closed := by
    intro σ τ ρ
    rw [act_v,P.geom.h_diff_v_add,diff_add_add,F.closed,F'.closed] <;> simp [mul_smul]

lemma vadd_app (F' : P.Bridge x y') (σ τ) :
    (F.vadd F').app σ τ = P.geom.v.add (F.app σ τ) (F'.app σ τ) := rfl

end Bridge

namespace LData

def hadd (u' : P.LData x' y t') : P.LData (x+x') y (t+t') where
  origin σ := by rw [atZ_add,u.origin,u'.origin,smul_add]; abel
  app σ := P.geom.h.add (u.app σ) (u'.app σ)
  lc := u.lc.eval₂ u'.lc _
  fst := by simp
  snd := by simp

lemma d_hadd (u' : P.LData x' y t') :
    (u.hadd u').d = u.d.hadd u'.d := by
  ext σ τ
  simp only [d_app, hadd, Bridge.hadd_app]
  rw [act_h,P.geom.v_diff_h_add,diff_add_add] <;> simp [atZ_mul]

def vadd (u' : P.LData x y' t) : P.LData x (y+y') t where
  origin := u.origin
  app σ := P.geom.v.add (u.app σ) (u'.app σ)
  lc := u.lc.eval₂ u'.lc _
  fst := by simp
  snd := by simp

lemma d_vadd (u' : P.LData x y' t) :
    (u.vadd u').d = u.d.vadd u'.d := by
  ext σ τ
  simp only [d_app, vadd, Bridge.vadd_app]
  rw [act_v,diff_add_add,P.geom.h_diff_v_add] <;> simp [atZ_mul]

end LData
end Add

/-! ## Scale a trivialization

If v = a u, then d u = (d a) d v (the inverse is important).
-/

namespace LData

def scale (a : GalAbs K → (Ω K)ˣ) (h : IsLocallyConstant a) : P.LData x y t where
  origin := u.origin
  app σ := a σ • u.app σ
  lc := h.eval₂ u.lc _
  fst := by simp
  snd := by simp

lemma scaled {a : GalAbs K → (Ω K)ˣ} (u' : P.LData x y t)
    (he : ∀ σ, u'.app σ = a σ • u.app σ) (σ τ) :
    (σ • a τ / a (σ*τ) * a σ) • u'.d.app σ τ = u.d.app σ τ := by
  simp only [d_app,he]
  rw [act_smul,P.geom.v_diff_smul,P.geom.h_diff_smul,← mul_smul]
  · have h (r s t : (Ω K)ˣ) : r/s*t*(s/t/r) = 1 := by
      rw [div_mul_eq_mul_div r,div_div,mul_comm t r,div_mul_div_cancel]; simp
    rw [h,one_smul]
  all_goals simp [atZ_mul]
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.LData
