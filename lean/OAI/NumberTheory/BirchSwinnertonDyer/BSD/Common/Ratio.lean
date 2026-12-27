module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Boundary

/-!
# Ratios of bridges
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory

namespace CRep

variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : CRep R G}

private lemma d_two (f : M.Cochain 2) (x) :
    M.d 2 f x = M.ρ (x 0) (f ![x 1,x 2]) - f ![x 0*x 1,x 2] +
      f ![x 0,x 1*x 2] - f ![x 0,x 1] := by
  rw [d_apply, Simplex.δ, Fin.sum_univ_four]
  let y := walk 1 x
  have a := congrFun (steps_walk 1 x) 0
  have b := congrFun (steps_walk 1 x) 1
  have c := congrFun (steps_walk 1 x) 2
  change y 0 * (y 1)⁻¹ = _ at a
  change y 1 * (y 2)⁻¹ = _ at b
  change y 2 * (y 3)⁻¹ = _ at c
  have h₀ : steps (y ∘ (0 : Fin 4).succAbove) = ![x 1,x 2] := by
    ext i; fin_cases i
    · exact b
    · exact c
  have h₁ : steps (y ∘ (1 : Fin 4).succAbove) = ![x 0*x 1,x 2] := by
    ext i; fin_cases i
    · change y 0 * (y 2)⁻¹ = x 0 * x 1
      rw [← a,← b,mul_assoc,inv_mul_cancel_left]
    · exact c
  have h₂ : steps (y ∘ (2 : Fin 4).succAbove) = ![x 0,x 1*x 2] := by
    ext i; fin_cases i
    · exact a
    · change y 1 * (y 3)⁻¹ = x 1 * x 2
      rw [← b,← c,mul_assoc,inv_mul_cancel_left]
  have h₃ : steps (y ∘ (3 : Fin 4).succAbove) = ![x 0,x 1] := by
    ext i; fin_cases i
    · exact a
    · exact b
  rw [h₀,h₁,h₂,h₃]
  have e : (walk 1 x 1)⁻¹ = x 0 := by simpa [y] using a
  simp [e, sub_eq_add_neg]

/-- Evaluation of a 1-cochain. -/
def ev1 (f : M.cochains.X 1) (g : G) : M := f (fun _ => g)

/-- Evaluation of a 2-cochain. -/
def ev2 (f : M.cochains.X 2) (g h : G) : M := f ![g,h]

lemma ext1 {f f' : M.cochains.X 1} (h : ∀ g, ev1 f g = ev1 f' g) : f = f' := by
  refine ContinuousMap.ext fun x => ?_
  rw [show x = fun _ => x 0 by ext i; fin_cases i; rfl]
  exact h _

lemma ext2 {f f' : M.cochains.X 2} (h : ∀ g k, ev2 f g k = ev2 f' g k) : f = f' := by
  refine ContinuousMap.ext fun x => ?_
  rw [show x = ![x 0,x 1] by ext i; fin_cases i <;> rfl]
  exact h _ _

lemma ev2_d (f : M.cochains.X 1) (g h) :
    ev2 (M.cochains.d 1 2 f) g h = M.ρ g (ev1 f h) - ev1 f (g*h) + ev1 f g := by
  rw [show M.cochains.d 1 2 = _ from M.cochains_d 1]
  exact d_one f ![g,h]

lemma cycle2_iff (f : M.cochains.X 2) :
    M.cochains.d 2 (2+1) f = 0 ↔
    ∀ g h k, M.ρ g (ev2 f h k) - ev2 f (g*h) k + ev2 f g (h*k) - ev2 f g h = 0 := by
  rw [show M.cochains.d 2 (2+1) = _ from M.cochains_d 2]
  constructor
  · intro e g h k
    exact (d_two f ![g,h,k]).symm.trans
      (congrArg (fun z : M.Cochain (2+1) => z ![g,h,k]) e)
  · intro e
    exact ContinuousMap.ext fun x => (d_two f x).trans (e ..)

/-- Construct a 1-cochain from a locally constant function. -/
def chain1 (f : G → M) (hf : IsLocallyConstant f) : M.cochains.X 1 :=
  (⟨_,hf.continuous.comp (continuous_apply (0 : Fin 1))⟩ : M.Cochain 1)

lemma ev1_chain1 (f : G → M) (hf) (g) : ev1 (chain1 f hf) g = f g := rfl

def chain2 (f : G → G → M) (hf : IsLocallyConstant (Function.uncurry f)) : M.cochains.X 2 :=
  (⟨_,hf.continuous.comp ((continuous_apply (0 : Fin 2)).prodMk
    (continuous_apply 1))⟩ : M.Cochain 2)

lemma ev2_chain2 (f : G → G → M) (hf) (g h) : ev2 (chain2 f hf) g h = f g h := rfl

lemma lc_ev1 [DiscreteTopology M] (f : M.cochains.X 1) : IsLocallyConstant (ev1 f) :=
  (IsLocallyConstant.iff_continuous _).mpr
    (ContinuousMap.continuous f |>.comp (continuous_pi fun _ => continuous_id))

lemma lc_ev2 [DiscreteTopology M] (f : M.cochains.X 2) :
    IsLocallyConstant (Function.uncurry (ev2 f)) :=
  (IsLocallyConstant.iff_continuous _).mpr
    (ContinuousMap.continuous f |>.comp (show Continuous (fun s : G × G => ![s.1,s.2]) from
      continuous_pi fun i => by fin_cases i; exact continuous_fst; exact continuous_snd))

end CRep

variable {K L : Type} [Field K] [Field L]
local notation "Ω" => AlgebraicClosure

namespace Br

open CRep

/-- Unit value. -/
def uv2 (z : (unitsRep K).cochains.X 2) (σ τ : GalAbs K) : (Ω K)ˣ := Additive.toMul (ev2 z σ τ)

def uv1 (z : (unitsRep K).cochains.X 1) (σ : GalAbs K) : (Ω K)ˣ := Additive.toMul (ev1 z σ)

abbrev unitC (K : Type) [Field K] := (unitsRep K).cochains

lemma uv2_d (z : (unitC K).X 1) (σ τ) :
    uv2 ((unitC K).d 1 2 z) σ τ = (σ • uv1 z τ) / uv1 z (σ*τ) * uv1 z σ :=
  congrArg Additive.toMul (ev2_d z σ τ)

lemma ext_uv2 {z z' : (unitC K).X 2} (h : ∀ σ τ, uv2 z σ τ = uv2 z' σ τ) : z = z' :=
  ext2 h

lemma uv2_add (z z' : (unitC K).X 2) (σ τ) :
    uv2 (z+z') σ τ = uv2 z σ τ * uv2 z' σ τ := rfl

lemma uv_cycle2 (z : (unitC K).X 2) (h : ∀ σ τ ρ,
    uv2 z (σ*τ) ρ / (σ • uv2 z τ ρ) = uv2 z σ (τ*ρ) / uv2 z σ τ) : (unitC K).d 2 (2+1) z = 0 := by
  rw [cycle2_iff]
  intro σ τ ρ
  have e : ev2 z (σ*τ) ρ - (unitsRep K).ρ σ (ev2 z τ ρ) =
      ev2 z σ (τ*ρ) - ev2 z σ τ := h σ τ ρ
  rw [add_sub_assoc,← e,sub_add_sub_cancel,sub_self]

end Br

namespace Biext
open GS

variable {G H : GS K}
variable [G.LocallyFiniteType] [H.LocallyFiniteType]
    {P : Biext G H} {x : G.galPts.Z1} {y : H.galPts.Z1}
namespace Bridge
open Br CRep

variable (F D E : P.Bridge x y)

def ratioZ : (unitC K).X 2 :=
  chain2 (fun σ τ => Additive.ofMul (P.geom.ratio (F.app σ τ) (D.app σ τ)))
    (F.lc.eval₂ D.lc (fun a b => Additive.ofMul (P.geom.ratio a b)))

lemma ratioZ_smul (σ τ) :
    uv2 (F.ratioZ D) σ τ • D.app σ τ = F.app σ τ :=
  P.geom.ratio_smul (by simp) (by simp)

lemma ratioZ_eq (z : (unitC K).X 2) (h : ∀ σ τ, F.app σ τ = uv2 z σ τ • D.app σ τ) :
    F.ratioZ D = z :=
  ext_uv2 fun σ τ => (P.geom.eq_ratio _ (h σ τ).symm).symm

lemma cycle : (unitC K).d 2 (2+1) (F.ratioZ D) = 0 := by
  apply uv_cycle2
  intro σ τ ρ
  have e := F.closed σ τ ρ
  simp only [← F.ratioZ_smul D,act_smul] at e
  rw [P.geom.h_diff_smul,P.geom.v_diff_smul,D.closed] at e
  · exact P.geom.smul_injective _ e
  all_goals simp [mul_smul]

def delta : Br K := (unitC K).cls 2 _ (F.cycle D)

lemma delta_eq (z : (unitC K).X 2) (hz : (unitC K).d 2 (2+1) z = 0)
    (h : ∀ σ τ, F.app σ τ = uv2 z σ τ • D.app σ τ) :
    F.delta D = (unitC K).cls 2 z hz :=
  CochainComplex.cls_congr _ _ (F.ratioZ_eq D z h)

lemma add_delta : F.delta D + D.delta E = F.delta E := by
  unfold delta
  rw [← CochainComplex.cls_add]
  symm
  apply delta_eq
  intro σ τ
  rw [uv2_add,mul_smul,ratioZ_smul,ratioZ_smul]

lemma delta_self : F.delta F = 0 :=
  (left_eq_add.mp (F.add_delta F F).symm)

lemma delta_res [Algebra K L] (j : Ω K →ₐ[K] Ω L) :
    (F.res j).delta (D.res j) = Br.res j (F.delta D) := by
  unfold delta
  rw [Br.res_apply,CochainComplex.homologyMap_cls,CochainComplex.homologyMap_cls]
  apply delta_eq
  intro σ τ
  rw [res_app,res_app,← F.ratioZ_smul D,lift_smul]
  rfl

lemma delta_hadd {x' : G.galPts.Z1} (F' D' : P.Bridge x' y) :
    (F.hadd F').delta (D.hadd D') = F.delta D + F'.delta D' := by
  unfold delta
  rw [← CochainComplex.cls_add]
  apply delta_eq
  intro σ τ
  rw [uv2_add,hadd_app,hadd_app,← F.ratioZ_smul D,← F'.ratioZ_smul D',
      P.geom.h_add_smul (e := by simp)]

lemma delta_vadd {y' : H.galPts.Z1} (F' D' : P.Bridge x y') :
    (F.vadd F').delta (D.vadd D') = F.delta D + F'.delta D' := by
  unfold delta
  rw [← CochainComplex.cls_add]
  apply delta_eq
  intro σ τ
  rw [uv2_add,vadd_app,vadd_app,← F.ratioZ_smul D,← F'.ratioZ_smul D',
      P.geom.v_add_smul (e := by simp)]

variable {t : G.pts (Ω K)} (u u' : P.LData x y t)

lemma delta_d_zero : u.d.delta u'.d = 0 := by
  rw [delta,CochainComplex.cls_eq_zero_iff' _ 2 1 rfl]
  let a σ := P.geom.ratio (u'.app σ) (u.app σ)
  let z : (unitC K).X 1 := chain1 (fun σ => Additive.ofMul (a σ))
    (u'.lc.eval₂ u.lc (fun x y => Additive.ofMul (P.geom.ratio x y)))
  refine ⟨z, (ratioZ_eq _ _ _ ?_).symm⟩
  intro σ τ
  rw [uv2_d]
  exact (u.scaled (a := a) u' (fun σ => (P.geom.ratio_smul (by simp) (by simp)).symm) σ τ).symm

lemma delta_d : F.delta u.d = F.delta u'.d := by
  rw [← F.add_delta u.d u'.d,delta_d_zero,add_zero]

lemma factors_iff_delta (z : (unitC K).X 2) (hz : (unitC K).d 2 (2+1) z = 0) :
    P.Factors x y F.app t (uv2 z) ↔ (unitC K).cls 2 z hz = F.delta u.d := by
  rw [F.factors_iff]
  constructor
  · rintro ⟨w,h⟩
    rw [F.delta_d u w]
    exact (F.delta_eq _ z hz h).symm
  · rw [delta,← sub_eq_zero,← CochainComplex.cls_sub,CochainComplex.cls_eq_zero_iff' _ 2 1 rfl]
    rintro ⟨a,ha⟩
    have h : IsLocallyConstant (uv1 a) := (lc_ev1 a).comp Additive.toMul
    let w := u.scale (uv1 a) h
    refine ⟨w, fun σ τ => ?_⟩
    have hw : uv2 ((unitC K).d 1 2 a) σ τ • w.d.app σ τ = u.d.app σ τ := by
      rw [uv2_d]
      exact u.scaled w (fun _ => rfl) σ τ
    have he : z = F.ratioZ u.d + (unitC K).d 1 2 a := by rw [ha]; abel
    rw [he,uv2_add,mul_smul,hw,ratioZ_smul]

variable {b : H.pts (Ω K)} (v : P.RData x y b)

lemma delta_l_r : F.delta u.d = F.delta v.d := by
  obtain ⟨w,e⟩ := v.same u.origin
  rw [F.delta_d u w,e]

/-- When x and y trivialize, the class measured by the bridge. -/
def eval : Br K :=
  Classical.epsilon fun b =>
    ∃ t, ∃ (z : (unitC K).X 2) (h : (unitC K).d 2 (2+1) z = 0),
      (unitC K).cls 2 z h = b ∧ P.Factors x y F.app t (uv2 z)

lemma eval_right (hx : CRep.H1.mk x = 0) : F.eval = F.delta v.d := by
  let Pairs (b : Br K) :=
    ∃ t, ∃ (z : (unitC K).X 2) (h : (unitC K).d 2 (2+1) z = 0),
      (unitC K).cls 2 z h = b ∧ P.Factors x y F.app t (uv2 z)
  have hex : ∃ b, Pairs b := by
    obtain ⟨t,ht⟩ := exists_origin hx
    let w := LData.pick P y ht
    exact ⟨F.delta w.d,t,_,F.cycle w.d,rfl,(F.factors_iff_delta w ..).mpr rfl⟩
  have h : Pairs F.eval := Classical.epsilon_spec hex
  obtain ⟨t,z,hz,e,hf⟩ := h
  let w := LData.pick P y hf.1
  rw [← F.delta_l_r w v,← e]
  exact (F.factors_iff_delta w ..).mp hf

variable (hx : CRep.H1.mk x = 0) (hy : CRep.H1.mk y = 0)
include hx hy

lemma eval_left : F.eval = F.delta u.d := by
  obtain ⟨b,hb⟩ := exists_primitive hy
  rw [F.eval_right (RData.pick P x hb) hx, F.delta_l_r u (RData.pick P x hb)]

lemma factors_iff_eval (ht : G.IsOrigin x t)
    (z : (unitC K).X 2) (hz : (unitC K).d 2 (2+1) z = 0) :
    P.Factors x y F.app t (uv2 z) ↔ (unitC K).cls 2 z hz = F.eval := by
  rw [F.eval_left (LData.pick P y ht) hx hy]
  exact F.factors_iff_delta ..

lemma eval_sub : F.eval - D.eval = F.delta D := by
  obtain ⟨b,hb⟩ := exists_primitive hy
  let w := RData.pick P x hb
  rw [F.eval_right w hx,D.eval_right w hx,sub_eq_iff_eq_add,add_delta]

lemma eval_hadd {x' x'' : G.galPts.Z1} (F' : P.Bridge x' y) (F'' : P.Bridge x'' y)
    (hx' : CRep.H1.mk x' = 0) (he : x'' = x + x')
    (h : ∀ σ τ, F''.app σ τ = P.geom.h.add (F.app σ τ) (F'.app σ τ)) :
    F''.eval = F.eval + F'.eval := by
  subst x''
  have ef : F'' = F.hadd F' := ext h
  obtain ⟨t,ht⟩ := exists_origin hx
  obtain ⟨t',ht'⟩ := exists_origin hx'
  let w := LData.pick P y ht
  let w' := LData.pick P y ht'
  rw [F''.eval_left (w.hadd w') (by rw [map_add,hx,hx',add_zero]) hy,
    F.eval_left w hx hy,F'.eval_left w' hx' hy,ef,w.d_hadd,delta_hadd]

lemma eval_vadd {y' y'' : H.galPts.Z1} (F' : P.Bridge x y') (F'' : P.Bridge x y'')
    (hy' : CRep.H1.mk y' = 0) (he : y'' = y + y')
    (h : ∀ σ τ, F''.app σ τ = P.geom.v.add (F.app σ τ) (F'.app σ τ)) :
    F''.eval = F.eval + F'.eval := by
  subst y''
  have ef : F'' = F.vadd F' := ext h
  obtain ⟨t,ht⟩ := exists_origin hx
  let w := LData.pick P y ht
  let w' := LData.pick P y' ht
  rw [F''.eval_left (w.vadd w') hx (by rw [map_add,hy,hy',add_zero]),
    F.eval_left w hx hy,F'.eval_left w' hx hy',ef,w.d_vadd,delta_vadd]

omit hx hy
variable [Algebra K L] (j : Ω K →ₐ[K] Ω L)

lemma evalOver_eq : F.evalOver j = (F.res j).eval := rfl

lemma gauge_iff_eval (hx : CRep.H1.mk (G.galResZ1 j x) = 0)
    (hy : CRep.H1.mk (H.galResZ1 j y) = 0) (χ : Br.Char L) (a : Lˣ) {t}
    (ht : (G.bc _).IsOrigin (G.galResZ1 j x) t) :
    F.Gauge j t χ.val a ↔ χ.symbol a = F.evalOver j :=
  (F.res j).factors_iff_eval hx hy ht _ (χ.d_cycle a)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.Bridge
