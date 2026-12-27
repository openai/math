module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.LowDegree
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.SES

/-!
# Cup product in bidegree (1,1)

For an equivariant jointly continuous bilinear pairing `P` on continuous
representations, `P.cup` pairs concrete H¹ into H². We realize it
as the connecting map of the coefficient extension classified by
the first cocycle (via P).
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
namespace CRep

open _root_.CategoryTheory CategoryTheory Function

variable {R G G' : Type} [CommRing R] [Group G] [TopologicalSpace G]
  [Group G'] [TopologicalSpace G']

@[expose] section
/-- Equivariant jointly continuous bilinear pairing. -/
@[ext]
structure Pair (M N T : CRep R G) where
  map : M →ₗ[R] N →ₗ[R] T
  comm (g : G) (x : M) (y : N) : map (M.ρ g x) (N.ρ g y) = T.ρ g (map x y)
  cont : Continuous (fun z : M × N => map z.1 z.2)

end

namespace Pair

variable {M N T : CRep R G} (P : Pair M N T)

@[expose] section

lemma continuous_map {X : Type*} [TopologicalSpace X] {x : X → M} {y : X → N}
    (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun i => P.map (x i) (y i)) :=
  P.cont.comp (hx.prodMk hy)

def flip : Pair N M T :=
  ⟨P.map.flip, fun g x y => P.comm g y x, P.cont.comp continuous_swap⟩

@[simp] lemma flip_flip : P.flip.flip = P := rfl
@[simp] lemma flip_map (y x) : P.flip.map y x = P.map x y := rfl

abbrev res (φ : G' →ₜ* G) : Pair (M.res φ) (N.res φ) (T.res φ) :=
  ⟨P.map, fun g => P.comm (φ g), P.cont⟩

abbrev ab : Pair M.ab N.ab T.ab :=
  ⟨P.map.restrictScalars₁₂ ℤ ℤ, P.comm, P.cont⟩

section Extension

variable (a : M.Z1)

def act (g : G) : T × N →ₗ[R] T × N where
  toFun x := (T.ρ g x.1 + P.map (a g) (N.ρ g x.2), N.ρ g x.2)
  map_add' := by intros; simp; abel
  map_smul' := by intros; simp [smul_add]

lemma act_apply (g : G) (x) :
    P.act a g x = (T.ρ g x.1 + P.map (a g) (N.ρ g x.2), N.ρ g x.2) := rfl

abbrev extension : CRep R G :=
  of {
    toFun := P.act a
    map_one' := by refine LinearMap.ext fun x => ?_; simp [act_apply]
    map_mul' := by intros; refine LinearMap.ext fun x => ?_; simp [act_apply,a.mul,← P.comm]; abel
  } (by
    change Continuous (fun x : G × T × N => P.act a x.1 x.2)
    simp_rw [act_apply]
    exact ((continuous_ρ (by fun_prop) (by fun_prop)).add
      (P.continuous_map (by fun_prop) (by fun_prop))).prodMk (by fun_prop))

lemma extension_ρ (g : G) (x : T × N) :
    (P.extension a).ρ g x = P.act a g x := rfl

def ι : T ⟶ P.extension a :=
  ⟨LinearMap.inl .., by simp [act_apply],
   continuous_id.prodMk continuous_const⟩

def π : P.extension a ⟶ N :=
  ⟨LinearMap.snd .., fun _ _ => rfl, continuous_snd⟩

lemma strict : StrictSES (P.ι a) (P.π a) where
  injective _ _ e := congrArg Prod.fst e
  exact x := ⟨fun h => ⟨x.1,Prod.ext rfl h.symm⟩, by rintro ⟨t,rfl⟩; rfl⟩
  inducing := .of_comp (P.ι a).cont continuous_fst .id
  split := ⟨⟨fun y => (0,y),continuous_const.prodMk continuous_id⟩,fun _ => rfl⟩

lemma π_split (x : M) : ∃ s, s ≫ P.π (M.coboundary x) = 𝟙 N := by
  refine ⟨⟨(- P.map x).prod LinearMap.id, ?_,
    (P.continuous_map continuous_const continuous_id).neg.prodMk continuous_id⟩, rfl⟩
  intro g y
  change (-P.map x _, _) = P.act (M.coboundary x) g (-P.map x y,y)
  simp [act_apply,P.comm]
  abel

end Extension

variable [IsTopologicalGroup G]

def cupZ (a : M.Z1) (b : N.Z1) : T.cochains.X 2 :=
  (⟨fun g => P.map (a (g 0)) (N.ρ (g 0) (b (g 1))),
    P.continuous_map (by fun_prop) (by fun_prop)⟩ : T.Cochain 2)

lemma cupZ_apply (a : M.Z1) (b : N.Z1) (g) :
    P.cupZ a b g = P.map (a (g 0)) (N.ρ (g 0) (b (g 1))) := rfl

def liftZ (a : M.Z1) (b : N.Z1) : (P.extension a).cochains.X 1 :=
  (⟨fun g => (0,b (g 0)),continuous_const.prodMk (by fun_prop)⟩ : (P.extension a).Cochain 1)

lemma π_liftZ (a : M.Z1) (b : N.Z1) :
    (P.π a).cochains.f 1 (P.liftZ a b) = N.to1 b := rfl

lemma d_liftZ (a : M.Z1) (b : N.Z1) :
    (P.extension a).cochains.d 1 2 (P.liftZ a b) =
      (P.ι a).cochains.f 2 (P.cupZ a b) := by
  erw [(P.extension a).cochains_d 1]
  refine ContinuousMap.ext fun g => ((P.extension a).d_one (P.liftZ a b) g).trans ?_
  change P.act a (g 0) (0,b (g 1)) - (0,b (g 0 * g 1)) + (0,b (g 0)) =
    (P.map (a (g 0)) (N.ρ (g 0) (b (g 1))),0)
  ext <;> simp [act_apply,b.mul]

lemma d_cupZ (a : M.Z1) (b : N.Z1) :
    T.cochains.d 2 (2+1) (P.cupZ a b) = 0 :=
  (P.strict a).cochains.cycle_of_lift 1 2 _ _ (P.d_liftZ a b).symm

def toCup (a : M.Z1) : N.H1 →ₗ[R] (T.H 2) :=
  ((P.strict a).δ 1).hom.comp N.h1Equiv.symm.toLinearMap

lemma toCup_mk (a : M.Z1) (b : N.Z1) :
    P.toCup a (H1.mk b) = T.cochains.cls 2 (P.cupZ a b) (P.d_cupZ a b) := by
  change (P.strict a).δ 1 (N.h1Equiv.symm (H1.mk b)) = _
  rw [h1Equiv_symm_mk]
  exact (P.strict a).cochains.δ_cls 1 _ _ _ (P.π_liftZ a b) _ (P.d_liftZ a b).symm

end
variable [IsTopologicalGroup G]

private def toCupL : M.Z1 →ₗ[R] N.H1 →ₗ[R] (T.H 2) where
  toFun := P.toCup
  map_add' a a' := by
    ext b
    cases b
    rw [LinearMap.add_apply,toCup_mk,toCup_mk,toCup_mk, ← CochainComplex.cls_add]
    apply CochainComplex.cls_congr
    ext; simp [cupZ]
  map_smul' r a := by
    ext b
    cases b
    rw [LinearMap.smul_apply,RingHom.id_apply,toCup_mk,toCup_mk, ← CochainComplex.cls_smul]
    apply CochainComplex.cls_congr
    ext; simp [cupZ]

/-- Cup pairing. See `cup_mk` for explicit cocycle formula. -/
def cup : M.H1 →ₗ[R] N.H1 →ₗ[R] (T.H 2) :=
  H1.desc P.toCupL fun x => LinearMap.ext fun b => by
    obtain ⟨s,e⟩ := P.π_split x
    exact (((P.strict _).exact₃ 1).ex (N.h1Equiv.symm b)).mpr
      ⟨s.H 1 (N.h1Equiv.symm b), by rw [← ModuleCat.comp_apply, ← Hom.H_comp,e,Hom.H_id]; rfl⟩

lemma cup_eq_δ (a : M.Z1) (b : N.H1) :
    P.cup (H1.mk a) b = (P.strict a).δ 1 (N.h1Equiv.symm b) := by unfold cup; rw [H1.desc_mk]; rfl

lemma cup_mk (a : M.Z1) (b : N.Z1) :
    P.cup (H1.mk a) (H1.mk b) = T.cochains.cls 2 (P.cupZ a b) (P.d_cupZ a b) :=
  P.toCup_mk a b

lemma cup_flip (a : M.H1) (b : N.H1) :
    P.flip.cup b a = - P.cup a b := by
  cases a; cases b; rename_i a b
  rw [eq_neg_iff_add_eq_zero,cup_mk,cup_mk,← CochainComplex.cls_add,
      CochainComplex.cls_eq_zero_iff' _ 2 1 rfl]
  let c : T.Cochain 1 := ⟨fun g => - P.map (a (g 0)) (b (g 0)),
    (P.continuous_map (by fun_prop) (by fun_prop)).neg⟩
  refine ⟨c,?_⟩
  erw [T.cochains_d 1]
  refine ContinuousMap.ext fun g => (T.d_one c g).trans ?_
  simp [c,cupZ,a.mul,b.mul,P.comm]; abel

lemma cup_res [IsTopologicalGroup G'] (φ : G' →ₜ* G) (a : M.H1) (b : N.H1) :
    (P.res φ).cup (M.restH1 φ a) (N.restH1 φ b) = T.restH φ 2 (P.cup a b) := by
  cases a; cases b
  rw [restH1_mk,restH1_mk,cup_mk,cup_mk,restH,CochainComplex.homologyMap_cls]
  apply CochainComplex.cls_congr
  rfl

lemma cup_map {M' N' T' : CRep R G} (P' : Pair M' N' T')
    (f : M ⟶ M') (g : N ⟶ N') (t : T ⟶ T')
    (h : ∀ x y, P'.map (f x) (g y) = t (P.map x y))
    (a : M.H1) (b : N.H1) :
    P'.cup (f.H1 a) (g.H1 b) = t.H 2 (P.cup a b) := by
  cases a; cases b; rename_i a b
  rw [Hom.H1_mk,Hom.H1_mk,cup_mk,cup_mk,Hom.H,CochainComplex.homologyMap_cls]
  apply CochainComplex.cls_congr
  ext σ
  change P'.map (f _) (N'.ρ (σ 0) (g _)) = t _
  rw [← g.comm,h]
  rfl

lemma cup_eq_zero_iff (a : M.Z1) (b : N.Z1) :
    P.cup (H1.mk a) (H1.mk b) = 0 ↔
    ∃ c : G → T, Continuous c ∧ ∀ g h,
      T.ρ g (c h) - c (g*h) + c g = P.map (a g) (N.ρ g (b h)) := by
  rw [cup_mk,CochainComplex.cls_eq_zero_iff' _ 2 1 rfl]
  erw [T.cochains_d 1]
  constructor
  · rintro ⟨c,e⟩
    exact ⟨fun g => c fun _ => g, by fun_prop, fun g h =>
      (T.d_one c ![g,h]).symm.trans (congrArg (fun z => z ![g,h]) e)⟩
  · rintro ⟨c,hc,e⟩
    exact ⟨(⟨_,hc.comp (continuous_apply 0)⟩ : T.Cochain 1),
      ContinuousMap.ext fun _ => (T.d_one ..).trans (e _ _)⟩

end Pair
end CRep
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
