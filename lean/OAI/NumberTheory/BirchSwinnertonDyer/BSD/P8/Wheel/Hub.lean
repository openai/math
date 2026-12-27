module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.Tau
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.Res
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Hub
public import OAI.NumberTheory.BirchSwinnertonDyer.Restriction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Sel.Sel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLift

/-!
# Comparison: kernel geometry and boundary
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel

open Common CategoryTheory BSDSpec.Abelian
open scoped Classical
attribute [local instance_reducible] Common.Weil.BC Common.Weil.BC.left Common.Weil.BC.right Common.Weil.BC.map RingPushout.desc
  Points.WR.Tensor Points.WR.left Points.WR.right Points.WR.desc

local notation "Ω" => AlgebraicClosure ℚ

variable (E : AV ℚ)
  {n : ℕ} [NeZero n] {K : Type} [Field K] [Algebra ℚ K]
  [FiniteDimensional ℚ K] [IsGalois ℚ K]
  (κ : Gal(K/ℚ) ≃* Multiplicative (ZMod n))
  (o : K →ₐ[ℚ] AlgebraicClosure ℚ)

def labeling : ZMod n ≃ (K →ₐ[ℚ] Ω) := Equiv.ofBijective _ (spoke_bijective κ o)

@[instance_reducible]
def hub : Hub E.spec κ where
  tr := (res E κ o).aug.spec
  trace := E.toGS.isTrace K
  proj i := (pr E i).spec
  proj_coord i := (E.toGS.spec_resBCoord _ _ i.comp_algebraMap).symm
  incl i := ((res E κ o).incl ((labeling κ o).symm i)).spec
  incl_proj i j := by
    obtain ⟨i,rfl⟩ := (labeling κ o).surjective i
    obtain ⟨j,rfl⟩ := (labeling κ o).surjective j
    rw [Equiv.symm_apply_apply]
    change ((res E κ o).incl i ≫ (res E κ o).proj j).spec = _
    rw [incl_proj]
    simp only [EmbeddingLike.apply_eq_iff_eq]
    split <;> rfl
  s := (res E κ o).s.spec
  shift i := congrArg GS.NatHom.spec (label_pr E i (turn κ (-1)))
  d := (res E κ o).absolute.d.spec
  diff := by
    have h := (res E κ o).absolute.d_i
    rw [pow_one] at h
    exact congrArg GS.NatHom.spec h
  sa := (res E κ o).absolute.sa.spec
  act := congrArg GS.NatHom.spec (res E κ o).absolute.sa_i

lemma hub_proj (k : ZMod n) :
    (hub E κ o).proj (spoke κ o k) = ((res E κ o).proj k).spec := rfl

lemma hub_incl (k : ZMod n) :
    (hub E κ o).incl (spoke κ o k) = ((res E κ o).incl k).spec :=
  congrArg (fun i => ((res E κ o).incl i).spec) ((labeling κ o).symm_apply_apply k)

private lemma kernel_ext {X Y T : Points ℚ} {tr : X ⟶ Y}
    {f g : T ⟶ Points.ker tr}
    (h : f ≫ Points.kerι tr = g ≫ Points.kerι tr) : f = g := by
  refine Points.hom_ext fun p x => Subtype.ext ?_
  exact congrArg (fun f => f.app p x) h

omit [NeZero n] [IsGalois ℚ K] in
private lemma hub_ext {H H' : Hub E.spec κ} (ht : H.tr = H'.tr)
    (hp : H.proj = H'.proj) (hi : H.incl = H'.incl) (hs : H.s = H'.s) :
    H = H' := by
  rcases H with ⟨t,_,p,_,i,_,s,_,d,hd,a,ha⟩
  rcases H' with ⟨t',_,p',_,i',_,s',_,d',hd',a',ha'⟩
  cases ht
  cases hp
  cases hi
  cases hs
  obtain rfl := kernel_ext (hd.trans hd'.symm)
  obtain rfl := kernel_ext (ha.trans ha'.symm)
  rfl

open AlgebraicGeometry in
private lemma hom_ext_geom {F : Type} [Field F] {X Y : AV F}
    {u v : X.spec ⟶ Y.spec} {L : Type} [Field L] [IsAlgClosed L] (i : F →+* L)
    (h : ∀ x, u.app i x = v.app i x) : u = v := by
  obtain ⟨u,rfl⟩ := GS.spec_surjective u
  obtain ⟨v,rfl⟩ := GS.spec_surjective v
  apply GS.spec_inj.mpr
  apply GS.bc_injective_ff (ff_field i)
  apply (GS.forgetSpace L).map_injective
  have := GeometricallyIntegral.isIntegral_of_subsingleton (X.toGS.bc i).space.scheme.hom
  change (u.bc i).space = (v.bc i).space
  exact Sch.hom_ext_ac h

lemma hub_unique (H : Hub E.spec κ) : H = hub E κ o := by
  have hp (i) : H.proj i = (hub E κ o).proj i :=
    hom_ext_geom (X := (res E κ o).X.bc (algebraMap ℚ Ω)) (Y := E.bc _)
      (.id Ω) (DFunLike.congr_fun ((H.proj_coord i).trans ((hub E κ o).proj_coord i).symm))
  apply hub_ext E κ ((E.toGS.isTrace_iff K _).mp H.trace) (funext hp)
  · funext i
    obtain ⟨u, hu⟩ := GS.spec_surjective (X := E.toGS.bc (algebraMap ℚ Ω))
      (Y := (res E κ o).X.toGS.bc _) (H.incl i)
    obtain ⟨k, rfl⟩ := (spoke_bijective κ o).2 i
    rw [← hu, hub_incl]
    refine GS.spec_inj.mpr ((res E κ o).proj_ext fun j => GS.spec_inj.mp ?_)
    dsimp only at hu
    rw [GS.NatHom.spec_comp, GS.NatHom.spec_comp, hu, ← hub_incl, ← hub_proj, Hub.incl_proj, ← hp, Hub.incl_proj]
  · obtain ⟨u,hu⟩ := GS.spec_surjective (X := (res E κ o).X.toGS) (Y := (res E κ o).X.toGS) H.s
    rw [← hu]
    change u.spec = (res E κ o).s.spec
    refine GS.spec_inj.mpr (GS.bc_injective_ff (ff_field (algebraMap ℚ Ω))
      ((res E κ o).proj_ext fun j => GS.spec_inj.mp ?_))
    dsimp only at hu ⊢
    rw [GS.NatHom.spec_comp, GS.NatHom.spec_comp, GS.NatHom.spec_bc, GS.NatHom.spec_bc, hu, ← hub_proj]
    erw [(hub E κ o).shift, ← hp, H.shift, hp]

namespace Step

variable {E κ o}
    {M : Type} [Field M] [Algebra ℚ M] [FiniteDimensional ℚ M] [IsGalois ℚ M]
    {m : ℕ} [NeZero m] {μ : Gal(M/ℚ) ≃* Multiplicative (ZMod m)}
    {j : M →ₐ[ℚ] AlgebraicClosure ℚ}
    (L : Step (res E κ o) (res E μ j)) (e : M →ₐ[ℚ] K)

@[instance_reducible]
def apex (h : o.comp e = j) : (hub E κ o).Apex e where
  tr := L.tr.spec
  trace x i := by
    obtain ⟨k,rfl⟩ := (spoke_bijective μ j).2 i
    rw [← (hub E μ j).proj_coord, hub_proj]
    refine (L.coord_tr (.id _ _) k x).trans ?_
    refine Finset.sum_equiv (labeling κ o) ?_ ?_
    · intro a
      simp only [mem_fiber, Finset.mem_filter, Finset.mem_univ, true_and]
      erw [L.spoke_comp e h]
      exact (spoke_injective μ j).eq_iff.symm
    · intros
      rfl
  sa := L.sa.spec
  act := congrArg GS.NatHom.spec L.sa_i

lemma apex_unique (h : o.comp e = j) (T : (hub E κ o).Apex e) : T = L.apex e h := by
  generalize ht : L.apex e h = U
  have he : T.tr = U.tr := by
    refine hom_ext_geom (X := (res E κ o).X) (Y := (res E μ j).X) (algebraMap ℚ Ω) fun x =>
      (res E μ j).coord_ext (.id _ _) fun k => ?_
    have p := (T.trace x (spoke μ j k)).trans (U.trace x (spoke μ j k)).symm
    rw [← (hub E μ j).proj_coord, hub_proj] at p
    exact p
  rcases T with ⟨_,_,a,ha⟩
  rcases U with ⟨_,_,a',ha'⟩
  cases he
  obtain rfl := kernel_ext (ha.trans ha'.symm)
  rfl

end Step

lemma hub_av : (hub E κ o).A.IsAV := (res E κ o).absolute.A.spec_isAV

local notation "W" => res E κ o
local notation "G" => AV.toGS (Step.A (absolute W))

lemma isTau_iff (y) (c : (G).galPts.Z1) :
    (hub E κ o).IsTau y (fun σ => (G).galPtsEquiv (c σ)) ↔ (W).absolute.tau y = CRep.H1.mk c :=
  ((W).absolute.tau_eq_mk_iff y c).symm

lemma rep0_isLift (y) :
    (hub E κ o).IsLift y (fun σ => (G).galPtsEquiv ((W).rep0 y σ))
      ((W).slot (.id _ _) 0 (E.extend ℚ Ω y)) :=
  ⟨(W).aug_slot .., fun σ => ((W).i_rep0 y σ).trans (by
    change _ = σ • (W).slot _ _ _ - _
    rw [smul_slot, zero_add, GS.smul_extend])⟩

lemma isTauClass_iff {C : Completions ℚ} (y) (x : Sel (hub E κ o).A C ⊤) :
    (hub E κ o).IsTauClass y x ↔ (W).absolute.tau y = (Sel.toSha G C x).val := by
  constructor
  · rintro ⟨α,hα,h,rfl⟩
    obtain ⟨c,rfl⟩ := Sel.lift_sha G C hα
    exact ((isTau_iff ..).mp h).trans (Sel.toSha_shaCl G C c hα).symm
  · intro h
    have hy := (Sel.locallySplit_iff G C ((W).rep0 y)).mpr (by rw [mk_rep0,h]; exact Subtype.property _)
    exact ⟨_,hy,⟨_,rep0_isLift E κ o y⟩, (Sel.toSha G C).injective (Subtype.ext
      ((Sel.toSha_shaCl G C _ hy).trans (((W).mk_rep0 y).trans h)))⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel
