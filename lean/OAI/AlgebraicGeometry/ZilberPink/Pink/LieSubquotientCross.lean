module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.CentralTorus
public import OAI.AlgebraicGeometry.ZilberPink.Pink.RepresentationSum

/-!
# Through condition for external sum
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QGrp
variable {G H : QGrp} {T S : G.QSub} {T' S' : H.QSub}

def Hom.coreMap (f : G.Hom H) (hf : Function.Surjective f) :
    G.core.group.Hom H.core.group :=
  (f.comp G.core.inc).into H.core fun x => by
    change f (G.core.inc x) ∈ H.core.inside
    rw [core_inside]; apply f.mem_center hf
    rw [← core_inside]; exact G.core.inc_mem x

lemma Hom.CoreMixed.sum {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {f : G.Rep m} {g : H.Rep n} (hf : f.CoreMixed) (hg : g.CoreMixed) :
    (sumRep f g).CoreMixed := by
  obtain ⟨A,u,v,hA,e⟩ := hf
  obtain ⟨B,a,b,hB,r⟩ := hg
  let l := fst.coreMap (surj_fst (G := G) (H := H))
  let k := snd.coreMap (surj_snd (G := G) (H := H))
  refine ⟨_,(u.comp l).join (a.comp k),sumRep v b,hA.pair hB,fun z => ?_⟩
  rw [sumRep_apply,sumRep_apply,Hom.join_apply,fst_both,snd_both,Hom.comp_apply,Hom.comp_apply,
    ← e,← r]; rfl

namespace LieSubquotient
variable (p : LieSubquotient T S) (q : LieSubquotient T' S')

/-- Product plate. -/
@[implicit_reducible]
def cross : LieSubquotient (T.cross T') (S.cross S') where
  le := QSub.cross_mono p.le q.le
  normal := p.normal.cross q.normal
  lower := p.lower.cross q.lower
  n := .of (p.n ⊕ q.n)
  π := (vecSumEquiv p.n q.n ℂ).toLinearMap ∘ₗ
    (p.π.comp fst.d.toLinearMap).prod (q.π.comp snd.d.toLinearMap)
  lift := bothD ∘ₗ p.lift.prodMap q.lift ∘ₗ (vecSumEquiv p.n q.n ℂ).symm.toLinearMap
  mem := by
    intro v
    rw [QSub.skin_cross]
    simp only [LinearMap.comp_apply,fst_bothD,snd_bothD]
    exact ⟨p.mem _,q.mem _⟩
  π_lift := by
    intro v
    simp only [LinearMap.comp_apply,LinearMap.prod_apply,Function.prod,LieHom.coe_toLinearMap,fst_bothD,
      snd_bothD,LinearMap.prodMap_apply,p.π_lift,q.π_lift]
    exact (vecSumEquiv p.n q.n ℂ).apply_symm_apply v
  ker := by
    intro X hX
    rw [QSub.skin_cross] at *
    change (vecSumEquiv p.n q.n ℂ) (p.π (fst.d X),q.π (snd.d X)) = 0 ↔ _
    rw [map_eq_zero_iff _ (LinearEquiv.injective _),Prod.mk_eq_zero,
      p.ker hX.1,q.ker hX.2]
  π_gal σ X := by
    let J := vecSumEquiv p.n q.n ℂ
    change J (p.π (fst.d _),q.π (snd.d _)) = twist σ (J (p.π (fst.d _),q.π (snd.d _)))
    rw [fst.d_gal,snd.d_gal,p.π_gal,q.π_gal]
    exact (twist_sum (p.π (fst.d X),q.π (snd.d X)) σ).symm
  lift_gal σ v := by
    obtain ⟨⟨a,b⟩,rfl⟩ := (vecSumEquiv p.n q.n ℂ).surjective v
    rw [twist_sum]
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,
      LinearMap.prodMap_apply,p.lift_gal,q.lift_gal]
    exact (gal_bothD ..).symm

lemma rep_cross : (p.cross q).rep = sumRep p.rep q.rep := by
  refine Hom.ext_fun fun g => stdOp_ext fun v => ?_
  obtain ⟨X,hX,rfl⟩ := (p.cross q).surj v
  rw [← (p.cross q).π_ad g hX]
  rw [QSub.skin_cross] at hX
  change (vecSumEquiv p.n q.n ℂ) (p.π (fst.d _),q.π (snd.d _)) =
    stdOp (sumRep p.rep q.rep g) ((vecSumEquiv p.n q.n ℂ) (p.π (fst.d X),q.π (snd.d X)))
  rw [stdOp_sumRep,fst.d_ad,snd.d_ad,p.π_ad _ hX.1,q.π_ad _ hX.2]

variable {p q}
lemma RadicalTrivial.cross_through (lp : p.RadicalTrivial) (lq : q.RadicalTrivial)
    (hp : G.Through T.sub S.sub) (hq : H.Through T'.sub S'.sub) :
    (G.pair H).Through (T.cross T').sub (S.cross S').sub := by
  obtain ⟨R,a,ha⟩ := G.exists_red_quotient
  obtain ⟨R',b,hb⟩ := H.exists_red_quotient
  obtain ⟨f,hf⟩ := ha.red_factor _ lp.kernel
  obtain ⟨g,hg⟩ := hb.red_factor _ lq.kernel
  have e : (sumRep f g).comp (a.cross b) = (p.cross q).rep := by
    rw [sumRep_comp,hf,hg,rep_cross]
  have h := Hom.RQ.cross ha hb
  have l : (p.cross q).RadicalTrivial := by
    refine ⟨lp.drop.cross lq.drop, fun x hx => ?_⟩
    rw [Hom.mem_kernel,← e,Hom.comp_apply,(h.2 x).mpr hx,map_one]
  rw [lp.through_iff ha hf] at hp
  rw [lq.through_iff hb hg] at hq
  exact (l.through_iff h e).mpr (hp.sum hq)
