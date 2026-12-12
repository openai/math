module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.LieSubquotientLog
public import OAI.AlgebraicGeometry.ZilberPink.Pink.Linearization
public import OAI.AlgebraicGeometry.ZilberPink.Pink.CharacterKernel
import OAI.NumberTheory.Transcendence.Groups.Group.Descent

/-!
# Criterion for Pink clause (viii)
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set Multiplicative

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QGrp
variable {G H R B : QGrp} {T S : G.QSub}

/-- Restriction to the full center factors through a mixed torus. -/
def Hom.CoreMixed (f : G.Hom H) : Prop :=
  ∃ (A : QGrp) (u : G.core.group.Hom A) (v : A.Hom H),
    A.MixedTorus ∧ ∀ z, f (G.core.inc z) = v (u z)

lemma Hom.coreMixed_of_core (f : G.Hom H) (h : G.core.group.MixedTorus) :
    f.CoreMixed :=
  ⟨_,G.core.group.id,f.comp G.core.inc,h,fun _ => rfl⟩

lemma Hom.coreMixed_of_trivial (f : G.Hom H) (h : ∀ z, f (G.core.inc z) = 1) :
    f.CoreMixed :=
  ⟨gm,trivialHom _ _,trivialHom _ _,split_gm.mixed,h⟩

namespace LieSubquotient.RadicalTrivial
variable {p : LieSubquotient T S} (l : p.RadicalTrivial)
include l

/-- Identification of a model of T/S with the plate space. -/
lemma vector (i : H.Hom G) (hi : ∀ g, g ∈ range i ↔ g ∈ T.inside)
    (b : H.Hom B) (hb : Function.Surjective b) (hk : ∀ x, b x = 1 ↔ i x ∈ S.inside) :
    ∃ m : B.VectorModel p.n,
      ∀ g x y, g * i x * g⁻¹ = i y → stdOp (p.rep g) (m.vec (b x)) = m.vec (b y) := by
  let a := i.into T fun x => (hi _).mp ⟨x,rfl⟩
  have ha : Function.Surjective a := by
    intro y
    obtain ⟨x,hx⟩ := (hi _).mpr (T.inc_mem y)
    exact ⟨x,T.injective hx⟩
  have he (x) : l.onto (a x) = 1 ↔ b x = 1 :=
    (l.kernel_onto _).trans (hk x).symm
  obtain ⟨k,r,e⟩ := b.regular.exists_factor hb (g := l.onto.comp a.hom)
    (l.regular.comp a.regular) (fun x => (he x).mpr)
  have ke (x) : k (b x) = l.onto (a x) := DFunLike.congr_fun e x
  have j : Function.Injective k := by
    refine (injective_iff_map_eq_one _).mpr (hb.forall.mpr fun x h => ?_)
    rwa [ke,he] at h
  have s : Function.Surjective k := by
    refine Function.Surjective.of_comp (g := b) ?_
    change Function.Surjective (k.comp b.hom)
    rw [e]
    exact l.surj.comp ha
  let m : B.VectorModel p.n :=
    { e := MulEquiv.ofBijective k ⟨j,s⟩
      regular := r
      gal := by
        intro σ y
        obtain ⟨x,rfl⟩ := hb y
        change k _ = twist σ (k _)
        rw [← b.gal,ke,ke,a.gal,l.gal] }
  refine ⟨m,fun g x y h => ?_⟩
  change stdOp (p.rep g) (toAdd (k _)) = toAdd (k _)
  rw [ke,ke]
  change stdOp (p.rep g) (p.π (l.drop.log (a x))) = p.π (l.drop.log (a y))
  rw [l.drop.log_conj g (show g * T.inc (a x) * g⁻¹ = T.inc (a y) from h),
    p.π_ad g (l.drop.log_mem _)]

variable {q : G.Hom R} {r : R.Rep p.n}

lemma through_iff (hq : q.RQ) (hr : r.comp q = p.rep) :
    G.Through T.sub S.sub ↔ r.CoreMixed := by
  constructor
  · intro ht
    obtain ⟨B,b,hb⟩ := (QSub.normal_pull T.inc p.lower).quotient
    have hi (g) : g ∈ range T.inc ↔ g ∈ T.inside := (T.mem_iff g).symm
    have hk (x) : b x = 1 ↔ T.inc x ∈ S.inside := (hb.2 x).trans (T.inc.mem_pull _ _)
    obtain ⟨m,hm⟩ := l.vector T.inc hi b hb.1 hk
    obtain ⟨A,u,a,hA,ha⟩ := ht R _ _ _ q R.core.inc T.inc b hq R.core.injective
      (fun _ => by rw [QSub.range,core_inside]; rfl) T.injective hi hb.1 hk
    obtain ⟨v,hv⟩ := m.exists_linear a
    refine ⟨A,u,v,hA,fun z => ?_⟩
    obtain ⟨g,hg⟩ := hq.1 (R.core.inc z)
    rw [← hg,← Hom.comp_apply,hr]
    apply stdOp_ext
    intro w
    obtain ⟨t,rfl⟩ := m.vec.surjective w
    obtain ⟨x,rfl⟩ := hb.1 t
    obtain ⟨y,hy⟩ := (hi _).mpr
      ((QSub.normal_iff.mp p.normal).conj_mem _ (T.inc_mem x) g)
    rw [hm g x y hy.symm,hv,ha z g hg x y hy.symm]
  · rintro ⟨A,u,v,hA,e⟩ R' Z H B q' j i b hq' - hj - hi hb hk
    obtain ⟨m,hm⟩ := l.vector i hi b hb hk
    obtain ⟨f,hf⟩ := q'.factor hq'.1 q fun x hx => (hq.2 x).mpr ((hq'.2 x).mp hx)
    have fs : Function.Surjective f :=
      fun t => let ⟨x,hx⟩ := hq.1 t; ⟨_, (hf x).trans hx⟩
    let k := (f.comp j).into R.core (fun z => by
      change f (j z) ∈ R.core.inside
      rw [core_inside]
      exact f.mem_center fs ((hj _).mp ⟨_,rfl⟩))
    obtain ⟨a,ha⟩ := m.of_linear v
    refine ⟨A,u.comp k,a,hA,fun z g hg x y he => m.vec.injective ?_⟩
    rw [← ha,Hom.comp_apply,← e]
    change stdOp (r (f (j z))) _ = _
    rw [← hg,hf,← Hom.comp_apply q r,hr,hm g x y he]
