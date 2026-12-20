module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.TateShafarevich.Nis
public import OAI.AlgebraicGeometry.FunctionFieldBSD.TateShafarevich.PointSupport
public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.Rational
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Generic
public import Mathlib.GroupTheory.Torsion

import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Cover
import OAI.AlgebraicGeometry.FunctionFieldBSD.LeadingCoefficient.Primary
import OAI.NumberTheory.Transcendence.Geo.Topos.AbLES

/-!
# Lift through relative Picard

Abstract last step of the surface argument. If A is a retract (up to n)
of P on Spec K, and on B the direct image of P can be presented
as a quotient of R with closed-point-supported kernel,
then finiteness of ℓ-primary part of H¹(R) implies finiteness
of ℓ-primary part of Sha, provided ℓ ∤ n.

We only need to lift Nisnevich-locally trivial classes of H¹ of
the direct image; their boundary is zero as detected on the closed
points. For ℓ-primary classes we can lift to ℓ-primary classes,
since H¹ of the kernel is torsion.
-/

@[expose] public section
noncomputable section

open Function _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence EtSite AddCommGroup

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Base

variable {B : Base} {ℓ n : ℕ}

section
variable {G H U : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup U]

private lemma lift_primary (a : U →+ G) (b : G →+ H) (ha : IsAddTorsion U)
    (s : Function.Exact a b) (l : ℓ ≠ 0)
    (y : H) (hy : y ∈ primaryComponent H ℓ) (h : ∃ x, b x = y) :
    ∃ x ∈ primaryComponent G ℓ, b x = y := by
  obtain ⟨x,rfl⟩ := h
  have hx : IsOfFinAddOrder x := by
    obtain ⟨m,e⟩ := hy
    obtain ⟨z,hz⟩ := (s (ℓ ^ m • x)).mp (by rw [map_nsmul, e])
    apply IsOfFinAddOrder.of_nsmul _ (pow_ne_zero m l)
    obtain ⟨t,pos,r⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (ha z)
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨t,pos,by rw [← hz, ← map_nsmul,r,map_zero]⟩
  have : Finite (AddSubgroup.zmultiples x) := hx.finite_zmultiples
  obtain ⟨z,hz,r⟩ := Index.primary_lift (b.comp (AddSubgroup.zmultiples x).subtype)
    ⟨x,AddSubgroup.mem_zmultiples _⟩ hy
  exact ⟨z, Index.primary_map (AddSubgroup.zmultiples x).subtype hz, r⟩


lemma finite_primary_injective (u : U →+ H) (inj : Injective u)
    (fin : Finite (primaryComponent H ℓ)) : Finite (primaryComponent U ℓ) :=
  Finite.of_injective (fun x => (⟨_,Index.primary_map u x.property⟩ : primaryComponent H ℓ))
    fun _ _ e => Subtype.ext (inj (congrArg Subtype.val e))

private lemma finite_primary_coverage (u : U →+ H) (inj : Injective u)
    (a : G →+ H) (fin : Finite (primaryComponent G ℓ)) (c : n.Coprime ℓ)
    (cover : ∀ x ∈ primaryComponent U ℓ, ∃ y ∈ primaryComponent G ℓ, a y = n • u x) :
    Finite (primaryComponent U ℓ) := by
  choose y hy e using fun x : primaryComponent U ℓ => cover x x.2
  refine Finite.of_injective (fun x => (⟨y x,hy x⟩ : primaryComponent G ℓ)) fun x z h =>
    Subtype.ext (inj ?_)
  have m : n • (u x - u z) = 0 := by
    rw [smul_sub, ← e, ← e]
    exact sub_eq_zero.mpr (congrArg (fun t => a t.val) h)
  obtain ⟨k,f⟩ := (primaryComponent H ℓ).sub_mem
    (Index.primary_map u x.2) (Index.primary_map u z.2)
  apply sub_eq_zero.mp
  rw [← one_nsmul (u x - u z), ← addOrderOf_dvd_iff_nsmul_eq_zero,
    ← (c.pow_right k).gcd_eq_one]
  exact Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero m) (addOrderOf_dvd_of_nsmul_eq_zero f)

end


section
variable {S T : Site}

private lemma pull_sq {K : AbSh S} {F : AbSh S} (a : K.Hom F) (i : Geom T S) :
    (i.pullAbHom a).arrow.comp (i.pullAbArrow K) = (i.pullAbArrow F).comp a.arrow :=
  AbSh.Arrow.ext ((Geom.comp_id i).trans (Geom.id_comp i).symm) fun _ => .refl _

private lemma vanish_conn {K : AbSh S} {F : AbSh S} {P : AbSh S}
    {a : K.Hom F} {b : F.Hom P} (s : AbSh.ShortExact a b)
    {i : Geom T S} {x : P.H 1} (h : i.Vanishes x) :
    i.Vanishes (s.conn (j := 2) rfl x) := by
  have t : AbSh.ShortExact (i.pullAbHom a) (i.pullAbHom b) :=
    ⟨fun _ => s.inj _, fun _ => s.exact _, fun _ => s.surj _⟩
  unfold Geom.Vanishes at *
  rw [← s.conn_arrow t _ _ _ (pull_sq a i) (pull_sq b i), h, map_zero]

end


private lemma kernel_small {K : AbSh (EtSite B.X)} {F : AbSh (EtSite B.X)}
    {P : AbSh (EtSite (Sp B.K))}
    (b : K.Hom F) (v : F.Arrow P) (e : v.base = map B.η.hom)
    (hv : (v.comp b.arrow).IsPull)
    (q : B.X.GeomPt) (hn : ¬ IsClosed ({q.center} : Set B.X)) :
    Subsingleton (b.kernel.stalk q) := by
  rw [B.closed_iff, not_ne_iff] at hn
  obtain ⟨g,hg⟩ := B.factor_η q.hom fun z => by
    rw [Subsingleton.elim z default]; exact hn
  let t : q.Lift B.η.hom := ⟨g,hg⟩
  have eq : v.base t.up = q := by rw [e]; exact t.push_up
  rw [← eq]
  exact ⟨fun x y => Subtype.ext ((hv t.up).1
    (congrArg (v.app t.up) (x.2.trans y.2.symm)))⟩

variable [EtCoherence] [SiteTower.Continuity.{1,1,0,1,1}] [EtIntegralBC.{1}]
  [RationalEt.{1}] {F : AbSh.{1,1} (EtSite B.X)}

private lemma nis_lift {K : AbSh.{1,1} (EtSite B.X)} {P : AbSh (EtSite B.X)}
    {a : K.Hom F} {b : F.Hom P} (s : AbSh.ShortExact a b)
    (k : ∀ q : B.X.GeomPt, ¬IsClosed ({q.center} : Set B.X) → Subsingleton (K.stalk q))
    (l : ℓ ≠ 0) (x : P.H 1) (hx : x ∈ B.nis P) (h : x ∈ primaryComponent (P.H 1) ℓ) :
    ∃ y ∈ primaryComponent (F.H 1) ℓ, b.H 1 y = x := by
  have : AlgebraicGeometry.IsNoetherian B.X := {}
  refine lift_primary (a.H 1) (b.H 1) ?_ (s.les.mid 1) l x h
    ((s.les.right (j := 2) rfl x).mp (PointSupport.detect K k _
      (fun z hz => vanish_conn s (mem_nis.mp hx ⟨z,hz⟩))))
  refine RationalEt.bound (d := 0) _ (fun q hq => ?_) (by decide)
  have := k q (fun c => by
    have z : Order.height q.center = 0 :=
      Order.height_eq_zero.mpr fun y e => (Specializes.mem_closed (s := {q.center}) e c rfl : y = q.center).ge
    simp [z] at hq)
  exact fun _ => isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1,by decide,Subsingleton.elim ..⟩


variable [Resolution.Available] [Spread.BasicFacts.{0}]
  [SiteTower.Continuity.{1,1,0,0,0}] [EtLocalBC.{0}]
  {P : AbSh.{1,1} (EtSite (Sp B.K))}
  {A : AGp (Sp B.K)}

lemma finite_sha_primary {P' : AbSh.{1,1} (EtSite B.X)}
    (i : (A.et (𝟙 _)).Hom P) (j : P.Hom (A.et (𝟙 _)))
    (m : j.comp i = n • AbSh.Hom.id _)
    (v : P'.Arrow P) (e : v.base = map B.η.hom) (hv : v.IsPush)
    (d : F.Hom P') (hd : ∀ q, Function.Surjective (d.app q)) (gen : (v.comp d.arrow).IsPull)
    (l : ℓ ≠ 0) (c : n.Coprime ℓ) (fin : Finite (primaryComponent (F.H 1) ℓ)) :
    Finite (primaryComponent (B.Sha A) ℓ) := by
  refine finite_primary_coverage (B.shaKer A).subtype Subtype.val_injective
    ((j.H 1).comp ((v.H 1).comp (d.H 1))) fin c ?_
  intro x hx
  let u := (map B.η.hom).counitAbArrow (A.et (𝟙 _))
  have hu : u.IsPush := (map B.η.hom).isPush_counitAbArrow _
  obtain ⟨y,hy,t⟩ := sha_lift hu rfl x x.property
  obtain ⟨a,ea⟩ : ∃ a, v.comp (AbSh.Hom.arrow a) = i.arrow.comp u :=
    ⟨_, hv.comp_verticalFactor _ ((Geom.comp_id _).trans e.symm)⟩
  obtain ⟨z,hz,k⟩ := nis_lift (d.shortExact_kernelι hd) (kernel_small d v e gen)
    l (a.H 1 y) (mem_nis.mpr fun q => (mem_nis.mp hy q).map a)
    (Index.primary_map _ (Index.primary_inj hu.injective_H_one (by
      rw [t]; exact Index.primary_map (B.shaKer A).subtype hx)))
  refine ⟨z,hz,?_⟩
  have w : v.H 1 (a.H 1 y) = i.H 1 x := by
    rw [← a.arrow_H, ← AddMonoidHom.comp_apply, ← AbSh.Arrow.comp_H, ea,
      AbSh.Arrow.comp_H, AddMonoidHom.comp_apply,t,i.arrow_H]
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,k,w, ← AddMonoidHom.comp_apply,
    ← AbSh.Hom.comp_H,m,
    show (n • AbSh.Hom.id (A.et (𝟙 _))).H 1 = n • (AbSh.Hom.id _).H 1 from
      map_nsmul (AbSh.Hom.HAdd 1) n _, AbSh.Hom.id_H]
  rfl

end OAI.AlgebraicGeometry.FunctionFieldBSD.Base
