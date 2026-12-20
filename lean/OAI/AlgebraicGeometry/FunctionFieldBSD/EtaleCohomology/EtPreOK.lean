module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.EtPreRing
public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.QC
public import OAI.NumberTheory.Transcendence.Geo.QC.Cohom
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbLES

/-!
# Examples for étale presheaf recipes

`EtPre.OK`: valid with acyclic associated abelian sheaf.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD
open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence OverPoint

namespace EtPre

variable {X : Scheme.{0}} {A B C : EtPre X}

structure OK (A : EtPre X) : Prop extends A.Valid where
  vanish : ∀ i : ℤ, 0 < i → Subsingleton ((A.ab toValid).H i)

lemma OK.mk_model (D : AbSh (EtSite X))
    (hd : ∀ i : ℤ, 0 < i → Subsingleton (D.H i))
    (e : ∀ x, A.stalk x ≃+ D.stalk x)
    (f : ∀ U : EtAff X, A.obj U ≃+ D.Sec U.chart)
    (h : ∀ U a x t, (f U a).app x t = e x (A.germ t a)) :
    A.OK := by
  obtain ⟨ha,k⟩ := valid_of_equiv D e f h
  let g : (A.ab ha).Hom D := ⟨fun x => (e x).toAddMonoidHom,k⟩
  exact ⟨ha,fun i hi => by
    have := hd i hi
    exact (g.bijective_H (fun x => (e x).bijective) i).1.subsingleton⟩

lemma OK.congr (hb : B.OK)
    (obj : ∀ U, A.obj U ≃+ B.obj U) (stalk : ∀ x, A.stalk x ≃+ B.stalk x)
    (h : ∀ U a x t, B.germ t (obj U a) = stalk x (A.germ t a)) :
    A.OK :=
  OK.mk_model _ hb.vanish stalk (fun U => (obj _).trans (B.sec hb.toValid U)) h

open Function in
lemma OK.ext
    (ha : A.OK) (hc : C.OK) (hr : B.Restricts)
    (f : ∀ U, A.obj U →+ B.obj U)
    (g : ∀ U, B.obj U →+ C.obj U)
    (i : ∀ x, A.stalk x →+ B.stalk x)
    (j : ∀ x, B.stalk x →+ C.stalk x)
    (hf : ∀ U a x t, B.germ t (f U a) = i x (A.germ t a))
    (hg : ∀ U a x t, C.germ t (g U a) = j x (B.germ t a))
    (ex : ∀ U, Exact (f U) (g U))
    (exs : ∀ x, Exact (i x) (j x))
    (hi : ∀ x, Injective (i x))
    (surj : ∀ U, Surjective (g U)) :
    B.OK := by
  have hb := valid_ext ha.toValid hc.toValid hr f g i j hf hg ex exs hi surj
  let F := hom ha.toValid hb i (fun U a => ⟨_,hf U a⟩)
  let G := hom hb hc.toValid j (fun U b => ⟨_,hg U b⟩)
  have ses : AbSh.ShortExact F G := by
    refine ⟨hi,exs,fun x c => ?_⟩
    obtain ⟨U,t,a,rfl⟩ := hc.lift c
    obtain ⟨b,rfl⟩ := surj U a
    exact ⟨_,(hg _ _ _ _).symm⟩
  exact ⟨hb,fun n hn => by
    have := hc.vanish n hn
    exact (Cx.inj_of_exact_zero (ses.les.mid n) (ha.vanish n hn)).subsingleton⟩

abbrev o (X : Scheme.{0}) : EtPre X where
  obj U := .of U.R
  stalk x := .of x.O
  germ {U} _ t := (U.ρ t).toAddMonoidHom

lemma OK.o [QCEt] [IsAffine X] : (EtPre.o X).OK := by
  refine OK.mk_model (EtO X).toAbSh (fun _ => QCEt.vanish X)
    (fun _ => .refl _) (fun U => (Sp.global.trans (EtO.secEquiv U.chart)).toAddEquiv) ?_
  exact fun U a _ t => t.spanPt.evalΓ_global a

abbrev vector (X : Scheme.{0}) (ι : Type*) : EtPre X where
  obj U := .of (ι → U.R)
  stalk x := .of (ι → x.O)
  germ {U} _ t := AddMonoidHom.pi fun i =>
    (U.ρ t).toAddMonoidHom.comp (Pi.evalAddMonoidHom _ i)

lemma OK.vector [QCEt] [IsAffine X] (ι : Type*) [Finite ι] :
    (EtPre.vector X ι).OK := by
  let D (_ : ι) := (EtO X).self
  refine OK.mk_model (ModSh.pi D).ab (fun n hn => ?_) (fun _ => .refl _)
    (fun U => (AddEquiv.piCongrRight (fun _ =>
      (Sp.global.trans (EtO.secEquiv U.chart)).toAddEquiv)).trans
      (ModSh.piSec D U.chart).symm.toAddEquiv) ?_
  · have : ∀ i, Subsingleton ((D i).H n) := fun _ => QCEt.vanish X hn
    exact ⟨fun _ _ => (ModSh.piH D n).injective (funext fun j => (this j).elim ..)⟩
  · intro U a x t
    exact funext fun i => t.spanPt.evalΓ_global (a i)

end EtPre
end OAI.AlgebraicGeometry.FunctionFieldBSD
