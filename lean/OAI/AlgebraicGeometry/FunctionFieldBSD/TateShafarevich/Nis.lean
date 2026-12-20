module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.TateShafarevich.Approx
public import OAI.AlgebraicGeometry.FunctionFieldBSD.TateShafarevich.HenselCompare
public import OAI.AlgebraicGeometry.FunctionFieldBSD.TateShafarevich.Low

import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Facts
import Mathlib.RingTheory.Smooth.AdicCompletion

/-!
# Tate–Shafarevich as Nisnevich-local classes

Write `nis` for H¹ classes of an abelian étale sheaf over a base curve
whose restriction to each closed point is trivial. We identify it for
`i_* A` with Sha of an algebraic group A over the generic point i.
(Key input for Sha transfer and Sha lifting through Picard.)
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence EtSite

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Base

universe u

variable {B : Base}

namespace V
variable (v : B.V)
open IsLocalRing

lemma exists_cres_section : ∃ s : v.k →+* v.Ô, ∀ x, v.cres (s x) = x := by
  let := (ZMod.castHom (dvd_refl B.p) v.k).toAlgebra
  let := (ZMod.castHom (dvd_refl B.p) v.Ô).toAlgebra
  have : Algebra.FormallySmooth (ZMod B.p) v.k := Algebra.FormallySmooth.of_perfectField
  let a : v.k →+* v.Ô ⧸ maximalIdeal v.Ô := v.resEquiv.toRingHom
  let f : v.k →ₐ[ZMod B.p] v.Ô ⧸ maximalIdeal v.Ô :=
    { a with
      commutes' := DFunLike.congr_fun
        (Subsingleton.elim (a.comp (algebraMap _ _)) (algebraMap _ _)) }
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete f
  exact ⟨g.toRingHom, fun x =>
    v.resEquiv.symm_apply_eq.mpr (DFunLike.congr_fun hg x)⟩


lemma arc_vanishes [EtLocalBC.{u}] [EtIntegralBC.{u}]
    {X : Scheme.{0}} (a : Sp v.Ô ⟶ X) {t : Sp v.k ⟶ X} (e : Sp.map v.cres ≫ a = t)
    {F : AbSh.{_,u} (EtSite X)} {n : ℤ} {x : F.H n} (h : (map t).Vanishes x) :
    (map a).Vanishes x := by
  obtain ⟨s,hs⟩ := v.exists_cres_section
  rw [← e, map_comp] at h
  have hh : HenselianRing v.Ô (maximalIdeal v.Ô) := inferInstance
  have : HenselianLocalRing v.Ô :=
    { is_henselian := fun f m a r u => hh.is_henselian f m a r (u.map _) }
  exact h.of_comp (compare_henselian v.cres s hs (AbSh.single.boundedBelow _ _))

end V


def nis (B : Base) (F : AbSh (EtSite B.X)) : AddSubgroup (F.H 1) :=
  ⨅ v : B.V, (((map v.pt.hom).pullAbArrow F).H 1).ker

lemma mem_nis {F : AbSh (EtSite B.X)} {x : F.H 1} :
    x ∈ B.nis F ↔ ∀ v : B.V, (map v.pt.hom).Vanishes x :=
  AddSubgroup.mem_iInf

variable {A : AGp (Sp B.K)} {F : AbSh.{_,u} (EtSite B.X)}
variable {u : F.Arrow (A.et (𝟙 _))}

lemma nis_sha [EtLocalBC.{u}] [EtIntegralBC.{u}]
    (e : u.base = map B.η.hom) (x : F.H 1) (hx : x ∈ B.nis F) :
    u.H 1 x ∈ B.shaKer A := by
  rw [mem_shaKer]
  intro v
  have h := v.arc_vanishes v.arcPt.hom
    (congrArg Scheme.pt.hom v.cres_arcPt) (mem_nis.mp hx v)
  rw [resH1, ← AddMonoidHom.comp_apply, ← AbSh.Arrow.comp_H]
  refine h.apply_comp _ (map (Sp.map v.cincl)) ?_
  rw [AbSh.Arrow.comp_base, e, AGp.etPull_base, ← map_comp, ← map_comp,
    v.arc_square.w]


lemma subgroupEquiv {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    {U : AddSubgroup X} {V : AddSubgroup Y}
    (f : X →+ Y) (hf : Function.Injective f)
    (h : ∀ x ∈ U, f x ∈ V) (k : ∀ y ∈ V, ∃ x ∈ U, f x = y) :
    Nonempty (U ≃+ V) :=
  ⟨.ofBijective ((f.comp U.subtype).codRestrict V (fun x => h _ x.property))
    ⟨fun _ _ e => Subtype.ext (hf (congrArg Subtype.val e)),
      fun y => let ⟨x,r,s⟩ := k _ y.property; ⟨⟨x,r⟩, Subtype.ext s⟩⟩⟩

variable [Resolution.Available] [Spread.BasicFacts.{0}] [EtCoherence]
  [SiteTower.Continuity.{1,1,0,0,0}] [EtLocalBC.{0}]

lemma sha_lift (hu : u.IsPush) (e : u.base = map B.η.hom)
    (x : (A.et (𝟙 _)).H 1) (hx : x ∈ B.shaKer A) :
    ∃ y ∈ B.nis F, u.H 1 y = x := by
  rw [mem_shaKer] at hx
  have loc (v : B.V) :
      ∃ (U : B.X.EtChart) (t : Sp v.k ⟶ U.left),
        t ≫ U.hom = v.pt.hom ∧ (map (pullback.fst B.η.hom U.hom)).Vanishes x := by
    obtain ⟨U,t,r,s⟩ := v.exists_et_neighborhood A x (hx v)
    exact ⟨U,t,r,.of_arrow _ (A.etPull_bijective _ _) rfl s⟩
  obtain ⟨y, hy⟩ := (hu.exact_lerayEdge e x).mp (by
    ext p
    obtain ⟨z,hz,hc⟩ := isClosed_closure.exists_closed_singleton
      (Set.singleton_nonempty p.center).closure
    let v : B.V := ⟨z,hc⟩
    have sp : p.center ⤳ v.x := specializes_iff_mem_closure.mpr hz
    obtain ⟨U,t,r,s⟩ := loc v
    obtain ⟨l⟩ := (p.nonempty_lift_iff U.hom).mpr (sp.mem_open
      U.hom.isOpenMap.isOpen_range (by rw [← v.support_pt]; exact ⟨_, congr(($r) _)⟩))
    rw [← l.push_up]
    exact s.lerayEdge_zero (EtLocalBC.bc_etale (IsPullback.of_hasPullback _ _) _) l.up)

  refine ⟨y, mem_nis.mpr fun v => ?_, hy⟩
  obtain ⟨U,t,r,s⟩ := loc v
  rw [← hy] at s
  rw [← r, map_comp]
  exact ((hu.vanishes_iff e
    (EtLocalBC.push_etale (IsPullback.of_hasPullback _ _) _) y).mp s).comp _

lemma sha_equiv_nis [EtLocalBC.{u}] [EtIntegralBC.{u}]
    (hu : u.IsPush) (e : u.base = map B.η.hom) :
    Nonempty (B.nis F ≃+ B.Sha A) :=
  subgroupEquiv (u.H 1) hu.injective_H_one (nis_sha e) (sha_lift hu e)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Base
