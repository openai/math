module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.AlgebraicSmooth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Cloak

/-!
# Conjugation

For algebraic de Rham to smooth comparison.

One subtlety: we want comparison strictly commuting with conjugation.
Geometric conjugation on our all-complex-point site moves points to
topologically indistinguishable points. Thus on sheaves there's a canonical
operation over this "ghost", invisible on sections; however this still
permutes slots of Godement resolutions. To get strict commutation we must
include this reindexing on the algebraic side of the square.

Here: sheaf-level analysis. We prove the conjugation law for any smooth
comparisons characterized by the formula on functions (`Fits`).

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter Topology

namespace BSD.Common.Sch

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y Z : Sch R}

variable (X) (i : ℂ →+* ℂ)

/-- Galois-style operation on all points. -/
def allMap (x : X.All) : X.All :=
  ⟨i.comp x.r, X.map i rfl x.pt⟩

lemma allMap_mk {r s : R →+* ℂ} (e : i.comp r = s) (x : X.pt r) :
    X.allMap i ⟨r,x⟩ = ⟨s,X.map i e x⟩ := by subst s; rfl

lemma support_allMap (x : X.All) :
    (X.allMap i x).support = x.support :=
  support_map i rfl x.pt

lemma inseparable_allMap (x : X.All) : Inseparable x (X.allMap i x) := by
  rw [← All.inducing_support.inseparable_iff, X.support_allMap]

lemma continuous_allMap : Continuous (X.allMap i) :=
  (continuous_congr_of_inseparable (f := id) (X.inseparable_allMap i)).mp continuous_id

variable {X}

lemma NatHom.allApp_allMap (u : X ⟶ Y) (x : X.All) :
    u.allApp (X.allMap i x) = Y.allMap i (u.allApp x) :=
  congrArg (All.mk _) (u.naturality i rfl x.pt)

lemma AffChart.value_allMap (c : X.AffChart) (x : X.All) (a : c.S) :
    c.value a (X.allMap i x) = i (c.value a x) := by
  by_cases hx : x ∈ c.region
  · exact c.coord_map hx i rfl a
  · rw [c.value_out hx, map_zero]
    exact c.value_out (mt
      ((X.inseparable_allMap i x).specializes.mem_open c.isOpen_region) hx) _

lemma AlgAt.of_specializes {x y : X.All} {f} (hf : AlgAt f y) (h : x ⤳ y) :
    AlgAt f x :=
  (hf.eventually.filter_mono h.nhds_le_nhds).self_of_nhds

lemma AlgAt.allMap {x : X.All} {f} (hf : AlgAt f x) :
    f (X.allMap i x) = i (f x) := by
  obtain ⟨c,a,-,e⟩ := hf
  rw [e.self_of_nhds,
    (e.filter_mono (X.inseparable_allMap i x).specializes'.nhds_le_nhds).self_of_nhds,
    c.value_allMap]

end BSD.Common.Sch

namespace BSD.Plate

open BSD.Common
open scoped BSD.Common.Analytic ComplexConjugate

variable {R : Type} [CommRing R]
variable {X Y : QP R}

namespace QP

variable (X)

/-- Conjugation on all points: a topologically invisible self-map. -/
def ghost : CMap X.space.All X.space.All :=
  ⟨_,X.space.continuous_allMap conj⟩

lemma ghost_spec (x : X.space.All) : x ⤳ X.ghost x :=
  (X.space.inseparable_allMap conj x).specializes

variable {X} in
lemma ghost_naturality (u : X ⟶ Y) (x : X.space.All) :
    u.hom.allApp (X.ghost x) = Y.ghost (u.hom.allApp x) :=
  u.hom.allApp_allMap conj x

lemma ghost_fiber {r s : R →+* ℂ} (e : (conj).comp r = s) (x : X.space.pt r) :
    X.ghost ⟨r,x⟩ = ⟨s,X.space.map conj e x⟩ :=
  X.space.allMap_mk conj e x

/-- Canonical ghost action on every sheaf. -/
abbrev glass (A : Sheaf X.space.All) : A.Map X.ghost A :=
  A.cloak X.ghost X.ghost_spec

end QP

namespace Boundary

variable {W V : Type} [TopologicalSpace W] [TopologicalSpace V]
variable {M : Stage W} {N : Stage V}
variable {p : CMap W X.space.All} {q : CMap V X.space.All}

variable {g : ((none X).forms .alg).Map p M.deRham}

lemma Fits.glass (h : Fits g) :
    Fits (X := X) (v := .alg) ((M.deRhamBar.comp g).comp (X.glass _)) where
  mul y a b := by
    let e := X.ghost_spec (p y)
    change M.deRhamBar y (g y (((none X).forms .alg).generize e
      ((none X).mul .alg _ a b))) = _
    rw [Sheaf.Pair.generize, h.mul, M.deRhamBar_cup]
    rfl
  fn y f hf := by
    change (View.alg).Reg f (X.ghost (p y)) at hf
    let e := X.ghost_spec (p y)
    have k : Sch.AlgAt f (p y) := Sch.AlgAt.of_specializes hf e
    obtain ⟨good,eq⟩ := h.fn y f k
    have bar : M.Agree y (M.bar (M.fn (fun z => f (p z))))
        (M.fn (fun z => f (X.ghost (p z)))) := by
      rw [M.bar_fn, M.agree_fn]
      exact ((p.tendsto y).eventually k.eventually).mono fun z hz => (hz.allMap conj).symm
    refine ⟨good.bar.congr bar, ?_⟩
    have hg := (Valid.fn (D := none X) hf).good_germ.generize e
    exact (congrArg (M.deRhamBar y) ((congrArg (g y) hg).trans eq)).trans
      ((M.deRhamBar_germ good).trans bar.germ)

/-- Conjugation law. -/
lemma Fits.conj_eq (h : Fits g) {u : ((none X).forms .alg).Map q N.deRham} (k : Fits u)
    {i : W → V} (hi : M.Smooth N i) (e : X.ghost.comp p = q.comp hi.cmap) :
    ((M.deRhamBar.comp g).comp (X.glass _)).rebase e =
      (M.deRhamPull N hi).comp u :=
  (h.glass.rebase e).eq (k.pull hi)

end Boundary
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
