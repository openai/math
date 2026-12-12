/-
The original formalization records similarities to the sources cited below.
Their notices are reproduced here.

Mathlib.Topology.Homeomorph.Lemmas
Copyright (c) 2019 Reid Barton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Patrick Massot, Sébastien Gouëzel, Zhouhang Zhou, Reid Barton
-/

module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.DomainAction
public import OAI.AlgebraicGeometry.ZilberPink.Pink.DatumPair

/-!
# Product seats
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix QGrp

attribute [local instance 100] LieRing.ofAssociativeRing

namespace PointedDomain
variable (m n : PointedDomain)

/-- Product seat. See caveat on `Datum.pair`. -/
@[implicit_reducible]
def pair : PointedDomain := ⟨m.D.pair n.D,(m.p,n.p)⟩

lemma pair_mem (p : m.D.X × n.D.X) :
    p ∈ connectedComponent (m.p,n.p) ↔
      p.1 ∈ connectedComponent m.p ∧ p.2 ∈ connectedComponent n.p :=
  ⟨fun h => ⟨continuous_fst.mapsTo_connectedComponent _ h,
    continuous_snd.mapsTo_connectedComponent _ h⟩,
    fun h => (isConnected_connectedComponent.prod isConnected_connectedComponent)
      |>.subset_connectedComponent ⟨mem_connectedComponent,mem_connectedComponent⟩ h⟩

def left : (m.pair n).Hom m where
  toHom := m.D.left n.D
  connected := continuous_fst.mapsTo_connectedComponent _

def right : (m.pair n).Hom n where
  toHom := m.D.right n.D
  connected := continuous_snd.mapsTo_connectedComponent _

variable {m n}

def pairPt (x : m.dom) (y : n.dom) : (m.pair n).dom :=
  ⟨(x.val,y.val),(m.pair_mem n _).mpr ⟨x.property,y.property⟩⟩

lemma left_pairPt (x : m.dom) (y : n.dom) : (m.left n).onDom (pairPt x y) = x := rfl
lemma right_pairPt (x : m.dom) (y : n.dom) : (m.right n).onDom (pairPt x y) = y := rfl

lemma h_pairPt (x : m.dom) (y : n.dom) :
    (m.pair n).h (pairPt x y) = (m.h x).pair (n.h y) := rfl

lemma pairPt_lr (p : (m.pair n).dom) : pairPt ((m.left n).onDom p) ((m.right n).onDom p) = p := rfl

def pairEquiv (m n : PointedDomain) : (m.pair n).dom ≃ₜ m.dom × n.dom where
  toFun p := ((m.left n).onDom p, (m.right n).onDom p)
  invFun p := pairPt p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).subtype_mk _
    |>.prodMk ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  continuous_invFun := ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _
