module
public import OAI.NumberTheory.BSD.C12.Test.DegreeAPI
public import OAI.NumberTheory.BSD.C12.BLex.WidthChange
public import OAI.NumberTheory.BSD.C06.XP.Affine

public noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage OAI.NumberTheory.RankCircuits.EC
namespace OAI.NumberTheory.BSD.C12
open BLex EP

variable {A : AC} [A.Tensor] [AG.stage.GradeAPI]

variable (E : Geo) (k : A.KLin Kalg)
local notation "M" => (fun s => BLex (widthChart E s) A)

structure Ops : Prop where
  can {s t u} {F : M s} {G : M t}
    (p : FParts₂ s t u) (l : F.Regular k) (r : G.Regular k) :
    CanBox₂ u F G
  regular {s t u} {F : M s} {G : M t} {H : M u}
    (x : IsBox₂ F G H) (p : FParts₂ s t u) (l : F.Regular k) (r : G.Regular k) :
    H.Regular k
  good {s t u} {F : M s} {G : M t} {H : M u}
    (x : IsBox₂ F G H) (p : FParts₂ s t u) {W V} (l : F.Good W) (r : G.Good V) :
    H.Good (W+V)
  line {s t u} {F : M s} {G : M t} {H : M u}
    (x : IsBox₂ F G H) (p : FParts₂ s t u) (l : F.IsLine k) (r : G.IsLine k) :
    H.IsLine k
  line_change {s s'} {F : M s'} (h : F.IsLine k) {c : WidthAffine s s'} (e : c.T = 0) :
    (F.change c).IsLine k
  cmp {s t u} {F : M s} {G : M t} {H H' : M u}
    (p : FParts₂ s t u) (x : IsBox₂ F G H) (y : IsBox₂ F G H') :
    Nonempty (H.Iso H')
  swap {s t u} {F : M s} {G : M t} {H : M u}
    (x : IsBox₂ F G H) :
    Nonempty (IsBox₂ G F H)
  assoc {s t u v w z} {F : M s} {G : M t} {H : M u} {L : M v} {R : M w} {K : M z}
    (l : FParts₂ s t v) (r : FParts₂ t u w) (d : FParts₂ s w z)
    (x : IsBox₂ F G L) (y : IsBox₂ G H R) (a : IsBox₂ F R K) :
    Nonempty (IsBox₂ L H K)
  change {s t u s' t' u'} {F : M s'} {G : M t'} {H : M u'}
    (x : IsBox₂ F G H) {a : WidthAffine s s'} {b : WidthAffine t t'} {c : WidthAffine u u'}
    (e : WidthAffine.IsAdd a b c) :
    Nonempty (IsBox₂ (F.change a) (G.change b) (H.change c))
  id {s} (F : M s) : Nonempty ((F.change (.id _)).Iso F)
  regular_shift {s} {F : M s} (h : F.Regular k) {W} (hw : GoodWidthIn s W) :
    (F.shift hw).Regular k

class OpsAPI : Prop where
  ops (E : Geo) {A : AC} [A.Tensor] [A.Ntensor] (k : A.KLin Kalg) : Ops E k

namespace Ops

variable {E k} (o : Ops E k)
  {s t u : Scope} {F : BLex (widthChart E s) A} {G : BLex (widthChart E t) A}

abbrev isBox (p : FParts₂ s t u) (l : F.Regular k) (r : G.Regular k) :
    IsBox₂ F G (F.box u G) :=
  (o.can p l r).isBox

abbrev isBoxL (p : FParts₂ s t u) (l : F.IsLine k) (r : G.IsLine k) :
    IsBox₂ F G (F.box u G) :=
  o.isBox p l.regular r.regular

include o

theorem regular_box (p : FParts₂ s t u) (l : F.Regular k) (r : G.Regular k) :
    (F.box u G).Regular k :=
  o.regular (o.isBox p l r) p l r

theorem line_box (p : FParts₂ s t u) (l : F.IsLine k) (r : G.IsLine k) :
    (F.box u G).IsLine k :=
  o.line (o.isBoxL p l r) p l r

theorem line_shrink (l : F.IsLine k) {s'} (hs : s' ⊆ s) :
    (F.shrink hs).IsLine k :=
  o.line_change l rfl

theorem change_left {H : M u} (x : IsBox₂ F G H)
    {s' u'} {a : WidthAffine s' s} {c : WidthAffine u' u}
    (e : WidthAffine.IsAdd a (.id t) c) :
    Nonempty (IsBox₂ (F.change a) G (H.change c)) :=
  ⟨(o.change x e).some.congr (.refl _) (o.id _).some (.refl _)⟩

theorem shrink_left {H : M u} (x : IsBox₂ F G H) (p : FParts₂ s t u)
    {s' u'} (p' : FParts₂ s' t u') (hs : s' ⊆ s) (hu : u' ⊆ u) :
    Nonempty (IsBox₂ (F.shrink hs) G (H.shrink hu)) :=
  o.change_left x ⟨p',p,p'.add_proj.symm,(add_zero _).symm⟩

theorem shift_left {H : M u} (x : IsBox₂ F G H) (p : FParts₂ s t u)
    {W} (hw : GoodWidthIn s W) :
    Nonempty (IsBox₂ (F.shift hw) G (H.shift (hw.mono p.left))) :=
  o.change_left x ⟨p,p,p.add_proj.symm,(add_zero _).symm⟩

variable [A.Ntensor] {P : Probes E A.N}

theorem dxp_pair (hp : P.DegreeRules k)
    (hF : F.Regular k) {H : M u} {x y : Test}
    (e : IsBox₂ F (P.oneB x) G) (e' : IsBox₂ G (P.oneB y) H)
    (p : FParts₂ s x.scope t) (p' : FParts₂ t y.scope u) :
    P.dxp k F {x,y} = H.degreeEuler := by
  have r : FParts₂ x.scope y.scope (axes {x,y}) := by
    rw [axes_insert, axes_singleton]
    exact (p.assoc p').1
  have q : FParts₂ s (axes {x,y}) u := by
    rw [axes_insert, axes_singleton]
    exact (p.assoc p').2
  have m := hp.regular_many (.insert (.singleton y) (by rw [axes_singleton]; exact r.disj))
  obtain rfl := q.union
  obtain ⟨b⟩ := o.assoc p r q e (hp.many_two r.disj).some (o.isBox q hF m)
  exact (o.cmp p' b e').some.degreeEuler_eq

end Ops
end OAI.NumberTheory.BSD.C12
