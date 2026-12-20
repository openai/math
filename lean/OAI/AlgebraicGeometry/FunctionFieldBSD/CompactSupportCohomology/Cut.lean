module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Signal

/-!
# Cutting the coast

The auxiliary open gives a restriction on compact cochains.
-/
@[expose] public section
noncomputable section
open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.Coast
open Sel

variable {k : Type} [Field k] {U : Scheme.{0}}

abbrev signal (C : Coast k U) := Signal.compact C.rim

namespace Cut
variable {C : Coast k U} (K : C.Cut)

abbrev site := EtSite.map K.u

@[implicit_reducible]
def res (A : AbSh.{1,0} (EtSite U)) :
    (C.pack A).Arrow (K.small.pack (K.site.pullAb A)) :=
  packArrow C.rim K.small.rim (K.site.pullAbArrow A) (fun _ => .id _) fun v => by
    rw [Geom.pullAbArrow_base, Geom.comp_id, site, rim, ← EtSite.map_comp, K.sq]

lemma res_nat {A B : AbSh.{1,0} (EtSite U)} (f : A.Hom B) :
    (K.res B).comp (C.packMap f).arrow =
      (K.small.packMap (K.site.pullAbHom f)).arrow.comp (K.res A) :=
  (pack_pulling _ _).arrow_ext (K.site.pullAbArrow_nat f)
    (fun _ => (Geom.id_comp _).trans (Geom.comp_id _).symm)

attribute [local irreducible] Cx.fiber Pocket.bank

@[implicit_reducible]
def edge : C.signal.Arrow (K.small.signal.via K.site) where
  app A := (K.res A).C
  nat f := (Pocket.Arrow.comp_C _ (C.packMap f).arrow).symm.trans
    ((congrArg Pocket.Arrow.C (K.res_nat f)).trans (Pocket.Arrow.comp_C ..))

end Cut
end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.Coast
