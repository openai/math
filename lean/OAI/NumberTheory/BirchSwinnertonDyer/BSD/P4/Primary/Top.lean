module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary
public import OAI.NumberTheory.BirchSwinnertonDyer.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DMap

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary

open CategoryTheory Common Hodge

variable (V : Primary) (p : Nat.Primes)

abbrev dR := Hodge.DR (base p) (V.obj.localRep p).V
abbrev fil : Submodule ℚ_[p] (V.dR p) := Hodge.DR.fil (base p) (V.obj.localRep p).V 0
abbrev tangent := Hodge.Tangent (base p) (V.obj.localRep p).V
abbrev tan : V.dR p →ₗ[ℚ_[p]] V.tangent p := Hodge.Tangent.mk (base p) (V.obj.localRep p).V


lemma tan_surjective : Function.Surjective (V.tan p) :=
  Tangent.mk_surjective (base p) (V.obj.localRep p).V

lemma ker_tan : LinearMap.ker (V.tan p) = V.fil p :=
  Tangent.ker_mk (base p) (V.obj.localRep p).V

variable {V W : Primary}

abbrev atHom (f : V ⟶ W) :
    (V.obj.localRep p).V ⟶ (W.obj.localRep p).V :=
  (f.hom.isEquivariant.atPrime p p).Vhom

abbrev dRMap (f : V ⟶ W) : V.dR p →ₗ[ℚ_[p]] W.dR p :=
  DR.map (base p) (atHom p f)

lemma map_mem_fil (f : V ⟶ W) {x : V.dR p} (hx : x ∈ V.fil p) :
    dRMap p f x ∈ W.fil p :=
  DR.map_mem_fil (base p) (atHom p f) hx

abbrev filMap (f : V ⟶ W) : V.fil p →ₗ[ℚ_[p]] W.fil p :=
  (dRMap p f).restrict (fun _ => map_mem_fil p f)

abbrev tangentMap (f : V ⟶ W) : V.tangent p →ₗ[ℚ_[p]] W.tangent p :=
  Tangent.map (base p) (atHom p f)

lemma tangentMap_tan (f : V ⟶ W) (x : V.dR p) :
    tangentMap p f (V.tan p x) = W.tan p (dRMap p f x) :=
  Tangent.map_mk (base p) (atHom p f) x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary
