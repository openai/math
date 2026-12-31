module

public import OAI.NumberTheory.Langlands.AG.Mesh.MD.MDExact

/-!
# Full faithfulness on the net
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Mesh

variable {k : Type} [CommRing k] {X : Space k} {G : GD X}

namespace EQC

def netFunctor (G : GD X) : EQC G ⥤ MD G.net where
  obj M := M.net
  map f := f.md.net

variable [MeshAPI k]

lemma net_map_bijective (h : G.CanNet) {M N : EQC G} :
    Function.Bijective (fun f : M ⟶ N => f.md.net) :=
  (MeshAPI.md_hom h M.cart_md N.cart_md.wet).comp md_bijective

def netFullyFaithful (h : G.CanNet) : (netFunctor G).FullyFaithful :=
  letI : (netFunctor G).Full := ⟨(net_map_bijective h).2⟩
  letI : (netFunctor G).Faithful := ⟨fun e => (net_map_bijective h).1 e⟩
  .ofFullyFaithful _

def ofNetIso (h : G.CanNet) {M N : EQC G} (e : M.net ≅ N.net) : M ≅ N :=
  (netFullyFaithful h).preimageIso e

end EQC

lemma Mesh.MD.Wet.exists_net [MeshAPI k] {M : MD G.net} (m : M.Wet) (h : G.CanNet) :
    ∃ M' : EQC G, Nonempty (M'.net ≅ M) :=
  let ⟨M',_,b⟩ := MeshAPI.md_ext h (MeshAPI.cart_md h m)
  ⟨M',⟨b.iso⟩⟩

end OAI.NumberTheory.Langlands.AG
