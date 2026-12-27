module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrameGrid.BlochPt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.BiextPt

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace Biext

variable {R : Type} [CommRing R] {G H : GS R} {ι : Type}

abbrev BlochPt (P : Biext G H) (q : ι → H.pts R)
    {S : Type} [CommRing S] (f : R →+* S) :=
  (P.obj f).BlochPt (fun j => H.map f rfl (q j))

@[instance_reducible]
def blochMap (P : Biext G H) (q : ι → H.pts R)
    {S T : Type} [CommRing S] [CommRing T]
      {f : R →+* S} {g : R →+* T}
    (i : S →+* T) (h : i.comp f = g) :
    P.BlochPt q f →+ P.BlochPt q g :=
  AddMonoidHom.mk' (fun x =>
    { base := G.map i h x.base
      frame := fun j => P.map i h (x.frame j)
      fst := by simp
      snd := fun j => by
        rw [P.snd_map, x.snd]
        exact H.map_map_eq h _ })
    (fun x y => FrameGrid.BlochPt.ext (map_add ..)
      (funext (fun _ => P.map_h i h (by simp))))

def BlochRepresentable (P : Biext G H) (q : ι → H.pts R) : Prop :=
  Nonempty (SchemeModel (P.BlochPt q) (fun i h => P.blochMap q i h))

end Biext
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
