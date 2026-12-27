module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
variable {G H : GS R}

namespace Biext
variable (P : Biext G H)
variable {f : R →+* S} {g : R →+* T} {k : R →+* U}

@[simp] theorem map_id (x : (P.obj f).E) : P.map (g:=f) (.id S) rfl x = x := by
  apply P.frame.injective
  rw [frame_map, LineBundle.mapTotal_id]

theorem map_map (i : S →+* T) (h : i.comp f = g) (j : T →+* U) (h' : j.comp g = k) (x : (P.obj f).E) :
    P.map j h' (P.map i h x) = P.map (j.comp i) (ringHom_triangle h h') x := by
  apply P.frame.injective
  rw [frame_map, frame_map, frame_map, LineBundle.mapTotal_mapTotal]

@[simp] theorem map_smul (i : S →+* T) (h : i.comp f = g) (r : Sˣ) (x : (P.obj f).E) :
    P.map i h (r • x) = Units.map i.toMonoidHom r • P.map i h x := by
  apply P.frame.injective
  rw [frame_map, frame_smul, frame_smul, frame_map, LineBundle.mapTotal_smul]

@[simp] theorem fst_frame_symm (x : P.line.Total f) :
    (P.obj f).fst (P.frame.symm x) = x.point.1 := by
  simpa using (congrArg Prod.fst (P.point_frame (P.frame.symm x))).symm

@[simp] theorem snd_frame_symm (x : P.line.Total f) :
    (P.obj f).snd (P.frame.symm x) = x.point.2 := by
  simpa using (congrArg Prod.snd (P.point_frame (P.frame.symm x))).symm

theorem exists_of_frame (a : G.pt f) (b : H.pt f)
    (h : Nonempty (P.line.fiber (a,b)).Frame) :
    ∃ x, (P.obj f).fst x = a ∧ (P.obj f).snd x = b :=
  ⟨P.frame.symm ⟨(a,b),h.some⟩, P.fst_frame_symm _, P.snd_frame_symm _⟩

theorem exists_pair [IsLocalRing S] (a : G.pt f) (b : H.pt f) :
    ∃ x, (P.obj f).fst x = a ∧ (P.obj f).snd x = b :=
  P.exists_of_frame a b inferInstance

def pick [IsLocalRing S] (a : G.pt f) (b : H.pt f) : (P.obj f).E :=
  P.frame.symm ⟨(a,b), (inferInstance : Nonempty _).some⟩

@[simp] theorem fst_pick [IsLocalRing S] (a : G.pt f) (b : H.pt f) :
    (P.obj f).fst (P.pick a b) = a := P.fst_frame_symm _

@[simp] theorem snd_pick [IsLocalRing S] (a : G.pt f) (b : H.pt f) :
    (P.obj f).snd (P.pick a b) = b := P.snd_frame_symm _

-- Projection of map simp attributes would need editing Biext. Add aliases with fresh names.
@[simp] theorem fst_map_eq (i : S →+* T) (h : i.comp f = g) (x) :
    (P.obj g).fst (P.map i h x) = G.map i h ((P.obj f).fst x) := P.fst_map ..

@[simp] theorem snd_map_eq (i : S →+* T) (h : i.comp f = g) (x) :
    (P.obj g).snd (P.map i h x) = H.map i h ((P.obj f).snd x) := P.snd_map ..

end Biext
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
