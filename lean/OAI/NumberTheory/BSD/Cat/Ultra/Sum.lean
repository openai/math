module
public import OAI.NumberTheory.BSD.Cat.Ultra.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage
open Obj HeckeWeil.AR

variable {C : Stage}

@[implicit_reducible]
def sumTransport (C : Stage) (ι : Type) [Finite ι] :
    Transport (fun _ : ι => C) C where
  adm _ := True
  adm_prod _ _ := trivial
  adm_zero _ := trivial
  adm_iso _ _ := trivial
  obj {X} _ := C.pi X
  map _ _ := Hom.piMap
  map_id _ := rfl
  map_add _ _ _ _ := rfl
  map_comp _ _ _ _ _ := rfl

section Finite
variable {ι : Type} [Finite ι] {X Y : ι → C.Obj}

private theorem sum_ker (f : ∀ i, X i ⟶ₒ Y i) :
    (Hom.piMap f).ker = Cut.pi fun i => (f i).ker := by
  ext x
  rw [Hom.mem_ker, Cut.mem_pi]
  simp only [Hom.mem_ker]
  exact funext_iff

private theorem sum_range (f : ∀ i, X i ⟶ₒ Y i) :
    (Hom.piMap f).range = Cut.pi fun i => (f i).range := by
  ext x
  rw [Hom.mem_range, Cut.mem_pi]
  simp only [Hom.mem_range]
  constructor
  · rintro ⟨y, rfl⟩ i
    exact ⟨y i, rfl⟩
  · intro h
    choose w hw using h
    exact ⟨w, funext hw⟩

instance : (C.sumTransport ι).Exact where
  adm_sub _ _ := trivial
  adm_quot _ _ := trivial
  map_exact _ _ _ f g h :=
    (sum_range f).trans ((congrArg Cut.pi (funext h)).trans (sum_ker g).symm)

@[implicit_reducible]
def sumLink (C : Stage) (X : ι → C.Obj) : (C.sumTransport ι).Link X (C.pi X) :=
  (C.sumTransport ι).root trivial

theorem sumLink_relHom (f : ∀ i, X i ⟶ₒ Y i) :
    (C.sumLink X).relHom (C.sumLink Y) f (Hom.piMap f) := by
  apply Hom.ext
  intro x
  exact congrArg (Hom.piMap f) ((C.sumLink X).iso.symm_apply_apply x)

theorem sumLink_relCut (U : ∀ i, (X i).Cut) :
    (C.sumLink X).relCut U (Cut.pi U) := by
  change Hom.map (C.pi X).id (Hom.piMap fun i => (U i).incl).range = _
  rw [Hom.id_map, sum_range]
  simp

end Finite

variable {ι : Type} [Fintype ι] {X : ι → C.Obj} {x : C.Obj}

theorem Transport.Link.sum_vol (l : (C.sumTransport ι).Link X x) :
    ∑ i, (X i).vol = x.vol :=
  (vol_pi X).symm.trans l.iso.vol_eq

end OAI.NumberTheory.ShaFiniteness.Stage
