module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineTensor

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
variable {f : R →+* S} {g : R →+* T} {k : R →+* U} {X Y Z : Sch R}

namespace LineBundle
variable {L M N : LineBundle X}

namespace Section

@[ext] theorem ext {s t : L.Section}
    (h : ∀ {S : Type} [CommRing S] {f : R →+* S} (x : X.pt f), s.app x = t.app x) : s = t := by
  cases s; cases t
  congr; funext S _ f x; exact h x

instance : Zero L.Section where zero := ⟨fun _ => 0, by simp⟩
instance : Add L.Section where add s t := ⟨fun x => s.app x + t.app x, by simp⟩
instance : Neg L.Section where neg s := ⟨fun x => -s.app x, by simp⟩
instance : Sub L.Section where sub s t := ⟨fun x => s.app x - t.app x, by simp⟩

instance : SMul R L.Section where
  smul r s := {
    app {_} _ {f} x := f r • s.app x
    naturality i h e := by simp; rw [← RingHom.comp_apply, h] }

@[simp] theorem zero_app (x : X.pt f) : (0:L.Section).app x = 0 := rfl
@[simp] theorem add_app (s t : L.Section) (x : X.pt f) :
    (s+t).app x = s.app x + t.app x := rfl
@[simp] theorem neg_app (s : L.Section) (x : X.pt f) :
    (-s).app x = -s.app x := rfl
@[simp] theorem sub_app (s t : L.Section) (x : X.pt f) :
    (s-t).app x = s.app x - t.app x := rfl
@[simp] theorem smul_app (r : R) (s : L.Section) (x : X.pt f) :
    (r • s).app x = f r • s.app x := rfl

instance : AddCommGroup L.Section :=
  letI : SMul ℕ L.Section := ⟨fun n s => (n : R) • s⟩
  letI : SMul ℤ L.Section := ⟨fun n s => (n : R) • s⟩
  Function.Injective.addCommGroup
    (fun s => (fun S (_ : CommRing S) f x => s.app x :
      ∀ S (_ : CommRing S) (f : R →+* S) (x : X.pt f), L.fiber x))
    (fun _ _ h => ext (fun {S} _ {f} x => congr($h S _ f x)))
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun s n => by
      funext S _ f x
      change f (n : R) • s.app x = n • _
      simp [Nat.cast_smul_eq_nsmul])
    (fun s n => by
      funext S _ f x
      change f (n : R) • s.app x = n • _
      simp [Int.cast_smul_eq_zsmul])

instance : Module R L.Section where
  smul_zero _ := by ext; simp
  zero_smul _ := by ext; simp
  one_smul _ := by ext; simp
  smul_add _ _ _ := by ext; simp [smul_add]
  add_smul _ _ _ := by ext; simp [add_smul]
  mul_smul _ _ _ := by ext; simp [mul_smul]

end Section

def evalSection (L : LineBundle X) (x : X.pt f) : L.Section →ₛₗ[f] L.fiber x where
  toFun s := s.app x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pullSection (L : LineBundle X) (u : Y ⟶ X) : L.Section →ₗ[R] (L.pull u).Section where
  toFun s := s.pull u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def bcSection (L : LineBundle X) (f : R →+* S) : L.Section →ₛₗ[f] (L.bc f).Section where
  toFun s := s.bc f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Section.mul (s : L.Section) (t : M.Section) : (L*M).Section where
  app x := LineMod.tmul (s.app x) (t.app x)
  naturality i h e := by
    change ((L.map i h e).tensor _) _ = _
    simp

end LineBundle
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
