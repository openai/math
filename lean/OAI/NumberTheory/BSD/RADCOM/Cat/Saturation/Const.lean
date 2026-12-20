module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Saturation.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkOps

/-!
# Constant UP links on fixed objects
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Ret

variable [UPTheory] {ι : Type} {C : Sheet} [C.Length] [C.Reg]
  [C.Tensor] [C.Rectangle] [C.ProductLength] {U : Ultrafilter ι}
  (r : C.Ret U) {X Y : C.Ob}

/-- A fixed object, as a constant UP link. -/
def link (h : r.Fixed X) : r.φ.UPLink where
  src := fun _ => X
  tgt := X
  fits := ⟨_, .of_forall fun _ => le_rfl⟩
  dom := r.φ.dom_all _
  iso := X.id
  iso_on := by rw [r.ob_eq h]; wt
  isIso := by wt

@[simp] theorem src_link (h : r.Fixed X) (i) : (r.link h).src i = X := rfl
@[simp] theorem tgt_link (h : r.Fixed X) : (r.link h).tgt = X := rfl
@[simp] theorem iso_link (h : r.Fixed X) : (r.link h).iso = X.id := rfl


theorem link_mul (hX : r.Fixed X) (hY : r.Fixed Y) (h : r.Fixed (X * Y)) :
    r.link h = r.link hX * r.link hY := by
  refine Map.UPLink.ext rfl ?_
  change _ = X.id * Y.id ⊚ r.φ.split (UP.ob U (fun _ => X)) (UP.ob U (fun _ => Y))
  rw [r.split_eq hX hY]
  simp [← Ob.id_mul]

theorem link_one (h : r.Fixed 1) : r.link h = 1 := by
  refine Map.UPLink.ext rfl ?_
  change _ = r.φ.unit
  simp [r.unit, Ob.id_one]

variable {r} {f : C.Arr}

theorem Keeps.arr (h : r.Keeps f) :
    (r.link h.src).Arr (r.link h.tgt) (fun _ => f) f where
  host := .of_forall fun _ => ⟨rfl,rfl⟩
  eq := by
    have hi : f.src.id.inv = f.src.id := (Ob.iso_id _).inv_eq_of_right rfl (by simp)
    simp [Map.UPLink.arr, h.arr_eq, hi]

theorem Keeps.arr_on (h : r.Keeps f) (hX : r.Fixed X) (hY : r.Fixed Y)
    (hf : f :ₒ X ⟶ Y := by wt) :
    (r.link hX).Arr (r.link hY) (fun _ => f) f := by
  obtain ⟨rfl,rfl⟩ := hf
  exact h.arr

end OAI.NumberTheory.BSD.RADCOM.Sheet.Ret
