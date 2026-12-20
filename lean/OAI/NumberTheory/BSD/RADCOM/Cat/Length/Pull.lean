module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Build
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.MapDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Total

/-! Pullback of charge and length. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map
open OAI.NumberTheory.HeckeWeil.AR
variable {C D : Sheet} (F : C.Map D) [F.Total] [F.PP]

/-- Pull back a charge through any total PP map. On an object fiber,
multiply nothing: simply use the charge of the image cut. For global cuts
we sum the objectwise values, as objects can collide under the map. -/
def pullCharge (q : D.Charge) : C.Charge :=
  Charge.ofFiber (fun _ U => q (F.cut U))
    (fun _ U V hu hv => by rw [F.cut_infT hu hv, F.cut_sup]; exact q.val ..)
    (fun f U hu => by
      rw [F.cut_mapT hu, F.cut_infT hu f.ker_le_full, F.cut_kerT]
      exact q.map _ (by simpa using F.cut_le_fullT hu))

theorem pullCharge_apply (q : D.Charge) {A : C.Ob} {U} (h : U ≤ A.full) :
    F.pullCharge q U = q (F.cut U) :=
  Charge.ofFiber_eval h

theorem pullCharge_preserves (q : D.Charge) : F.Preserves (F.pullCharge q) q :=
  fun _ _ _ h => (F.pullCharge_apply q h).symm

@[simp] theorem obj_pullCharge (q : D.Charge) (A : C.Ob) :
    (F.pullCharge q).obj A = q.obj (F.ob A) := by
  rw [Charge.obj, Charge.obj, F.pullCharge_apply q le_rfl, F.cut_fullT]

variable [D.Length]

@[instance_reducible]
def pullLength : C.Length :=
  ⟨F.pullCharge (Length.charge D), Charge.mono_of_fiber _ fun _ _ _ hu hv => by
    rw [F.pullCharge_apply _ (hu.trans hv), F.pullCharge_apply _ hv]
    exact Length.mono (F.cut_mono hu)⟩

theorem pullLength_lengthPreserving :
    letI := F.pullLength
    F.LengthPreserving :=
  let := F.pullLength
  ⟨fun h k => F.pullCharge_preserves _ h k⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
