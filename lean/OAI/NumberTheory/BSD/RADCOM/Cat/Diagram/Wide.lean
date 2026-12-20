module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Diagram.Rack
public import OAI.NumberTheory.BSD.RADCOM.Cat.Diagram.Ops
import OAI.NumberTheory.BSD.RADCOM.Cat.Diagram.Build
import OAI.NumberTheory.BSD.RADCOM.Cat.Diagram.RackAPI
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalSub
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NarrowMap

/-!
# Existence of a rack from closure properties
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

variable {C : Sheet} [C.Ab] {N : Net} {P : C.Table N → Prop}

public structure Table.Wide (P : C.Table N → Prop) : Prop where
  valid {X} : P X → X.Valid
  zero : P 0
  plus {X Y} : P X → P Y → P (X ⊞ Y)
  kernel {X Y f} : P X → P Y → X.IsHom Y f → P (X.sub fun i => (f i).ker)
  cokernel {X Y f} : P X → P Y → X.IsHom Y f → P (Y.quot fun i => (f i).im)

namespace Rack
variable (R : Rack (Table.Valid (C := C) (N := N)))

lemma wide (h : Table.Wide P) : Wide (fun X => P (R.table X)) where
  zero := R.table_zero ▸ h.zero
  plus hx hy := R.table_plus .. ▸ h.plus hx hy
  kernel f hx hy := by
    rwₒ [R.table_sub]
    rw [show R.slice f.ker = (fun i => (R.raw f i).ker) from
      funext fun i => (R.pt i).cut_kerT f]
    exact h.kernel hx hy (R.isHom_raw f)
  cokernel f hx hy := by
    rwₒ [R.table_quot]
    rw [show R.slice f.im = (fun i => (R.raw f i).im) from
      funext fun i => (R.pt i).cut_imT f]
    exact h.cokernel hx hy (R.isHom_raw f)

def via [Wide (fun X => P (R.table X))]
    (valid : ∀ T, P T → T.Valid) : Rack P where
  cat := R.cat.narrow (fun X => P (R.table X))
  pt i := (R.pt i).comp (R.cat.narrowIncl _)
  edge e := {
    dom := fun _ => Map.Total.all _
    app := fun X => (R.edge e).app X.widen
    on := fun X => (R.edge e).on X.widen
    natural' := fun f _ _ =>
      (R.edge e).natural' f.widen (Map.Total.all _) (Map.Total.all _) }
  total _ := inferInstance
  add _ := inferInstance
  sub _ := inferInstance
  quot _ := inferInstance
  bij := fun _ _ h => Ob.widen_injective (R.table_injective h)
  range T := by
    constructor
    · rintro ⟨X,rfl⟩; exact X.widen_property
    · intro h
      obtain ⟨X,rfl⟩ := R.exists_ob (valid T h)
      exact ⟨⟨X,h⟩, rfl⟩
  faithful p h := Arr.widen_injective (R.faithful (Arr.widen_on.mpr p) h)
  full {X Y _} h := by
    obtain ⟨g,t,e⟩ := R.full (X := X.widen) (Y := Y.widen) h
    exact ⟨g.narrow (t.src ▸ X.widen_property) (t.tgt ▸ Y.widen_property),
      Arr.widen_on.mp t, e⟩

end Rack

public def Table.Wide.rack (h : Table.Wide P) : Rack P :=
  let := (diagramRack C N).wide h
  (diagramRack C N).via fun _ => h.valid

end OAI.NumberTheory.BSD.RADCOM.Sheet
