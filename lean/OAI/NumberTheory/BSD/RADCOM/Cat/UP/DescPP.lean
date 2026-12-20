module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.DescExact
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Exact
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map

/-!
# Cut action and length for descended functors
-/

@[expose] public section
noncomputable section
open Filter OAI.NumberTheory.HeckeWeil.AR
open scoped Topology
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.UP.PreFun

variable {ι : Type*} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}
variable [Small.{1} ι] [UPTheory]

variable [∀ i, (C i).Reg]
variable {D : Sheet} (p : PreFun U C D) [p.Inverts] [p.MidExact]

@[instance_reducible, no_expose, instance] def descPP : p.desc.PP :=
  let := p.desc_midExact
  p.desc.canonicalPP

theorem desc_cut (hx : Fits U X)
    (h : ∀ᶠ i in (U : Filter ι), A i ≤ (X i).full) :
    p.desc.cut (UP.cut U A) = (p.arr (fun i => (X i).incl (A i))).im := by
  rw [← im_arr_incl hx h, p.desc.cut_im (Map.dom_all ..) (Map.dom_all ..),
    p.desc_arr hx.incl]

instance [D.Length] [p.LengthPreserving] : p.desc.LengthPreserving := by
  apply Map.LengthPreserving.of_rk
  intro x _
  obtain ⟨X,hx,rfl⟩ := ob_lift x
  rw [p.desc_ob hx]
  exact tendsto_nhds_unique (LengthPreserving.tendsto_rk hx) (ob_rk hx)

instance [D.Length] [p.LengthPreserving] : p.desc.Reflects :=
  p.desc.reflects_of_length

end OAI.NumberTheory.BSD.RADCOM.Sheet.UP.PreFun
