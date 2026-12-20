module
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.EndpointV
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.UltraPD
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.MatrixLimitService

/-!
# Single-frame matrix relaxation

Interface between EI limit theory on a cone and relaxation on cuts via the link.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open Energy Sheet Filter Set
open scoped Topology

universe u

local notation:90 d:90 " ↾ₗ " x:90 => Deg.comap d (Subtype.val : (Iic (Ob.full x)) → _)

variable {ι : Type u} {U : Ultrafilter ι} {B : Blocks} {v : Dims B}
variable {C : ι → Sheet} [∀ i, (C i).Length] [∀ i, (C i).Complete]

structure MatrixNet (U : Ultrafilter ι)
    (d : ∀ i, Deg (C i).Cut (Form v)) (x : ∀ i, (C i).Ob) : Prop where
  host : ∀ᶠ i in U, ∀ ⦃a⦄, (d i).Reg a → a ≤ (x i).full
  eiNet : ∃ e E, EINet U (fun i => d i ↾ₗ x i) e E

namespace MatrixNet
variable [_root_.Small.{1} ι] [UPTheory] {D : Sheet} [D.Length] [D.Complete]
variable {F : (UP U C).Map D} [F.PP] [F.LengthPreserving] {m : F.UPLink}
variable {x : ∀ i, (C i).Ob} {X : D.Ob} (hx : m.Endpoints x X)
variable {d : ∀ i, Deg (C i).Cut (Form v)} (h : MatrixNet U d x)
include h hx


theorem bdd : VRelaxBdd U d := by
  obtain ⟨_,_,hn⟩ := h.eiNet
  obtain ⟨r,hr⟩ := hn.net.vRelaxBdd hx.rankCone
  refine ⟨r,?_⟩
  filter_upwards [hr,h.host] with i hi hh
  intro a ha
  exact hi (x := ⟨_,hh ha⟩) ha

theorem exists_relax [FreeUl U] [MatrixLimitService.{u}] :
    ∃ c, VRelax U m.Cut d c := by
  obtain ⟨_,_,hn⟩ := h.eiNet
  obtain ⟨_,hc⟩ := MatrixLimitService.vRelax hx.rankCone hn
  exact ⟨_,hx.vRelax_vrelax hc⟩

variable {c : Deg D.Cut (Form v)} (hc : VRelax U m.Cut d c)
include hc

theorem eiLimit :
    ∃ e E, EILimit hx.rankCone (fun i => d i ↾ₗ x i) (c ↾ₗ X) e E := by
  obtain ⟨e,E,hn⟩ := h.eiNet
  exact ⟨e,E,hn,hx.vRelax_rankCone hc⟩

theorem recover_bot : VRecover U m.Cut d c ⊥ ⊥ := by
  obtain ⟨_,_,hl⟩ := h.eiLimit hx hc
  exact hx.vrecover_iff.mp hl.bot

theorem recover_full : VRecover U m.Cut d c (fun i => (x i).full) X.full := by
  obtain ⟨_,_,hl⟩ := h.eiLimit hx hc
  exact hx.vrecover_iff.mp hl.top

end MatrixNet
end OAI.NumberTheory.BSD.RADCOM.Deg
