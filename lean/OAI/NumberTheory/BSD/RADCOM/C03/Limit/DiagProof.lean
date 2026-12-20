module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Diag
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Square
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Constant
import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Neutral
import OAI.NumberTheory.BSD.RADCOM.C09.Relax.Pressure
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Relax
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Map
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map

/-!
# Proof of diagonal theory
-/

namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
noncomputable section
open Sheet Filter Topology

variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V Z : Coh}
variable [∀ i, (W i).Core] [V.Core] [Z.Core]
variable (L : Ultra U W V) (F : ∀ i, Z.Strong (W i))

omit [V.Core] in
theorem exists_generic :
    ∃ g : Z.G.Map V.G, ∃ _ : g.Total, ∃ _ : g.PP, ∃ _ : g.Sym, ∃ _ : g.Strict,
      ∃ l, L.DiagLaw F g l := by
  let H := UP.constant L.g (fun i => (F i).g)
  obtain ⟨s,hs,-⟩ := H.exists_strict_section (fun _ => True)
    (Shape.Closed.top _) (fun X => ⟨H.link X, by wt, trivial⟩)
  refine ⟨s.replace,inferInstance,inferInstance,inferInstance,s.strict hs,
    fun X => UP.constantLink (s.l X), ?_⟩
  have d := H.dom_all
  have src : ∀ X, (s.l X).src = X := fun X => s.src (d X)
  constructor
  · intro X
    rw [UP.src_constantLink,src]
  · intro; rfl
  · intro X Y f hf
    rw [s.replace_arr hf (d _) (d _)]
    exact UP.constantLink_arr _ _ (by rw [src,src]; exact hf)
  · intro X A ha
    rw [s.replace_cut (d _) ha]
    exact UP.constantLink_cut _ (by rw [src]; exact ha)
  · rw [hs.one, UP.constantLink_one]
  · intro X Y
    rw [hs.mul X Y (d _) (d _), UP.constantLink_mul]
  · intro X Y
    rw [hs.plus X Y (d _) (d _), UP.constantLink_plus]

def relation (l : Z.G.Ob → L.g.UPLink) (A : Z.C.Ob) (B : V.C.Ob) : Prop :=
  Z.Bundle A ∧ L.Pass (fun i => (F i).c.ob A) (l (Z.η.ob A)) B

namespace DiagLaw
variable {L F} {g : Z.G.Map V.G} [g.Total] [g.PP] [g.Sym] [g.Strict]
  {l : Z.G.Ob → L.g.UPLink} (h : L.DiagLaw F g l)
include h

omit [V.Core] [g.Total] [g.Sym] [g.Strict] in
theorem exists_relation {A} (ha : Z.Bundle A) : ∃ B, L.relation F l A B := by
  have a : Adm U W (fun i => (F i).c.ob A) :=
    ⟨.of_forall (fun i => (F i).bundle ha),
     (SLaw.UI.const _ _).congr (.of_forall fun i => ((F i).slope ha).symm)⟩
  obtain ⟨B,b⟩ := L.passLaw.exists_pass a (l (Z.η.ob A)) (by
    rw [h.src]
    exact .of_forall fun i => (F i).eta_ob _)
  exact ⟨B,ha,b⟩

omit [V.Core] in
theorem builder : Strong.Builder Z V g (L.relation F l) where
  rk X := by
    have t := (l X).rk
    rw [h.tgt,h.src] at t
    exact tendsto_nhds_unique (t.congr (fun i => (F i).g.rk_ob ((F i).g.dom_all X)))
      tendsto_const_nhds
  bundle r := ⟨r.1, (L.passLaw.typed r.2).2.2.1⟩
  η r := (L.passLaw.typed r.2).2.2.2.trans (h.tgt _)
  one := by
    refine ⟨Z.bundle_one, ?_⟩
    simp only [Sheet.Map.ob_one,h.one]
    exact L.passLaw.pass_one
  mul r s := by
    refine ⟨r.1.mul s.1, ?_⟩
    simp only [Sheet.Map.ob_mulT,h.mul]
    exact L.passLaw.pass_mul r.2 s.2
  plus r s := by
    refine ⟨r.1.plus s.1, ?_⟩
    simp only [Sheet.Map.ob_plusT,h.plus]
    exact L.passLaw.pass_plus r.2 s.2
  ess {A} ha := by
    obtain ⟨B,r⟩ := h.exists_relation ha
    exact ⟨A,B,A.id,r,⟨rfl,rfl⟩,A.iso_id⟩
  P_fin r _ p t nn le := by
    let a : L.BLink := ⟨_,_,_,r.2⟩
    have k : Pens.Pass U a.g.Cut (fun i => p.map (F i).g.cut) (p.map g.cut) :=
      ⟨fun _ => tendsto_const_nhds, fun j => h.cut (le j)⟩
    exact tendsto_nhds_unique ((a.relaxed.tendsto_P k tendsto_const_nhds).congr
      (fun i => (F i).P_fin r.1 p t nn le)) tendsto_const_nhds

theorem exists_diag [Strong.BuildTheory] :
    ∃ D : L.Diag F, D.Over g ∧ D.link = l := by
  obtain ⟨M,m,e⟩ := Strong.BuildTheory.build h.builder
  have passes {A} (ha : Z.Bundle A) :
      L.Pass (fun i => (F i).c.ob A) (l (Z.η.ob A)) (M.c.ob A) := by
    obtain ⟨_,r⟩ := h.exists_relation ha
    rw [e r]
    exact r.2
  let D : L.Diag F := ⟨M.changeG g m,l,h,passes⟩
  exact ⟨D,⟨fun _ => rfl,fun _ => rfl,fun _ => rfl⟩,D.l_eq_link.symm⟩

end DiagLaw
end
end OAI.NumberTheory.BSD.RADCOM.Coh.Ultra

namespace OAI.NumberTheory.BSD.RADCOM.Coh.Limit

public theorem diagTheory [Strong.BuildTheory] : DiagTheory where
  nonempty L F := by
    obtain ⟨_,_,_,_,_,_,h⟩ := L.exists_generic F
    exact ⟨h.exists_diag.choose⟩
  given _ := fun h => h.exists_diag

end OAI.NumberTheory.BSD.RADCOM.Coh.Limit
