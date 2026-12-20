module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Ultra
public import OAI.NumberTheory.BSD.RADCOM.C03.Envelope.Tasks
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.CohDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.FreeReplacement
public import OAI.NumberTheory.BSD.RADCOM.Cat.FreeUl
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.BoxProof
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Admissible
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TensorReflect
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Quasi
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Pull
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Reflect
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Complete
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Rectangle

/-!
# Existence of raw ultralimit

Via the abelian envelope applied to the relaxation chart
(previous files Kit/BoxProof).
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Filter Topology

local instance lp_quasi {C D : Sheet} [C.Ab] [D.Ab] [C.Length] [D.Length]
    (F : C.Map D) [F.Total] [F.PP] [F.IsEquiv] [F.LengthPreserving] :
    F.quasi.LengthPreserving := by
  apply Map.LengthPreserving.of_rk
  intro Y _
  rw [← F.rk_ob (F.dom_all _)]
  have h := (F.isIso_quasiTarget Y (by wt)).rk_eq
  rw [(F.quasiTarget.on Y).src, (F.quasiTarget.on Y).tgt] at h
  exact h

/-- Replacement of a rank complete tensor category by one with
free shape, up to equivalence. -/
public theorem Sheet.free_rank [FreeReplacement]
    (C : Sheet) [C.Ab] [C.Tensor] [C.Rectangle] [C.Biexact]
    [C.Length] [C.Complete] [C.ProductLength] :
    ∃ (G : Sheet) (_ : G.Ab) (_ : G.Tensor) (_ : G.Rectangle) (_ : G.Biexact)
      (_ : G.Tag) (_ : G.StrictZero) (_ : G.FreeShape)
      (_ : G.Length) (_ : G.Complete) (_ : G.ProductLength)
      (g : C.Map G) (_ : g.Total) (_ : g.PP) (_ : g.Sym) (_ : g.IsEquiv),
      g.LengthPreserving := by
  obtain ⟨G, a, t, tg, z, f, F, _, _, _, _⟩ := FreeReplacement.exists_free C
  let r := F.liftRectangle
  have : F.Rect := F.liftRect
  let l := F.pullLength
  have : F.LengthPreserving := F.pullLength_lengthPreserving
  refine ⟨G, a, t, r, F.reflect_biexact, tg, z, f, l, F.reflect_complete,
    F.reflect_productLength, F.quasi, inferInstance, inferInstance, inferInstance,
    inferInstance, lp_quasi F⟩

namespace Coh.Ultra

variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
variable {W : ι → Coh} [∀ i, (W i).Core] {V : Coh} [V.Strict]

/-- Exact realization of a limit kit gives a raw limit. -/
def Kit.ultra {g : (UP U (fun i => (W i).G)).Map V.G} [g.Total] [g.PP] [g.Sym]
    [g.IsEquiv] [g.LengthPreserving]
    (k : Kit g) (r : Envelope.Realization V k.c k.P k.I) (hr : r.Onto) :
    Ultra U W V where
  g := g
  Pass a l B := ∃ A, k.L A a l ∧ r.send A = B
  passLaw := {
    typed := by
      rintro _ _ _ ⟨_, ha, rfl⟩
      exact ⟨k.adm ha, (k.rel.src ha).mono fun _ e => e.symm, r.bundle (k.rel.ok ha),
        (r.eta (k.rel.ok ha)).trans (k.rel.tgt ha).symm⟩
    exists_pass h l e := by
      obtain ⟨A, ha⟩ := k.has h l e
      exact ⟨_, A, ha, rfl⟩
    exists_src b := by
      obtain ⟨A, hA, h⟩ := hr b
      obtain ⟨a, l, ha⟩ := k.rel.exists_link hA
      exact ⟨a, l, A, ha, h⟩
    relax := by
      rintro _ _ _ ⟨A, ha, rfl⟩
      exact (k.rel.relax ha).congr
        (.of_forall fun _ => ⟨fun _ => .rfl, fun _ => rfl⟩)
        ⟨fun _ => (r.reg (k.rel.ok ha)).symm, fun e => (r.deg e).symm⟩
    pass_zero := by
      obtain ⟨A, ha⟩ := k.has (Adm.zero ..) 0 (.of_forall fun i => (W i).η.ob_zero)
      refine ⟨A, ha, (r.bundle (k.rel.ok ha)).eq_zero (V.tor_iff.mpr ?_)⟩
      rw [r.eta (k.rel.ok ha), ← k.rel.tgt ha]
      simp
    pass_one := ⟨_, k.unit, r.unit⟩
    pass_mul := by
      rintro _ _ _ _ _ _ ⟨_, ha, rfl⟩ ⟨_, hb, rfl⟩
      exact ⟨_, k.mul ha hb, r.box (k.rel.ok ha) (k.rel.ok hb)⟩
    pass_plus := by
      rintro _ _ _ _ _ _ ⟨_, ha, rfl⟩ ⟨_, hb, rfl⟩
      exact ⟨_, k.rel.plus ha hb, r.plus (k.rel.ok ha) (k.rel.ok hb)⟩ }

public theorem over [ChartTheory] [Envelope.Available] [FreeUl U]
    {G : Sheet} [G.Ab] [G.Tensor] [G.Biexact] [G.Rectangle] [G.StrictZero]
    [G.Tag] [G.Length] [G.Ranked] [G.ProductLength]
    (g : (UP U (fun i => (W i).G)).Map G)
    [g.Total] [g.PP] [g.Sym] [g.IsEquiv] [g.LengthPreserving] :
    ∃ (O : Coh.Over G) (_ : O.coh.Strict) (_ : O.coh.Metric),
      ∃ P, PassLaw U W O.coh g P := by
  obtain ⟨k⟩ := kit g
  obtain ⟨_, q⟩ := k.full
  obtain ⟨O, s, m, r, h⟩ := Envelope.Available.realize_onto k.rel.law k.monoidal q
  exact ⟨O, s, m g.quasi.reflect_complete k.closed, _, (k.ultra r h).passLaw⟩

public theorem exists_ultra [FreeReplacement] [ChartTheory] [Envelope.Available]
    (U : Ultrafilter ι) [FreeUl U] (W : ι → Coh) [∀ i, (W i).Core] :
    ∃ (V : Coh) (_ : V.Strict) (_ : V.Metric) (_ : V.G.FreeShape),
      Nonempty (Ultra U W V) := by
  obtain ⟨G, _, _, _, _, _, _, f, _, _, _, g, _, _, _, _, _⟩ :=
    Sheet.free_rank (UP U (fun i => (W i).G))
  obtain ⟨O, s, m, P, h⟩ := over g
  exact ⟨O.coh, s, m, f, ⟨{g := g, Pass := P, passLaw := h}⟩⟩

end Coh.Ultra
end OAI.NumberTheory.BSD.RADCOM
