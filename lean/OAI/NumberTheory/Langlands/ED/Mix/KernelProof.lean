module

public import OAI.NumberTheory.Langlands.ED.Mix.HeightCylinderAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.MoverAPI
import OAI.NumberTheory.Langlands.ED.Mix.Device.DevicePlain
import OAI.NumberTheory.Langlands.ED.Mix.PipeExact
import OAI.NumberTheory.Langlands.ED.Mix.Patch
import OAI.NumberTheory.Langlands.JetInfo

/-! # Kernel estimate from cylinder estimate -/

public section

namespace OAI.NumberTheory.Langlands.ED.Mix

open ArithmeticIntersections FundamentalCurve Arith

variable [Division]

private theorem patch_eq {W : Ac.{0}} [Tensor W] {R S : Arith}
    {F : TFun W R.B} {G : TFun W S.B} {m : AddMap R S} {M : m.Mover F G}
    {neg} (k : Test neg) (X : RelDiagram Unit R) (Y : RelDiagram Unit S)
    (h : M.Coh) :
    let Z := (Device.plain F G k.pattern X Y).cylinder.patch M
    Z.rank = k.rank (X.post m) Y ∧ Z.d = k.degree (X.post m) Y := by
  have e := Device.plain_match k.pattern X Y h
  rw [Test.rank, Test.degree, ← Test.cut_plain]
  exact ⟨e.rank,e.d⟩

theorem KernelAPI.of_cylinder [CylinderAPI] [SlotMoverAPI] : KernelAPI where
  usc := by
    intro G _ _ _ R _ _ D hc hs c hf neg k X Y
    simp_rw [show ∀ z, k.degree (X.post (via D c z)) Y = _ from
      fun z => (patch_eq k X Y (viaCoh D c z)).2.symm]
    exact CylinderAPI.usc hc hs hf _
  upper := by
    intro G _ _ _ _ _ _ _ _ R _ P L t l s h D hd c c' hf hle T ht neg k X Y w g hg f cont u r d slot
    subst D
    have hs := h.slots.horiz c hf
    have ji := h.slotJets.jetInfo w hs ht hle hg
    have hm : (slotMover s.D c T l s w g).Coh :=
      ((h.moverLaws hs ht hle).mover ji.gok).valid.toCoh.seq T.realize.coh_mover
    obtain ⟨a,b⟩ := patch_eq k X Y hm
    have income (z) := patch_eq k X Y (viaCoh s.D c z)
    rw [← b]
    apply CylinderAPI.full h rfl hf hle ht _ w hg cont _ _ (a.trans slot)
    · rw [← r 1, ← (income 1).1]
      exact Patch.nonneg _
    · intro z hz
      exact ⟨(income z).1.trans (r z), (income z).2.trans_le (d z hz)⟩

end OAI.NumberTheory.Langlands.ED.Mix
