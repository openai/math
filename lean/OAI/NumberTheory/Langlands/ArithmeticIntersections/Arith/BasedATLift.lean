module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Unique
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedTI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetricIntegral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Square.SquareBundle
import OAI.NumberTheory.Langlands.AF.SubquotDense.DensityAT

/-! Lift additive transformations under form generation. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {C : Ac} {R S : Arith} {F : AF C R.B} {G H : AF C S.B} {close : Bool}

theorem AddMap.exists_square_of_wires [SquareAPI]
    (hf : F.FormGenerates close) (m n : AddMap R S) (g : AT m.g n.g)
    (hm : close = true → m.ContinuousForms)
    (hn : close = true → n.ContinuousForms)
    (hg : ∀ X, m.IntOn n g _ (F.bundle X).form) :
    ∃ c, m.Square n c g := by
  apply SquareAPI.lift
  intro Y
  have h : F.intervals Y ⊆ {L | m.IntOn n g Y L} := by
    rintro L ⟨X, h⟩
    exact SquareAPI.interval (hg X) h
  cases close
  · exact fun L => h (hf.interval L)
  · have hc : IsClosed {L | m.IntOn n g Y L} :=
      (Form.isClosed_integral (g.app Y)).preimage ((hm rfl Y).prodMk (hn rfl Y))
    exact fun L => closure_minimal h hc (hf.dense Y L)

namespace BasedAddMap

variable (m : BasedAddMap F G) (n : BasedAddMap F H) (e : AT G H)

/-- Forced coherent transformation on wires. -/
def wireC : AT ((F.seq R.obj).seq m.c) ((F.seq R.obj).seq n.c) :=
  m.cAI.hom.seq ((e.post S.obj).seq n.cAI.inv)

/-- Forced generic transformation on wires. -/
def wireG : AT ((F.seq R.gen).seq m.g) ((F.seq R.gen).seq n.g) :=
  m.gAI.hom.seq ((e.post S.gen).seq n.gAI.inv)

theorem map_wireC (X : C) :
    (m.bundle (F.bundle X)).map (n.bundle (F.bundle X)) ((m.wireC n e).app X) =
      (m.wireG n e).app X := by
  change (m.bundle (F.bundle X)).map (n.bundle (F.bundle X)) ((m.ciso X).hom ≫ₐ S.obj.map (e.app X) ≫ₐ (n.ciso X).inv) = _
  rw [Bundle.map_seq _ (G.bundle X), Bundle.map_seq _ (H.bundle X)]
  rfl

theorem fits_iff (c : AT m.c n.c) :
    m.Fits n c e ↔ ∀ X, c.app (F.bundle X).obj = (m.wireC n e).app X := by
  unfold Fits
  apply forall_congr'
  intro X
  rw [← (n.ciso X).hom_monic.cancel (f := c.app _)]
  simp [wireC]

private theorem compatible_sends (he : m.Compatible n e) {X} (p : (F.bundle X).Cut) :
    ((m.wireG n e).app X).Sends (m.g.sub p) (n.g.sub p) := by
  rw [Mor.sends_iff_push]
  have h := Mor.push_mono (n.giso X).inv (he p)
  unfold cut at h
  rw [← Mor.seq_push, ← Mor.seq_push, ← Mor.seq_push, IsoA.hom_inv, Mor.aid_push] at h
  exact h

theorem lift_at [SquareAPI] (hf : F.FormGenerates close)
    (hm : close = true → m.ContinuousForms)
    (hn : close = true → n.ContinuousForms)
    (he : m.Compatible n e) :
    ∃ c g, m.Square n.toAddMap c g ∧
      (∀ X, c.app (F.bundle X).obj = (m.wireC n e).app X) ∧
      (∀ X, g.app (F.bundle X).gen = (m.wireG n e).app X) := by
  obtain ⟨g, hg⟩ := hf.generic.exists_at m.exactG n.exactG
    (m.wireG n e) (fun p => m.compatible_sends n e he p)
  change ∀ X, g.app (F.bundle X).gen = _ at hg
  obtain ⟨c, hc⟩ := AddMap.exists_square_of_wires hf m.toAddMap n.toAddMap g hm hn (by
    intro X
    rw [AddMap.IntOn, m.form_bundle, n.form_bundle, Bundle.integral_form, hg]
    exact ⟨_, m.map_wireC n e X⟩)
  refine ⟨c, g, hc, ?_, hg⟩
  intro X
  apply (m.bundle (F.bundle X)).map_injective (n.bundle (F.bundle X))
  rw [hc.bundle_map, hg, map_wireC]

end BasedAddMap
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
