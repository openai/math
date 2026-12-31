module

public import OAI.NumberTheory.Langlands.ED.Mix.SeedExposure
public import OAI.NumberTheory.Langlands.FundamentalCurve.SlotsSlotsAPI
import OAI.NumberTheory.Langlands.Profile.Mass

namespace OAI.NumberTheory.Langlands.ED.Mix
open ArithmeticIntersections FundamentalCurve Arith Filter
open Jet.Low

section
variable {R : Arith}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  {P : PrimePlaces R} {L : ℝ} {t : Tape P L} {l : t.Label G} {s : Sample P G}
  {w : ℝ} {g : Profile G}

private theorem getBox (ok : l.SlotOK 0 g) : ∃ i : Box L, g ≤ i.profile :=
  ok.fits.resolve_left (not_lt.mpr g.mass_nonneg)

private theorem shape (v : l.HasSlots) (ok : l.SlotOK 0 g) (u) :
    u * (l.slots.slot w g).rank = t.mult * g.mass * u := by
  have ok' : l.slots.OK w g := ⟨ok.toFirm,.inr (getBox ok)⟩
  rw [v.valid.rank ok',l.slots_mult,mul_comm]

private theorem pay (u f) :
    bill l g w u f = u * (l.slots.slot w g).deg + t.mult * income g f := by
  unfold bill income
  rw [add_comm]
  simp only [mul_comm]

variable [T2Space G] [SecondCountableTopology G] [Ambient R] [SeedExposure]
variable (h : SlotSetup l s) (ok : l.SlotOK 0 g) {i : Box L} (b : g ≤ i.profile)
include h ok b

private theorem swing {D : Scene s} (fits : D.fits l w g) :
    Sandwich l i g w D.deck (D.jetHigh l w g) D.low D.high := by
  intro z _ e he
  have hp : 0 < max D.factor 1 := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  have tiny := div_pos he hp
  filter_upwards [SeedExposure.close h (w := w) ok b D.xc z tiny,
    SeedExposure.close h (w := w) ok b D.ac z tiny] with j hx ha
  refine (D.edge fits hx.1 z hx.2 ha.2).trans ?_
  have := mul_nonneg h.tape.mult_pos.le (j.2-j.1).mass_nonneg
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ this
  exact (mul_le_mul_of_nonneg_right (le_max_left ..) tiny.le).trans_eq
    (mul_div_cancel₀ _ hp.ne')

variable [Jet.Low.MixAPI] [SlotsAPI]

private theorem exactLow : Scene.Exact l s w g := by
  intro D fits u f pos cont full eqr
  have sw := swing h ok b fits
  have rk_eq : rk (D.jetHigh l w g) = u * (l.slots.slot w g).rank := by
    rw [shape h.slots.ambient ok]
    exact eqr
  rw [← pay]
  exact (Jet.Low.MixAPI.balanced h.toSetup h.slots.ambient ok b w _ sw pos
    (fun z hz => (full z hz).1.le)).2 rk_eq _ cont.continuousOn
      (fun z hz => (full z hz).2)

private theorem costLow (c k n : ℝ)
    (est : ∀ v C, Estimate l i g v C w k) :
    Scene.Cost l s (w+c) g (fun z => n + z.scale * c) (n+k) := by
  intro D fits u f pos cont good
  have sw := swing h ok b fits
  rw [← shape (w:=w+c) h.slots.ambient ok, ← pay]
  refine ⟨(Jet.Low.MixAPI.balanced h.toSetup h.slots.ambient ok b _ _ sw pos
    (fun z hz => (good z hz).rank)).1,?_⟩
  refine est _ _ sw pos (fun z hz => ?_) f cont.continuousOn n ?_
  · have t := good z hz
    exact ⟨t.rank,t.le,t.low,t.high⟩
  · intro z hz W lo hi
    rw [add_sub_cancel_left, mul_comm c]
    exact (good z hz).cost W lo hi
end

public theorem sceneProof [Jet.Low.MixAPI] [SeedExposure] [SlotsAPI] [Jet.SetupAPI] :
    SceneAPI where
  exact_bound h _ _ ok := exactLow h ok (getBox ok).choose_spec
  cost_bound h w _ ok := by
    obtain ⟨i,b⟩ := getBox ok
    obtain ⟨k,est⟩ := Jet.Low.MixAPI.estimate h.toPhase h.full h.mult ok b w
    exact ⟨k,fun c n _ => costLow (h.toPhase.slotSetup h.full) ok b c k n est⟩

end OAI.NumberTheory.Langlands.ED.Mix
