module

public import OAI.NumberTheory.Langlands.LatticeModifications.EmissionSector
public import OAI.NumberTheory.Langlands.LatticeModifications.Scenery
public import OAI.NumberTheory.Langlands.LatticeModifications.RateSchedule
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.PinBroker
open LatticeModifications Supply Filter

/-! ## Postage agrees

The yearly record's scales need not match literally across
a lane. But they are regulated, with settlement pixels
unchanged by simultaneously shifting palette and references.
This gives exact equality of stamp postages.
-/

variable {L : Type} [Fintype L] {c : ClockData L}

/-- Palette and references spun by the same amount. -/
@[expose] def Sync (s t : Schedule c) : Prop :=
  ∃ r, (∀ i, t.reference i = s.reference i + r) ∧
    (∀ a, t.color a = c.shift r (s.color a))

theorem Sync.ratio {s t : Schedule c} (h : Sync s t) : t.ratio = s.ratio := by
  obtain ⟨r, hx, hy⟩ := h
  funext b
  rw [Schedule.ratio, Schedule.ratio, hx, hy]
  simp only [c.speed_shift, div_pow, Finset.prod_div_distrib, ← c.vol_prod_panel, c.vol_add]
  rw [mul_assoc, mul_div_cancel₀ _ (c.vol_pos _).ne']

variable {I J : Type} {S : Theme I} {T : Theme J}
  {U : UFrame I} {V : UFrame J} {A : S.Patch} {B : T.Patch}
  {x : S.Pad U} {y : T.Pad V} {F G : Face}
  {q : Fuel} {s : I → Schedule c} {t : J → Schedule c}
private theorem unit_post (fu : A.Fueled U q s)
    (hx : A.Apt F F x) (sub : G ⊆ F) :
    ∀ᶠ i in U.f, (x.data.scale i).unit (x.data.mark G i) =
      (q.scale (s i) (x.data.tray i)).unit (x.data.mark G i) := by
  have ok : A.OK {x.card} x.data := hx.works
  have d : x.data.decks {x.card} G := by
    refine ⟨hx.valid, ⟨_,Finset.mem_singleton_self _⟩,?_,ok.tray⟩
    intro a ha
    obtain ⟨b,hb,-,r⟩ := hx.small a ha
    rw [← r]
    exact sub.trans hb.1
  filter_upwards [fu, d.finalMarker.valid, ok.scale, ok.tray] with i hi hd h r
  rw [← Fuel.regulator_unit]
  refine Finset.prod_congr rfl fun a ha => ?_
  rw [← r, hi] at h
  exact h _ (hd.2 ha)

/-- Synchronized schedules on linked pads give identical payments. -/
theorem payment_eq {b : U.Branch V}
    (fu : A.Fueled U q s) (fv : B.Fueled V q t)
    (h : ∀ᶠ j in V.f, Sync (s (b.base j)) (t j))
    (hx : A.Apt F F x) (hy : B.Apt F F y)
    (tray : ∀ᶠ j in V.f, y.data.tray j = x.data.tray (b.base j))
    (sub : G ⊆ F) :
    ∀ᶠ j in V.f,
      (y.data.scale j).payment (y.data.mark G j) =
        (x.data.scale (b.base j)).payment (x.data.mark G (b.base j)) := by
  filter_upwards [b.tendsto.eventually (unit_post fu hx sub),
    unit_post fv hy sub, tray, h] with j u v e d
  have m : y.data.mark G j = x.data.mark G (b.base j) :=
    congrArg (fun a => a.mark G) e
  rw [m] at v ⊢
  apply Scale.payment_of_unit
  rw [u,v,e,Fuel.scale_unit,Fuel.scale_unit,d.ratio]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.PinBroker
