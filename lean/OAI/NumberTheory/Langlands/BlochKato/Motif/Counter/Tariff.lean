module

public import OAI.NumberTheory.Langlands.BlochKato.Motif.Counter.Venue
public import OAI.NumberTheory.Langlands.BlochKato.Motif.Counter.Extend
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.TriangleAction
public import OAI.NumberTheory.Langlands.SlotPeriod
public import OAI.NumberTheory.Langlands.Profile.Weight

/-!
# Single bill for a scalar shelf
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Motif.Counter

open Analysis.Langlands

open ArithmeticIntersections.Packet _root_.Filter
open scoped Topology

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {J : Type} [Nonempty J] {S : Space}
  {A : Slots G J S} {Q : Chart G J} {p : Pack}

lemma shelf_size [A.DetectionLaws]
    (h : A.Scene) (d : p.wire ≠ Q.wire)
    (D : A.Divisor) (hd : D.deg < Q.width) (f : Age G) :
    (box A Q p).size (shelf A Q p D f) =
      A.number f.toProfile p.size (Q.width - D.deg) + p.size * D.deg := by
  have dp : Q.wire ≠ (p.chart : Chart G J).wire := d.symm
  have k := D.cost h dp hd f.toProfile.dual
  rw [Slots.box_comm, Slots.tri_dual, h.market.dual, h.market.dual,
    Chart.width_chart, ← row_cyl h.mds p (D.has Q)] at k
  have s : (box A Q p).size (edge A Q p f) = A.number f.toProfile p.size Q.width := by
    rw [box, edge, h.size dp.symm, Chart.width_chart]
  have r := row_size h.toGenerated d (wire_gap (D.supports Q) d)
  rw [D.size_eq_deg h.mds hd.le] at r
  have e := (box A Q p).size_sup_add_size_inf (edge A Q p f) (row p (D Q))
  rw [s, r, show (box A Q p).size (edge A Q p f ⊓ _) = _ from k] at e
  rw [shelf]
  linarith

end

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {J : Type} [LinearOrder J] {S : Space}
    {T : Stage G J S} {k : J}
local notation "A" => T.slots

lemma Hall.asymptote [NoMinOrder J] (h : Hall T k) (f : Age G)
    (hf : 0 ≤ f) (hc : f.Compact) :
    ∃ b : ℝ, ∀ w : ℝ, f.H < w →
      Tendsto (fun a => T.slots.number f.toProfile a w - a * f.H)
        atTop (𝓝 (w * f.V + b)) := by
  obtain ⟨b, hb⟩ := h.scalar f hf hc
  refine ⟨b, fun w hw => ?_⟩
  obtain ⟨Q, rfl, fresh⟩ := Chart.exists_width_fresh (G := G) k w
  rw [← (hb Q fresh hw).2]
  rw [← Age.mass_toProfile hc hf] at hw ⊢
  have t := h.priced.tendsto_height fresh f.jordan_toProfile
  refine ((ENNReal.tendsto_toReal (hb Q fresh (by rwa [← Age.mass_toProfile hc hf])).1.ne).comp
    t).congr' ?_
  filter_upwards [eventually_ge_atTop f.toProfile.moment] with a ha
  apply ENNReal.toReal_ofReal
  have m := f.toProfile.moment_nonneg
  have u := f.toProfile.mass_nonneg
  have l := h.scene.market.lower f.jordan_toProfile a Q.width
  rw [max_eq_left (m.trans ha), max_eq_left (u.trans hw.le),
    max_eq_left (sub_nonneg.mpr ha), max_eq_left (sub_nonneg.mpr hw.le)] at l
  nlinarith [mul_nonneg m (sub_nonneg.mpr hw.le)]

section
variable (B : Slots G J S) (Q : Chart G J)

abbrev crop (i : J) (z : Profile G) : Cut S := B.slot Q (.single i z)

omit [LinearOrder J] in
lemma crop_size (h : B.MDS) (i : J) {z : Profile G} (hz : z.mass ≤ Q.width) :
    (B.obj Q).size (crop B Q i z) = z.mass := by
  rw [crop, h.size_slot, MP.mass_single,
    min_eq_right (hz.trans (le_max_left _ _))]

def kern (i : J) (z : Profile G) (p : Pack) (x : Cut S) : Cut S :=
  x ⊓ row p (crop B Q i z)

end

lemma Hall.tariff [T.slots.DivisorLaws] [T.slots.DetectionLaws] [NoMinOrder J]
    (h : Hall T k) (s : Set Wire) {Q : Chart G J} {i z} {D : T.slots.Divisor}
    (clear : ClearOf D i) (f : Age G) (hf : 0 ≤ f) (hc : f.Compact)
    (room : D.deg + f.H + (z : Profile G).mass < Q.width) :
    Tendsto (fun p => (box A Q p).size (kern A Q i z p (shelf A Q p D f)))
      (wide s Q) (𝓝 (z.mass * f.V)) := by
  let : Nonempty J := ⟨i⟩
  have pos : 0 ≤ f.H := (Age.mass_toProfile hc hf) ▸ f.toProfile.mass_nonneg
  have u := D.nonneg
  have v := z.mass_nonneg
  obtain ⟨E, deg, sup, -⟩ := enlarge h.scene clear z
  obtain ⟨b, t⟩ := h.asymptote f hf hc
  rw [show z.mass * f.V =
    ((Q.width-D.deg)*f.V+b) - ((Q.width-E.deg)*f.V+b) by rw [deg]; ring]
  refine (((t (Q.width-D.deg) (by linarith)).sub (t (Q.width-E.deg) (by linarith))).comp
    (growth s Q)).congr' ?_
  filter_upwards [locations s Q] with p hp
  have dx : Apart (crop A Q i z) p.wire :=
    wire_gap (h.scene.mobile.supports_slot Q _) hp.ne
  have sum : shelf A Q p D f ⊔ row p (crop A Q i z) = shelf A Q p E f := by
    rw [shelf, shelf, sup_assoc, ← row_sup (wire_gap (D.supports Q) hp.ne) dx, sup Q]
  have r := (box A Q p).size_sup_add_size_inf (shelf A Q p D f) (row p (crop A Q i z))
  rw [sum, row_size h.scene.toGenerated hp.ne dx, crop_size _ _ h.scene.mds _ (by linarith),
    shelf_size h.scene hp.ne D (by linarith), shelf_size h.scene hp.ne E (by linarith)] at r
  simp only [Function.comp_apply, kern]
  linarith [congrArg (fun x => p.size * x) deg]

end OAI.NumberTheory.Langlands.BlochKato.Motif.Counter
