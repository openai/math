module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel.Mixer
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Matches
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.SparkMore
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.ClockBasic
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
# Geometry on departure

We will use two horizontal appointments.

* Bigger: two-slot appointment, at clearance width, on the whole lot.
* Smaller (here): unary, at the Y pole, on the **small** spark itself
  (same names). Keep colors as on the big appointment even for names
  not in use here.

This gives a useful literal overlap of horizontal eligibility, without
any XP through wider recuts or through two-slot avatar change.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel

open LatticeModifications Windrose Aero Supply Emission

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
    {q p : Pole g K} {v : Vista g K} {n : ℕ} {y : Swatch g}

/-- Data on departing toward the short side. -/
structure Spring (p : Pole g K) (v : Vista g K) (n : ℕ) (y : Swatch g) : Prop where
  zero : p.Site 0 v
  slots : y.shape.slots = {n}
  stars : (y.palette mainU).Stars n
  spans : Function.Surjective y.polar
  short : y.All (g.d.Short g.clock)
  rat : y.Rational

namespace Spring
variable (h : Spring p v n y)
include h

lemma fits : y.All (p.cut 0 v).Fits :=
  fun a ha => Vista.cut_short (h.short a ha) (h.rat a ha)

lemma pal : (y.palette mainU).Pal n ((p.cut 0 v).Color mainU) :=
  ⟨h.slots, h.stars, fun a ha => AbsPlan.Color.const (h.fits a ha)⟩

lemma nonempty : y.shape.Nonempty :=
  Finset.image_nonempty.mp (show y.shape.slots.Nonempty by rw [h.slots]; simp)

lemma showsZero : (p.cut 0 v).Shows p.d 0 :=
  ⟨Or.inr List.mem_cons_self,h.zero.safe,h.zero.nonneg,h.zero.mono,p.fixes 0⟩

omit h in
lemma fold : FoldView p.d 0 (y.palette mainU) y.color := by
  intro _ a _
  rw [ClockData.fold, Lists.lag_highFold, Lists.highLag_zero, neg_zero, ClockData.shift_zero]

lemma range : ∀ a ∈ y.shape, g.d.Range g.clock p.d.P (y.color a) :=
  fun a ha => (h.short a ha).range.mono (Lists.half_le_log p.d.p.property.one_lt)

end Spring

abbrev sprout (x : Spark g) (w : Coord g) : Swatch g :=
  ⟨x.face,w.color⟩

variable {b x : Spark g} {w : Coord g} {a : Pilot q p}

lemma Stop.sprout_le (s : Stop a b x w) : sprout x w ≤ w.x :=
  ⟨s.fits.1.1,fun _ _ => rfl⟩

lemma Stop.spring (s : Stop a b x w) (v : a.Ok) :
    Spring p a.v b.slot (sprout x w) := by
  have l : x.swatch ≤ sprout x w := ⟨le_rfl,s.fits.1.2⟩
  rw [← s.fresh.slot]
  refine ⟨site_zero v, x.slots, Swatch.stars l mainU, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨u,e⟩ := Swatch.spans l z
    exact ⟨(x.face.route (sprout x w).shape).vec u,e⟩
  · intro a ha
    rw [← l.2 a ha]
    exact s.fresh.short.short a
  · intro a ha
    rw [← l.2 a ha]
    exact s.fresh.short.rat a

end OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel
