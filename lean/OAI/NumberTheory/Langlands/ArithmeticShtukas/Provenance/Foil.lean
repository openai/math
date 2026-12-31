module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Foyer
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.District.PaintDay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.Short.SparkMission
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.SparkMore
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
Rank entries, including hub entrance,
under the palette-endpoint polarization license.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Travel Emission _root_.CategoryTheory

open Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {L : Ac.{0}} [Tensor L]

variable [Serre.Available.{0}]

abbrev Full (G : GGov g L) :=
  G.At (U := mainU) (g.district (loose g) _)

/-- Input: polarization license at full-palette endpoints. -/
def FullLicense (G : GGov g L) (D : Depot L) : Prop :=
  ∀ ⦃n x i col⦄, Full G n x i →
    Paints mainU 0 x.toRamp col →
    (salon G D x i).P.Nominal (StarPower.polar col x.shape)

variable {G : GGov g L} {D : Depot L} {n : ℕ}
variable {x y : Parlor g} {i j : G.Pad mainU}

omit [Serre.Available] in
lemma allowed_full (a : Full G n x i) :
    Allowed x :=
  ⟨a.pal.eligible,⟨n,a.pal.slots⟩⟩

omit [Serre.Available] in
private lemma xp {col : Col → g.clock.Color} (p : Paints mainU 0 x.toRamp col) :
    ∀ a ∈ x.shape, Tendsto (x.col a) mainU.f (𝓝 (col a)) := by
  intro a ha
  simpa only [Pi.zero_apply,neg_zero,ClockData.shift_zero] using p a ha

lemma expands_full (s : FullLicense G D) (a : Full G n x i) (b : Full G n y j)
    (e : x ≤ y) : Expands G D x.shape y j := by
  obtain ⟨col,p⟩ := District.generic_hasPaint b.pal.eligible
  have r : Paints mainU 0 x.toRamp col := p.mono e
  obtain ⟨w,hw⟩ := r.spans a.pal.stars e.sub (StarPower.polar col y.shape 1)
  exact ⟨col,xp p,s b p,w,(StarPower.extends_map col e.sub w).symm.trans hw⟩

lemma expands_hub (s : FullLicense G D) {p : Spark g}
    (b : Full G p.slot (p.palette mainU) j) :
    Expands G D {p.hub} (p.palette mainU) j := by
  have tp : Paints mainU 0 (p.palette mainU).toRamp p.colors := by
    intro a _
    simp only [Pi.zero_apply, neg_zero, ClockData.shift_zero]
    exact tendsto_const_nhds (x := p.colors a)
  have le : ({p.hub} : Face) ⊆ p.face := Finset.singleton_subset_iff.mpr p.hub_mem
  have h : StarPower.Has p.colors p.star p.slot p.center := ⟨p.colors_name⟩
  exact ⟨p.colors,xp tp,s b tp,_,(StarPower.extends_map _ le _).symm.trans h.hub⟩

variable [Theme.GrowLaw] {q : Fuel}
variable (l : D.BasicLaw) (high : GUp G q (loose g)) (s : FullLicense G D)
include l high s

lemma enters_full (a : Full G n x i) (b : Full G n y j) (e : x ≤ y)
    (ti : i.tempo = mainTempo) (tj : j.tempo = mainTempo) :
    Enters G D x y i j (G.inc D (g.district (loose g) _) x y i j) :=
  enters_inc high l (open_apt high (allowed_full a) a.apt ti)
    (open_apt high (allowed_full b) b.apt tj) e
    (expands_full s a b e)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
