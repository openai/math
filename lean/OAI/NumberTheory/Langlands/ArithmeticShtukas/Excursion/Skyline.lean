module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trip
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Plain
public import OAI.NumberTheory.Langlands.LatticeModifications.Synch
import OAI.NumberTheory.Langlands.Sounds

/-!
# Excursion skyline

Angles approaching the skyline after each year give the Era climate.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FieldSetup Supply Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {p : Nat.Primes} {I J : Type} {U : UFrame I} {V : UFrame J}

namespace Excursion

variable {s : Stage g.d.N} (e : Excursion g K s I) (l : g.setup.Scope e.d.p)
    (x : Ramp g.clock I)

@[expose] def tint (U : UFrame I) (a) := U.f.limUnder ((e.hues x).col a)

abbrev skyline (U : UFrame I) := g.plain l (g.lids _) (e.tint x U)

abbrev sky (i : I) := g.plain l (g.lids _) ((e.hues x).colors i)

variable {e x} {S : Finset Nat.Primes}

lemma Eligible.tinted (h : e.Eligible S U x) {a} (ha : a ∈ x.shape) :
    Tendsto ((e.hues x).col a) U.f (𝓝 (e.tint x U a)) ∧
    g.d.Range g.clock e.d.P (e.tint x U a) := by
  obtain ⟨t,ht,hr⟩ := h.all a ha
  rw [show e.tint x U a = t from ht.limUnder_eq]
  exact ⟨ht,hr⟩

lemma Eligible.skyline_fits (h : e.Eligible S U x) :
    (e.skyline l x U).Fits x.shape :=
  Config.plain_fits (g.lids_standard l _) (fun _ ha => (h.tinted ha).2)

variable {l} {J : I → Type} {V : ∀ i, UFrame (J i)}
    {T : ∀ i, J i → Terrain l (fun _ => g.slot l)}

@[expose] def Blue (e : Excursion g K s I) (x : Ramp g.clock I)
    (U : UFrame I) (V : ∀ i, UFrame (J i)) {l : g.setup.Scope e.d.p}
    (T : ∀ i, J i → Terrain l (fun _ => g.slot l)) :=
  ∀ᶠ i in U.f, ∃ tag : J i → _,
    (∀ d, ∀ᶠ j in (V i).f, TagSynch d (tag j) (g.lids _)) ∧
    ∀ᶠ j in (V i).f, T i j = g.plain l (tag j) ((e.hues x).colors i)

lemma Blue.rows (h : e.Blue x U V T) (hx : e.Eligible S U x) :
    ∀ᶠ i in U.f, (e.sky l x i).Fits x.shape ∧
      Terrain.Climate (V i) x.shape (T i) (e.sky l x i) := by
  unfold Blue at h
  filter_upwards [h, hx.range_year] with i hi hr
  obtain ⟨tag,ht,hT⟩ := hi
  have fits : (e.sky l x i).Fits x.shape :=
    Config.plain_fits (g.lids_standard l _) hr
  refine ⟨fits, ⟨fits.legal, fun _ _ a d => ?_, fun _ _ => ?_, fun _ _ _ hv => ?_⟩⟩
  · filter_upwards [hT,ht d] with j hj htag
    rw [hj]
    exact htag a
  · filter_upwards [hT] with j hj
    rw [hj]
    rfl
  · apply hT.mono
    intro j hj
    beta_reduce
    rw [hj]
    exact mem_of_mem_nhds hv

lemma Blue.climate (h : e.Blue x U V T) (hx : e.Eligible S U x) :
    Terrain.Climate (U.bind V) x.shape (fun ij => T ij.1 ij.2) (e.skyline l x U) where
  toLegal := (hx.skyline_fits l).legal
  venue a ha b d := U.eventually_bind.mpr
    ((h.rows hx).mono fun _ hi => hi.2.venue a ha b d)
  side a ha := U.eventually_bind.mpr
    ((h.rows hx).mono fun _ hi => hi.2.side a ha)
  colors a ha t ht := by
    apply U.eventually_bind.mpr
    unfold Blue at h
    filter_upwards [h, (hx.tinted ha).1.eventually (eventually_mem_set.mpr ht)] with i hi hit
    obtain ⟨tag,_,hT⟩ := hi
    filter_upwards [hT] with j hj
    rw [hj]
    exact hit

end Excursion
end OAI.NumberTheory.Langlands.ArithmeticShtukas
