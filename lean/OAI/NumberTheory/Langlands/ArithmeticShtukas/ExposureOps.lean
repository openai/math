module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Exposure
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Shuttle
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Over

/-!
# Exposure properties
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {s : Stage g.d.N} {S : Finset Nat.Primes}
variable {b : U.Branch V}

section Redo

variable {Leg : Type} {c : ClockData Leg} {x : Ramp c I} {y : Ramp c J}

lemma redo_reindex (b : U.Branch V) (x : Ramp c I) : Redo b x (x.reindex b.base) where
  shape := rfl
  cols a _ := .of_forall fun i =>
    tendsto_const_nhds.congr' ((b.back i).mono fun _ e => congrArg (x.col a) e.symm)

lemma Redo.trans {L : Type} {W : UFrame L} {d : V.Branch W} {z : Ramp c L}
    (h : Redo b x y) (k : Redo d y z) :
    Redo (b.trans d) x z where
  shape := h.shape.trans k.shape
  cols a ha := by
    filter_upwards [h.cols _ ha, b.cascade (k.cols _ (h.shape ▸ ha))] with i hi ki
    exact Over.tendsto_fiber (d.restage (b.over i)) ki hi

lemma Redo.cascade {L : Type} {R : UFrame L} {W : L → UFrame I}
    (h : Redo b x y) (hc : R.Cascade U W) :
    ∀ᶠ i in R.f, Redo (b.restage (W i)) x y := by
  suffices ∀ᶠ i in R.f, ∀ a ∈ x.shape, ∀ᶠ j in (W i).f,
      Tendsto (y.col a) (b.over j).f (𝓝 (x.col a j)) from
    this.mono fun _ hi => ⟨h.shape, hi⟩
  exact (eventually_all_finite x.shape.finite_toSet).mpr fun _ ha => hc (h.cols _ ha)

end Redo

variable {x : Ramp g.clock I} {y : Ramp g.clock J}
    {h : J → s.Packet → TimeGroup K}
    {e : Excursion g K s I} {k : J → s.Packet → ℤ}

namespace Config

omit [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K] in
lemma Twine.cascade {L : Type} {R : UFrame L} {W : L → UFrame I}
    (ht : g.Twine s b h x y) (hc : R.Cascade U W) :
    ∀ᶠ i in R.f, g.Twine s (b.restage (W i)) h x y := by
  suffices ∀ᶠ i in R.f, ∀ a ∈ x.shape, g.Weft s (b.restage (W i)) h (x.col a) (y.col a) from
    this.mono fun _ hi => ⟨ht.shape, hi⟩
  exact (eventually_all_finite x.shape.finite_toSet).mpr fun _ ha => (ht.weft _ ha).cascade hc

omit [GalCompact K] [Evaluators K] in
lemma WindNear.twine {h'} (hn : g.WindNear s b h h') (ht : g.Twine s b h x y) :
    g.Twine s b h' x y :=
  ⟨ht.shape, fun _ ha => hn.weft (ht.weft _ ha)⟩

end Config

namespace Excursion

lemma Exposure.shape (hE : e.Exposure S b k x y) : x.shape = y.shape :=
  hE.redo.shape

lemma Exposure.convergence (hE : e.Exposure S b k x y)
    (a) (ha : a ∈ x.shape) :
    ∃ c, Tendsto (y.col a) V.f (𝓝 c) ∧ g.d.Range g.clock e.d.P c := by
  obtain ⟨_, ht, hp⟩ := hE.eligible.all _ ha
  exact ⟨_, Over.tendsto_fiber b (hE.redo.cols _ ha) ht, hp⟩

lemma Exposure.cascade {L : Type} {R : UFrame L} {W : L → UFrame I}
    (hE : e.Exposure S b k x y) (hc : R.Cascade U W) :
    ∀ᶠ i in R.f, e.Exposure S (b.restage (W i)) k x y := by
  filter_upwards [hE.eligible.cascade hc, hc hE.escapes, hE.redo.cascade hc]
    with _ he hk hs
  exact ⟨he, hk, hs⟩

lemma Eligible.exposure (he : e.Eligible S U x) {b : U.Branch V}
    (hk : ∀ᶠ i in U.f, Lags.Escapes (b.over i) k) :
    e.Exposure S b k x ((e.hues x).reindex b.base) :=
  ⟨he, hk, redo_reindex _ _⟩

variable {e' : Excursion g K s I} {p : I → s.Packet → TimeGroup K}

lemma Leads.hues (w : e.Leads p e') (x) :
    e.hues x = e'.hues (g.relagRamp s p x) :=
  Ramp.ext rfl (funext fun _ => funext fun _ => w.hue _ _)

/-- Use the same lag specialization with matched excursions. -/
lemma Leads.exposure (w : e.Leads p e') (hE : e.Exposure S b k x y)
    (he' : e'.Eligible S U (g.relagRamp s p x)) :
    e'.Exposure S b k (g.relagRamp s p x) y :=
  ⟨he', hE.escapes, w.hues x ▸ hE.redo⟩

lemma Leads.drives (w : e.Leads p e') (b : U.Branch V) (k) :
    e.drives b k = (p ∘ b.base) * e'.drives b k :=
  funext fun _ => w.roll _ _

end Excursion
end OAI.NumberTheory.Langlands.ArithmeticShtukas
