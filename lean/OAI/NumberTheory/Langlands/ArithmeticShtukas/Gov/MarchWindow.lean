module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.March
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Window

/-!
# Palette sample nominal window.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I M : Type} {J : M → Type} {U : UFrame I} {X : UFrame M}
    {V : ∀ k, UFrame (J k)} {f : (X.bind V).Reindex U}

open Supply Emission

variable {W : Type} {L : Ac.{0}} [Tensor L]

variable {H : Gov g W L} {q : Fuel} {d : District g W I} {e : ∀ k, District g W (J k)}

variable [Serre.Available.{0}] {D : Depot L}

namespace Gov

open Travel

variable {n : ℕ} {x : Palette g.clock U} {y : ∀ k, Palette g.clock (V k)}

-- Annual station on a realm, and an active smaller palette:
-- nominal at painted polar.
lemma Bright.sunlit {z : Palette g.clock U} (b : H.Bright D U q d)
    {s : Deck U} {m}
    (t : ((H.bureau.farm U d n).zone ⊤).Station s z m)
    (a : ((H.bureau.farm U d n).zone ⊤).Active s z x) :
    ∃ col, Paints U d.r x.toRamp col ∧
      (D.Venue U (H.years I) x.shape m).P.Nominal (StarPower.polar col x.shape) := by
  obtain ⟨_, h⟩ := b.hasPaint (District.Pal.eligible (i := n) a.pal)
  refine ⟨_, h, b.nominal (District.Pal.eligible (i := n) t.pal) ?_ t.works
    (i := n) a.pal a.le a.covers h⟩
  exact (((b.era n).byBand ⊤).under t.toLayout).toUnder


omit [Serre.Available] in
lemma oft {M : Type*} {Z : M → Type*} [∀ k, Nonempty (Z k)]
    {l : Filter M} {P : ∀ k, Z k → Prop} (h : ∀ᶠ k in l, ∃ z, P k z) :
    ∃ f : ∀ k, Z k, ∀ᶠ k in l, P k (f k) :=
  ⟨fun k => Classical.epsilon (P k), h.mono fun _ => Classical.epsilon_spec⟩

lemma Parade.window (p : H.Parade D q d e f)
    (hx : d.Pal n x) {z} (hz : d.Pal n z) (le : z ≤ x)
    (shape : ∀ᶠ k in X.f, x.shape = (y k).shape) (r : read f x y)
    {m : ∀ k, (H.script.theme (J k)).Records}
    (sun : ∀ᶠ k in X.f, ∃ col, Paints (V k) (e k).r (y k).toRamp col ∧
      (D.Venue (V k) (H.years (J k)) (y k).shape (m k)).P.Nominal
        (StarPower.polar col (y k).shape)) :
    Lab.Window X (fun k => D.Venue (V k) (H.years (J k)) x.shape (m k))
      (orth z.shape) (z.shape.route x.shape) := by
  obtain ⟨c, hc⟩ := p.bright.hasPaint hx.eligible
  obtain ⟨c', hc'⟩ := oft sun

  refine Lab.Window.of_span (Face.safe_route ..)
    ((hc.mono le).spans hz.stars (Ramp.LE.sub le))
    (p.paints r shape hc (hc'.mono fun _ h => h.1)) ?_
  filter_upwards [shape, hc'] with k s h
  rw [s]
  exact h.2

end Gov
end OAI.NumberTheory.Langlands.ArithmeticShtukas
