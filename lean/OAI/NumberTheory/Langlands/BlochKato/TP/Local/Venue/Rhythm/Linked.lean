module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue.Rhythm.Branch

/-!
# Branch hypotheses for color masks

These are window estimates. Joint detection up to shortening, and lifting
branch tuples after multiplying by Teichmüller elements of sufficiently
large depth.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue

open Studio DC BKF

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R₀ : Type} [Ring R₀]
  {p : ℕ} [Fact p.Prime] {W : Warp R₀ (Paint K)}
  {V : Venue p W}

namespace Rhythm

variable (g : V.Rhythm)


structure Linked (b : ℝ) : Prop where
  support (i : V.Box) (F : GField) (σ r s : F.G) :
    V.Tagged i.n i.s F σ → (∀ v, label p F r s v ≠ σ) →
    g.run i (Duet.tag p F r s) = 0
  joint (n d) (F : GField) {s : ℝ} (hs : 0 ≤ s) :
    ∃ t, ∃ le : s ≤ t, ∀ z,
      (∀ σ, (g.sprout F σ n t d).map.f z = 0) →
      ((W.F n).shortenTo V.tx {V.cut} d hs le).map.f z = 0
  lift (n d) (F : GField) (I : Gap p) {a : TiltO p} :
    a ≠ 0 → 4*(b/I.slow) * F.toll ⟨p,Fact.out⟩ < tv a →
    ∀ {t : ℝ} (ht : 0 ≤ t) (z : ∀ σ, (g.twig F σ n d ht).obj), ∃ y,
      ∀ σ, (g.sprout F σ n t d).map.f y =
        (g.run (g.twig F σ n d ht) (Duet.L (I.zone.ind * Light.teich a))).f (z σ)

variable {I J : Gap p}

lemma pay_sprout (F : GField) (σ : F.G) (n d) {t} (ht : 0 ≤ t)
    (a : g.vault I J) (z) :
    (g.sprout F σ n t d).map.f ((g.pay I J (g.X.win n d ht) a).f z) =
      (g.pay I J (g.twig F σ n d ht) a).f ((g.sprout F σ n t d).map.f z) :=
  g.pay_move (g.X.view n d ht) (g.pc_over F σ n d ht) le_rfl (g.sprout F σ n t d) a z

variable {g} {b : ℝ}

theorem Linked.detect (hl : g.Linked b) (F : GField) (a : g.vault I J)
    (h : ∀ (i : V.Box) (σ : F.G), V.Tagged i.n i.s F σ → g.pay I J i a = 0) :
    a = 0 := by
  apply g.X.pay_ext
  intro n d s hs
  obtain ⟨t,le,hu⟩ := hl.joint n d F hs
  rw [map_zero]
  ext z
  obtain ⟨z,rfl⟩ := ((W.F n).shortenTo g.X.e {V.cut} d hs le).same_surj z
  rw [← g.X.pay_shorten n d hs le]
  apply hu
  intro σ
  rw [g.pay_sprout,h _ _ (g.twig_tag F σ n d (hs.trans le))]
  rfl

end Rhythm
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue
