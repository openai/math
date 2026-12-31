module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Swings.Swing
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.House
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Loom.Tight
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.SquareMiss
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.TriCat.TriAPI
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Dressing winch attachments

Do all record theory on raw winches; here we can post-compose the transfer
and the seed action with a passive normalization ribbon of any positive rank.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Winch

open LatticeModifications.Sweep _root_.CategoryTheory UpperHalfPlane Filter

variable {X Y Z : Davit} {t : ℚ} {μ : Mesh}
variable {w : Winch X Y t} {M : ℕ → X.Coef}
variable {F : Y.Act ⥤ Y.Act} {π : Y.dial.C ⟶ Y.dial.C} {r : ℝ}

def dress (w : Winch X Y t) (F : Y.Act ⥤ Y.Act) : Winch X Y t where
  readX := w.readX
  readY := w.readY
  S := w.S ⋙ F
  L := w.L ⋙ F
  β := Functor.whiskerRight w.β F

lemma Finishes.dress {u} (q : w.Finishes μ M u) (s : Swings F π r) :
    (w.dress F).Finishes μ M u := by
  intro ε e
  filter_upwards [q (ε / r) (div_pos e s.pos)] with j h
  intro a V g tri
  change Y.Act.tri (F.map (w.L.map a) ≫ F.map (w.β.app _)) g at tri
  erw [← F.map_comp] at tri
  obtain ⟨B, f, hB⟩ := Y.Act.cone (w.L.map a ≫ w.β.app _)
  obtain ⟨i, _⟩ := tri.cone_iso (s.exact hB)
  have read (b : ℝ) :
      Y.y ((Y.P I).lower b V) = r * Y.y ((Y.P I).lower b B) :=
    (Y.charge_y.iso (((Y.P I).lower_iso b i).some ≪≫ (s.lower I b B).some)).trans (s.read _)
  obtain ⟨⟨b, l, k, h₁⟩, ⟨b', l', k', h₂⟩⟩ := h a B f hB
  rw [div_mul_eq_mul_div, le_div_iff₀' s.pos] at h₁
  rw [div_mul_eq_mul_div, ← neg_div, div_le_iff₀' s.pos] at h₂
  exact ⟨⟨b, l, k, (read _).le.trans h₁⟩, ⟨b', l', k', h₂.trans (read _).ge⟩⟩

lemma Serves.dress {θ : Z.Act ⥤ X.Act} {k} (q : w.Serves μ k θ M)
    (s : Swings F π r) : (w.dress F).Serves μ k θ M where
  spread := q.spread
  proto := q.proto
  tight := by
    obtain ⟨l, e⟩ := q.tight
    obtain ⟨l', p⟩ := s.passes l
    exact ⟨l', e.mono (fun _ h => p h)⟩
  narrow := by
    intro v e
    refine ⟨?_, s.low (q.narrow e).2⟩
    intro a ha
    exact (s.display I).high (by
      rw [Price.scale_high, sub_zero]
      exact (q.narrow e).1 ha)
  cover := q.cover

lemma gives_dress {u : Schedule} {n}
    (h : w.y.Gives u n (X := w.x.slot) w.L)
    (s : Swings F π r) :
    w.y.Gives u n (X := w.x.slot) (w.L ⋙ F) := by
  obtain ⟨B, _, b⟩ := h
  refine ⟨max 1 (r*B), le_max_left .., fun v => ?_⟩
  have le : r * (B * X.Q.mass v) ≤ max 1 (r*B) * X.Q.mass v := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (X.Q.mass_nonneg v)
  refine ⟨le_trans ?_ le, ?_⟩
  · exact (s.mass I _).le.trans (mul_le_mul_of_nonneg_left (b v).1 s.pos.le)
  · have welcome : Welcomes π (Y.home (u.G.label n)) (Y.home (u.G.label n)) := s.home _
    obtain ⟨_, ⟨i⟩, a⟩ := Stand.Sends.expand (welcome.sends s.shows) s.shows (b v).2
    exact Stand.expand_mono a ((s.agree (w.L.obj v)).some ≪≫ i).symm le

variable {d : ℕ} {c : Cable d X.dial Y.dial}

/-- Hook compatibility before the normalization. -/
structure Coupled (w : Winch X Y t) (c : Cable d X.dial Y.dial) : Prop where
  gives {u : Schedule} {n} : u.G.label n = t →
    w.y.Gives u n (X := w.x.slot) w.L
  exact : TriCat.Exact w.S
  source (u : ℚ) : |(u:ℝ)| ≤ 1 → ∀ v,
    Nonempty (Y.enter.obj (w.L.obj ((w.readX u).obj v)) ≅
      (tap d Y.dial.C u).obj (c.A (X.enter.obj v)))
  square (v) : IsoArrow (Y.enter.map (w.β.app v))
    ((tap d Y.dial.C c.t).map (c.β (X.enter.obj v)))

lemma via {C : Type} [Category.{0} C] {x y x' y' x'' y'' : C}
    {f : x ⟶ y} {g : x' ⟶ y'} {h : x'' ⟶ y''}
    (s : IsoArrow f g) (t : IsoArrow g h) : IsoArrow f h := by
  obtain ⟨i, j, a⟩ := s
  obtain ⟨k, l, b⟩ := t
  refine ⟨i ≪≫ k, j ≪≫ l, ?_⟩
  rw [Iso.trans_hom, ← Category.assoc, a, Category.assoc, b, Iso.trans_hom, Category.assoc]

lemma Coupled.holds (h : w.Coupled c) (s : Swings F π c.r) :
    (w.dress F).Holds c π where
  gives e := gives_dress (h.gives e) s
  exact := h.exact.comp s.exact
  shows := s.shows
  source u b v := ⟨(s.agree _).some ≪≫ π.h.mapIso (h.source _ b v).some⟩
  square v := by
    obtain ⟨e⟩ := s.square
    refine via ?_ ((h.square v).map π.h)
    exact ⟨e.app _, e.app _, e.hom.naturality (w.β.app v)⟩

variable [Probe.PricingAPI]

/-- To power a winch by dressing, besides the cable certification we
need a raw (dial) reading forecast and to verify that dressed attachments
are still phase-seeded at the relevant y. -/
lemma Coupled.power
    (h : w.Coupled c)
    (pass : X.loom.Passes Y.loom w.S)
    {sX : Sonar d X.dial} {sY : Sonar d Y.dial} {R : Rigging}
    {η ε ξ : ℝ}
    (x : w.x.Reporting sX) (y : w.y.Reporting sY)
    (i : X.Q.IsIntegral) (j : Y.Q.IsIntegral)
    (taut : c.Taut sY R X.home ξ)
    (label : c.t = t) (a : c.a ≤ ε) (b : c.offset ≤ ε) (e : ξ ≤ ε)
    (forecast : ∀ v, |c.r * Y.fee (c.shuttle v) - X.fee v| ≤
      η * (X.dial.price I).mass v)
    (s : Swings F π c.r)
    (seed : Seeded (X := w.x.slot) (Y := w.y.slot) (w.L ⋙ F) c.y) :
    (w.dress F).Power R c η ε where
  label := label
  aperture := a
  offset := b
  reports := ⟨sX, x⟩
  ready := ⟨sY, ξ, taut, e, y⟩
  integralX := i
  integralY := j
  holds := ⟨π, h.holds s⟩
  seed := seed
  passes := pass.comp s.passes
  drift v := by
    obtain ⟨_, z, _⟩ := h.square v
    have q : Y.y (w.S.obj v) = Y.fee (c.shuttle (X.enter.obj v)) := Y.charge.iso z
    change |Y.y (F.obj _) - _| ≤ _
    rw [s.read, q, ← (X.view I).mass]
    exact forecast _
