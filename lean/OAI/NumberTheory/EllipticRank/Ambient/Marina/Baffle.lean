module
public import OAI.NumberTheory.EllipticRank.Ambient.Marina.Clarion
public import OAI.NumberTheory.EllipticRank.ANG.Paint.Cells
public import OAI.NumberTheory.RankCircuits.Rectangle.Probe.ScalarHit

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.EllipticRank.Casting

open OAI.NumberTheory.RankCircuits

open WPrism Wind Spectrum DeskTheory
open Flow (Ctx Test)
open NumberField

namespace Earshot
variable {ι : Type} [Fintype ι] {S : Scene} {p : Nat.Primes}
variable {F : Type} [Field F] [NumberField F] {G : Setup F S} {C : Ctx G.flow} {v : FinEmb F p}

/-- The signal is not heard in cells beyond the angular stop, in any
attested world. -/
def Baffled (C : Ctx G.flow) (v : FinEmb F p) (a : Chart S ι) (k : Sector ι)
    {A : Type} (x : C.Ω → A) : Prop :=
  ∀ ⦃t w⦄, Attest C v t w →
    ∀ ⦃U : Set (Space ι)⦄, IsCell U → PosBand U →
    ∀ f ∈ k.faces, (∀ q ∈ U, 0 < f (mom ι q)) →
    ∀ g : A → Ainf p, w.proj (frame a) U (g ∘ x) = 0

variable {a : Chart S ι} {k : Sector ι} {b : Band} {m : ℕ} {h : ℝ}
variable {A : Type} {x : C.Ω → A} {g : A → Ainf p}

/-- Label for angular filter. -/
def coneLabel (a : Chart S ι) (k : Sector ι) (b : Band) (m : ℕ) : WLabel S where
  F := frame a
  U := scope a k b
  cell := cell ..
  pos := ANG.slab_positive (frame a) Set.inter_subset_left
  k := m

/-- Cone hit suffices for band hit: split at aperture faces. -/
lemma hears_band (hv : Baffled C v a k x) {t w} (att : Attest C v t w)
    (hit : w.Hit (coneLabel a k b m) 0 h (g ∘ x)) :
    w.Hit (bandLabel (frame a) b m) 0 h (g ∘ x) := by
  rw [hit_def] at hit ⊢
  intro V c s t d
  refine ANG.or_cone c k (fun q => ANG.slab_away _ _ (s q))
    (fun U => W.Deep m t (w.proj (frame a) U (g ∘ x))) ?_ ?_ ?_
  · intro _ _ _ _ cut l r
    rw [← ANG.proj_cut w _ cut]
    exact l.add r
  · intro U u cu f mf out
    rw [hv att cu (ANG.slab_positive (frame a) (b := b) (u.trans s)) _ mf out]
    exact W.deep_zero
  · intro U u cu cone
    exact hit U cu (fun q mq => ⟨s (u mq), cone q mq⟩) t (fun q mq => d q (u mq))

lemma hears_cone {α : Type} {w : World S p α} {t} {f}
    (hit : w.Hit (bandLabel (frame a) b m) t h f) :
    w.Hit (coneLabel a k b m) t h f := by
  rw [hit_def] at *
  exact fun V c s => hit V c (fun _ q => (s q).1)

variable [Flow.Laws G.flow] [Probing G]

-- Variant of Ray.pay_row for an aperture.
lemma pay_probe (hv : Baffled C v a k x) {t w} (att : Attest C v t w) {μ} (hn : 0 ≤ μ)
    (pHit : w.Hit (bandLabel (frame a) b (m-1)) 0 h (g ∘ x))
    (uHit : w.Hit (bandLabel (frame a) b m) (-μ) h (g ∘ x)) :
    Pays C v t (.probe h (bandLabel (frame a) b m) (g ∘ x)) (k.mass * (b.mu * μ)) := by
  let charge := (m - (m-1) : ℕ) * ((frame a).mass (scope a k b) * μ)
  let localTest : Sheet S p C.Ω := .probe h (coneLabel a k b m) (g ∘ x)
  have localPays : Pays C v t localTest charge := by
    intro z
    have hp := hears_cone (k := k) pHit
    have hu := hears_cone (k := k) uHit
    simpa only [mul_zero,add_zero] using!
      att.add_probe z h (coneLabel a k b m) (g ∘ x) μ 0 (m-1) (Nat.sub_le ..)
        (fun _ _ => by simpa only [mul_zero,add_zero])
        (by rw [sub_zero]; exact hp) (by simpa only [sub_zero])
  have low : charge ≤ k.mass * (b.mu * μ) := by
    have nn : 0 ≤ (frame a).mass (scope a k b) := MeasureTheory.measureReal_nonneg
    rw [← mul_assoc]
    refine (mul_le_of_le_one_left (mul_nonneg nn hn) ?_).trans
      (mul_le_mul_of_nonneg_right (mass a k b) hn)
    exact_mod_cast show m - (m - 1) ≤ 1 by omega
  refine (localPays.relax low).then_free ?_
  obtain ⟨w',att'⟩ := attest C v localTest
  exact Checks.probe.free att' (hears_band hv att' (Checks.probe.forces_self att'))

end Earshot

end OAI.NumberTheory.EllipticRank.Casting
