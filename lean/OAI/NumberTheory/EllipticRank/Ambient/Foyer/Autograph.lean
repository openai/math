module
public import OAI.NumberTheory.EllipticRank.Ambient.Foyer.CurtainCall
public import OAI.NumberTheory.EllipticRank.Ambient.Acoustics.Credits

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square NSA Growth HX ScaleSeq
open scoped Performance

set_option synthInstance.maxSize 4096
set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pair FQ.Input.pairShape FQ.Input.reg
  FQ.Input.many Performance.padWire Performance.rawWire snapshot

variable [PrismAPI]

namespace Playhouse
variable (z : Playhouse) [z.OffBook]

abbrev crank :=
  (z.gala .high .solo).wheel.comp (z.resonate .high)

structure Poster (t : Souvenirs z) : Prop where
  cube (x) : t.cube x = z.cubeKey x
  card (s : Slot) (x A) : t.card s x A = z.cardKey s x s.mu A
  cart (c f) : t.cart c f = z.cartKey c f
  out : t.out = z.crank

lemma poster : ∃ t, z.Poster t := by
  obtain ⟨cube,h₁⟩ : ∃ g : ★(ℝ) ⟶ᵢ (z.showing .high).U, ∀ x, g x = z.cubeKey x := by
    standardize; exact ⟨_,fun _ => rfl⟩
  obtain ⟨card,h₂⟩ : ∃ g : ★(Stamp) ⟶ᵢ ★(ℝ) ⟶ᵢ z.Col ⟶ᵢ (z.showing .high).U,
      ∀ (s : Slot) x A, g s x A = z.cardKey s x s.mu A := by
    standardize; exact ⟨_,fun _ _ _ => rfl⟩
  obtain ⟨cart,h₃⟩ : ∃ g : Quotes ⟶ᵢ z.high.Cart ⟶ᵢ (z.showing .high).U, ∀ c f, g c f = z.cartKey c f := by
    standardize; exact ⟨_,fun _ _ => rfl⟩
  exact ⟨⟨cube, cart, z.crank, card⟩, h₁, h₂, h₃, rfl⟩

variable [Spectrum.WAPI]

lemma imprint (v : View) {s x A}
    (hs : z.Spot s) (hx : z.Size x) (ha : z.Handy A)
    {graph : ∀ r, (z.gauge v).C.Zone (Knobs.prod (z.wire v r) (z.wire v r))}
    (h : ∀ r, graph r = (z.gala v r).pairzone s x s.mu A) :
    Showpiece.Imprint z v (z.cardKey s x s.mu A) graph where
  sharp := z.card_sharp v hs hx ha
  solo := (h _).trans (z.solo_pins v _)
  ear j := by
    rw [h .big,(h .solo).trans (z.solo_pins v _)]
    exact (z.big_pins v (z.cardKey s x s.mu A) j).le

end Playhouse

namespace CurtainCall
variable [Spectrum.WAPI] {z : Playhouse} [z.OffBook] (d : CurtainCall z)

/-- Pin presentations and sharpness for cube (sections) and card
(evaluations and branches), section chorus product,
and High-solo cart mask presentation. -/
lemma autograph {t} (p : z.Poster t) : d.piece.Signed t where
  sharp v {_} hx := by rw [p.cube]; exact z.cube_sharp v (z.width_size v hx)
  solo v {_} hx := by rw [p.cube]; exact d.solo v hx
  chorus := d.chorus
  ev v {_ _} hs hx := by
    rw [p.card]
    refine z.imprint v (hs.elim (z.live_spot v) (z.extra_spot v)) (z.width_size v hx) z.handy_one ?_
    exact fun r => (d.date v r).colored.ev_card hs hx
  br v {_ _} hs ha := by
    rw [p.card]
    have hs' := z.live_spot v hs
    refine z.imprint v hs' (z.size_mu hs') (z.cheap_handy v ha) ?_
    exact fun r => (d.date v r).colored.br_card hs ha
  mask hc hf := by
    rw [p.cart, p.out, Playhouse.crank, Zone.image_comp]
    erw [Playhouse.resonate_trace]
    exact (d.date .high .solo).colored.cart hc hf

lemma signed : ∃ t, d.piece.Signed t :=
  let ⟨t,p⟩ := z.poster; ⟨t,d.autograph p⟩

end CurtainCall
end OAI.NumberTheory.EllipticRank.Casting
