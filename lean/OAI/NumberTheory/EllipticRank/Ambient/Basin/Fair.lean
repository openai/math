module

public import OAI.NumberTheory.EllipticRank.Ambient.Basin.Boat
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Post
public import OAI.NumberTheory.EllipticRank.Rebase.Raw

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX Filter Params
variable [PrismAPI]

class Fair (z : Boat) : Prop extends
    SectionPage z.toPlates, ColdPage z.toPlates, PlusPage z.toPlates where

  sharp_eq : z.sharp = z.G
  space : z.roomy = true
  unit_pos : 0 < z.unit

  dim_strip {x} : z.Strip x → (z.v x).dim = z.unit * z.G.res x

  under {x} : z.Strip x → ∀ {p}, z.red₂ p (z.v x) ≤ z.master p

  hot_le {p} (X : z.soil p) : z.hot X ≤ z.master p
  hotPair_le {p} (X : z.ground p) :
    z.hotPair X ≤ (z.master p).prod (z.master p)

  dim_hot {p} : z.Has p → ∀ {X : z.soil p}, z.sea ≤ X →
    ((z.hot X).dim / z.unit).val =ₐ[z.G.v] z.vol z.sea (X ⊓ z.earth)
  dim_hotPair {p} : z.Has p → ∀ {X : z.ground p}, z.sea ≤ X →
    ((z.hotPair X).dim / z.unit).val =ₐ[z.G.v] z.vol z.sea (X ⊓ z.earth)

  hot_sea {p} : z.Has p → z.hot (p := p) z.sea = ⊥
  hot_earth {p} : z.Has p → z.hot (p := p) z.earth = z.master p

  color_iff {p o} {x : z.Bit o} : z.Has p → ∀ {X : z.soil p}, z.sea ≤ X →
    x ∈ₕ z.master p →
    (x ∈ₕ z.hot X ↔ ∀ᶠ ω in z.germ p o, ω.color x ∈ₗ X)

  pair_color_iff {p o} {x y : z.Bit o} : z.Has p → ∀ {X : z.ground p}, z.sea ≤ X →
    x ∈ₕ z.master p → y ∈ₕ z.master p →
    (x.pair y ∈ₕ z.hotPair X ↔
      ∀ᶠ ω in z.germ p o, z.zip (ω.color x) (ω.color y) ∈ₗ X)

  color_add {p o} {x y : z.Bit o} : z.Has p →
    x ∈ₕ z.master p → y ∈ₕ z.master p →
    ∀ᶠ ω in z.germ p o, ω.color (x+y) - (ω.color x + ω.color y) ∈ₗ z.sea

  hot_roll {p o} {x : z.Bit o} {d : z.Pulse p} {t} :
    z.Has p → z.Plays d t → ∀ {X : z.soil p},
    z.sea ≤ X → x ∈ₕ z.master p →
    (x.roll t ∈ₕ z.hot X ↔ x ∈ₕ z.hot ((z.time d).pull X))

  clears {p x} {j : ℕˢ} :
    z.Has p → z.Strip x → j ≤ z.countMaster p → x ≤ₐ[z.G.v] z.fare p j →
    z.red₂ p (z.v x) ⊓ z.hot (p := p) (z.crates j) = ⊥

  color_track {p x y A o} {i : z.Bit o} :
    z.Has p → z.Pass x y A →
    i ∈ₕ z.master p → z.H.act (z.track A) i ∈ₕ z.master p →
    ∀ᶠ ω in z.germ p o, (z.nib A).hit (ω.color i) -
      ω.color (z.H.act (z.track A) i) ∈ₗ z.sea

  color_prune {p o} {U : z.H.Zone z.w} {i : z.Bit o} :
    z.Has p → U ≤ z.master p → i ∈ₕ U →
    ∀ f : IPred (z.k.fin p), ∃ j ∈ₕ U,
      ∀ᶠ ω in z.germ p o, (z.prune (z.placeFlag f)).hit (ω.color i) - ω.color j ∈ₗ z.sea

  monochrome {p s x} :
    z.Has p → (z.Live s ∨ z.Extra s) → z.Width x →
    z.red₂ p (z.ev s x).ker.zone ≤ z.hot (p := p) (z.ghost s ⊔ z.sea)

  duplex {p s x y A o} {i j : z.Bit o} :
    z.Has p → z.Live s → z.Width x → z.Width y → z.CheapB A →
    i.pair j ∈ₕ z.red₂ p (z.MM s x y A) →
    ∀ {r : z.Pen p} {e}, z.Note s r (z.atPrime p A) →
      ((z.stroke e).pen * r).Sends (z.plain s) (z.plain s) →
      ∀ᶠ ω in z.germ p o, r.hit (ω.color i) - ω.color j ∈ₗ
        (z.stroke e).pen.pull (z.stroke 8 ◃ z.plain s)

namespace Boat
export Fair (sharp_eq space unit_pos dim_strip under hot_le hotPair_le dim_hot dim_hotPair
  hot_sea hot_earth color_iff pair_color_iff color_add hot_roll clears color_track color_prune
  monochrome duplex)

variable (z : Boat) [Fair z]
example : SectionPage z.toPlates := inferInstance
example : z.roomy = true := z.space

variable {p : HPrime}

lemma color_zero {o} (hp : z.Has p) :
    ∀ᶠ ω in z.germ p o, ω.color 0 ∈ₗ z.sea :=
  (z.color_iff hp le_rfl (Zone.zero_mem _)).mp (Zone.zero_mem _)

lemma color_sub {o} {x y : z.Bit o} (hp : z.Has p)
    (m : x ∈ₕ z.master p) (n : y ∈ₕ z.master p) :
    ∀ᶠ ω in z.germ p o, ω.color (x-y) - (ω.color x - ω.color y) ∈ₗ z.sea := by
  filter_upwards [z.color_add hp (Zone.sub_mem _ m n) n] with ω h
  rw [sub_add_cancel] at h
  rw [sub_sub_eq_add_sub]
  simpa using z.sea.holds_zero.sub h

lemma hot_mono (hp : z.Has p) {X Y : z.soil p} (h : z.sea ≤ X) (l : X ≤ Y) :
    z.hot X ≤ z.hot Y := by
  intro _ x hx
  have m := z.hot_le _ hx
  exact (z.color_iff hp (h.trans l) m).mpr
    (((z.color_iff hp h m).mp hx).mono (fun _ hm => hm.mono l))

lemma hot_inf (hp : z.Has p) {X Y : z.soil p} (h : z.sea ≤ X) (k : z.sea ≤ Y) :
    z.hot (X ⊓ Y) = z.hot X ⊓ z.hot Y := by
  have l := le_inf h k
  refine le_antisymm (le_inf (z.hot_mono hp l inf_le_left) (z.hot_mono hp l inf_le_right)) ?_
  intro _ x hx
  rw [Zone.mem_inf] at hx
  have m := z.hot_le _ hx.1
  simpa [z.color_iff hp l m,z.color_iff hp h m,z.color_iff hp k m,eventually_and] using hx

lemma gap_hot (hp : z.Has p) {X Y : z.soil p}
    (h : z.sea ≤ X) (l : X ≤ Y) (k : Y ≤ X ⊔ z.earth) :
    (((z.hot Y).dim - (z.hot X).dim)/z.unit).val =ₐ[z.G.v] z.vol X Y := by
  rw [sub_div]
  have t := z.dim_hot hp (h.trans l)
  rw [← z.vol_add (link_ground le_rfl (le_inf (h.trans l) Land.sea_earth)
      (inf_le_right.trans le_sup_right)) (le_inf h Land.sea_earth) (inf_le_inf_right _ l),
      vol_trim l k] at t
  rtrop only [t, z.dim_hot hp h]

end Boat
end OAI.NumberTheory.RankCircuits.Square
