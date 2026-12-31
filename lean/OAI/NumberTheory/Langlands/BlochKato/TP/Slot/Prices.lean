module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Deck.Grow
public import OAI.NumberTheory.Langlands.BlochKato.TP.Back

/-!
# From wall and intersection lengths to all slot lengths
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Slot

open scoped NNReal
open Pad Fusion

/-- Mixed intersection length. -/
def Rate.joint (ρ : Rate) (r : Rim) (t : ℝ) :=
  r.retained t - (ρ.full r - ρ.loss r t)

variable {P D V Δ L : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable [CompleteLattice L] [SMul ℝ≥0 D]

/-- Numerical laws to be transferred through models, in any rectangle. -/
structure Prices (c : Catalog D P) (m : Mix D V) (h : V → ℝ) (g : Turn V)
    (len : L → ℝ) (r : Rim)
    (Z : D → L) (wall : Δ → ℝ → L) : Prop where
  sectors {ι : Type} [Fintype ι] [Nonempty ι] {η : ι → Δ} {t : ι → ℝ} :
    Function.Injective η → (∀ i, 0 ≤ t i) →
    len (⨅ i, wall (η i) (t i)) = r.retained (∑ i, t i)
  joint {d ρ} : Ready c m h d g.u g.v ρ → ∀ η {t}, 0 ≤ t → r.Admits ρ.τ t →
    len (wall η t ⊓ Z d) = ρ.joint r t

variable {A : Chart P} (v : Aspect A) (l : Length L)

/-- All geometry and numerical input to final rigidity. -/
structure Paid (c : Catalog D P) (m : Mix D V) (h : V → ℝ) (g : Turn V)
    (W : Cost P → L) (wall : Cost P → Δ → ℝ → L) : Prop where
  bot_ok : l.ok ⊥
  bot : l.d ⊥ = 0
  twin : A.Twins
  width : c.width = A.width
  solid : v.Solid l W
  clear : c.Clear W l.d v
  has : v.Has g.axes
  good (p) : (v.rim g h p).Good
  ok {d} : c.Good d → ∀ p, l.ok (c.seam W g.x g.y d p)
  wall_ok (p η t) : l.ok (wall p η t)
  wall_le (p η t) : wall p η t ≤ W p
  meet (p q η t) : wall (p ⊓ q) η t = wall p η t ⊓ wall q η t
  prices (p) : Prices c m h g l.d (v.rim g h p) (fun d => c.seam W g.x g.y d p) (wall p)

variable {v l}
variable {c : Catalog D P} {m : Mix D V} {h : V → ℝ} {g : Turn V}
variable {W : Cost P → L} {wall : Cost P → Δ → ℝ → L}
variable (k : Paid v l c m h g W wall)

include k

theorem Paid.funded (p : Cost P) {z : L} (hz : l.ok z) (le : z ≤ W p) :
    Deck.Funded l ⟨W p, z, wall p⟩ (v.rim g h p) where
  w := k.solid.ok p
  z := hz
  le := le
  wall := k.wall_ok p
  wall_le := k.wall_le p
  good := k.good p
  vol := (k.solid.length p).trans (k.solid.toValid.vol_rim h k.has p)
  joint := (k.prices p).sectors

theorem Paid.blank (p : Cost P) :
    Deck.Funded l ⟨W p, ⊥, wall p⟩ (v.rim g h p) :=
  k.funded p k.bot_ok bot_le

theorem Paid.grows [IsOrderedAddMonoid P]
    (Z : Cost P → L) (hz : ∀ p, l.ok (Z p)) (le : ∀ p, Z p ≤ W p)
    (pull : ∀ p, ∀ e : Bool → P, 0 ≤ e → W p ⊓ Z (p + seat g.activePair e) = Z p) :
    Deck.Grows l v g (fun p => ⟨W p, Z p, wall p⟩) where
  valid := k.solid.toValid
  twin := k.twin
  meet := k.solid.meet
  wall := k.meet
  link p e he := by
    let q := p + seat g.activePair e
    have pq : p ≤ q := le_add_of_nonneg_right ((seat_nonneg _).mpr he)
    refine ⟨⟨k.solid.mono pq,(pull p e he).ge.trans inf_le_right, ?_⟩,
      (k.funded p (hz p) (le p)).toValid, (k.funded q (hz q) (le q)).toValid, pull p e he⟩
    intro η t
    have h := k.meet p q η t
    rw [inf_eq_left.mpr pq] at h
    exact h.le.trans inf_le_right

theorem Paid.premium {p : Cost P} {d ρ} (hr : Ready c m h d g.u g.v ρ)
    (wide : (v.rim g h p).Wide ρ.τ) :
    Deck.Premium l ⟨W p, c.seam W g.x g.y d p, wall p⟩ (v.rim g h p) ρ := by
  have f := k.funded p (k.ok hr.good p) (c.seam_le ..)
  have e := k.clear.full k.solid k.width k.has hr wide
  refine ⟨f,wide,hr.threshold, e, ?_⟩
  intro η t ht ho
  have a := f.single η ht
  dsimp at a ⊢
  have b := l.valuation (k.ok hr.good p) (k.wall_ok p η t)
  rw [a, inf_comm, (k.prices p).joint hr η ht ho, Rate.joint] at b
  linear_combination e - b

theorem Paid.lengths [IsOrderedAddMonoid P] [Nontrivial Δ] (p : Cost P) :
    Lengths A.width (fun d ρ => Ready c m h d g.u g.v ρ)
      l.d (W p) (fun a => W (p - poi g.x a))
      (fun d => c.seam W g.x g.y d p) (wall p) (v.rim g h p) where
  blank x y w := (k.blank p).blank w x y k.bot
  seam hr w := (k.premium hr w).region
  joint {d a ρ} hr ha w := by
    have grow := k.grows _ (k.ok hr.good) (fun _ => c.seam_le ..)
      (fun p _ => k.clear.pull k.solid.toValid k.has.pair hr.good p)
    exact grow.mark ρ p ha w fun _ w' _ => k.premium hr w'
  unary {a} hy ha w := by
    have grow := k.grows _ (fun _ => k.bot_ok) (fun _ => bot_le) (fun _ _ _ => inf_bot_eq _)
    let y := (v.rim g h p).y
    rw [← sup_bot_eq (a := W (p - poi g.x a))]
    refine grow.mark ⟨0,y,0,0,fun _ => y*h g.u⟩ p ha w fun q w' e => ?_
    have eq : (v.rim g h q).y = y := e hy
    rw [← eq]
    exact (k.blank q).of_unary w' hy rfl k.bot

end OAI.NumberTheory.Langlands.BlochKato.TP.Slot
