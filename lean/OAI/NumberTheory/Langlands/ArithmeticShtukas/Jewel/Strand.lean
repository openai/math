module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Luff
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Anchors

/-! # A Cockle yields a Chord for every focus -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac

open _root_.CategoryTheory Filter LatticeModifications DG Emission Supply PIT Cuisine Cache Cache.Freight

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {M : Type}
  {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
  {x : Years K S} {y : Years K T}
  {F G : Face} {m : S.Records} {n : T.Records}
  {h : Perch x U F G m} {h' : Perch y V F G n}

variable [GeneralizedBooleanAlgebra M]
  {c : Trolley h M} {c' : Trolley h' M} {v : h.seed} {p : h.tX.Packet}
  {v' : h'.seed} {p' : h'.tX.Packet}

namespace Luff
variable {H : Heart} {Z : DGCat.{0}} {s : Scanner Z} {B : Bandstand s H}
  {θ : h.Y ⟶ Z}
  (l : Luff c v p)

abbrev port (a : Flute h.ey U G m s.high H) :
    Cache.Tour.Port (s := s) a (c.pierY a v p) l.row :=
  ⟨l.lease.here, l.lease.iso⟩

theorem paid {a : Flute h.ey U G m s.high H} (A : Cache.Tour B θ a)
    (b : c.Backing) (high : ∀ᶠ i in s.high, c.HotY (a.tick i)) :
    Anchors.Paid A (l.port a) c.Ω := by
  refine ((l.port a).played A (cost := fun i => c.pays v p (a.tick i)) b.complete ?_).pays
  filter_upwards [high] with i hi
  obtain ⟨_, hb⟩ := b.funds _ _ _ l.hot hi
  exact (l.port a).honor A (r₀ := c.recipe)
    (ℓ := c.label v p (a.tick i)) (l.lease.earns _ hi) hb

end Luff

open Rod

theorem Cockle.strike {θ : h.Y ⟶ h'.Y} {R : Rule θ}
    (k : Cockle c c' v p v' p' θ R) (det : Detects θ)
    (eq : c.Ω = c'.Ω) (b : c.Backing) (b' : c'.Backing)
    (l : Luff c v p) (r : Luff c' v' p') (μ : M) :
    Chord R (l.arrow μ) (r.arrow μ) := by
  obtain ⟨_, _, u, p, q, ru, pb, qb, m⟩ :=
    through_gate det k.stern k.left k.right (v := l.land) (w := r.land) k.pulse.can
  have P := l.paid k.A b k.high
  rw [eq] at P
  let e := θ.h.map p.inv ≫ u.hom ≫ q.hom
  obtain ⟨z, sq⟩ := Anchors.closeRight (θ.h.map (l.arrow μ)) (r.arrow μ) e <|
    Anchors.square _ _ _ _ P (r.paid k.D b' k.high') k.pulse _ m μ
  refine ⟨_, _, u, p, q, z, ru, pb, qb, ?_⟩
  dsimp only [e] at sq
  rw [Functor.map_comp, Category.assoc, sq, Category.assoc (θ.h.map p.inv),
    ← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, θ.h.map_id,
    Category.id_comp, Category.assoc]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
