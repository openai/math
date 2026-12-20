module

public import OAI.NumberTheory.EllipticRank.Ambient.Lighthouse.Graves
public import OAI.NumberTheory.EllipticRank.Ambient.Radio.Reception
public import OAI.NumberTheory.RankCircuits.Rectangle.Mail.Dispatch

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NumberField WPrism DeskTheory Gate Gems FQ Spectrum
open Atlas.Chip

namespace Production.Trial
variable {P : Production} {p : Nat.Primes} {A : P.Port p}
    {R : P.Shape} {x : P.Ore R} {T : Type}
    (D : P.Trial A x T)

abbrev ray := (P.horn A D.c.v).ray D.c.i

lemma post [PrismAPI] {s : Stamp} (l : s.b ≤ P.bar)
    (safe : P.Safe s D.c)
    (i : (P.floor x).I)
    {σ : Gal(P.K/ℚ)} {f : ((P.floor x).desk i).1 → 𝓞 P.K}
    (tag : ∀ r, ((P.floor x).desk i).2.Tagged (Frost.entry P.n (P.core s r) σ) f) :
    (D.c.room s).Posted D.ray D.w σ (f ∘ (P.floor x).sym i) := by
  unfold Cabin.Posted Cabin.beta B
  by_cases t : D.c.Lit s
  · obtain ⟨r,y⟩ := safe t
    let j := D.ray.c.scale (rho p (D.c.room s).j)
    have h : A.g.At (P.core s r).toBand D.c.i (D.c.room s).j := by
      rw [slot_lap t l, lap_of_sub (P.core_le r) y]
      exact Mesh.lap_at y
    rw [room_on t,wave_tag]
    exact ((D.att.carry i).comp f).tag (D.ray.E.slab_cell j)
      ⟨j.a,j.b,subset_rfl⟩ (tag r ⟨p,D.c.v⟩ _ _ h)
  · simp [room_off t]

end Production.Trial

end OAI.NumberTheory.EllipticRank.Casting
