module
public import OAI.NumberTheory.EllipticRank.Arrow.Activate
public import OAI.NumberTheory.EllipticRank.Flux.Target

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting.Showpiece
open OAI.NumberTheory.RankCircuits NSA Growth
open Performance Arrow Square
set_option synthInstance.maxSize 4096

open HX Obj
attribute [local implicit_reducible] Knobs.prod Knobs.pi

variable {z : Playhouse} (b : Showpiece z) (v : View)

open Flux ScaleSeq

/-- A request which sees all jams as good is set for Flux.
Use with `e := rfl` (eliminating transport). -/
theorem Premiere.setup {b : Showpiece z} (p : b.Premiere)
    (a : Request (z.fuel .high).toMill)
    (e : (b.plates .high .solo).V 1 = a.V)
    (h : ∀ j : Jam (b.plates .high .solo) (b.grid .high .solo),
      a.Good (e ▸ (j.first))) :
    Nonempty a.Setup := by
  cases a with
  | mk V =>
    change _ = V at e
    subst V
    obtain ⟨t,s⟩ := p.souvenirs
    exact ⟨{
      e := (z.showing .high).env
      S := (z.showing .high).stock
      tolInv := Ej 20
      veto := p.veto
      action := s.opener
      good_scalar := fun c _ => h (s.jam .high (.inl c))
      good_gate := fun g _ => h (s.jam .high (.inr g))
      activate := fun _ _ h => s.start (by standardize with h; exact h)
      double := double (b.plates .high .solo) (by trop)
    }⟩

end OAI.NumberTheory.EllipticRank.Casting.Showpiece
