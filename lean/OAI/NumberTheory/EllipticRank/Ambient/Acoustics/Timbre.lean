module

public import OAI.NumberTheory.EllipticRank.Ambient.Acoustics.Tape

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate DeskTheory Frost

namespace Scenery
variable (z : Scenery) {r : Shard}

/-- Colors per seat. -/
abbrev Chord (r : Shard) := z.Seat r → SpectrumWire z.K z.L

def sing : z.Song r →+ z.Chord r where
  toFun x v := spray (x v)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

def play (A : z.Col) : z.Chord r →+ z.Chord r where
  toFun x v := act A (x v)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

theorem play_zero (x : z.Chord r) : z.play 0 x = 0 :=
  funext fun _ => funext fun _ => Matrix.zero_mulVec _

theorem play_one [DecidableEq z.L] (x : z.Chord r) : z.play 1 x = x :=
  funext fun _ => funext fun _ => Matrix.one_mulVec _

theorem play_add (A B : z.Col) (x : z.Chord r) :
    z.play (A+B) x = z.play A x + z.play B x :=
  funext fun _ => funext fun _ => Matrix.add_mulVec ..

theorem play_mul (A B : z.Col) (x : z.Chord r) :
    z.play (A*B) x = z.play A (z.play B x) :=
  funext fun _ => funext fun _ => (Matrix.mulVec_mulVec ..).symm

variable [PrismAPI]

/-- Silence at all seats on the core (if any). -/
def shade (s : Stamp) : Mark z.theater.P (z.Chord r) :=
  Mark.all fun v => Mark.all fun h : PLift (z.Rings s) =>
    (crayon _ _ z.n (z.core s h.down)).pull (Pi.evalAddMonoidHom _ v)

lemma shade_mono {s t} (h : t ≤ s) :
    (z.shade (r := r) s).Stronger (z.shade t) :=
  fun a v k => crayon_mono _ (z.core_mono h)
    (a v ⟨z.rings_mono h k.down⟩)

lemma shade_play (s : Stamp) (A) :
    (z.shade (r := r) s).Stronger ((z.shade s).pull (z.play A)) :=
  fun a v k => act_crayon _ _ _ (a v k)

lemma shade_sing {α} (s : Stamp) (d : Desk z.theater.P α) (x : α → z.Song r) :
    (z.shade s).check d (fun a => z.sing (x a)) ↔
    ∀ v, z.Hears d s (fun a => x a v) :=
  ⟨fun h v k => (spray_iff ..).mp (h v ⟨k⟩),
   fun h v k => (spray_iff ..).mpr (h v k.down)⟩

end Scenery

end OAI.NumberTheory.EllipticRank.Casting
