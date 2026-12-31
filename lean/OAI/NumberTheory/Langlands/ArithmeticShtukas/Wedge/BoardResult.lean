module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Board
public import OAI.NumberTheory.Langlands.GenerationAPI
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Sheet.Gild
import OAI.NumberTheory.Langlands.Profile

/-!
# PP comparison

Equal profiles lift through one common measured abelian category
and then through that heart's master mint.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge
open LatticeModifications DG

private lemma meet [GenerationAPI]
    (Q : Ac.Quiver.{0}) {H H' : Heart} {Y : Q.cat H.C} {Y' : Q.cat H'.C}
    (eq : Q.ranks Y = Q.ranks Y') :
    ∃ (E : Heart) (Z : Q.cat E.C) (F : AF E.C H.C) (F' : AF E.C H'.C),
      F.Scales 1 ∧ F'.Scales 1 ∧ Nonempty (IsoA Y (Q.map F Z)) ∧ Nonempty (IsoA Y' (Q.map F' Z)) := by
  obtain ⟨E,_,_,Z,F,F',s,s',⟨i⟩,⟨i'⟩⟩ := Q.common eq
  exact ⟨{ C := E, qLinear := s.qLinear one_pos },Z,F,F',s,s',⟨i.symm⟩,⟨i'.symm⟩⟩

open Sheet
-- Avoid expensive elaborator projection unfolding on DG diagram endpoints
set_option backward.isDefEq.lazyProjDelta false

public theorem boardLaw [MoritaLaw] [MintLaw] [GenerationAPI] : BoardLaw where
  compare {G T _ _ _ K p r} c {H H' Y Y'} eq {A A' u u'} a a' {x x'} d d' := by
    obtain ⟨E,Z,F,F',s,s',⟨i⟩,⟨i'⟩⟩ := meet p.Q eq
    obtain ⟨B,b⟩ := MintLaw.rich E
    have t : (stamp F A).Good u := by simpa only [mul_one] using stamp_good s one_pos a
    have t' : (stamp F' A').Good u' := by simpa only [mul_one] using stamp_good s' one_pos a'
    have f : p.Draw r Z (stamp F A) x := d.iso i
    have f' : p.Draw r Z (stamp F' A') x' := d'.iso i'
    obtain ⟨w,dw⟩ := f.promote c b t
    exact ⟨B.metal,b.metal,w,dw.agrees c f b t,dw.agrees c f' b t'⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge
