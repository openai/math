module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Shell.Polish
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Rosette
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Mariner
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Shell.Polish.Reset

/-! # Carrying a wick in through the sample -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac

open _root_.CategoryTheory Filter LatticeModifications Emission Supply PIT Cuisine Stereo Cache Caravel Diagonal

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}]
  {M : Type} [GeneralizedBooleanAlgebra M] {g : Game M} {o : Isle s}
  {L : Lock (o.yard g)} {m : L.Officers} {h : Shell g L.years L.U m}


namespace Mariner

open Shell Buoy

variable [TowLaw] [RosetteLaw]
    {J : Type} {W : UFrame J} {H : J → Type} {Z : ∀ j, UFrame (H j)}
    {π : (W.bind Z).Reindex L.U} {rs : Table π m}
    {p : L.years.Buttons} {ps : ∀ j, (row π j).years.Buttons}
    {u : (L.pier m).Rate} {us : ∀ j, (pier π m j).Rate}

theorem dip (pass : Passage h π rs) (f : Floats π u us)
    (k : h.Placed p) (k' : ∀ j, (bit h π rs j).Polish (ps j) (us j))
    {v a} (d : h.Strung v a)
    (gr : ∀ j, Grown h π rs v j)
    (ds : ∀ j, (bit h π rs j).Strung ⟨_, gr j⟩ (echoMoon (π.piece j) a))
    {q : Sirocco} {P : K}
    (z : ∀ᶠ j in W.f, (bit h π rs j).Wick (us j) q P) :
    h.Wick u q P := by
  obtain ⟨l⟩ := k.carve d
  let ls j := ((k' j).toPlaced.carve (ds j)).some
  exact ⟨_, d.ok l, pass f l gr ls q P
    (z.mono fun j => ((k' j).reset (ds j) _ _ _).mp)⟩

end Mariner
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
