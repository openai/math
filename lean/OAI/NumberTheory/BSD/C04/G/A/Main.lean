module

public import OAI.NumberTheory.BSD.C04.G.A.Reverse
public import OAI.NumberTheory.BSD.C04.G.A.Width
public import OAI.NumberTheory.BSD.C04.G.I.Game
public import OAI.NumberTheory.BSD.C04.G.P.Bin
public import OAI.NumberTheory.BSD.C04.High

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C04.G

open RankCircuits RankCircuits.EC Real HeckeWeil.AR Filter Topology

class ReverseMain : Prop where
  run {E : Geo} {b : GRW} {C : ℝ} {I : Type}
    (u : Ultrafilter I)
    (g : I → Game E b C)
    (j : ∀ i, (g i).r.J)
    (xs : I → Finset ℝ)
    (exh : Exhausts u (fun i => (g i).Fx))
    (hk : Tendsto (fun i => (g i).r.k) u atTop)
    (hx : ∀ᶠ i in u, (xs i).card = (g i).r.count 0) :
    let J i := (g i).join (j i) ((g i).r.initialFamily (xs i))
    let a i := (g i).r.a (j i) 0
    (∀ z (ε : ℝ), 0 < ε → ∀ᶠ i in u, a i * (exp (-z) - ε) ≤ len (J i z)) →
      (∀ z, Tendsto (fun i => len (J i z) / a i) u (𝓝 (exp (-z)))) ∧
      ∀ p : ProbeGen E b, Nonempty (Reverse b.D p.w
        (fun z t => limUnder u fun i =>
          len (J i z ⊓ cut ((g i).H (j i) ((g i).probes.eval p)) t) / a i))

end OAI.NumberTheory.BSD.C04.G
