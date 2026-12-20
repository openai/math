module

public import OAI.NumberTheory.BSD.C09.Mask.Smooth
public import OAI.NumberTheory.BSD.C03.Slope.Conv

public section

namespace OAI.NumberTheory.BSD.Hardening

class API : Prop where
  step {A : AC} [A.Tensor] [A.Ambient] {X Y : A.Bundle}
    {U C : X.Cut} {J : Y.Cut} {c h B t : ℝ} {n : ℕ} (p : Penalty X.Cut)
    (hc : 0 < c)
    (hy : Y.Neutral) (ho : Y.rank = 1)
    (hU : X.Good U) (hC : X.Good C) (hJ : (Y.D.scale c).Thin J h)
    (hn : 0 < n) (hh : 0 ≤ h) (hs : h ≤ 1 / (n : ℝ)^2)
    (hr : X.rank ≤ B) (hp : (X.D.scale c).call 0 ≤ B) (hd : -(X.D.scale c).d C ≤ B)
    (ht : t+1 ≤ B) :
    |(X.D.scale c).smoothPressure U n t (Penalty.one h C + p) -
        ((X ⊗ᵦ Y).D.scale c).smoothPressure ((U ⊗ₛ ⊤) ⊓ C.cross J) n t
          (p.push (fun x => x ⊗ₛ ⊤))| ≤
      h * (K B / (n : ℝ))

end OAI.NumberTheory.BSD.Hardening
