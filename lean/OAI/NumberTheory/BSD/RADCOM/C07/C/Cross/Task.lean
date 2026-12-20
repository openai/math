module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Cross.Defs

/-!
# Five-cable test criterion
-/

open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM.Braid

public class BenchTheory [EvalTheory] : Prop where
  test {T : Tower} [T.Laws] {W : Coh} [W.Strict] [W.C.Linear KB] [W.C.Compatible KB]
    {v : W.Place} {ω : v.Ev} {d : ℝ} {Y : Tests T W.C}
    {J : Type} [Infinite J] {F : Bench T W.C J}
    (e : Engine d ω Y) (h : F.Valid d ω) {a p} (links : F.Links d ω Y a p)
    {s S t T' : ℍ}
    (left : F.L.Visible ω F.x.y s S) (right : F.R.Visible ω F.x.w t T')
    (hs : s ≠ 0) (hT : T' ≠ 0) :
    s⁻¹ * S - (a : ℍ) + (p : ℍ) * (T'⁻¹ * t) = 0

end OAI.NumberTheory.BSD.RADCOM.Braid
