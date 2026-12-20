module

public import OAI.NumberTheory.BSD.C07.Melt.Rank.Make
public import OAI.NumberTheory.BSD.C07.Melt.Rank.Couple
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Ambient
public import OAI.NumberTheory.BSD.C12.Test.Gen
public import OAI.NumberTheory.BSD.C12.Test.Defs
public import OAI.NumberTheory.BSD.Cat.Neutral.Linear
public import OAI.NumberTheory.BSD.C06.LexCut.Width

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Trial
open ShaFiniteness Stage HeckeWeil.AR OrderDual
open RankCircuits.EC (Geo)
open scoped HeckeWeil.AR.DualLen RealInnerProductSpace

class ContrastAPI [RFClosed] : Prop where
  cal {S : ArithSys} {E : Geo} {P : Probes E S.A.N} {tag : Option Index} {d : Dial}
    {ι : Type} [Finite ι] {T : Thermos S E ι} {m : PktMode} {c K : ℝ}
    {B : Box} {w : ℝ} {i : ι} {a₀ a ah : ι → ℚ} {τ : Dyad} {e : ℝ}
    {W : (T.Y a B w).DCut}
    (hp : P.Good S.k.N)
    (hT : T.Valid m c K) (ha : ∀ k, 0 < a k) (hi : a i = d.aq)
    (hf : ∀ k, k ≠ i → a k = a₀ k) (hh : ah i = d.aq / 2) (q : Fin 4) :
    let r := rig tag
    let C := T.couple r i a₀ B w
    let z : Unit → ℚ := fun _ => d.cq
    ∀ X : C.F.gen.Cut,
    X.Good (C.wt ah (fun _ => d.cq / 2)) →
    (C.splitMap a z).fiber.map (X.eval (C.wt a z)) =
      ofDual (W ⊗ᵈ ⊤ ⊓ (C.board a z).diag (.axis i) () τ d.ell e) →
    ∑ σ, sign σ * len (W ⊗ᵈ ⊤ ⊓ (recipe S E P tag d).hit T i τ a B w (some e) (q, σ)) =
      4 * (δ : ℝ)^2 * d.r * d.s *
      ⟪qb q, (P.gen.H C.F.gen 0 - P.gen.H X.sub 0).entry r.y r.z⟫

end OAI.NumberTheory.BSD.C07.Trial
