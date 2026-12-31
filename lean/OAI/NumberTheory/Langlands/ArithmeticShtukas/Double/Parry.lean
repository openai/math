module

import OAI.NumberTheory.Langlands.Probe.Show

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Double.Sheen
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Signal.Launch

/-!
# Compare readings across a common mint
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Double
open _root_.CategoryTheory Filter DG LatticeModifications Emission Signal Probe

set_option backward.isDefEq.lazyProjDelta false

variable {ι σ : Type} [Fintype σ] {d : σ → ℕ}
    {L : Lab ι} {s : Lab.Stencil σ ι}
    {M N : Metal} {D : DGCat.{0}} [Stable D]
    {p : (ι → ℂ) → Price D.triCat}
    {G H : Graph} {S : Signal G H}

omit [Fintype σ] in
theorem postDraws {X : Roll G (Line ℚ d) M.C.Obj} {x : G.Rep (M.probe d).Obj}
    (a : (M.portrait d).Draws X x) (f : M.C ⟶ N.C) :
    (N.portrait d).Draws (X.post f.h) (x.post (f.diag (shape ℚ d)).h) :=
  ⟨(a.some.post f.h).ofIso (x.postIso (postPanel d f))⟩

variable [PricingAPI] [PrismLaw] {r : ℝ}
    {y : H.Rep D.Obj}

theorem CarryDraws
    (cover : s.Covers L) (g : M.Good) (hs : S.Full)
    {X : Roll G (Line ℚ d) M.C.Obj} {Y : Roll H (Line ℚ d) M.C.Obj}
    {x : G.Rep (M.probe d).Obj}
    (hX : (M.portrait d).Positive X) (hY : (M.portrait d).Positive Y)
    (yk : S.Yoke X Y) (a : (M.portrait d).Draws X x)
    {j : Light D M d} (hj : Light.Shines j L s p r) (b : Light.Draws j Y y) :
    Nonempty (S.Carry x (y.post j.h)) := by
  obtain ⟨q,c,u,-⟩ := assign hs g cover hX hY hj b.some yk
  have a' : (M.portrait d).Draws (S.overlap X Y) x :=
    ⟨a.some.restrict (X.matchTrim _)⟩
  have i := (PrismLaw.clean d g).unique (S.positive hX hY) a'
      (y := q.post j.h) ⟨u⟩
  exact ⟨(c.post j.h).left i.some⟩


omit [Fintype σ] [PricingAPI] [PrismLaw] in
theorem postPositive {X : Roll G (Line ℚ d) M.C.Obj} {f : M.C ⟶ N.C}
    (a : (M.portrait d).Positive X)
    (b : f.Shows M.price N.price r) :
    (N.portrait d).Positive (X.post f.h) :=
  ⟨a.live,fun h => ⟨b.high (a.ok h).1,b.low (a.ok h).2⟩⟩

variable [MintLaw] [ComparisonAPI]
    {I K : Heart} {Z : Roll G (Line ℚ d) I.C}
    {Y : Roll H (Line ℚ d) K.C}

theorem parry
    (cover : s.Covers L) (hs : S.Full)
    (lz : ∀ i, ∀ᶠ t in probeHigh d, Z.live i t)
    {z : G.Rep (I.mint.metal.probe d).Obj}
    (dz : (I.mint.metal.portrait d).Draws (Z.post I.mint.up) z)
    {E : AF I.C K.C} (he : E.Scales 1)
    (yk : S.Yoke (Z.post (view E)) Y)
    (tgt : Sheen L s p y K Y r) :
    ∃ (N : Metal) (_ : N.Good) (f : I.mint.metal.C ⟶ N.C)
      (k : Light D N d), f.Shows I.mint.metal.price N.price 1 ∧
      Light.Shines k L s p r ∧
      Nonempty (S.Carry (z.post (f.diag (shape ℚ d)).h) (y.post k.h)) := by
  have m := K.master.toGood
  obtain ⟨N,n,f,g,hf,hg,⟨i⟩⟩ := I.master.common (castMint_good he m)
  have b := (tgt.beam m).post m.metal hg
  rw [mul_one] at b
  obtain ⟨k,hk,dy⟩ := b
  have pz := postPositive (mint_positive lz (castMint E K.mint)) hg
  have py := postPositive (mint_positive tgt.live K.mint) hg
  refine ⟨N,n,f,k,hf,hk,CarryDraws cover n hs pz py ((yk.post K.mint.up).post g.h) ?_ hk dy⟩
  exact ⟨(postDraws dz f).some.restrict (Z.matchPost i)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Double
