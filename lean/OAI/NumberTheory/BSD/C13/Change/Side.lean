module

public import OAI.NumberTheory.BSD.C13.Layout.Width
public import OAI.NumberTheory.BSD.C13.Turn
public import OAI.NumberTheory.BSD.C07.Horiz.Diag
public import OAI.NumberTheory.BSD.C06.LexCut.Width
public import OAI.NumberTheory.BSD.C14.Dual.TensorDefs

@[expose] public section
noncomputable section
set_option autoImplicit false
open OrderDual

namespace OAI.NumberTheory.BSD

open C07 C13

variable {X : Case} {S : ArithSys} {d : ℕ} (F : Mixed.Bank X S) (L : Layout X d)

theorem C13.Layout.diagonal (c : Fin d → ℚ) :
    Horiz.Diag L.z L.zScope c (L.hWidth c 0) where
  inj := L.z_injective
  range := Set.ext fun _ => L.mem_zScope.symm
  unif := ⟨_, L.z_uniform⟩
  sum := by simp [L.hWidth_eq, finsum_eq_sum_of_fintype, Axis.sq]

theorem C13.Layout.diagonalW (c : Fin d → ℚ) :
    Horiz.Diag L.z L.zScope c (diagW (c ∘ L.zEquiv)) :=
  (L.hWidth_diagW c) ▸ L.diagonal c

theorem C13.Layout.sideShape_pureW (c : Fin d → ℚ) :
    (L.sideShape c 0).Pure (diagW (c ∘ L.zEquiv)) 0 :=
  (L.hWidth_diagW c) ▸ L.sideShape_pure c

namespace Mixed.Bank

abbrev side : BLex (widthChart X.E L.side) S.A :=
  F.moduleOn L.zScope L.refs

/-- Read a raw diagonal: the binary XP projection and then the
plain diagonal identification with raw horizontals. -/
def sideDecode (c : Fin d → ℚ) :
    (F.side L).eval (L.hWidth c 0) ⟶ᵦ
    horizObj S.coord c ⊗ᵦ (F.aux L.refs).eval 0 :=
  Horiz.diag S.coord X.E L.z L.zScope c (diagW (c ∘ L.zEquiv)) ⊗ₕᵦ ((F.aux L.refs).eval 0).id ∘ᵦ
    F.pureSplit (L.sideShape c 0) (diagW (c ∘ L.zEquiv)) 0

end Mixed.Bank

namespace C13

/-- Lifted packets on Side. -/
structure Sheet where
  pkt (i : Fin d) (g : Dyad) (r : ℝ) : (F.side L).gen.Cut
  reads (c : Fin d → ℚ) :
    (F.side L).eval (L.hWidth c 0) ≅ᵦ horizObj S.coord c ⊗ᵦ (F.aux L.refs).eval 0
  reads_hom (c : Fin d → ℚ) : (reads c).hom = F.sideDecode L c
  raw (c : Fin d → ℚ) (hc : ∀ i, 0 < c i) (i : Fin d) (g : Dyad) (r : ℝ) :
    (reads c).fiber.hom.dmap (horizPkt S.coord X.E c i g r ⊗ᵈ ⊤) =
      toDual ((pkt i g r).eval (L.hWidth c 0))
  center (t : Fin d → ℚ) (c : ℚ) (hc : 0 < c) :
    ∃ (K : S.A.Bundle) (e : (F.side L).eval (L.hWidth (fun _ => c) t) ≅ᵦ
        F.turn L.dir L.slots t c ⊗ᵦ K),
      K.Neutral ∧ K.rank = 1 ∧ ∀ i g r,
        e.fiber.hom.dmap (F.tab L.dir L.slots t c i g r ⊗ᵈ ⊤) =
          toDual ((pkt i g r).eval (L.hWidth (fun _ => c) t))
  rank (c : Fin d → ℚ) (hc : ∀ i, 0 < c i) (t : Fin d → ℚ) :
    ((F.side L).eval (L.hWidth c t)).rank = ∏ i, (c i : ℝ)
  neutral (c : Fin d → ℚ) (hc : ∀ i, 0 < c i) (t : Fin d → ℚ) :
    ((F.side L).eval (L.hWidth c t)).Neutral

class SideAPI : Prop where
  sheet {X : Case} {S : ArithSys} {d : ℕ}
      (F : BSD.Mixed.Bank X S) (L : Layout X d) :
    Nonempty (Sheet F L)

end C13
end OAI.NumberTheory.BSD
