module

public import OAI.NumberTheory.BSD.C13.Light.Lamp
public import OAI.NumberTheory.BSD.C13.Frame.Defs
public import OAI.NumberTheory.BSD.C06.LexCut.RCut
public import OAI.NumberTheory.BSD.C06.Lex.Width
public import OAI.NumberTheory.BSD.C03.Slope.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C13
open RankCircuits.EC (Geo)
open AG ShaFiniteness Stage HeckeWeil.AR Filter
open scoped Quaternion Topology

variable {E : Geo} {J : Scope} {A : AC}

structure Mesh (F : BLex (widthChart E J) A) where
  n : ℕ
  flag : Fin (n+1) → F.RCut
  mono : Monotone flag
  first : flag 0 = ⊥
  last : flag (Fin.last n) = ⊤
  point : Fin n → ℍ

namespace Mesh

variable {F : BLex (widthChart E J) A} (M : Mesh F) (i : Fin M.n)

def degree (W : Width) : ℝ :=
  let V := widthTag E J W
  (F.obj V).price ((M.flag i.succ).obj V) - (F.obj V).price ((M.flag i.castSucc).obj V)

def call (W : Width) (t : ℝ) : ℝ :=
  let V := widthTag E J W
  (F.obj V).D.callBetween ((M.flag i.castSucc).obj V) ((M.flag i.succ).obj V) t

def len (W : Width) : ℝ :=
  let V := widthTag E J W
  HeckeWeil.AR.len ((M.flag i.succ).obj V) - HeckeWeil.AR.len ((M.flag i.castSucc).obj V)

def portionAt (W : Width) (X : (F.gen.eval W).Cut) : ℝ :=
  let V := widthTag E J W
  HeckeWeil.AR.len (X ⊓ (M.flag i.succ).obj V) - HeckeWeil.AR.len (X ⊓ (M.flag i.castSucc).obj V)

def portion (X : F.gen.Cut) (W : Width) : ℝ :=
  M.portionAt i W (X.obj (widthTag E J W))

/-- Degree prediction for an unrestricted twist. -/
def moment (l : Lamp) (X : F.gen.Cut) (W T : Width) : ℝ :=
  ∑ j, l.g (M.point j) T * M.portion j X W

end Mesh

structure Light (S : Split J) (F : BLex (widthChart E J) A) where
  lamp : Lamp
  scope_eq : lamp.scope = S.u
  mesh : ℕ → Mesh F
  diam : ℕ → ℝ
  diam_nonneg : ∀ n, 0 ≤ diam n
  tendsto_diam : Tendsto diam atTop (𝓝 0)
  bounded : ∃ R, ∀ n i, ‖(mesh n).point i‖ ≤ R
  slope : ∀ n i ⦃a⦄, S.Positive a →
    ∀ ⦃U T⦄, GoodWidthIn S.u U → GoodWidthIn S.u T →
    ∀ ⦃c⦄, (∀ s, dist s ((mesh n).point i) ≤ diam n → lamp.g s T ≤ c) →
    (mesh n).degree i (S.diag a + (U + T)) - (mesh n).degree i (S.diag a + U) ≤
      c * (mesh n).len i (S.diag a)
  call_ref : ∀ n i ⦃a⦄, S.Positive a →
    ∀ ⦃R⦄, GoodWidthIn lamp.refs R →
    (mesh n).call i (S.diag a + R) (lamp.g 0 R) ≤ (mesh n).call i (S.diag a) 0

end OAI.NumberTheory.BSD.C13
