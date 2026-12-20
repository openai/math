module

public import OAI.NumberTheory.BSD.C06.Poly.Euler
import OAI.NumberTheory.BSD.Cat.Arrow.Rank

/-!
# Euler formulas
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage
open OAI.NumberTheory.RankCircuits.EC (Geo)
open Filter
namespace OAI.NumberTheory.BSD

open scoped ComplexOrder

namespace EP

class EulerAPI : Prop where
  tail {E : Geo} {s : Scope} {C : Stage} {F : LexMod (widthChart E s) C} :
    F.HasGood → ∀ᶠ W in EP.tail s, F.Good W
  eval {E : Geo} {s : Scope} {C : Stage} {F : LexMod (widthChart E s) C}
    {v : C.Obj → ℝ} {W : Width} :
    AdditiveInvariant v → F.Good W → F.euler v W = v (F.eval W)
  nonneg {E E' : Geo} {s : Scope} {C C' : Stage} {F : LexMod (widthChart E s) C}
    {F' : LexMod (widthChart E' s) C'} {W : Width} {P : Poly} :
    F.Good W → F'.Good W → P.On s →
    (∀ V, W ≤ V → F.Good V → F'.Good V → 0 ≤ P V) → P.Nonneg W

end EP

namespace LexMod

open EP

variable [EulerAPI]
variable {E : Geo} {s : Scope} {C : Stage} (F : LexMod (widthChart E s) C)
variable {v : C.Obj → ℝ} {W : Width}

theorem euler_eval (hv : AdditiveInvariant v) (h : F.Good W) :
    F.euler v W = v (F.eval W) :=
  EulerAPI.eval hv h

theorem volEuler_eval (h : F.Good W) : F.volEuler W = (F.eval W).vol :=
  F.euler_eval .vol h

theorem euler_rawEval (hv : AdditiveInvariant v) (h : F.Good W) :
    F.euler v W = v (F.rawEval W) :=
  (F.euler_eval hv h).trans (hv.iso (F.evalIso h.valid))

theorem volEuler_rawEval (h : F.Good W) : F.volEuler W = (F.rawEval W).vol :=
  F.euler_rawEval .vol h

variable {F}

theorem HasGood.eventually_good (h : F.HasGood) : ∀ᶠ W in tail s, F.Good W :=
  EulerAPI.tail h

theorem HasGood.eventually_euler (h : F.HasGood) (hv : AdditiveInvariant v) :
    ∀ᶠ W in tail s, F.euler v W = v (F.eval W) :=
  h.eventually_good.mono fun _ => F.euler_eval hv

theorem HasGood.eventually_volEuler (h : F.HasGood) :
    ∀ᶠ W in tail s, F.volEuler W = (F.eval W).vol :=
  h.eventually_euler .vol

theorem Good.poly_nonneg (h : F.Good W) {P : Poly} (hP : P.On s)
    (hn : ∀ V, W ≤ V → F.Good V → 0 ≤ P V) : P.Nonneg W :=
  EulerAPI.nonneg h h hP (fun V hV _ => hn V hV)

variable (F) in
theorem euler_nonneg (hv : AdditiveInvariant v) (h : F.Good W)
    (hn : ∀ V, W ≤ V → F.Good V → 0 ≤ v (F.eval V)) : (F.euler v).Nonneg W :=
  h.poly_nonneg (F.euler_on v) (fun V hV h => F.euler_eval hv h ▸ hn V hV h)

variable (F) in
theorem volEuler_nonneg (h : F.Good W) : F.volEuler.Nonneg W :=
  F.euler_nonneg .vol h (fun _ _ _ => Obj.vol_nonneg _)

theorem volEuler_sub_nonneg {E' : Geo} {C' : Stage} {G : LexMod (widthChart E' s) C'}
    (hf : F.Good W) (hg : G.Good W)
    (hle : ∀ V, W ≤ V → F.Good V → G.Good V → (F.eval V).vol ≤ (G.eval V).vol) :
    (G.volEuler - F.volEuler).Nonneg W := by
  apply EulerAPI.nonneg hf hg ((space s).sub_mem G.volEuler_on F.volEuler_on)
  intro V hV h₁ h₂
  rw [Poly.sub_apply, F.volEuler_eval h₁, G.volEuler_eval h₂]
  exact sub_nonneg.mpr (hle V hV h₁ h₂)

variable {G : LexMod (widthChart E s) C}

theorem Hom.volEuler_mono (t : F.Hom G) (hf : F.Good W) (hg : G.Good W)
    (hi : ∀ V, W ≤ V → F.Good V → G.Good V → Function.Injective (t.eval V)) :
    (G.volEuler - F.volEuler).Nonneg W := by
  refine volEuler_sub_nonneg hf hg (fun V hV hf hg => ?_)
  rw [← Obj.Hom.rk_of_injective (hi V hV hf hg)]
  exact (t.eval V).rk_le_tgt

theorem Hom.volEuler_anti (t : F.Hom G) (hf : F.Good W) (hg : G.Good W)
    (hs : ∀ V, W ≤ V → F.Good V → G.Good V → Function.Surjective (t.eval V)) :
    (F.volEuler - G.volEuler).Nonneg W := by
  refine volEuler_sub_nonneg hg hf (fun V hV hg hf => ?_)
  rw [← Obj.Hom.rk_of_surjective (hs V hV hf hg)]
  exact (t.eval V).rk_le_src

end LexMod
end OAI.NumberTheory.BSD
