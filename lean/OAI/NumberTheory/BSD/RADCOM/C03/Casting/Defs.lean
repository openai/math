module
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Cols

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C03.Casting

open OAI.NumberTheory.HeckeWeil AR G
open Sheet

variable {P : Type} {ν : P → ℝ} {W : Coh}
variable (S : Stage ν) (shift : P → ℝ → W.C.Ob → W.C.Ob)

/-- A realization of a register of the metric system by a bundle. -/
structure Item (A : S.F) (B : W.C.Ob) where
  cut : S.X A → W.G.Cut
  bundle : W.Bundle B
  total : W.d B = 0
  nonpos {U} : W.Reg B U → W.deg B U ≤ 0
  host {x} : IsInd x → W.Host B (cut x)
  len_cut {x} : IsInd x → len (cut x) = W.r B * len x
  cut_zero : cut 0 = ⊥
  cut_one : cut (anchor 1) = (W.η.ob B).full
  cut_inf {x y} : IsInd x → IsInd y → cut (x ⊓ y) = cut x ⊓ cut y
  cut_sup {x y} : IsInd x → IsInd y → cut (x ⊔ y) = cut x ⊔ cut y
  reg {x} : IsInd x → S.h x ≠ ⊤ → W.Reg B (cut x)
  le_deg {x} : IsInd x → S.h x ≠ ⊤ →
    -(W.r B * (S.h x).untopD 0) ≤ W.deg B (cut x)
  /-- Witness for reading specialization lengths: exact degree difference
  on modifying by a local point. -/
  form (v : P) (t : ℝ) : 0 ≤ t → ∀ z : S.Y v A, InCap 0 t z →
    ∃ C, W.Below B C ∧ W.Below C (shift v t B) ∧
      ∀ x, IsInd x → S.h x ≠ ⊤ →
        W.deg C (cut x) = W.deg B (cut x) + ν v * W.r B * charge (S.R v) x z

variable [W.G.Linear ℚ]

/-- Realization on all copies of one register.
Stack/perm/block maps are given with their canonical coordinate
characterizations to avoid extra dependencies on a particular
presentation of these isomorphisms. -/
structure Deck (A : S.F) (B : W.C.Ob) where
  raw : Item S shift A B
  slots (I : Slots) : Item S shift (S.F.copy I ▣ A) (B.cols I)
  act : (A ⟶ᵍ A) → W.C.Arr
  act_on (g) : act g :ₒ B ⟶ B
  act_iso (g) : (act g).Iso
  act_id : act (S.F.id A) = B.id
  act_seq (g h) : act (g ≫ᵍ h) = act h ⊚ act g

  raw_act (g : A ⟶ᵍ A) {x} : IsInd x →
    raw.cut (g ▷ᵍ x) = (W.η.arr (act g)).map (raw.cut x)

  cut_ctrl (I : Slots) (g : I → (A ⟶ᵍ A)) {x} : IsInd x →
    let s := (W.η.ob B).colsStack I
    (slots I).cut (S.F.ctrl I g ▷ᵍ x) =
      (s.diag s fun i => W.η.arr (act (g i))).map ((slots I).cut x)

  cut_mix (I : Slots) [DecidableEq I] (g : I.GLQ) {x} : IsInd x →
    (slots I).cut (mix I g x) =
      ((W.η.ob B).mtrx (LinearMap.toMatrix' g.toLinearMap)).map ((slots I).cut x)

  cut_perm (I J : Slots) (e : I ≃ J) {x} : IsInd x →
    let s := (W.η.ob B).colsStack I
    let t := (W.η.ob B).colsStack J
    ∀ f : W.G.Arr, (f :ₒ s.total ⟶ t.total) →
      (∀ i, f ⊚ s.inc i = t.inc (e i)) →
      (slots J).cut (S.F.rowsPerm A I J e ▷ᵍ x) = f.map ((slots I).cut x)

  raw_stack (I : Slots) {x} : (∀ i, IsInd (x i)) →
    (slots I).cut (G.stack I x) =
      ((W.η.ob B).colsStack I).box fun i => raw.cut (x i)

  cut_stack (K I : Slots) {x} : (∀ k, IsInd (x k)) →
    let s := (W.η.ob B).colsStack I
    let t := ((W.η.ob B).cols I).colsStack K
    let u := (W.η.ob B).colsStack (K × I)
    ∀ f : W.G.Arr, (f :ₒ t.total ⟶ u.total) →
      (∀ k i, f ⊚ t.inc k ⊚ s.inc i = u.inc (k, i)) →
      (slots (K.prod I)).cut (S.F.rowsFuse A K I ▷ᵍ G.stack K x) =
        f.map (t.box fun k => (slots I).cut (x k))

end OAI.NumberTheory.BSD.RADCOM.C03.Casting
