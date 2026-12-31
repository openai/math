module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Scanner
public import OAI.NumberTheory.Langlands.TriCat.CuffAPI
import OAI.NumberTheory.Langlands.Price.IsIntegral.IntegralHeart
import OAI.NumberTheory.Langlands.ConcreteBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.TriCat.CuffCut

/-!
## Measuring a sensor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

open _root_.CategoryTheory LatticeModifications Cache TriCat Filter
open scoped Ac

section
variable {Y : TriCat.{0}} {P : Price Y} {X W : Y}

abbrev Band (P : Price Y) := P.Ioc (-1/2) (-1/2+1)

lemma band (h : P.Icc 0 0 X) : Band P X :=
  ⟨h.1 (by norm_num), P.low_mono h.2 (by norm_num)⟩

lemma iso_metered (m : P.IsIntegral) {f : X ⟶ W}
    (hx : Band P X) (hw : Band P W) (z : P.Z X = P.Z W)
    (d : ∀ {V}, Band P V → ∀ a b : W ⟶ V, f ≫ a = f ≫ b → a = b) :
    IsIso f := by
  let := m.iMeasured
  let A : P.heart (-1/2) := ⟨_,hx⟩
  let B : P.heart (-1/2) := ⟨_,hw⟩
  let g : Mor A B := Mor.heart f
  have ep : g.Epic := by
    refine Mor.epic_of_cancel fun {V} a b e => Mor.unheart_inj ?_
    apply d V.2
    simpa only [Mor.unheart_seq,g,Mor.unheart_heart] using congrArg Mor.unheart e
  have l : len _ A = len _ B := by
    rw [m.iMeasured_length, m.iMeasured_length]
    have q : P.Z A.val = P.Z B.val := z
    rw [m.Z_iHeart, m.Z_iHeart] at q
    exact_mod_cast q
  have faithful : (len (P.heart (-1/2))).Faithful := Measured.faithful
  have i : g.IsIso :=
    faithful.isIso_iff.mpr ⟨((len _).rk_epic ep).trans l.symm, (len _).rk_epic ep⟩
  exact inferInstanceAs (IsIso i.iso.unheart.hom)

end

variable {L : Metal} {M : Type}

def Joint (L : Metal) (r : Row M L.C.Obj) : Prop :=
  ∀ {V}, Band L.price V → ∀ a b : r.tgt ⟶ V, (∀ i, r.cash i ≫ a = r.cash i ≫ b) → a = b

/-- At a sensor the proposed resizing arrow is iso. -/
lemma gauge (m : L.Good) {r t : Row M L.C.Obj} (u : r ⟶ t)
    (hr : r.Both (L.price.Icc 0 0)) (ht : t.Both (L.price.Icc 0 0))
    (j : Joint L t) (s : CuffChain (C := L.C.triCat) u.src)
    {W : L.C.Obj} (q : r.tgt ⟶ W) (θ : W ⟶ t.tgt) (e : q ≫ θ = u.tgt)
    (cq : CuffChain (C := L.C.triCat) q) (z : L.price.Z W = L.price.Z t.tgt) :
    IsIso θ := by
  apply iso_metered m.integral (cq.ioc (band hr.2)) (band ht.2) z
  intro V h a b ea
  apply j h
  intro i
  apply s.cancel (band hr.1).1 h.2
  rw [← Category.assoc, ← Category.assoc u.src, ← u.comm, ← e]
  simp only [Category.assoc, ea]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
