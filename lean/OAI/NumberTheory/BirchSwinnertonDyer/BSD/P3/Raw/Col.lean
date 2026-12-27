module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.PinTurn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Engrave
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Glaze
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pulse
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bleach
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Covers.TurnAccessor

/-!
# Pinned columns

A phasewise column in the local insertion frame, at finite precision,
gives a column of the longitudinal band (at depth zero). Additive and
unaffected by null changes. The source of the column is the wire at
the same precision.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Opposite _root_.MeasureTheory MeasureTheory
open scoped _root_.Matrix
namespace BSD.P3.Raw

open P4 Common P2 Surf Hodge

variable {C : Context}

/-- A constant phase column. -/
abbrev sprig (p : Nat.Primes) (n : ℕ) {ι : Type*} (x : ι → AInf p) :
    ι → Spume p n :=
  fun i => SimpleFunc.const _ (WInt.map p n (x i))

namespace Cabin.Covers

variable {r : Cabin C} {D : Sheet C} {a b : Spokes}

noncomputable def col (h : r.Covers D a) (A : Primary) (c : ℝ) (p : Nat.Primes) (n : ℕ) :
    (A.obj.ι → Spume p n) →+ (D.paper p n ⟶ (D.hull a A c p n).J 0) := by
  exact h.pipeJet p n A c

variable (h : r.Covers D a) (A : Primary) (c : ℝ) (p : Nat.Primes) (n : ℕ)

abbrev colL (x : A.obj.ι → Spume p n) :=
  h.col A c p n x ≫ (D.hull a A c p n).jetι 0

lemma col_ae {x y : A.obj.ι → Spume p n}
    (e : ∀ᵐ θ : Phase p, ∀ i, x i θ = y i θ) :
    h.col A c p n x = h.col A c p n y := by
  exact h.pipeJet_ae p n A c e

@[reassoc] lemma col_res (g : r.Covers D b) (i : a ≤ b) (j : a.root = b.root) (x) :
    h.colL A c p n x ≫
      ((D.deckRes D a b A c c p n).localMap (.finite p)).mapL =
        g.colL A c p n x := by
  exact h.pipeL_patch p n A c g i j x

@[reassoc] lemma col_melt (x) {m} (u : op n ⟶ op m) :
    h.colL A c p n x ≫ ((D.deckMelt a A c p u).localMap (.finite p)).mapL =
      D.W.map ((powerTower p).map u) ≫
        h.colL A c p m
          (SimpleFunc.mapRingHom (WInt.reduce (leOfHom u.unop)) ∘ x) := by
  exact h.pipeL_drip p A c u x

@[reassoc] lemma col_rise {d : ℝ} (i : c ≤ d) (x) :
    h.colL A c p n x ≫
      ((D.deckRes D a a A c d p n).localMap (.finite p)).mapL =
        h.colL A d p n
          ((((A.obj.matRep p).res (ratPlace p).loc).phaseTau c d).map
            (Mist.red p n) *ᵥ x) := by
  exact h.pipeL_raise p n A c i x

private lemma colL_turn (x) (k) :
    h.colL A c p n x ≫ (h.turn A c p n k).mapL =
      h.colL A c p n ((Mist.red p n (Mist.z p ^ k)) • x) := by
  rw [turn_eq_capstan]; exact h.pipeL_capstan p n A c x k

@[reassoc] lemma col_turn (x) (k) :
    h.col A c p n x ≫ h.turnJ A c p n k 0 =
      h.col A c p n ((SimpleFunc.const (Phase p) (WInt.map p n (AInf.z p ^ k))) • x) := by
  have e : Mist.red p n (Mist.z p ^ k) =
      SimpleFunc.const (Phase p) (WInt.map p n (AInf.z p ^ k)) :=
    SimpleFunc.ext (by simp [Mist.red_apply])
  rw [← e,← cancel_mono ((D.hull a A c p n).jetι 0),
    turnJ,Category.assoc,← Wide.Band.Hom.jetι_mapL, ← Category.assoc]
  exact h.colL_turn A c p n x k

/-- An unframed column in global raw coordinates (global basis, depending
only on the root place) gives the same column as engraving. -/
lemma col_global (z : GQ → A.obj.ι → ℤ_[p])
    (hz : Continuous z)
    (loc : ∀ g (δ : GalAbs ℚ_[p]), z (g * (ratPlace p).loc δ) = z g)
    (s : A.obj.ι → Spume p n)
    (hs : ∀ θ : Phase p, ∀ i, s i θ = algebraMap _ _ (z θ.rep.g i)) :
    D.engrave ⟨a, h.valid.ok (.finite p)⟩ A c p n
      (fun t => ModPow.mk p n (z (t a.root))) =
        h.colL A c p n ((A.obj.matRep p).globalShoot n c *ᵥ s) := by
  exact pipeL_global p n ⟨a,h.valid.ok _⟩ h A c z hz loc s hs

end Cabin.Covers
end BSD.P3.Raw

end OAI.NumberTheory.BirchSwinnertonDyer
