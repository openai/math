module
public import OAI.NumberTheory.HeckeWeil.T.Strip.Separate

/-!
# Read the three sectors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open scoped Classical

namespace Strip

open Gen Gen.Ctx

variable {K : Type} [Field K] {C : Tariff K} {P : Price Site C}
variable {r L J : ℝ} {s : Finset Plane} {k : ℕ}

variable {N : Type} [Fintype N] [DecidableEq N]

variable {I O B D : Type}

namespace Cargo

local notation "R" => Rows I O B D

variable (t : Cargo K I O B D N)

/-- Indices on active branch. -/
def wet (j : R) (x : t.g.X) : t.X :=
  ((t.row j).2, some (j, x), none)

/-- Auxiliary dark indices. -/
def dry (d : D) (y : N) : t.X :=
  (t.dark d, none, some y)

lemma wet_inj {i j x y} (eq : t.wet i x = t.wet j y) : i = j ∧ x = y := by
  simpa [wet] using congrArg (fun p : t.X => p.2.1) eq

lemma wet_active (j x) : t.loadTag (t.wet j x) = true := rfl

lemma wet_bit (j x) : t.pos (t.wet j x) = j.isLeft := t.row_bit _

lemma wet_fee (j x) (C : Tariff K) (α : ℝ) : t.tax C α (t.wet j x) = t.g.s x := by
  simp [tax, pairScore, wet, offset, stamp, Square.back]

lemma wet_entry (j x) : t.aligned (t.wet j x) = t.g.T (t.row j).1 x := by
  rw [aligned, t.wet_bit, ite_eq_left (by rfl)]
  simp [output, wet]

lemma aligned_cover (p : t.X) (hp : t.aligned p ≠ 0) :
    (∃ j x, t.wet j x = p) ∨ (∃ d y, t.dry d y = p) := by
  rcases p with ⟨i, (_ | ⟨j, x⟩), (_ | y)⟩
  · simp [aligned, output] at hp
  · obtain ⟨d, rfl⟩ := t.dark_bit i (t.agree _ hp)
    exact .inr ⟨_, _, rfl⟩
  · have : i = (t.row j).2 := by
      by_contra h; simp [aligned, output, h] at hp
    subst i
    exact .inl ⟨_, _, rfl⟩
  · simp [aligned, output] at hp

lemma dry_bit (d y) : t.pos (t.dry d y) = false := t.bit_dark d

lemma dry_active (d y) : t.loadTag (t.dry d y) = false := rfl

namespace Loaded
variable {t} (w : t.Loaded s k) (P) (r)
include w

lemma tail_ship [Finite I] [Finite O] [Finite B] [Finite D] (L J α : ℝ) :
    t.ship P r s L J α (t.splitTag false) =
      P.hubPrice r t.tail L + ↑(α - dust C N) := by
  rw [Price.hubPrice, ← P.sc_shift
    ((sc_place ..).add (.const (α - dust C N))) (sc_place ..) _ (fun _ _ => rfl)]
  symm
  refine P.sc_embed (fun p => t.dry p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro x y e
    simp only [dry, t.dark_inj.eq_iff, Prod.ext_iff] at e
    exact Prod.ext e.1 (Option.some.inj e.2.2)
  · intro a x y
    exact and_congr (imp_congr_right fun _ => t.dark_inj.eq_iff.symm)
      ((box_rel w.ih).symm.trans (and_iff_right ((mail ..).refl a none)).symm)
  · intro p _
    change -t.h.weight p.2 + (α - dust C N) =
      0 + (α + (-t.h.weight p.2 - dust C N))
    ring
  · intro p
    simp [splitTag, sectionBit, aligned, neg, dry, pos, loadTag, active]
    rfl
  · intro p hp
    replace hp : t.loadTag p = false ∧ t.pos p = false ∧ t.aligned p ≠ 0 := by
      simpa [splitTag, sectionBit, Set.indicator] using hp
    rcases t.aligned_cover p hp.2.2 with ⟨j, x, rfl⟩ | ⟨d, y, rfl⟩
    · simp [t.wet_active] at hp
    · exact ⟨(d, y), rfl⟩

lemma wet_rel (a : Site) (i j : R) (x y : t.g.X) :
    (t.fleet r s L J).rel a (t.wet i x) (t.wet j y) ↔
      (a = hub L → (t.row i).2 = (t.row j).2) ∧
      (a = hub (-J) → i = j) ∧ (t.g.view.map (cloud r)).rel a x y :=
  and_congr Iff.rfl ((and_iff_left ((t.h.pouch r s).refl a none)).trans (mail_rel w.ig))

omit w in
lemma link (U : Type) [Finite U] [Nonempty U] (hL : 0 < L) (hJ : 0 < J) :
    P.score (ghzView {hub L, hub (-J)} U) (fun _ => 0) (fun _ => 1) =
      ↑((L + J + C.c) * Real.log (μ U)) := by
  let := Fintype.ofFinite U
  rw [P.ghz_score (Finset.insert_nonempty ..), width_pair, span hL hJ]
  simp [OAI.NumberTheory.ExtendedRiemannHypothesis.soft_const, μ, Nat.card_eq_fintype_card]

variable [Finite I] [Finite O] [Finite B] [Finite D]

lemma blue_ship [Nonempty B] (hL : 0 < L) (hJ : 0 < J) (α : ℝ) :
    t.ship P r s L J α (t.sectionBit true) =
      P.flip.hubPrice r t.g J + ↑((L + J + C.c) * Real.log (μ B)) := by
  rw [← P.reversed, Price.hubPrice, ← link P B hL hJ,
    ← P.sc_prod (sc_place ..) (.const _)]
  symm
  refine P.sc_embed (fun p => t.wet (.inl (p.1.1, p.2)) p.1.2) ?_ ?_
    (fun _ _ => (add_zero _).trans (t.wet_fee ..).symm) ?_ ?_
  · rintro ⟨⟨i, x⟩, b⟩ ⟨⟨j, y⟩, d⟩ e
    have h := t.wet_inj e
    simp only [Sum.inl.injEq, Prod.mk.injEq] at h; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; rfl
  · intro a p q
    rw [w.wet_rel]
    simp [place, row, t.blue_inj.eq_iff]
    tauto
  · intro p
    simp [sectionBit, t.wet_bit, t.wet_entry]
    rfl
  · intro p hp
    replace hp : t.pos p = true ∧ t.aligned p ≠ 0 := by
      simpa [sectionBit, Set.indicator] using hp
    rcases t.aligned_cover p hp.2 with ⟨(⟨i, b⟩ | _), x, rfl⟩ | ⟨d, y, rfl⟩
    · exact ⟨((i, x), b), rfl⟩
    · simp [t.wet_bit] at hp
    · simp [t.dry_bit] at hp

set_option backward.isDefEq.respectTransparency false in
lemma dark_ship [Nonempty D] (hL : 0 < L) (hJ : 0 < J) (α : ℝ) :
    t.ship P r s L J α (t.splitTag true) =
      P.flip.hubPrice r t.short J + ↑((L + J + C.c) * Real.log (μ D)) := by
  rw [← P.reversed, Price.hubPrice, ← link P D hL hJ,
    ← P.sc_prod (sc_place ..) (.const _)]
  symm
  refine P.sc_embed (fun p => t.wet (.inr (p.1.1, p.2)) p.1.2) ?_ ?_
    (fun _ _ => (add_zero _).trans (t.wet_fee ..).symm) ?_ ?_
  · rintro ⟨⟨i, x⟩, b⟩ ⟨⟨j, y⟩, d⟩ e
    have h := t.wet_inj e
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; rfl
  · intro a p q
    rw [w.wet_rel]
    simp [place, row, t.dark_inj.eq_iff]
    tauto
  · intro p
    simp [splitTag, sectionBit, t.wet_active, t.wet_bit, t.wet_entry]
    rfl
  · intro p hp
    replace hp : t.loadTag p = true ∧ t.pos p = false ∧ t.aligned p ≠ 0 := by
      simpa [splitTag, sectionBit, Set.indicator] using hp
    rcases t.aligned_cover p hp.2.2 with ⟨(_ | ⟨i, b⟩), x, rfl⟩ | ⟨d, y, rfl⟩
    · simp [t.wet_bit] at hp
    · exact ⟨((i, x), b), rfl⟩
    · simp [t.dry_active] at hp

end Loaded
end Cargo
end Strip

end OAI.NumberTheory.HeckeWeil.T
