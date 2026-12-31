module

public import OAI.Geometry.PlaneColoring.Parity.Centers
public import OAI.Geometry.PlaneColoring.Parity.Shots
import OAI.Geometry.PlaneColoring.Parity.Records
import Mathlib.Order.PiLex
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Normalizing the anchor

Applies to both subcases of Case U. Rotate so the left sample has even
parity and two specified F positions. Then sort colors by presence bits
through the two samples (excluding F from the sort).
-/

namespace OAI.Geometry.PlaneColoring.Parity

open Words

-- Given keys, sort the first five colors by key.
private lemma sort_five {α : Type*} [LinearOrder α] (f : Color → α) :
    ∃ σ : Equiv.Perm Color, σ 5 = 5 ∧
      ∀ a b, a < b → b < 5 → f (σ.symm a) ≤ f (σ.symm b) := by
  let g : Color → WithTop α := fun c => if c = 5 then ⊤ else (f c : WithTop α)
  let τ : Equiv.Perm Color := Tuple.sort g
  have mono : Monotone (fun a => g (τ a)) := Tuple.monotone_sort g
  have top : τ 5 = 5 := by
    by_contra h
    have bound : τ.symm 5 ≤ 5 := Fin.le_last _
    have e := mono bound
    dsimp only at e
    rw [τ.apply_symm_apply] at e
    simp only [g, ↓reduceIte, h] at e
    exact (WithTop.coe_lt_top _).not_ge e
  refine ⟨τ.symm, τ.injective ((τ.apply_symm_apply 5).trans top.symm), ?_⟩
  intro a b hab hb
  have ne {c} (hc : c < 5) : τ c ≠ 5 := fun h => hc.ne (τ.injective (h.trans top.symm))
  simpa [g, ne hb, ne (hab.trans hb)] using mono hab.le

private lemma earlier {α : Type*} [LinearOrder α] {f g : α → Bool}
    (h : toLex f ≤ toLex g) {i : α} (hi : g i < f i) : ∃ j < i, f j < g j := by
  rcases lt_or_eq_of_le h with lt|eq
  · obtain ⟨j,hj,e⟩ := lt
    rcases lt_trichotomy j i with lt|rfl|gt
    · exact ⟨j,lt,e⟩
    · exact (hi.not_gt e).elim
    · exact (hi.ne' (hj i gt)).elim
  · exact (hi.ne' (congrFun (toLex.injective eq) i)).elim

private lemma member {σ : Equiv.Perm Color} {c : Color} {p : Shot} {t k} :
    c ∈ (p.relabel σ).w t k ↔ σ.symm c ∈ p.w t k := by
  obtain ⟨c,rfl⟩ := σ.surjective c
  simp [Shot.relabel]

private abbrev Index := Lex (Bool × Fin 6)

private lemma exists_ordered (p : Shot)
    (h₂ : 5 ∈ p.w false 2) (h₄ : 5 ∈ p.w false 4) :
    ∃ σ : Equiv.Perm Color, σ 5 = 5 ∧ Ordered (p.relabel σ) := by
  let col (c : Color) (i : Index) : Bool :=
    decide (c ∉ p.w (ofLex i).1 (ofLex i).2)
  have bit {a b : Color} {i : Index} : col a i < col b i ↔
      a ∈ p.w (ofLex i).1 (ofLex i).2 ∧ b ∉ p.w (ofLex i).1 (ofLex i).2 := by
    simp [col,Bool.lt_iff]
  obtain ⟨σ,hσ,sort⟩ := sort_five (fun c => toLex (col c))
  refine ⟨σ,hσ,⟨?_,?_⟩⟩
  · dsimp only [Shot.relabel]
    exact ⟨(five_mem_rename hσ).mpr h₂,(five_mem_rename hσ).mpr h₄⟩
  · intro a b t k hab hb h₁ h₂'
    obtain ⟨j,hj,e⟩ := earlier (sort a b hab hb) (i := toLex (t,k))
      (bit.mpr ⟨member.mp h₁,(mt member.mpr h₂')⟩)
    exact ⟨(ofLex j).1,(ofLex j).2, Prod.Lex.lt_iff.mp hj,
      member.mpr (bit.mp e).1, mt member.mp (bit.mp e).2⟩

/-- Either kind of (not necessarily normalized) anchor is impossible. -/
public lemma Tests.no_anchor (T : Tests)
    {H : Cover} [H.Good] {x : ℂ} {b : Bool} {p : Shot}
    (hx : Five H x) (hs : AllStriped H x)
    (hp : Valid H x p) (ha : Anchor H x p b)
    (h : Firm H x p true (!b) ∨ ∃ q, Valid H x q ∧ Mate H x p q b) : False := by
  obtain ⟨k,hk,h₂,h₄⟩ := (ha.left.sample hp).choose_shift
  obtain ⟨σ,hσ,ord⟩ := exists_ordered (p.rot k) h₂ h₄
  have ha' := (ha.rot k).relabel hσ
  have e : (b ^^ parity k) = false := by simp [hk]
  rw [e] at ha'
  have hx' := hx.relabel σ hσ
  have hs' := hs.relabel hσ
  have hp' := (hp.rot k).relabel σ
  rcases h with hi | ⟨q,hq,hm⟩
  · apply T.isolated hx' hs' hp' ha' ord
    simpa [hk] using (hi.rot k).relabel hσ
  · apply T.perfect hx' hs' hp' ha' ord ((hq.rot k).relabel σ)
    simpa [e] using (hm.rot k).relabel hσ

end OAI.Geometry.PlaneColoring.Parity
