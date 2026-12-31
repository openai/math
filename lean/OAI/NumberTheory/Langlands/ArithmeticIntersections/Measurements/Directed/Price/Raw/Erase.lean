module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Sector
import OAI.NumberTheory.Langlands.BatchSum

/-!
# Erasure with scores

Pull back the priced sector along a powered erasure. On the source, the
live coefficients sent into the sector are cut out by a local box.
-/

public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac IsoA
open Tensor (Format)

variable {C : Ac.{0}} [Tensor C]

open Envelope

variable {H : Type} [Zero H] {p : Price C H} {good : C → Prop}
  {A B X Y : Ports C} {x : Job H A B} {y : Job H X Y}


namespace Price.Raw

variable (hp : p.Raw good)
include hp

omit hp in
private lemma pull_box {S L K : Type} {F : Format S L} {G : Format S K} {live r}
    (h : Erasure F G live r) {Q} (hQ : G.IsBox Q) :
    ∃ P, F.IsBox P ∧ ∀ i, live i → (i ∈ P ↔ ∃ k ∈ Q, r i = some k) := by
  refine ⟨{i | ∀ z, ∃ j, live j ∧ F.eqAt z i j ∧ ∃ k ∈ Q, r j = some k}, ?_, ?_⟩
  · intro i hi z
    obtain ⟨j, hj, e⟩ := hi z
    obtain ⟨k, hk, e', hh⟩ := hj z
    exact ⟨_, hk, Format.eqAt_trans e e', hh⟩
  · intro i hi
    refine ⟨fun hP => ?_, fun hk z => ⟨i, hi, F.eqAt_refl .., hk⟩⟩
    cases e : r i with
    | none =>
      obtain ⟨z, hz⟩ := h.drop _ hi e
      obtain ⟨j, hj, he, k, _, hh⟩ := hP z
      rw [hz _ hj he] at hh
      contradiction
    | some k =>
      refine ⟨k, hQ _ ?_, rfl⟩
      intro z
      obtain ⟨j, hj, he, l, hl, hh⟩ := hP z
      exact ⟨l, hl, h.localize _ _ hi hj _ _ e hh z he⟩

private lemma pull_reaches {y : Job H A B}
    (hx : x.Ok good) {r} (h : Erasure x.F y.F (fun i => x.f i ≠ 0) r)
    (he : y.f = eraseSum r x.f) {Q} (hQ : y.F.IsBox Q)
    (t : ℝ) (ht : ∀ i, x.f i ≠ 0 → ∀ k ∈ Q, r i = some k → t ≤ x.s i) :
    x.Reaches p.stripped ((y.mask Q).val p.stripped + ↑t) := by
  obtain ⟨P, hP, hp'⟩ := pull_box h hQ
  refine ⟨P, t, hP, ?_, add_le_add ?_ le_rfl⟩
  · intro i hi hn
    obtain ⟨k, hk, e⟩ := (hp' i hn).mp hi
    exact ht _ hn _ hk e
  have eq : Q.indicator y.f = eraseSum r (P.indicator x.f) := by
    funext k
    by_cases hk : k ∈ Q
    · rw [Set.indicator_of_mem hk, he]
      exact finsum_congr fun i => by
        by_cases e : r i = some k
        · by_cases hi : x.f i = 0
          · simp [hi, Set.indicator]
          · simp [(hp' i hi).mpr ⟨_, hk, e⟩]
        · simp [e]
    · rw [Set.indicator_of_notMem hk]
      refine (eraseSum_zero fun i e => ?_).symm
      by_cases hi : x.f i = 0
      · simp [Set.indicator, hi]
      · refine Set.indicator_of_notMem (fun hm => ?_) _
        obtain ⟨l, hl, e'⟩ := (hp' i hi).mp hm
        exact hk ((Option.some.inj (e'.symm.trans e)) ▸ hl)
  have live i : P.indicator x.f i ≠ 0 → x.f i ≠ 0 :=
    fun hz hi => hz (by simp [Set.indicator, hi])
  simp only [Job.val, Job.mask, eq]
  refine hp.erase (Job.mask_ok hx P).forget _ ⟨?_, ?_⟩
  · intro i hi e
    obtain ⟨z, hz⟩ := h.drop _ (live _ hi) e
    exact ⟨z, fun _ hj => hz _ (live _ hj)⟩
  · exact fun _ _ hi hj => h.localize _ _ (live _ hi) (live _ hj)

lemma score_erase {y : Job H A B}
    (hx : x.Ok good) {r} (h : Erasure x.F y.F (fun i => x.f i ≠ 0) r)
    (he : y.f = eraseSum r x.f) (hs : y.F.LocalSum y.s)
    (c : ℝ) (hc : ∀ i, x.f i ≠ 0 → ∀ k, r i = some k → y.s k ≤ x.s i + c) :
    y.val p.score ≤ x.val p.score + ↑c := by
  have hy : y.Ok good :=
    ⟨hx.source, hx.target, hs, he.symm ▸ Runs.eraseSum hx.runs _⟩
  refine (hp.sector hy _).mpr ?_
  intro s _ j
  have eq : (y.pow s).f = eraseSum (piErase fun _ => r) (x.pow s).f := by
    change powEntries _ _ _ y.f = _
    rw [he]; exact powEntries_eraseSum ..
  let z := Nat.card s.pos • c
  let t := (y.pow s).s j - z
  rw [smul_add, ← WithBot.coe_nsmul, show (y.pow s).s j = t + z by simp [t],
    WithBot.coe_add, ← add_assoc]
  refine add_le_add (hp.lower hx (hp.pull_reaches (hp.base.pow_ok hx s) (h.pow s)
    eq (y.F.sector_isBox _) t ?_)) le_rfl
  intro i hi k hk e
  unfold t
  rw [sub_le_iff_le_add, ← Job.floor_sector _ _ hs k hk]
  simpa [Job.pow, Job.pack, z, Nat.card_eq_fintype_card, finsum_eq_sum_of_fintype,
    Finset.sum_add_distrib] using Finset.sum_le_sum (s := Finset.univ)
      (fun l _ => hc _ (ne_zero_of_powEntries_ne_zero hi l) _
        ((piErase_eq_some ..).mp e l))

lemma score_shift (hx : x.Ok good) (c : ℝ) :
    p.score.val A B x.F (fun i => x.s i + c) x.f = x.val p.score + ↑c := by
  let y := { x with s := fun i => x.s i + c }
  have hy : y.Ok good := ⟨hx.source, hx.target, hx.scores.add (.const _), hx.runs⟩
  have h : Erasure x.F x.F (fun i => x.f i ≠ 0) some := .total (fun _ _ _ _ _ => id)
  have e : x.f = eraseSum some x.f :=
    funext fun i => (eraseSum_eq_single i rfl fun _ h hn => (hn (Option.some.inj h)).elim).symm
  refine le_antisymm (hp.score_erase (y := y) hx h e hy.scores c ?_) ?_
  · simp [y]
  · have hz : x.val p.score ≤ y.val p.score + ↑(-c) :=
      hp.score_erase hy h e hx.scores _ (by simp [y])
    simpa only [add_assoc, ← WithBot.coe_add, neg_add_cancel, WithBot.coe_zero, add_zero]
      using add_le_add_left hz (c : WithBot ℝ)

end Price.Raw

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
