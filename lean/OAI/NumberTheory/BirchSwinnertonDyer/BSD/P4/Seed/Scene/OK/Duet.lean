module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Scene.Solo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VPBatch

/-!
# Combining halves and paying for the lift
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Scene

open _root_.CategoryTheory CategoryTheory Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P2 P3 Filter Sample

variable {R : Realization} {p : Nat.Primes}
variable {I J : Type} {u : I → ℝ} {S : I → Set ℝ} {X : I → Scene R p}

namespace OK
variable (h : OK u S X)
include h

lemma words : Poly u (fun j => (X j).words) := by
  unfold Scene.words RootLifts.bound
  push_cast
  exact ((h.stage.poly.mul (.const ..)).add
    ((((Poly.const ..).mul h.stage.poly).mul (.const ..)).add (.const ..))).add h.stage.poly


lemma rows : ScaledModerate u 0 (fun j => Fintype.card (X j).Row) := by
  have hp : Poly u (fun j => ((2 * (X j).n : ℕ) : ℝ) * Real.log p.val) := by
    push_cast
    exact ((Poly.const ..).mul h.stage.poly).mul (.const ..)
  simp only [Row,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  refine (((hp.exp).scaled _).congr fun j => ?_).add (.const ..)
  rw [Real.exp_nat_mul,Real.exp_log (positive p),M,weight,Nat.cast_pow,Nat.sub_zero]

lemma mark (t : ∀ j, (X j).Row) :
    Moderate u (fun j => (X j).mark (t j)) := by
  unfold Scene.mark
  refine h.start.sub ((ScaledModerate.zero_iff.mp h.span).of_le' fun j => ?_)
  have hm := (X j).M_pos
  have hn := blaze_nonneg p (X j).r
  rw [abs_of_nonneg (div_nonneg (mul_nonneg (by positivity) hn) hm.le),
    div_le_iff₀ hm,mul_comm]
  exact mul_le_mul_of_nonneg_left
    (by exact_mod_cast Nat.lt_succ_iff.mp (t j).isLt) hn


variable [R.World]

lemma pocket (t : ∀ j, (X j).Row) :
    Tight R (.basic u) S (fun j => 𝟙 ((X j).pocket (t j))) :=
  h.stage.toNice.clean _

lemma board : Tight R (.basic u) S (fun j => 𝟙 (X j).board.box) :=
  let hw := (h.pull Sigma.fst).pocket (fun j : Σ i,(X i).Row => j.2)
  ⟨hw.good.diag (b := .basic u) (β := fun i => (X i).Row) h.rows,
    fun j => Raw.sum_over (fun t => hw.over ⟨j,t⟩)⟩


lemma put (t : ∀ j, (X j).Row) :
    Tight R (.basic u) S (fun j => (X j).board.put (t j)) :=
  ⟨Plot.Good.test h.board.src (h.pocket t).src
      (fun r a b => h.board.good.entry_reindex r .rfl a (fun k => ⟨t _,b k⟩)),
    fun j a b => h.board.over j a ⟨t j,b⟩⟩

lemma out (t : ∀ j, (X j).Row) :
    Tight R (.basic u) S (fun j => (X j).board.out (t j)) :=
  ⟨Plot.Good.test (h.pocket t).src h.board.src
      (fun r a b => h.board.good.entry_reindex r .rfl (fun k => ⟨t _,a k⟩) b),
    fun j a b => h.board.over j ⟨t j,a⟩ b⟩


variable (i : Bool) (a : ∀ j, (X j).Seat i)

def Placed (u : I → ℝ) (S : I → Set ℝ) {i : Bool} (a : ∀ j, (X j).Seat i) : Prop :=
  Tight R (.basic (u ∘ Sigma.fst)) (S ∘ Sigma.fst)
    (fun k : Σ j,(X j).Row => (a k.1).mask k.2)

lemma seats (clear : Clear R p) : ∃ a : ∀ j, (X j).Seat i, Placed u S a := by
  let r := fun k : Σ j,(X j).Row => k.1
  obtain ⟨g,hg,e⟩ := (h.pull r).cell clear (fun _ => early p) i _
    ((h.pull r).mark (fun k => k.2))
  refine ⟨fun j => ⟨fun t => g ⟨j,t⟩,fun t => ?_⟩,hg⟩
  exact e ⟨j,t⟩

variable {i a} (ha : Placed u S a)
include ha

omit h in
lemma Placed.pull (r : J → I) : Placed (u ∘ r) (S ∘ r) (X := X ∘ r) (fun j => a (r j)) :=
  Plot.Tidy.pull ha (fun k : Σ j,(X (r j)).Row => ⟨r k.1,k.2⟩)

section
variable {m : I → ℕ} (l : ∀ j, (X j).Label (m j))
    (hm : ∀ j, m j ≤ 2*(X j).n)
include hm

lemma toy {t v : ∀ j, (X j).Row}
    (e : ∀ j, (t j).val + (X j).weight (m j) = (v j).val) :
    Tight R (.basic u) S (fun j => (a j).toy (l j) (t j) (v j)) :=
  (h.stage.toNice.run (h.op i l) (fun j =>
    ((X j).pay i _).allows ((X j).pay_weight (hm j) (e j)))).comp
    (Plot.Tidy.pull ha (fun j => ⟨j,v j⟩))

lemma column (t : ∀ j, (X j).Row) :
    Tight R (.basic u) S (fun j =>
      (X j).board.column ((X j).weight (m j)) ((a j).toy (l j)) (t j)) := by
  let g j := (t j).val + (X j).weight (m j)
  let P j := g j < (X j).M + 1
  apply Plot.Tidy.cases P
  · let r := (Subtype.val : Subtype P → I)
    let v j : (X (r j)).Row := ⟨_,j.prop⟩
    exact (((h.pull r).toy (ha.pull r) (fun j => l _) (fun j => hm _) (v := v)
      (t := fun j => t _) (fun _ => rfl)).comp ((h.pull r).put v)).congr
      (fun j => by
        rw [Holster.Table.column,dite_eq_left (show (t j).val + (X j).weight (m j) < _ from j.prop)]
        rfl)
  · let r := (Subtype.val : {j // ¬P j} → I)
    exact (Plot.Tidy.zero ((h.pocket t).pull r).src (h.board.pull r).src).congr
      (fun j => by
        rw [Holster.Table.column,dite_eq_right (show ¬ (t j).val + (X j).weight (m j) < _ from j.prop)])


lemma lift : Tight R (.basic u) S (fun j => (a j).lift (l j)) := by
  let r : (Σ j,(X j).Row) → I := Sigma.fst
  refine Plot.Tidy.sum h.board.src h.board.src h.rows
    (fun j t => (X j).board.out t ≫ (X j).board.column _ _ t) ?_
  exact ((h.pull r).out (fun j => j.2)).comp
    ((h.pull r).column (ha.pull r) (fun j => l _) (fun j => hm _) (fun j => j.2))

end

lemma alphabet {y : ∀ j, End (X j).board.box} (hy : ∀ j, y j ∈ (a j).alphabet) :
    Tight R (.basic u) S y := by
  apply Plot.Tidy.cases (fun j => y j = -1)
  · exact (h.board.neg.pull Subtype.val).congr (fun j => j.prop.symm)
  let r := (Subtype.val : {j // y j ≠ -1} → I)
  choose m hm l e using fun j => Or.resolve_left (hy (r j)) j.prop
  exact ((h.pull r).lift (ha.pull r) l hm).congr (fun j => (e j).symm)


omit ha
variable (clear : Clear R p) (f : I → PlaceForm p)
include clear

lemma solo (b : Bool) :
    ∃ z, Tight R (.basic u) S z ∧ ∀ j, (X j).Hit (half p b) (f j) (z j) := by
  obtain ⟨a,ha⟩ := h.seats b clear
  choose y c d using fun j => Seat.solo (X j) b (a j) (f j)
  have hy : Tight R (.basic u) S y :=
    Plot.Tidy.word h.board c h.words
      (fun r _ hx => (h.pull r).alphabet (ha.pull r) hx)
  exact ⟨fun j => (X j).strip (y j),(h.put _).comp (hy.comp (h.out _)),d⟩


theorem duet :
    ∃ z, Tight R (.basic u) S z ∧ ∀ j, (X j).Hit ⊤ (f j) (z j) := by
  obtain ⟨_,a,b⟩ := h.solo clear f false
  obtain ⟨_,c,d⟩ := h.solo clear f true
  refine ⟨_,a.add c,fun j => ?_⟩
  filter_upwards [b j,d j] with q h₁ h₂
  rw [Functor.map_add,← (X j).T.flint_split _ _ q _ _ (half p false),
      inf_top_eq,inf_top_eq]
  exact h₁.add h₂

end OK
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Scene
