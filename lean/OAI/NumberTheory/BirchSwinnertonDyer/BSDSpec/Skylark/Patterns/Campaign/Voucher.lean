module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Skylark.Patterns.Campaign.Campaign
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Skylark.Patterns.Action
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Round
import Mathlib.Data.Fintype.BigOperators


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Skylark.Patterns.Campaign
open scoped Classical
open BSD.P2 Protocol

variable {S : Type} [SemilatticeInf S] {v : S → ℝ}

open Pricing Pattern

variable {B : Bank S} {H : Setoid B.Ω} {c : ℝ}

private lemma flatten (h : Story v B H [] c) :
    ∃ (O : Type) (_ : Fintype O) (_ : LinearOrder O)
      (z : O → Zone S) (y : O → Setoid B.Ω),
      (∀ x w, H x w → (∀ o, y o x w) → x = w) ∧
      (∀ o, Predict B (H ⊓ preRead y o) (z o) (y o)) ∧
      (∑ o, v (z o).base * B.dist.fee (H ⊓ preRead y o) (y o)) = c := by
  generalize e : ([] : List (Read S)) = us at h
  induction h with
  | done =>
    exact ⟨Fin 0, inferInstance, inferInstance, Fin.elim0, Fin.elim0,
      fun _ _ h _ => h, fun o => o.elim0, by simp⟩
  | buy => cases e
  | @out H A u _ _ p _ ih =>
    obtain ⟨O,_,_,z,y,inj,pred,charge⟩ := ih e
    let z' : WithBot O → Zone S := WithBot.recBotCoe A z
    let y' : WithBot O → Setoid B.Ω := WithBot.recBotCoe u y
    let : Fintype (WithBot O) := inferInstanceAs (Fintype (Option O))

    have hb : H ⊓ preRead y' ⊥ = H := by
      simp [preRead]
    have hu (o : O) : H ⊓ preRead y' ↑o = H ⊓ u ⊓ preRead y o := by
      rw [inf_assoc]
      congr 1
      refine Setoid.ext fun _ _ => ?_
      rw [Setoid.inf_iff_and,preRead_iff,preRead_iff]
      constructor
      · exact fun h => ⟨h ⊥ (by simp), fun i l => h ↑i (WithBot.coe_lt_coe.mpr l)⟩
      · intro h i
        induction i with
        | bot => exact fun _ => h.1
        | coe i => exact fun l => h.2 i (WithBot.coe_lt_coe.mp l)
    refine ⟨WithBot O, inferInstance, inferInstance, z', y',
      fun x w h a => inj x w ⟨h,a ⊥⟩ (fun i => a i), ?_, ?_⟩
    · intro o
      induction o with
      | bot => rw [hb]; exact p
      | coe o => rw [hu]; exact pred o
    · have sum (f : WithBot O → ℝ) : ∑ i, f i = f ⊥ + ∑ i : O, f i :=
        Fintype.sum_option f
      rw [sum,hb,← charge]
      simp_rw [hu]
      rfl

/-- No purchases: a special case of the entropy inequality.
Restrict readers to the union of the generators of the zones used. -/
lemma ordinary (r : Rule v) (h : Story v B ⊤ [] c) : B.credit v ≤ c := by
  obtain ⟨O,_,_,z,y,inj,pred,rfl⟩ := flatten h
  simp only [top_inf_eq] at pred ⊢
  let a (i : B.I) := (B.pocket i).zone
  let D := Finset.univ.biUnion (fun i => (a i).gens) ∪ Finset.univ.biUnion (fun o => (z o).gens)
  let take (A : Zone S) := D.filter fun s : S => A.has s
  obtain ⟨w,hw,e⟩ := r.rates D
  have eq (A : Zone S) (hA : A.gens ⊆ D) : v A.base = w (take A) := by
    have ha : A.gens ⊆ take A := fun s hs => Finset.mem_filter.mpr ⟨hA hs,s,hs,le_rfl⟩
    rw [e _ (Finset.filter_subset ..) (A.live.mono ha)]
    congr 1
    refine le_antisymm (Finset.le_inf' _ _ ?_) (Finset.le_inf' _ _ fun _ h => Finset.inf'_le _ (ha h))
    intro s hs
    obtain ⟨-,t,ht,h⟩ := Finset.mem_filter.mp hs
    exact (Finset.inf'_le id ht).trans (WithBot.coe_le_coe.mp h)
  have input (i : B.I) : v (B.pocket i).zone.base = w (take (a i)) :=
    eq _ fun _ h => Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩)
  have output (o : O) : v (z o).base = w (take (z o)) :=
    eq _ fun _ h => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨o,Finset.mem_univ _,h⟩)
  simp_rw [Bank.credit,input,output]
  let play : Round (fun i => take (a i)) (fun o => take (z o)) (fun i => (B.pocket i).X) :=
    { P := fun i => (B.pocket i).p
      y := y
      inj := fun all => inj _ _ trivial all
      predict := by
        intro o s hs x z see pre
        obtain ⟨hd,hs⟩ := Finset.mem_filter.mp hs
        exact pred o s hs (preRead_iff.mpr pre) (fun i hi => see i (Finset.mem_filter.mpr ⟨hd,hi⟩)) }
  exact (rounds w).mp hw _ _ _ _ _ play

variable {ps : Read S → ℝ} {U : Read S} {us : List (Read S)}

def Quote (v : S → ℝ) (U : Read S) (x : ℝ) : Prop :=
  ∃ A : Zone S, (∀ s : S, A.has s → U.Full s) ∧
    x = v A.base * Real.log (Nat.card U.Letter)

/-- Convert some or all readings to quoted ordinary outputs. -/
private lemma convert_read (r : Rule v) (h : Story v B H us c) (keep : Read S → Bool)
    (new : Read S → ℝ) (same : ∀ U, keep U → ps U = new U)
    (change : ∀ U, ¬ keep U → Quote v U (new U)) :
    ∃ d, Story v B H (us.filter keep) d ∧
      d + total ps (us.filter keep) ≤ c + total new us := by
  induction h with
  | done => exact ⟨_,.done, by simp⟩
  | out p _ ih =>
    obtain ⟨_,h,l⟩ := ih
    exact ⟨_,.out p h, by rw [add_assoc,add_assoc]; exact add_le_add le_rfl l⟩
  | @buy H U f us c p _ ih =>
    obtain ⟨d,h,l⟩ := ih
    rw [List.filter_cons,total_cons]
    split
    · rename_i yes
      exact ⟨_,.buy p h,
        by rw [total_cons,same U yes,add_left_comm d,add_left_comm c]; exact add_le_add le_rfl l⟩
    rename_i no
    obtain ⟨A,full,e⟩ := change U no
    have q : Predict B H A (Setoid.ker f) :=
      fun s hs _ _ hist see => full s hs (p s hist see)
    let := Fintype.ofFinite U.Letter
    refine ⟨_,.out q h, ?_⟩
    rw [add_assoc, add_left_comm c,e,Nat.card_eq_fintype_card]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (B.dist.fee_le_log f inf_le_right) (r.nonneg _)) l

lemma initial [Nonempty S] [IsDirectedOrder S] (r : Rule v) :
    ∃ ps, (market v).Feasible ps := by
  have quotes (U : Read S) : ∃ x, Quote v U x := by
    obtain ⟨t,ht⟩ := U.exists_full
    obtain ⟨s,hs⟩ : ∃ s : S, t ≤ ↑s := by
      clear ht
      induction t with
      | bot => exact ⟨Classical.ofNonempty,bot_le⟩
      | coe _ => exact ⟨_,le_rfl⟩
    refine ⟨_, ⟨{s},Finset.singleton_nonempty _⟩, ?_, rfl⟩
    rintro i ⟨j,hj,l⟩
    obtain rfl : j = s := Finset.mem_singleton.mp hj
    exact ht.mono (hs.trans l)
  choose ps hp using quotes
  refine ⟨ps, ?_⟩
  rintro _ _ ⟨B,c,h,rfl⟩
  obtain ⟨d,h',l⟩ := convert_read r h (fun _ => false) ps (ps := ps)
    (fun _ _ => rfl) (fun U _ => hp U)
  simp at h' l
  exact (sub_le_iff_le_add'.mpr ((ordinary r h').trans l))

lemma min_le (r : Rule v) (hp : Minimal (market v).Feasible ps)
    {x} (q : Quote v U x) : ps U ≤ x := by
  by_contra! hx
  let new := Function.update ps U x
  have le : new ≤ ps := by
    intro V
    by_cases e : V = U
    · simpa [new,e] using hx.le
    · simp [new,e]
  suffices hf : (market v).Feasible new by
    exact hx.not_ge (by simpa [new] using hp.2 hf le U)
  rintro _ us ⟨B,c,h,rfl⟩
  obtain ⟨d,h',l⟩ := convert_read r h (fun V => decide (V ≠ U)) new (ps := ps)
    (by simp +contextual [new])
    (by simpa [new] using q)
  exact sub_le_iff_le_add'.mpr
    ((sub_le_iff_le_add'.mp (hp.1 ⟨_,_,h',rfl⟩)).trans l)

/-- Price of a probe giving the letter precisely to readers in the zone. -/
lemma price (r : Rule v) (hp : Minimal (market v).Feasible ps) (A : Zone S)
    (ha : ∀ s x z, U.agree s x z ↔ (A.has s → x = z)) :
    ps U = v A.base * Real.log (Nat.card U.Letter) := by
  apply le_antisymm (min_le r hp ⟨A,fun s hs _ _ h => (ha ..).mp h hs,rfl⟩)
  let := Fintype.ofFinite U.Letter
  let B : Bank S := ⟨Unit,fun _ => ⟨A,U.Letter,Dist.uniform _⟩⟩
  let f (x : B.Ω) : U.Letter := x ()
  have story : Story v B ⊤ [U] 0 := by
    have p : Know B ⊤ U f := fun s _ _ _ see => (ha ..).mpr (fun h => see () h)
    have e : Setoid.ker f = ⊥ :=
      Setoid.ker_eq_bot_iff.mpr fun _ _ h => funext (show ∀ _ : Unit, _ from fun _ => h)
    refine .buy p ?_
    rw [top_inf_eq,e]
    exact .done
  have charge : B.credit v = v A.base * Real.log (Nat.card U.Letter) := by
    simp [Bank.credit,B,Dist.uniform_cost,Nat.card_eq_fintype_card]
  simpa [charge] using hp.1 ⟨_,_,story,rfl⟩

/-- Existence of a pattern law by reader pricing and the reader-stage site. -/
theorem Rule.exists_law [Nonempty S] [IsDirectedOrder S] (r : Rule v) :
    ∃ d, Law (withQuiet v) d := by
  obtain ⟨_,hi⟩ := initial r
  obtain ⟨D,-,h⟩ := Market.exists_realDim hi
  have pair (s t : WithBot S) :
      D.δ (twice s t) = withQuiet v (s ⊓ t) * Real.log 2 := by
    induction s with
    | bot =>
      rw [D.quiet (fun _ _ a => full_twice_left _ _ a), bot_inf_eq]
      exact (zero_mul _).symm
    | coe s =>
      induction t with
      | bot =>
        rw [D.quiet (fun _ _ a => full_twice_right _ _ a), inf_bot_eq]
        exact (zero_mul _).symm
      | coe t =>
        let A : Zone S := ⟨{s,t},by simp⟩
        have b : A.base = s ⊓ t := by simp [Zone.base,A]
        have a u : A.has u ↔ ↑s ≤ u ∨ ↑t ≤ u := by simp [A,Zone.has]
        rw [price r h A (fun u x z => by rw [a,agree_twice]), b, ← WithBot.coe_inf]
        change v _ * Real.log (Nat.card Bool) = v _ * Real.log 2
        simp
  exact ⟨_,(Site.calibrated D pair).law⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Skylark.Patterns.Campaign
