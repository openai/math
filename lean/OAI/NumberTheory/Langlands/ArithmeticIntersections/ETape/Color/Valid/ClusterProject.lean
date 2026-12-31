module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.ClusterSplit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Color.Valid.ClusterPaths

/-!
## A scalar crossing respects cells on sector projection
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape

open scoped Ac
open Arith

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : ETape P L}

namespace Color.Valid

variable {F : GField} {v : R.Place} {c : t.Color F} (hc : c.Valid)
  {p q : Nat.Primes} {a b : ℝ} {B C : Box L} {j : ℤ} (w : ℝ)
  [(P.spec p).Good]

include hc

variable (ht : t.Valid) (ne : q ≠ p) (hv : (P.place q).Coprime v)
  (τ : AT ((P.place p).reduce a b) (v.reduce a b))
  (proj : ∀ (X : R.C), (τ.app X).Epic)
  (h : Cross p j B C a b)

include ht ne hv proj h

lemma scalar_project {s r : Set F.G}
    (send : (c.lane C s).Sends (c.lane B r) v a b) :
    (τ.app _).push ((t.cross p B C w a b).push (c.spl (P.spec p) a b C w s)) ≤
      (τ.app _).push (c.spl (P.spec p) a b B w r) := by
  obtain ⟨f,hf⟩ := send
  have k := (hc.cross_incl.comp (ht.crosses_cross h)).natural (hf.comp hc.cross_incl)
    (hc.lane_good ht.toLaws (ht.coprime ne) _ _) (ht.lane_good hv _) h.le h.le τ.app τ.natural w
  rw [hc.spl_range, hc.spl_range, ← Mor.range_seq, ← Mor.range_seq, ← Mor.range_seq]
  erw [k, τ.natural, (proj _).range_seq, (proj _).range_seq]
  exact Mor.range_seq_le ..

lemma scalar_project_unram (act : F.G → F.G)
    (span : ∀ s, c.spl (P.spec p) a b C w s ⊔ c.spl (P.spec p) a b C w sᶜ = ⊤)
    (send : ∀ g, (c.lane C {g}).Sends (c.lane B (act ⁻¹' {g})) v a b) (s : Set F.G) :
    (τ.app _).push ((t.cross p B C w a b).push (c.spl (P.spec p) a b C w s)) ≤
      (τ.app _).push (c.spl (P.spec p) a b B w (act ⁻¹' s)) := by
  induction s, s.toFinite using Set.Finite.induction_on with
  | empty => rw [hc.spl_empty, Mor.push_bot, Mor.push_bot]; exact bot_le
  | @insert g s _ _ ih =>
    rw [Set.insert_eq, hc.spl_union (span _), Mor.push_sup, Mor.push_sup, Set.preimage_union]
    exact sup_le
      ((hc.scalar_project w ht ne hv τ proj h (send g)).trans
        (Mor.push_mono _ (hc.spl_mono Set.subset_union_left)))
      (ih.trans (Mor.push_mono _ (hc.spl_mono Set.subset_union_right)))

end Color.Valid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
