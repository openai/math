module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Price.Raw.Rate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Split
import OAI.NumberTheory.Langlands.Tensor.Count

/-!
# Sector characterization of the envelope

Refine any box witness at large powers into polynomially many histogram
sectors, which are themselves box witnesses with no variation in score.
The crude binary price bound means one can stand in for the original
witness, losing arbitrarily little rate.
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


namespace Envelope

namespace Job

variable (x)

omit [Zero H] in
lemma floor_sector {r : Shape} (j : r.pos → x.L) (hs : x.F.LocalSum x.s) :
    ∀ k ∈ x.F.sector j, (x.pow r).s k = (x.pow r).s j :=
  fun _ h => hs.sum_eq h

end Job

lemma clip (hp : p.Raw good) (hx : x.Ok good)
    {P Q : Set x.L} (hP : x.F.IsBox P)
    {t u : ℝ} (h : ∀ i ∈ P ∩ Q, x.f i ≠ 0 → t ≤ u) :
    (x.mask (P ∩ Q)).val p.stripped + ↑t ≤ (x.mask Q).val p.stripped + ↑u := by
  by_cases ht : t ≤ u
  · exact add_le_add
      (by simpa [Job.val, Job.mask, Set.indicator_indicator] using
        hp.base.indicator (Job.mask_ok hx Q) hP)
      (WithBot.coe_le_coe.mpr ht)
  · have hz : (P ∩ Q).indicator x.f = 0 := by
      funext i
      by_cases hi : i ∈ P ∩ Q
      · exact (Set.indicator_of_mem hi _).trans (not_not.mp fun h' => ht (h i hi h'))
      · exact Set.indicator_of_notMem hi _
    simp [Job.mask, Job.val, hz, hp.zero hx.source hx.target]

end Envelope

namespace Price.Raw

variable (hp : p.Raw good)
include hp

lemma sector_any (hx : x.Ok good)
    {S : Type} (F : Format S x.L) (hs : F.LocalSum x.s)
    (read : ∀ z, ∃ w, ∀ i j, x.F.eqAt w i j → F.eqAt z i j)
    (c : WithBot ℝ) :
    x.val p.score ≤ c ↔ ∀ (r : Shape) [Nonempty r.pos] (j : r.pos → x.L),
      ((x.pow r).mask (F.sector j)).val p.stripped + ↑((x.pow r).s j) ≤
        Nat.card r.pos • c := by
  constructor
  · intro h r _ j
    refine (hp.score_le_iff hx).mp h (r := r)
      ⟨F.sector j, _, ?_, fun _ hm _ => (hs.sum_eq hm).ge, le_rfl⟩
    intro k hk
    apply F.sector_isBox j
    intro z
    obtain ⟨w, hw⟩ := read z
    obtain ⟨l, hl, e⟩ := hk w
    exact ⟨l, hl, fun i => hw _ _ (e i)⟩
  · intro hsct
    obtain ⟨C₀, hC⟩ := hp.refine_power hx
    refine csSup_le' (s := x.rates p) ?_
    intro b hb
    obtain ⟨n, hn, amp⟩ := hp.amplify hx hb
    refine ignore_poly n (Nat.card x.L) hn C₀ ?_
    rintro m k hm ⟨l, he⟩ hk
    obtain ⟨r, er, P, t, hP, ht, hr⟩ := amp l (Nat.pos_of_mul_pos_left (he ▸ hm))
    rw [mul_comm] at er
    have em : m = Nat.card r.pos := he.trans er.symm
    clear he
    subst m
    have : Nonempty r.pos := (Nat.card_pos_iff.mp hm).1
    let tag : (r.pos → x.L) → Set.range (F.sector (ι := r.pos)) :=
      fun j => ⟨F.sector j, j, rfl⟩
    refine hr.trans (hC r _ rfl P t _ tag k (le_trans ?_ hk) ?_)
    · exact F.card_sector_le r.pos
    · rintro ⟨_, j, rfl⟩
      change ((x.pow r).mask (P ∩ tag ⁻¹' {tag j})).val _ + _ ≤ _
      have eq : tag ⁻¹' {tag j} = F.sector j := by
        ext i
        change tag i = tag j ↔ _
        rw [Subtype.ext_iff]
        exact ⟨fun e => (show F.sector i = F.sector j from e) ▸ F.mem_sector_self i,
          Format.sector_eq⟩
      rw [eq]
      exact le_trans (clip hp (hp.base.pow_ok hx _) hP
        (fun i hi h => (ht i hi.1 h).trans (hs.sum_eq hi.2).le)) (hsct _ j)

lemma sector (hx : x.Ok good) (c : WithBot ℝ) :
    x.val p.score ≤ c ↔ ∀ (r : Shape) [Nonempty r.pos] (j : r.pos → x.L),
      ((x.pow r).mask (x.F.sector j)).val p.stripped + ↑((x.pow r).s j) ≤
        Nat.card r.pos • c :=
  hp.sector_any hx _ hx.scores (fun z => ⟨z, fun _ _ => id⟩) c

lemma sector_lower (hx : x.Ok good) {r : Shape} [Nonempty r.pos] (j : r.pos → x.L) :
    ((x.pow r).mask (x.F.sector j)).val p.stripped + ↑((x.pow r).s j) ≤
      Nat.card r.pos • x.val p.score :=
  (hp.sector hx _).mp le_rfl r j

end Price.Raw

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
