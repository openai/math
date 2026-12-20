module
public import OAI.NumberTheory.HeckeWeil.Prism.Forge.Approx

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

/-! Comparing hub fees with the origin wire. -/
namespace Forge

open Feature Bell
open T Filter Topology
open scoped Classical

variable {K R S : Type} [Field K] {T : Tariff K} {P : Price Site T}
variable {F G : Packet K R} {m : R → ℝ} {n : S → ℝ}

abbrev spool (K R : Type) [Field K] : Packet K R :=
  .atom 0 0 fun i j => if i = j then 1 else 0

variable [Finite R]

lemma spool_stock : (spool K R).Stock T := by
  cases nonempty_fintype R
  let : Fintype (spool K R).X := inferInstanceAs (Fintype R)
  refine ⟨fun _ _ => (hasSum_fintype _).summable, .of_delta ?_, 1, ?_⟩
  · intro i
    exact ⟨{i}, fun _ => 1, fun j => by rw [Finset.sum_singleton, one_mul]⟩
  · intro x i
    change T.abv (if x = i then 1 else 0) ≤ 1
    split <;> simp

abbrev post (F : Packet K R) (J : ℝ) (w : R → ℝ) := (podium K J w).onF F

variable [Nonempty R] [Quiet T] [SaleAPI] [Price.ScoreRules] [WidthAPI]

lemma run_fee (h : F.Stock T) (J w) :
    F.run P (podium K J w) = F.fee P J w := by
  have st := spool_stock (T := T) (R := R)
  obtain ⟨a, ha⟩ := cash_bound h st
  obtain ⟨b, hb⟩ := cash_bound st h
  have ha := le_def.mp (ha P) (podium K J w)
  have hb := le_def.mp (hb P) (podium K J w)
  rw [eval_cash] at ha hb
  change sale P (post F J w) ≤ sale P (post (spool K R) J w) + _ at ha
  change sale P (post (spool K R) J w) ≤ sale P (post F J w) + _ at hb
  let : Finite (post (spool K R) J w).X := inferInstanceAs (Finite (R × R))
  refine (EReal.coe_toReal (x := sale P (post F J w)) ?_ ?_).symm
  · apply ne_top_of_le_ne_top _ ha
    rw [sale_finite]
    cases (post (spool K R) J w).score P <;> simp [← EReal.coe_add]
  · intro e
    rw [e, EReal.bot_add, le_bot_iff, sale_bot] at hb
    obtain ⟨i⟩ := ‹Nonempty R›
    have e := congrFun hb (i, i)
    change (if i = i then (1 : K) else 0) = 0 at e
    simp at e

lemma sale_post (h : F.Stock T) (J w) : sale P (post F J w) = F.fee P J w := run_fee h J w

lemma fee_mono (h : F.Stock T) (k : G.Stock T) (l : bell P F ≤ bell P G)
    (J w) : F.fee P J w ≤ G.fee P J w := by
  rw [← EReal.coe_le_coe_iff, ← run_fee h, ← run_fee k]
  exact l _

lemma fee_shift (h : F.Stock T) (J w c) :
    (F.shift c).fee P J w = F.fee P J w + c := by
  rw [← EReal.coe_eq_coe_iff, ← run_fee (h.shift _), EReal.coe_add, ← run_fee h]
  rw [← eval_bell, bell_shift, eval_cash]
  rfl

lemma fee_const (h : F.Stock T) (J) (w : R → ℝ) (c : ℝ) :
    F.fee P J (fun i => w i + c) = F.fee P J w + c := by
  rw [← EReal.coe_eq_coe_iff, ← sale_post h, EReal.coe_add, ← sale_post h, ← sale_shift]
  exact sale_congr P id Function.surjective_id (fun _ _ _ => Iff.rfl)
    (fun i => add_right_comm (w i.1) c _) (fun _ => rfl)

lemma fee_cash (h : F.Stock T) (k : G.Stock T) {c}
    (l : bell P F ≤ bell P G * cash c) (J w) :
    F.fee P J w ≤ G.fee P J w + c := by
  rw [← fee_shift k]
  exact fee_mono h (k.shift _) (by rw [bell_shift]; exact l) _ _

lemma fee_spool {J} (hJ : 0 < J) (w : R → ℝ) :
    (spool K R).fee P J w = J * Real.log (∑ᶠ i, Real.exp (w i / J)) := by
  cases nonempty_fintype R
  have hu : ({hub J, 0} : Finset Site).Nonempty := by simp
  have hw : width ({hub J, 0} : Finset Site) = J := by
    rw [width_pair]; simp [hub, abs_of_pos hJ]
  rw [← EReal.coe_eq_coe_iff, ← sale_post spool_stock]
  trans sale P (ghz K hu w)
  · refine sale_match (fun i => (i, i)) id ?_
    constructor
    · intro a i j
      change ((a = hub J → i = j) ∧ (a = 0 → i = j)) ↔
        (a ∈ ({hub J, 0} : Finset Site) → i = j)
      simp [or_imp]
    · rintro ⟨i, j⟩ (h : (if j = i then (1 : K) else 0) ≠ 0)
      have e : j = i := by simpa using h
      subst j; exact ⟨i, rfl⟩
    · exact fun _ _ => ⟨_, rfl⟩
    · exact fun i => ite_eq_left (rfl : i = i)
    · exact fun i _ => add_zero (w i)
  · have e := ghz_hasSum P hu (hw.symm ▸ hJ) (s := w) (hasSum_fintype _)
    rw [e, hw, finsum_eq_sum_of_fintype]

lemma fee_chord {F : ℝ → Packet K R} (p : Moves F)
    {t} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (a : (F 0).Stock T) (b : (F 1).Stock T) (c : (F t).Stock T)
    (J L : ℝ) {u v w : R → ℝ} (e : ∀ i, w i = (1 - t) * u i + t * v i) :
    (F t).fee P ((1 - t) * J + t * L) w ≤ (1 - t) * (F 0).fee P J u + t * (F 1).fee P L v := by
  let D s := podium K ((1 - s) * J + s * L) (fun i => (1 - s) * u i + s * v i)
  have hd : Moves D := by
    refine Moves.atom (hub J, hub L) ?_ (fun _ _ _ _ => by ring) _
    intro s
    apply WithLp.ofLp_injective
    simp [Stops.run, hub]
  have h := (hd.both p (fun f x => f x)).chord P 0 1 ht
  simp only [D, sub_zero, sub_self, one_mul, zero_mul, add_zero, zero_add, mul_zero,
    mul_one] at h
  rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_mul, EReal.coe_mul,
    ← sale_post c, ← sale_post a, ← sale_post b, funext e]
  exact h

end Forge
end OAI.NumberTheory.HeckeWeil.Prism
