module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength.Match
public import OAI.NumberTheory.Langlands.DiffusePencil
import OAI.NumberTheory.Langlands.PaidExact
import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.LatticeData.Sequence
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormPrices
import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.Beta
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured

/-!
# Price bound for absolute discrepancies
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form
open FundamentalCurve Trop TorsionLength
open scoped Ac
variable {k B : Type} [Field k] [CommRing B] [Algebra k B]
variable {R : Arith} {s : k →+* R.k} {X : R.G} {F : Form X}
variable {ℓ ℓ₀ : TorsionLength R} (t : ℓ.Tariff)

lemma delta_bound {ρ : B →ₐ[k] R.End s X} (h : F.On ρ) (M N : F.Component) {c}
    (hc : ℓ.Within M.val N.val (.refl _) c) :
    (h.lat t).δ M N + (h.lat t).δ N M ≤ c := by
  rw [h.delta, h.delta, add_comm, ← add_div]
  rw [← ENNReal.toReal_add]
  · exact hc.cost
  · exact ((t.le ..).trans_lt hc.finite).ne
  · exact ((t.le ..).trans_lt hc.symm.finite).ne

lemma delta_bound' {ρ : B →ₐ[k] R.End s X} (h : F.On ρ) (M N : F.Component) {c}
    (hc : ℓ.Within M.val N.val (.refl _) c) :
    (h.lat t).δ M N ≤ c := by
  refine le_trans (le_add_of_nonneg_right ?_) (delta_bound t h M N hc)
  rw [h.delta]
  exact div_nonneg ENNReal.toReal_nonneg (R.rank_nonneg _)

variable [HaveDiffuse] [Uncountable k] {r : Reading k (R.End s X) B}

include t in
lemma budget_many (hm : ManyUnits k B)
    (g : ℓ₀.FullTariff) (hr : r.OK (F.meter s))
    (u : Bˣ) {U V : System k B} {L M N : ℕ → Form X} {c b : ℝ}
    (h : ∀ n, F.Paid (r.eval n) U (L n) (M n))
    (k' : ∀ n, F.Paid (r.eval n) V (L n) (N n))
    (hL : ∀ n, ℓ.Within (L n) F (.refl _) (c * r.weight n))
    (hd : ∀ n, ℓ.Within (N n) (M n) (KEnd.isoOf (r.eval n) u) (b * r.weight n)) :
    r.beta (F.fee s ℓ) |U.term - V.term - prin k u| ≤ b := by
  obtain ⟨reg, carries⟩ := g.priced s F
  have := t.carries s F
  have j (n) : F.On (r.eval n) := ⟨hr.rat n, hm⟩
  let S : LatticeData.Sequence k B (fun _ => F.Component) :=
    { lat := fun n => (j n).lat t
      scale := fun n => (r.weight n)⁻¹
      base := fun _ => F.base
      nonneg := fun n => inv_nonneg.mpr (hr.pos n).le
      bound := by
        intro v
        obtain ⟨d,hd⟩ := hr.bound v
        refine ⟨d,fun n => ?_⟩
        rw [(j n).delta_base,inv_mul_eq_div,div_le_iff₀ (hr.pos n)]
        exact (Meter.Carries.le (fee := F.fee s ℓ) (hr.rat n _)).trans (hd n) }
  have pe : r.beta (F.fee s ℓ) = S.data.alpha := by
    apply (hr.prices_beta _).unique (S.prices _ _ ?_) hm
    intro v n
    simp [S, (j n).delta_base, inv_mul_eq_div]
  rw [pe,sub_sub, ← System.term_single, ← System.term_mul]
  let A (n) : F.Component := ⟨L n,(h n).left⟩
  let D (n) : F.Component := ⟨M n,(h n).right⟩
  let C (n) : F.Component := ⟨N n,(k' n).right⟩
  let E n := (S.lat n).perm u (C n)
  have mild : S.Moderate A := by
    refine ⟨⟨c,fun n => ?_⟩,⟨c,fun n => ?_⟩⟩
    all_goals
      dsimp only [S]
      rw [inv_mul_eq_div,div_le_iff₀ (hr.pos n)]
    · exact delta_bound' t _ _ _ (hL n).symm
    · exact delta_bound' t _ _ _ (hL n)
  apply S.abs_le (B := D) (C := E) _ _ mild
  · exact fun n => (j n).paid_exact g t (h n)
  · intro n
    refine LatticeData.Exact.mul ?_ ((S.lat n).exact_single u (C n))
    exact (j n).paid_exact g t (k' n)
  · intro n
    have i : ℓ.Within (E n).val (D n).val (.refl _) (b * r.weight n) := by
      have e : (E n).val = (N n).reframe (KEnd.isoOf (r.eval n) u) :=
        (j n).val_perm t u _
      have z := (Within.of_reframe t e.symm).symm.trans t (hd n)
      rw [zero_add] at z
      convert z using 1
      apply IsoA.ext; simp
    rw [show S.scale n = (r.weight n)⁻¹ from rfl, inv_mul_eq_div, div_le_iff₀ (hr.pos n)]
    have q : (S.lat n).δ (E n) (D n) + (S.lat n).δ (D n) (E n) ≤ b * r.weight n :=
      delta_bound t (j n) (E n) (D n) i
    unfold LatticeData.δ at q
    rw [sup_comm (E n)] at q
    linarith [(S.lat n).modular (D n) (E n)]

include t in
/-- Exact steps at each pose estimate the ultra-price discrepancy,
as long as their source is of moderate distance to the base. -/
public theorem budget (g : ℓ₀.FullTariff) (hr : r.OK (F.meter s))
    (u : Bˣ) {U V : System k B} {L M N : ℕ → Form X} {c b : ℝ}
    (h : ∀ n, F.Paid (r.eval n) U (L n) (M n))
    (k' : ∀ n, F.Paid (r.eval n) V (L n) (N n))
    (hL : ∀ n, ℓ.Within (L n) F (.refl _) (c * r.weight n))
    (hd : ∀ n, ℓ.Within (N n) (M n) (KEnd.isoOf (r.eval n) u) (b * r.weight n)) :
    r.beta (F.fee s ℓ) |U.term - V.term - prin k u| ≤ b := by
  obtain ⟨reg, carries⟩ := g.priced s F
  have := t.carries s F
  rw [← hr.beta_inc, Trop.map_abs, map_sub, map_sub, ← System.term_map,
    ← System.term_map, map_prin]
  have hlo (n) : (Reading.fixed (r.localize.eval n)).OK (F.meter s) :=
    { rat := fun _ => hr.localize.rat n
      pos := fun _ => zero_lt_one
      bound := fun x => ⟨_, fun _ => (mul_one ((F.meter s).height (r.localize.eval n x))).symm.le⟩ }
  apply budget_many t hr.manyUnits g hr.localize _
    (fun n => (h n).map _ (hlo n) (r.localize_inc n))
    (fun n => (k' n).map _ (hlo n) (r.localize_inc n)) hL
  intro n
  convert hd n using 1
  · apply IsoA.ext
    exact congrArg KEnd.hom (r.localize_inc n (u : B))
  · rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength

public theorem Tariff.budgetLaw {R : Arith} {ℓ ℓ₀ : TorsionLength R}
    [HaveDiffuse] {k : Type} [Field k] [Uncountable k]
    (t : ℓ.Tariff) (g : ℓ₀.FullTariff) (s : k →+* R.k) : ℓ.BudgetLaw s := by
  intro B _ _ X F r u U V c b hr h
  choose L M N hm hn hl hi using h
  exact Form.budget t g hr u hm hn hl hi

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength
