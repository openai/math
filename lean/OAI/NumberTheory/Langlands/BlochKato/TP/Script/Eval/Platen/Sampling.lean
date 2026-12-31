module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Resolver
public import OAI.ArithmeticGeometry.Langlands.Script.Req.Promote

/-!
# Sampling criterion for witness promotion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ED ED.Torsion ArithmeticGeometry.Langlands.Script Generic Sea
open scoped Ac Scalar
variable {C : Ac.{0}} [Tensor C] [Scalar C] [Sea C]
variable {d : Type} [Fintype d]

open ED.Code Filter
variable [Division] [TorsionData] [Phases] [Abel C]
variable [TorsionLaws] [OpenSea C] [Framed.FlatProductLaw] [Measured C]
variable {I : Type} [Fintype I] {Y : C}

namespace Platen

variable (p : Platen d Y)

/-- Cost criteria for an input triple. -/
structure Focused (m : ℕ) (A U B : Sb Y) (δ : ℝ) : Prop where
  merge : gap (p.grid.mu.push (A.tensor U)) ((tLeft p.D).sub B) ≤ δ * len C p.D
  billed (i) : p.bath.Billed (step m i) ((tLeft p.D).sub B) (δ * len C p.D)

/-- Rank test through all first reads. -/
def Sharp (F : AF C C) (S : Sb (F Y)) : Prop :=
  ∀ j, rk S * len C p.D ≤ rk ((F.map (p.first j)).push S) * len C Y

/-- Platens meeting a wish are available against arbitrary rank demands. -/
def Stock (wish : Platen d Y → Prop) : Prop :=
  ∀ F : AF C C, ∀ (I : Type) [Finite I] (S : I → Sb (F Y)),
    ∃ p : Platen d Y, 0 < len C p.D ∧ len C p.D ≤ 1 ∧ wish p ∧ ∀ i, p.Sharp F (S i)

omit [TorsionData] [Phases] [TorsionLaws] [OpenSea C] [Framed.FlatProductLaw] in
lemma Stock.imp {a b : Platen d Y → Prop} (h : Stock a)
    (f : ∀ p, a p → b p) : Stock b := by
  intro F I _ S
  obtain ⟨p, hp, lp, w, s⟩ := h F I S
  exact ⟨_, hp, lp, f _ w, s⟩

section
omit [Measured C] [Framed.FlatProductLaw]

def sentence (c : Param d) (r : Row d I) : Sb (Vec I Y) :=
  (p.back.read.eqn r (proj Y) c).ker

lemma mem_sentence (c) (r : Row d I) (v) :
    v ∈ p.sentence c r ↔ p.back.Tests c r (fun i => proj Y i v) := by
  rw [sentence, Mor.mem_ker, Read.eqn, Mor.sum_apply]
  simp only [Mor.seq_apply]
  rfl

lemma sentences (S : Finset (Row d I)) (c) (v) :
    v ∈ S.inf (p.sentence c) ↔
      ∀ r ∈ S, p.back.Tests c r (fun i => proj Y i v) := by
  classical
  induction S using Finset.induction_on <;> simp_all [mem_sentence]

lemma Resolves.cut (results : Generic.Results)
    {E : Sb Y} {G : Param d → Sb (Vec I Y)}
    (h : p.Resolves E G) (A : I → Sb Y) (hA : ∀ i, A i ≤ E) :
    Cut (fun c => Sb.prodPi A ⊓ G c) := by
  obtain ⟨S, j, t⟩ := h
  have eq c : Sb.prodPi A ⊓ G c = Sb.prodPi A ⊓ S.inf (p.sentence c) := by
    ext v
    rw [Sb.mem_inf, Sb.mem_inf, p.sentences]
    exact and_congr_right (fun h => t c v (fun i => hA i (h i)))
  simp only [eq]
  refine Cut.inf (.const _) ?_
  classical
  clear t j eq
  induction S using Finset.induction_on with
  | empty => exact Cut.const _
  | insert r _ _ ih =>
    simp only [Finset.inf_insert]
    exact .inf (results.cut ..) ih

end

omit [Measured C] in
lemma back_pass (r : Row d I) (c) (w : I → El Y)
    (h : ∀ j, (p.reads j).y.Pass c r (fun i => p.cut.proj j (w i))) :
    p.back.Tests c r w := by
  unfold Still.Tests
  rw [← Mor.aid_apply (∑ _ : I, _), ← p.cut.total, Mor.sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  simp only [Mor.seq_apply]
  rw [Mor.map_sum]
  simp only [← Mor.seq_apply, p.back_look]
  simp only [Mor.seq_apply]
  have hj : (p.y j).Tests c r (fun i => p.cut.proj j (w i)) := h j
  unfold Still.Tests at hj
  rw [hj]
  simp

variable {T L : Type} {ar : L → Type} [∀ l, Finite (ar l)]
variable (E : Sb Y) (A : I → Sb Y) (U : T → Sb Y) (B : T → I → Sb Y)
variable (R : Req ar I) (g : Param d → Pal ar Y)

/-- A platen supply resolving all constraints of R (for this
palette g, envelope E), at low leakage costs for the given examples. -/
def Supplies : Prop :=
  ∀ m : ℕ, 0 < m → ∀ δ : ℝ, 0 < δ → Stock (fun p =>
    p.Resolves E (fun c => R.sol (g c) (fun _ => ⊤)) ∧
    ∀ t i, p.Focused m (A i) (U t) (B t i) δ)

omit [TorsionData] [Division] [TorsionLaws] [Measured C] [Tensor C] [Phases]
  [Sea C] [OpenSea C] [Framed.FlatProductLaw] in
lemma sol_eq (g : Pal ar Y) :
    R.sol g A = Sb.prodPi A ⊓ R.sol g (fun _ => ⊤) := by
  simp [Req.sol, inf_assoc]

variable {E A U B R g}

/-- Compare to Generic sampling criterion via paired reading and bleaching. -/
lemma Supplies.samples [Division.Laws] (h : Supplies E A U B R g)
    (hB : ∀ t i, B t i ≤ E) : (R.dem g A U B).Samples := by
  intro P m hm F hf ζ hζ
  choose n hn using fun f : F => coupons hm (hf _ f.prop)
  obtain ⟨N, hN⟩ := Finite.exists_le n
  let δ : ℝ := ζ / (N+1)
  have pos : 0 < δ := by unfold δ; positivity
  have small : δ ≤ ζ := div_le_self hζ.le (by simp)
  obtain ⟨p, p0, p1, ⟨⟨S, X, Yt⟩, b⟩, rank⟩ := h m hm δ pos (AF.id C) I P
  obtain ⟨u, hu⟩ := p.bath.displacement_bound m
  refine ⟨p.D, p.grid, p.reads, p.portUnit u, fun _ => S, p0, p1,
    fun i j => rank i j, ?_, ?_, ?_, ?_⟩
  · intro c v hv
    change v ∈ R.sol (g c) A at hv
    rw [sol_eq] at hv
    exact X _ _ hv.2
  · intro t c v hv pass
    change v ∈ R.sol (g c) (B t)
    rw [sol_eq, Sb.mem_inf, Yt c v (fun i => hB t i (hv i))]
    exact ⟨hv, fun r hr => p.back_pass r c _ (fun j => pass j r hr)⟩
  · intro t i
    rw [leak, ← Mor.gap_push_eq_rk]
    exact (b t i).merge.trans (mul_le_mul_of_nonneg_right small p0.le)
  · intro t i f hf
    rw [disp_diag, leak, ← Mor.gap_push_eq_rk]
    refine (hu _ _ (b t i).billed _ _ (hn ⟨f, hf⟩)).trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ p0.le
    calc
      _ ≤ (N+1:ℝ) * δ := mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr (hN _)).trans (le_add_of_nonneg_right zero_le_one))
        pos.le
      _ = ζ := mul_div_cancel₀ ζ (by positivity)

lemma Supplies.ok [Division.Laws] [Finite T] [TensorScalar C]
    [TensorMeasured C] [AllLengths C] (results : Generic.Results)
    (h : Supplies E A U B R g) (hY : 0 < len C Y)
    (hA : ∀ i, A i ≤ E) (hB : ∀ t i, B t i ≤ E)
    {l : Ultrafilter (Param d)} (uni : Uni l)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ c in (l : Filter _), R.Ok (g c) A U B ε := by
  refine R.eventually_ok g A U B results hY uni ?_ (h.samples hB) hε
  obtain ⟨p, _, _, ⟨hr, _⟩, _⟩ := h 1 one_pos 1 one_pos (AF.id C) Empty Empty.elim
  simp_rw [sol_eq A R]
  exact hr.cut p results A hA

end Platen

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
