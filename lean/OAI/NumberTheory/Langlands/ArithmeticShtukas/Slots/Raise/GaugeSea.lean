module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Vial
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Flag
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Stairs
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Gauge construction from component projectors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise

open scoped Ac

open Filter Topology
variable [Serre.Available.{0}] [Brew]
variable {I : Type} {U : UFrame I} {B : Cloud}
local notation "Bs" => fun _ : I => B
local notation "E" => U.brew (fun _ => B)
local notation "av" => U.pass (fun _ => B)

omit [Serre.Available] [Brew] in
private lemma spacing (U : UFrame I) [U.CI] :
    ∃ δ : I → ℝ, (∀ i, 0 < δ i) ∧ ∀ r, 0 < r → ∀ᶠ i in U.f, δ i ≤ r := by
  obtain ⟨n,hn⟩ := UFrame.CI.exists_tendsto U
  have p (i : I) : (0:ℝ) < n i + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos
  refine ⟨fun i => 1 / ((n i:ℝ)+1), fun i => div_pos one_pos (p i), fun r hr => ?_⟩
  obtain ⟨m,hm⟩ := exists_nat_ge (1/r)
  filter_upwards [hn.eventually (eventually_ge_atTop m)] with i hi
  rw [div_le_iff₀ (p i)]
  have e : (m:ℝ) ≤ n i := Nat.cast_le.mpr hi
  linarith [(div_le_iff₀ hr).mp (hm.trans e)]

variable [B.Central]

private def distill {X : (E).N} (A : ∀ i, Gauge (av i X))
    (k : ℝ) (hn : 0 ≤ k) (hk : ∀ᶠ i in U.f, (A i).k = k) : Gauge X where
  g := U.bmat Bs X X (fun i => (A i).g)
  h := U.bmat Bs X X (fun i => (A i).h)
  k := k
  nonneg := hn
  pg := pure_bmat _ (Eventually.of_forall fun i => (A i).pg)
  ph := pure_bmat _ (Eventually.of_forall fun i => (A i).ph)
  hg := by
    rw [← U.bmat_seq, ← U.bmat_scalar]
    apply U.bmat_congr_ae
    filter_upwards [hk] with i hi
    rw [(A i).hg, hi]

theorem make_gauge [U.CI] {T : ℝ → (E).N} (F : Flag T)
    {c a : ℝ} (hc : 0 < c) (ha : 0 < a)
    (p : ∀ i, ℝ → B.W.Mat (av i (T a)) (av i (T a)))
    (hp : ∀ᶠ i in U.f, ∀ b ∈ Set.Icc 0 a, B.R.stored.Supports ⊥ (p i b) ∧
        ∀ l ∈ Set.Icc 0 a, p i b ≫ₐ p i l = p i (min b l))
    (cut : ∀ b, 0 < b → b ≤ a →
      U.bmat Bs (T a) (T a) (fun i => p i b) = F.C a b ≫ₐ F.I b a) :
    ∃ G : Gauge (T a), G.k = c*a ∧ Raw G.g ∧ Raw G.h ∧ F.Controls c G := by
  obtain ⟨δ,hd,small⟩ := spacing U
  let (X : B.N) : Nonempty (Gauge X) := ⟨Gauge.one X⟩
  let A i := Classical.epsilon (Stair.Bounds (p i) c a (δ i) a)
  have hA : ∀ᶠ i in U.f, Stair.Bounds (p i) c a (δ i) a (A i) :=
    hp.mono fun i h => Classical.epsilon_spec (Stair.climb (p i) hc.le ha.le (hd i) h)
  let G := distill A (c*a) (mul_nonneg hc.le ha.le) (hA.mono fun _ h => h.fee)
  refine ⟨G, rfl, ⟨_,rfl⟩, ⟨_,rfl⟩, hc, ha, ?_, ?_⟩
  · intro b hb hba
    dsimp only [G, distill]
    rw [Flag.tail, ← cut b hb hba, ← U.bmat_aid, ← bmat_sub, ← U.bmat_seq]
    apply delay_bmat
    filter_upwards [hA] with i h
    exact (h.lo b ⟨hb.le,hba⟩).mono (by rw [min_eq_left hba])
  · intro b hb hba
    have eq : (G.h ≫ₐ F.C a b ≫ₐ F.I b a) ≫ₐ F.C a b = G.h ≫ₐ F.C a b := by
      rw [Mor.seq_assoc, Mor.seq_assoc, F.sec hb hba, Mor.seq_aid]
    rw [← eq, ← cut b hb hba]
    refine dR ?_ _
    dsimp only [G, distill]
    rw [← U.bmat_seq]
    apply Wires.delay_closed
    intro t ht
    apply delay_bmat
    have pos : 0 < (c*a-c*b-t)/c := div_pos (by linarith) hc
    filter_upwards [hA, small _ pos] with i h e
    exact (h.hi b ⟨hb.le,hba⟩).mono (by linarith [(le_div_iff₀ hc).mp e])

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise
