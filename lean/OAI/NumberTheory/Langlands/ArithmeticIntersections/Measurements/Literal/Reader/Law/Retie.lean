module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Law
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Pass

/-!
# Change a port by an instantaneous matrix

No invertibility needed. Signs on port scores are additive on both
boundaries; thus in testing the matrix itself, negate the scores
from the *old* port.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Reader.Law

set_option autoImplicit false

open OC Filter Classical
variable {s : Scale} {F N L : Type} [CommRing F]
  {p : Budget s F} {D : ProbeData.{1}} {r : Reader s F N D}
  {A B : Bundle s} {T : Tag N}

private abbrev anyMeter (s : Scale) (F N : Type) : Meter s F N := fun _ _ => True

/-- As in `Free.instant`, with the cost accounted. -/
private theorem instantHop {t c : ℝ}
    (ha : A.At t) (hb : B.At t)
    {m : Block F A B} (hm : Allowed p A B m)
    (cost : ∀ d > c, ∀ᶠ i in s.U, ∀ b a,
      p.le i (m i b a) (d - (A.score i a + B.score i b))) :
    Hop p (anyMeter s F N) A B m c := by
  have h : Pass p (anyMeter s F N) A B (.single (0, t) (0 : Unit → ℝ)) (fun _ => m) c := {
    valid := .forward hm.grade (fun i j => by rw [ha i, hb j]) fun _ _ => hm
    price := fun l _ => l.instant _ _ _ (fun i => by rw [ha i]) (fun i => by rw [hb i])
      hm.grade (fun _ => hm) _ fun d h _ => by simpa using cost d h
  }
  exact h.iso (U := .one) (.refl _) (.refl _) (.refl _) (by intros; trivial) (fun _ => rfl)
    fun _ _ _ _ => rfl

private lemma constHop (h : r.Law p) {m : Block F A B} {c : ℝ}
    (hm : Hop p (anyMeter s F N) A B m c) (L : Type) [Finite L] :
    Valid (N := N) p A B .one (fun (_ : L) _ => m) ∧
      r.read A B .one (fun (_ : L) _ => m) ≤ Probe.scalar c := by
  refine ⟨hm.valid.pull (fun _ => ()), ?_⟩
  rw [h.constant _ hm.valid]
  exact Probe.scalar_mono (hm.price h trivial)

private lemma collapse {α β : Type} [Finite α] [Finite β] (a : α)
    (f : β → F) (g : α × β → F)
    (h : ∀ i j, g (i, j) = if i = a then f j else 0) :
    (∑ᶠ j, f j) = ∑ᶠ u, g u := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  simp [finsum_eq_sum_of_fintype, Fintype.sum_prod_type, h]

variable [Finite L]

/-- Apply a matrix to the trailing input bundle. -/
public theorem retie_pre (h : r.Law p) {X X' : Bundle s}
    {f : Entries F L (A ⊗ᵦ X) B T}
    (hf : Valid p (A ⊗ᵦ X) B T f)
    (m : Block F X' X) (hm : Allowed p X' X m)
    (t c : ℝ) (hx : ∀ i, X.time i = t) (hx' : ∀ i, X'.time i = t)
    (cost : ∀ d > c, ∀ᶠ i in s.U, ∀ x x',
      p.le i (m i x x') (d + X.score i x - X'.score i x'))
    {g : Entries F L (A ⊗ᵦ X') B T}
    (eqn : ∀ l t, ∀ᶠ i in s.U, ∀ b a x',
      g l t i b (a, x') = ∑ᶠ x, m i x x' * f l t i b (a, x)) :
    Valid p (A ⊗ᵦ X') B T g ∧
      r.read (A ⊗ᵦ X') B T g ≤ (r.read (A ⊗ᵦ X) B T f).shift c := by
  have v : Hop p (anyMeter s F N) X' X.opp m c := by
    refine instantHop (B := X.opp) hx' hx ⟨hm.grade, hm.adm⟩ fun d hd => ?_
    filter_upwards [cost d hd] with i hi x x'
    rw [Bundle.score_opp]
    convert! hi x x' using 1
    ring
  let M : Block F (A ⊗ᵦ X') (A ⊗ᵦ X).opp :=
    fun i a b => (if a.1 = b.1 then 1 else 0) * m i a.2 b.2
  have v' : Hop p (anyMeter s F N) (A ⊗ᵦ X') (A ⊗ᵦ X).opp M c := by
    rw [← zero_add c]
    exact ((Free.opp_delta A).hop.tensor v).left.rewire
      (.refl _) (.oppPair ..) (fun _ _ _ _ => rfl)
  obtain ⟨vm, le⟩ := constHop h v' L
  obtain ⟨vs, ls⟩ := h.seqOpp vm hf
  rw [Probe.shift_eq]
  refine (h.iso vs (.refl _) (.refl _) (Equiv.punitProd _).symm
    (fun _ _ _ => ⟨fun e => ⟨trivial, e⟩, And.right⟩)
    (fun _ => (zero_add _).symm) (g := g) ?_).imp id
      (fun e => e.trans_le (ls.trans ((mul_le_mul' le le_rfl).trans (mul_comm _ _).le)))
  intro l t
  filter_upwards [eqn l t] with i hi b ⟨a, x'⟩
  change _ = ∑ᶠ z, f l t i b z * M i z (a, x')
  rw [hi]
  refine collapse a _ _ (fun u x => ?_)
  by_cases e : u = a <;> simp [M, e, mul_comm]

/-- Apply a matrix to the trailing output bundle. -/
public theorem retie_post (h : r.Law p) {Y Y' : Bundle s}
    {f : Entries F L A (B ⊗ᵦ Y) T}
    (hf : Valid p A (B ⊗ᵦ Y) T f)
    (m : Block F Y Y') (hm : Allowed p Y Y' m)
    (t c : ℝ) (hy : ∀ i, Y.time i = t) (hy' : ∀ i, Y'.time i = t)
    (cost : ∀ d > c, ∀ᶠ i in s.U, ∀ y y',
      p.le i (m i y' y) (d + Y.score i y - Y'.score i y'))
    {g : Entries F L A (B ⊗ᵦ Y') T}
    (eqn : ∀ l t, ∀ᶠ i in s.U, ∀ b a y',
      g l t i (b, y') a = ∑ᶠ y, m i y' y * f l t i (b, y) a) :
    Valid p A (B ⊗ᵦ Y') T g ∧
      r.read A (B ⊗ᵦ Y') T g ≤ (r.read A (B ⊗ᵦ Y) T f).shift c := by
  have v : Hop p (anyMeter s F N) Y.opp Y' m c := by
    refine instantHop (A := Y.opp) hy hy' ⟨hm.grade, hm.adm⟩ fun d hd => ?_
    filter_upwards [cost d hd] with i hi y' y
    rw [Bundle.score_opp]
    convert! hi y y' using 1
    ring
  let M : Block F (B ⊗ᵦ Y).opp (B ⊗ᵦ Y') :=
    fun i a b => (if a.1 = b.1 then 1 else 0) * m i a.2 b.2
  have v' : Hop p (anyMeter s F N) (B ⊗ᵦ Y).opp (B ⊗ᵦ Y') M c := by
    rw [← zero_add c]
    exact ((Free.delta B).hop.tensor v).left.rewire
      (.oppPair ..) (.refl _) (fun _ _ _ _ => rfl)
  obtain ⟨vm, le⟩ := constHop h v' L
  rw [Probe.shift_eq]
  refine (h.iso (hf.seq vm) (.refl _) (.refl _) (Equiv.prodPUnit _).symm
    (fun _ _ _ => ⟨fun e => ⟨e, trivial⟩, And.left⟩)
    (fun _ => (add_zero _).symm) (g := g) ?_).imp id
      (fun e => e.trans_le ((h.seq hf vm).trans (mul_le_mul' le_rfl le)))
  intro l t
  filter_upwards [eqn l t] with i hi ⟨b, y'⟩ a
  change _ = ∑ᶠ z, M i (b, y') z * f l t i z a
  rw [hi]
  refine collapse b _ _ (fun u y => ?_)
  by_cases e : u = b
  · simp [M, e]
  · simp [M, e, Ne.symm e]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Reader.Law
