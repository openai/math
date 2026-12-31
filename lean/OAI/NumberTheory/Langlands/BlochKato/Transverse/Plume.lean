module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Pack
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Bay

/-! Cost of a facet -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse
open Section Filter Topology
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}
  {g : Gap F} {p : Nat.Primes} {x : F} {r : ℝ}
local notation "A" => F.monoCut p
local notation "R" => F.rect p
local notation "H" => F.triangle p
local notation "e+" => ENNReal.ofReal

variable {m : Mesh} {P : Curve m} {i : m.Index} {Y : ℝ → F} {e : ℝ}

namespace Berth
local notation "s" => i.val
local notation "C" => buoy g p x Y s

private lemma stair {w : ℝ} (hw : 0 < w) {f : ℝ → ℝ≥0∞} {c}
    (b : Trail s f 0 c) {A₀ : ℝ≥0∞}
    (h : ∀ N : ℕ, N * A₀ ≤ f (s * (N * w))) :
    A₀ ≤ e+ (w * c) := by
  let T : ℕ → ℝ := fun N => s * (N*w)
  have lim : Tendsto T atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const hw).const_mul_atTop i.pos
  rw [ENNReal.ofReal_mul hw.le]
  have e := (b.enn_limit i.pos).comp lim
  refine ge_of_tendsto (ENNReal.Tendsto.const_mul e (Or.inr ENNReal.ofReal_ne_top)) ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have S := i.pos
  dsimp only [T,Function.comp_apply]
  refine le_trans ?_ (mul_le_mul_right (mul_le_mul_right (h N) _) _)
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_natCast N,
      ← ENNReal.ofReal_mul hw.le, ← ENNReal.ofReal_mul (by positivity)]
  have eq : w * (s / (s * (N*w))) * (N:ℝ) = 1 := by field_simp
  rw [eq,ENNReal.ofReal_one,one_mul]

lemma facet (b : Berth g p x Y s r e) {t D w}
    (high : t * P.eval s ≤ D) (spread : Film.Spread P i t D w) (hw : 0 < w)
    {z : F} (hz : z ≤ polygon p (t • P) x)
    {v} (read : g z (Y v) = 0) :
    g z (H s D x) ≤ e+ (w * (C (D-v) - C (t * P.eval s - v))) := by
  have u := (b.through (sub_le_sub_right high v)).shift v
  simp only [show ∀ (q d : ℝ), q+v+(d-v) = q+d by intros; ring,
    zero_mul, add_zero] at u
  refine stair hw u fun N => b.film.pack spread hz hw.le N le_rfl _ ?_
  intro a d ha hd eq
  refine g.inf_zero.mpr ⟨g.zero_trans ((b.film.cut a d _ _).trans read) (g.zero ?_), g.zero ?_⟩
  · rw [add_comm _ v, ← eq]
    exact b.rolls.step v ha hd
  · rw [add_comm, ← eq]
    apply le_trans _ ((F.rolls_triangle p s x).step _ ha hd)
    exact (A a d).monotone <| hz.trans <| by
      simpa [Curve.eval_smul] using polygon_le_triangle p (t • P) x i

lemma local_facet (b : Berth g p x Y s r e) (hk : 0 ≤ P.curv) (pos : 0 < P.eval s)
    {k : F} {v} (read : g k (Y v) = 0) :
    ∃ d > 0, ∀ ⦃ε t u⦄, 0 < ε → 0 ≤ t → t ≤ u → u ≤ t+ε →
      g (k ⊓ polygon p (t • P) x) (H s (u * P.eval s) x) ≤
        e+ ((t * P.curv i + ε*d) * (C (u * P.eval s-v) - C (t * P.eval s-v))) := by
  obtain ⟨a,ha,h⟩ := wedge P i
  refine ⟨P.eval s * a, by positivity, ?_⟩
  intro ε t u posε ht hu le
  have := hk i
  apply b.facet (by gcongr) _ (by change 0 ≤ P.curv i at this; positivity)
    inf_le_right (g.zero_trans (g.zero inf_le_left) read)
  intro _ _ _ l hb r
  have ht' := mul_le_mul_of_nonneg_right le pos.le
  rw [mul_comm (P.eval s), ← mul_assoc,mul_comm ε, mul_assoc]
  exact h l r (by linarith only [hb,ht'])
