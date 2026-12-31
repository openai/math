module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Plume
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Enlarge

/-! Combine row telescoping and the packed strip bound using a polygon clip -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse
open Section Filter _root_.Topology
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}
  {g : Gap F} {p : Nat.Primes} {x : F} {r : ℝ}
local notation "A" => F.monoCut p
local notation "R" => F.rect p
local notation "H" => F.triangle p


open _root_.MeasureTheory
open scoped RealInnerProductSpace

private lemma nearby (f : ℝ → ℝ) {ε : ℝ} (he : 0 < ε)
    (h : ∀ ⦃t u⦄, 0 ≤ t → t ≤ u → u ≤ t+ε → f u ≤ f t)
    {t} (ht : 0 ≤ t) : f t ≤ f 0 := by
  have aux (n : ℕ) : ∀ ⦃t⦄, 0 ≤ t → t ≤ n * ε → f t ≤ f 0 := by
    induction n with
    | zero =>
      simpa using fun t ht le => (le_of_eq <| congrArg f <| le_antisymm le ht)
    | succ n ih =>
      intro t ht le
      rcases le_total t (n*ε) with l|l
      · exact ih ht l
      · rw [Nat.cast_succ, add_mul, one_mul] at le
        exact (h (by positivity) l le).trans (ih (by positivity) le_rfl)
  obtain ⟨n,hn⟩ := exists_nat_gt (t/ε)
  exact aux n ht ((div_lt_iff₀ he).mp hn).le

private lemma strips {ι : Type} [Fintype ι] (K d : ι → ℝ) (C : ι → ℝ → ℝ)
    (hk : 0 ≤ K) (mono : ∀ i, Monotone (C i)) (f : ℝ → ℝ)
    (inc : ∀ ⦃ε t u⦄, 0 < ε → 0 ≤ t → t ≤ u → u ≤ t+ε →
      f u - f t ≤ ∑ i, (t*K i + ε*d i) * (C i u - C i t))
    {v} (hv : 0 ≤ v) :
    f v - f 0 ≤ ∑ i, K i * (v*C i v - ∫ t in (0:ℝ)..v, C i t) := by
  have cross : ∀ {a b c d : ℝ}, a-b ≤ c-d → a-c ≤ b-d := by intros; linarith
  let a (ε t : ℝ) i := K i * (t*C i t - ∫ u in (0:ℝ)..t, C i u) + ε*d i*C i t
  have cont (v) : Continuous fun ε => ∑ i, a ε v i := by unfold a; fun_prop
  have : f v - f 0 ≤ ∑ i, a 0 v i - ∑ i, a 0 0 i := by
    refine ge_of_tendsto ((cont v).sub (cont 0) |>.tendsto 0
      |>.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
    filter_upwards [self_mem_nhdsWithin] with ε he
    change 0 < ε at he
    apply cross
    refine nearby (fun t => f t - ∑ i, a ε t i) he ?_ hv
    intro t u ht hu le
    apply cross
    refine (inc he ht hu le).trans ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold a
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((mono i).intervalIntegrable (b := t)) (mono i).intervalIntegrable]
    have l := intervalIntegral.integral_mono_on (μ := volume) hu
      (mono i).intervalIntegrable intervalIntegrable_const (fun x hx => mono i hx.2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at l
    linarith only [mul_le_mul_of_nonneg_left l (hk i)]
  simpa [a] using this

variable {m : Mesh} {P Q e : Curve m} {Y : m.Index → ℝ → F} {k : F}
variable (f : Film g p x r) (b : ∀ i, Berth g p x (Y i) i.val r (e.eval i.val))
  (read : Reaches g k Y P)
  (sub : k ≤ x) (concave : 0 ≤ Q.curv) (pos : ∀ i : m.Index, 0 < Q.eval i.val)
local notation "B" "[" t "]" => polygon p (t • Q) x
local notation "C" "[" i "]" => buoy g p x (Y i) (Subtype.val i)
local notation "path" "[" i "]" => (fun t => C[i] (t * Q.eval (Subtype.val i) - P.eval (Subtype.val i)))
include f b read sub concave pos

lemma radial {v} (hv : 0 ≤ v) :
    (g k B[v]).toReal ≤
      ∑ i, Q.curv i * (v * path[i] v - ∫ t in (0:ℝ)..v, path[i] t) := by
  have zero : g k B[(0:ℝ)] = 0 := by
    apply g.zero
    simp [polygon]
    exact sub
  let pathC := fun i => path[i]
  have mono i : Monotone (pathC i) := by
    intro t u le
    have := pos i
    apply (b i).call_monotone
    gcongr
  choose d nonneg hi using fun i => (b i).local_facet concave (pos i) (read i)
  have fin (t : ℝ) (ht : 0 ≤ t) : g k B[t] ≠ ⊤ := by
    have w : 0 ≤ (t • Q).curv := fun i => mul_nonneg ht (concave i)
    exact ((g.mono_left sub).trans_lt (by rw [f.polygon_area w]; exact ENNReal.ofReal_lt_top)).ne
  conv_lhs => rw [← sub_zero (g k _).toReal, ← ENNReal.toReal_zero, ← zero]
  refine strips Q.curv d pathC concave mono (fun t => (g k B[t]).toReal) ?_ hv
  intro ε t u he ht hu le
  have gain := g.triangle k (k ⊓ B[t]) B[u]
  rw [g.inf] at gain
  let target i := (t*Q.curv i + ε*d i) * (pathC i u - pathC i t)
  have good i : 0 ≤ target i := mul_nonneg
    (add_nonneg (mul_nonneg ht (concave i)) (mul_nonneg he.le (nonneg i).le))
    (sub_nonneg.mpr (mono i hu))
  suffices j : g (k ⊓ B[t]) B[u] ≤ ENNReal.ofReal (∑ i, target i) by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨fin t ht,ENNReal.ofReal_ne_top⟩)
      (gain.trans (add_le_add le_rfl j))
    rw [ENNReal.toReal_add (fin t ht) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => good i)] at this
    exact sub_le_iff_le_add'.mpr this
  refine (g.inf_right _ _ _).trans ?_
  rw [g.zero (inf_le_left.trans sub),zero_add, ← Finset.inf_univ_eq_iInf,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => good i)]
  generalize (Finset.univ : Finset m.Index) = I
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I notin ih =>
    rw [Finset.sum_insert notin,Finset.inf_insert]
    refine (g.inf_right ..).trans (add_le_add ?_ ih)
    rw [Curve.eval_smul]
    exact hi i he ht hu le

theorem clipped (center : r • P - e = r • Q) (fin : g x k ≠ ⊤) :
    ∑ i, Q.curv i * (∫ t in (0:ℝ)..2, path[i] t) ≤ (g x k).toReal := by
  let clip := k ⊓ B[(2:ℝ)]
  let Z := fun (i : m.Index) t => Y i t ⊓ H i.val (t+(2*Q.eval i.val-P.eval i.val)) x
  let err : Curve m := Curve.valueEquiv.symm fun i => path[i] 2
  have rolls i : F.Rolls p i.val (Z i) := by
    refine (b i).rolls.inf ?_
    have := (F.rolls_triangle p i.val x).roll (-(2*Q.eval i.val-P.eval i.val))
    unfold roll at this
    simpa only [sub_neg_eq_add] using this
  have trail i : Trail i.val (fun t => g x (Z i t)) r (- (e-err).eval i.val) := by
    rw [Curve.eval_sub, show err.eval i.val = path[i] 2 from Curve.eval_valueEquiv_symm ..,
      neg_sub,sub_eq_add_neg,add_comm]
    exact (b i).enter _
  have seen : Reaches g clip Z P := by
    intro i
    refine g.inf_zero.mpr ⟨g.zero_trans (g.zero inf_le_left) (read i),
      g.zero (inf_le_right.trans ?_)⟩
    simpa using polygon_le_triangle p ((2:ℝ) • Q) x i
  have nn : 0 ≤ ((2:ℝ) • Q).curv := fun i => mul_nonneg (by norm_num) (concave i)
  have fu : g k B[(2:ℝ)] ≠ ⊤ :=
    ((g.mono_left sub).trans_lt (by rw [f.polygon_area nn]; exact ENNReal.ofReal_lt_top)).ne
  have sum : g x clip = g x k + g k B[(2:ℝ)] := by
    rw [← g.inf k,g.add sub inf_le_left]
  have cap := f.support rolls seen (sum.symm ▸ ENNReal.add_ne_top.mpr ⟨fin,fu⟩) trail nn
  rw [sum, ENNReal.toReal_add fin fu, sub_sub_eq_add_sub, add_sub_right_comm, center,
      real_inner_smul_left, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at cap
  have price : 2*⟪Q,err⟫ = ∑ i, Q.curv i * (2* path[i] 2) := by
    rw [← Curve.pair_eq_inner, Curve.pair, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [show err.eval i.val = path[i] 2 from Curve.eval_valueEquiv_symm .., mul_left_comm]
  have used := radial f b read sub concave pos (by norm_num : (0:ℝ) ≤ 2)
  simp only [mul_sub, Finset.sum_sub_distrib] at used
  linarith only [cap,price,used]
