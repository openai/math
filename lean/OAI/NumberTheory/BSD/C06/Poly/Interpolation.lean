module

public import OAI.NumberTheory.BSD.C06.Lex.DiagAffine
public import OAI.NumberTheory.BSD.C06.Poly.Defs
import OAI.NumberTheory.BSD.C06.Poly.Calc
import OAI.NumberTheory.BSD.C06.Poly.Grid
import OAI.NumberTheory.BSD.C06.Poly.Tail
import OAI.NumberTheory.BSD.AG.Widths.ProjectPull
import OAI.NumberTheory.BSD.AG.Widths.Restrict
import OAI.NumberTheory.BSD.AG.Widths.Density
import Mathlib.Tactic.LinearCombination

/-!
# Polynomial interpolation on a width tail

Assume `f` is defined on a tail of good widths and satisfies the square
second difference identities there. We prove this gives rise to a
square-affine polynomial. The proof uses a redundant generating grid,
with both discrete and subdivisible steps, to construct first an ordinary
polynomial on the real width space.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace OAI.NumberTheory.BSD.EP
open Filter Topology FMat
open scoped ComplexOrder

/-- Square second difference identities at a point. -/
@[expose] public def SqAffine (s : Scope) (f : Width → ℝ) (W : Width) : Prop :=
  ∀ ⦃p⦄, SquareStep s p → 2 * f (W + p) = f W + f (W + p + p)

variable {s : Scope} {B W p : Width} {f : Width → ℝ} {d : Dir s} {t : ℝ}

def High (s : Scope) (B W : Width) : Prop := GoodWidthIn s W ∧ B ≤ W

lemma High.add (h : High s B W) (hp : SquareStep s p) : High s B (W + p) :=
  ⟨h.1.add hp.good, h.2.trans (le_add_of_nonneg_right hp.nonneg)⟩

lemma High.add_nsmul (h : High s B W) (hp : SquareStep s p) (n : ℕ) :
    High s B (W + n • p) :=
  ⟨h.1.add (hp.good.nsmul n),
    h.2.trans (le_add_of_nonneg_right (nsmul_nonneg hp.nonneg n))⟩

def Above (s : Scope) (B : Width) (f : Width → ℝ) : Prop :=
  ∀ ⦃W⦄, High s B W → SqAffine s f W

lemma seq_affine (a : ℕ → ℝ) (ha : ∀ n, 2 * a (n+1) = a n + a (n+1+1)) (n : ℕ) :
    a n = a 0 + n * (a 1 - a 0) := by
  have step (m : ℕ) : a (m+1) - a m = a 1 - a 0 := by
    induction m with
    | zero => rfl
    | succ m ih => linear_combination ih - ha m
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    linear_combination ih + step n

lemma Above.nsmul (h : Above s B f) (hw : High s B W) (hp : SquareStep s p) (n : ℕ) :
    f (W + n • p) = f W + n * (f (W + p) - f W) := by
  have ha (k : ℕ) := h (hw.add_nsmul hp k) hp
  simpa only [zero_smul, add_zero, one_smul] using seq_affine (fun k => f (W + k • p))
    (fun k => by simp only [add_smul, one_smul, ← add_assoc]; exact ha k) n

/-! ## Admissible multiples of a grid step -/

lemma Dir.squareStep (d : Dir s) : SquareStep s d.step := by
  cases h : d.divided with
  | false =>
    obtain ⟨i, hi, _, he⟩ := d.ord h
    rw [Dir.step, he]
    exact .axis hi
  | true =>
    obtain ⟨_, hd⟩ := d.div h
    exact .two_outer hd

def Admissible (d : Dir s) (t : ℝ) : Prop :=
  ∃ (p : Width) (_ : SquareStep s p) (n m : ℕ), d.step = n • p ∧ t * n = m

lemma Admissible.natCast (d : Dir s) (n : ℕ) : Admissible d (n : ℝ) :=
  ⟨_, d.squareStep, 1, n, (one_smul ℕ _).symm, by simp⟩

lemma Admissible.zero (d : Dir s) : Admissible d 0 :=
  Nat.cast_zero (R := ℝ) ▸ natCast d 0

lemma Dir.signed (d : Dir s) (hw : GoodWidthIn s W) :
    ∃ (p : Width) (_ : SquareStep s p) (n : ℕ) (m : ℤ),
      d.step = n • p ∧ d.coeff W * n = m := by
  cases h : d.divided with
  | false =>
    obtain ⟨m, hm⟩ := d.int h hw
    exact ⟨_, d.squareStep, 1, m, (one_smul ℕ _).symm, by simp [hm]⟩
  | true =>
    obtain ⟨_, hd⟩ := d.div h
    obtain ⟨q, hq⟩ := d.rat h hw
    have hn : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
    refine ⟨_, .smul_outer hd (show 0 < 2 / (q.den : ℚ) from div_pos (by norm_num) hn),
      q.den, q.num, ?_, ?_⟩
    · rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_div_cancel₀ _ hn.ne']
      simp only [Dir.step, two_smul]
    · rw [hq]
      exact_mod_cast q.mul_den_eq_num

lemma Dir.eventually_admissible (d : Dir s) (hw : GoodWidthIn s W) :
    ∀ᶠ k : ℕ in atTop, Admissible d (d.coeff W + k) := by
  obtain ⟨p, hp, n, m, he, hr⟩ := d.signed hw
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (-d.coeff W))]
    with k hk
  have eq : (d.coeff W + k) * n = ((m + k * n : ℤ) : ℝ) := by
    rw [add_mul, hr]; push_cast; rfl
  have pos : 0 ≤ m + k * n := by
    apply (Int.cast_nonneg_iff (R := ℝ)).mp
    rw [← eq]
    exact mul_nonneg (neg_le_iff_add_nonneg'.mp hk) (Nat.cast_nonneg _)
  exact ⟨p, hp, n, _, he, eq.trans (by exact_mod_cast (Int.toNat_of_nonneg pos).symm)⟩

lemma High.step (h : High s B W) (ht : Admissible d t) : High s B (W + t • d.step) := by
  obtain ⟨p, hp, n, m, he, hr⟩ := ht
  rw [he, ← Nat.cast_smul_eq_nsmul ℝ n, smul_smul, hr, Nat.cast_smul_eq_nsmul]
  exact h.add_nsmul hp m

lemma Above.step (h : Above s B f) (hw : High s B W) (ht : Admissible d t) :
    f (W + t • d.step) = f W + t * (f (W + d.step) - f W) := by
  obtain ⟨p, hp, n, m, he, hr⟩ := ht
  rw [he, h.nsmul hw hp, ← Nat.cast_smul_eq_nsmul ℝ n, smul_smul, hr, Nat.cast_smul_eq_nsmul,
    h.nsmul hw hp, add_sub_cancel_left, ← mul_assoc t, hr]

/-! ## Auxiliary polynomials on grid coordinates -/

def LinePolynomial {V : Type} [AddCommGroup V] [Module ℝ V] (g : V → ℝ) : Prop :=
  ∀ v w, IsPolynomial (fun t : ℝ => g (v + t • w))

lemma IsPolynomial.eq_of_eventually_nat {a b : ℝ → ℝ} (ha : IsPolynomial a)
    (hb : IsPolynomial b) (h : ∀ᶠ k : ℕ in atTop, a k = b k) : ∀ t, a t = b t := by
  apply ha.eq_of_infinite hb
  apply Set.infinite_of_forall_exists_gt
  intro t
  obtain ⟨k, hk, ht⟩ := (h.and (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop t))).exists
  exact ⟨k, hk, ht⟩

section

variable {ι : Type}

lemma High.sum (h : High s B W) (D : ι → Dir s) (u : Finset ι) {r : ι → ℝ}
    (hr : ∀ i, Admissible (D i) (r i)) : High s B (W + ∑ i ∈ u, r i • (D i).step) := by
  classical
  induction u using Finset.induction_on with
  | empty => rw [Finset.sum_empty, add_zero]; exact h
  | @insert i u hi ih =>
    rw [Finset.sum_insert hi, add_comm (r i • _), ← add_assoc]
    exact ih.step (hr i)

def Fits (f : Width → ℝ) (D : ι → Dir s) (u : Finset ι) (W : Width)
    (F : (ι → ℝ) → ℝ) : Prop :=
  ∀ r, (∀ i, Admissible (D i) (r i)) → F r = f (W + ∑ i ∈ u, r i • (D i).step)

lemma Above.fits (h : Above s B f) (D : ι → Dir s) (u : Finset ι) (hw : High s B W) :
    ∃ F, Fits f D u W F ∧ Continuous F ∧ LinePolynomial F := by
  classical
  induction u using Finset.induction_on generalizing W with
  | empty =>
    exact ⟨fun _ => f W, fun _ _ => by rw [Finset.sum_empty, add_zero],
      continuous_const, fun _ _ => .const _⟩
  | @insert i u hi ih =>
    obtain ⟨F, hF, cF, lF⟩ := ih hw
    obtain ⟨G, hG, cG, lG⟩ := ih (hw.add (D i).squareStep)
    refine ⟨fun r => F r + r i * (G r - F r), ?_,
      cF.add ((continuous_apply i).mul (cG.sub cF)), ?_⟩
    · intro r hr
      dsimp only
      rw [hF r hr, hG r hr, Finset.sum_insert hi,
        add_right_comm W (D i).step,
        add_comm (r i • _), ← add_assoc]
      exact (h.step (hw.sum D u hr) (hr i)).symm
    · intro x y
      have a : IsPolynomial (fun t : ℝ => (x + t • y) i) :=
        .add (.const (x i)) (.mul .id (.const (y i)))
      exact (lF x y).add (a.mul ((lG x y).sub (lF x y)))

variable [Fintype ι] {D : ι → Dir s}

/-- Continue agreement from the positive grid at B to all high widths:
compare the positive-grid extensions at B and W on the overlap. -/
lemma Above.bridge (h : Above s B f) (hb : GoodWidthIn s B) (hd : Grid D)
    {F} (hF : Fits f D Finset.univ B F) (lF : LinePolynomial F)
    (hw : High s B W) :
    F (fun i => (D i).coeff (W - B)) = f W := by
  obtain ⟨G, hG, _, lG⟩ := h.fits D Finset.univ hw
  have hwb := hw.1.sub hb
  let r : ι → ℝ := fun i => (D i).coeff (W - B)
  have he : ∀ᶠ k : ℕ in atTop, ∀ i, Admissible (D i) (r i + k) :=
    eventually_all.mpr fun i => (D i).eventually_admissible hwb
  have ha : ∀ᶠ k : ℕ in atTop, F (r + (k : ℝ) • 1) = G (0 + (k : ℝ) • 1) := by
    filter_upwards [he] with k hk
    rw [zero_add, hF, hG]
    · simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      rw [show ∑ i, r i • (D i).step = W - B from hd hwb.toRealWidthIn,
        ← add_assoc, add_sub_cancel]
    · intro i; rw [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]; exact .natCast ..
    · intro i; rw [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]; exact hk i
  have hh := (lF r 1).eq_of_eventually_nat (lG 0 1) ha 0
  rw [zero_smul, add_zero, add_zero, hG 0 (fun i => .zero (D i))] at hh
  simpa only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] using hh

end

/-! ## The polynomial on widths -/

def SeqCont (s : Scope) (g : Width → ℝ) : Prop :=
  ∀ (V : ℕ → Width) (W : Width), (∀ n, (V n).In s) → W.In s →
    (∀ i j, Tendsto (fun n => V n i j) atTop (𝓝 (W i j))) →
    Tendsto (fun n => g (V n)) atTop (𝓝 (g W))

lemma seqCont_linear (s : Scope) (l : Width →ₗ[ℝ] ℝ) : SeqCont s l := by
  have ct (X : Width) : Continuous (fun z : ℂ => l (z • X)) := by
    have a (z : ℂ) : l (z • X) = z.re * l X + z.im * l (Complex.I • X) := by
      conv_lhs => rw [← Complex.re_add_im z]
      rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul, map_add, map_smul, map_smul]
      rfl
    rw [funext a]
    exact (Complex.continuous_re.mul continuous_const).add
      (Complex.continuous_im.mul continuous_const)
  have e (W : Width) (hw : W.In s) :
      l W = ∑ i ∈ s, ∑ j ∈ s, l (W i j • single i j 1) := by
    simp_rw [← map_sum]
    rw [Width.sum_smul_single hw]
  intro V W hv hw ht
  simp_rw [e W hw, fun n => e _ (hv n)]
  exact tendsto_finsetSum s fun i _ => tendsto_finsetSum s fun j _ =>
    ((ct _).tendsto _).comp (ht i j)

lemma Above.exists_poly (h : Above s B f) (hb : GoodWidthIn s B) :
    ∃ g, (∀ W, High s B W → g W = f W) ∧ LinePolynomial g ∧ SeqCont s g := by
  obtain ⟨ι, _, D, hd⟩ := exists_grid s
  obtain ⟨F, hF, cF, lF⟩ := h.fits D Finset.univ ⟨hb, le_rfl⟩
  refine ⟨fun W => F (fun i => (D i).coeff (W - B)), fun _ => h.bridge hb hd hF lF, ?_, ?_⟩
  · intro V W
    refine (lF (fun i => (D i).coeff (V - B)) (fun i => (D i).coeff W)).congr (fun t => ?_)
    refine congrArg F (funext fun i => ?_)
    dsimp only [Pi.add_apply, Pi.smul_apply]
    rw [← map_smul, ← map_add, sub_add_eq_add_sub]
  · intro V W hv hw ht
    refine (cF.tendsto _).comp (tendsto_pi_nhds.mpr (fun i => ?_))
    simp only [map_sub]
    exact (seqCont_linear s (D i).coeff V W hv hw ht).sub_const _

lemma LinePolynomial.shift {g : Width → ℝ} (hg : LinePolynomial g) (V : Width) :
    LinePolynomial (fun W => g (W + V)) :=
  fun X Y => (hg (X + V) Y).congr (fun _ => congrArg g (add_right_comm ..))

lemma LinePolynomial.ext_high {a b : Width → ℝ} (ha : LinePolynomial a)
    (hb : LinePolynomial b) (hB : GoodWidthIn s B)
    (h : ∀ W, High s B W → a W = b W) (hw : RealWidthIn s W) :
    a W = b W := by
  obtain ⟨ι, _, D, hd⟩ := exists_grid s
  let r : ι → ℝ := fun i => (D i).coeff (W - B)
  let v : Finset ι → Width := fun u => ∑ i ∈ u, r i • (D i).step
  have ev : v Finset.univ = W - B := hd (hw.sub hB.toRealWidthIn)
  suffices aux : ∀ (u : Finset ι) (V : Width), High s B V →
      a (V + v u) = b (V + v u) by
    simpa only [ev, add_sub_cancel] using aux Finset.univ B ⟨hB, le_rfl⟩
  classical
  intro u
  induction u using Finset.induction_on with
  | empty =>
    simpa only [v, Finset.sum_empty, add_zero] using h
  | @insert i u hi ih =>
    intro V hV
    rw [show v (insert i u) = r i • (D i).step + v u from Finset.sum_insert hi,
      ← add_assoc]
    refine (ha.shift (v u) V _).eq_of_nat (hb.shift (v u) V _) ?_ (r i)
    intro n
    rw [Nat.cast_smul_eq_nsmul]
    exact ih _ (hV.add_nsmul (D i).squareStep n)

/-! ## Affinity -/

def Along (g : Width → ℝ) (W p : Width) : Prop :=
  ∀ t : ℝ, g (W + t • p) = g W + t * (g (W + p) - g W)

lemma Above.along {g : Width → ℝ} (h : Above s B f) (hb : GoodWidthIn s B)
    (hg : ∀ W, High s B W → g W = f W) (lg : LinePolynomial g)
    (hw : RealWidthIn s W) (hp : SquareStep s p) : Along g W p := by
  intro t
  refine (lg.shift (t • p)).ext_high (b := fun V => g V + t * (g (V+p) - g V))
    (fun U V => (lg U V).add (.mul (.const _) ((lg.shift _ U V).sub (lg U V))))
    hb ?_ hw
  intro V hv
  refine (lg V p).eq_of_nat (.add (.const (g V)) (.mul .id (.const (g (V+p) - g V)))) ?_ t
  intro n
  rw [Nat.cast_smul_eq_nsmul, hg _ (hv.add_nsmul hp n), hg _ hv, hg _ (hv.add hp)]
  exact h.nsmul hv hp n

variable {g : Width → ℝ} {x : MarkRow} {c : Color}

lemma Along.zero : Along g W 0 :=
  fun _ => by simp

lemma Along.smul (h : Along g W p) (r : ℝ) : Along g W (r • p) := by
  intro t
  rw [smul_smul, h, h, add_sub_cancel_left, mul_assoc]

lemma along_realRow (cg : SeqCont s g) (hw : W.In s)
    (ha : ∀ p, SquareStep s p → Along g W p)
    (hx : RealRowIn s c x) : Along g W (outer x) := by
  obtain ⟨v, hv, tv⟩ := hx.exists_seq_good
  have tg (t : ℝ) : Tendsto (fun n => g (W + t • outer (v n))) atTop
      (𝓝 (g (W + t • outer x))) := by
    refine cg _ _ (fun n => hw.add ((In.outer (hv n).2).smul t))
      (hw.add ((In.outer hx.2).smul t)) ?_
    intro i j
    simp only [FMat.add_apply, FMat.smul_apply, outer_apply]
    exact tendsto_const_nhds.add (tendsto_const_nhds.smul ((tv i).star.mul (tv j)))
  intro t
  have tg1 := tg 1
  simp only [one_smul] at tg1
  apply tendsto_nhds_unique (tg t)
  simp_rw [fun n => ha _ (.outer (hv n)) t]
  exact tendsto_const_nhds.add (tendsto_const_nhds.mul (tg1.sub tendsto_const_nhds))

lemma along_pull (cg : SeqCont s g) (hw : W.In s)
    (ha : ∀ p, SquareStep s p → Along g W p) (hx : SqRow x) :
    Along g W (pullW (projW s) (outer x)) := by
  have hs : (projW s).In s := .proj
  rcases hx with ⟨_, hx⟩ | ⟨i, z, rfl⟩
  · rw [pullW_outer]
    exact along_realRow cg hw ha ⟨hx.vecMul .proj, hs.2.support_vecMul x⟩
  rw [square_complex_smul, pullW_smul]
  apply Along.smul
  by_cases hi : i ∈ s
  · change Along _ _ (pullW _ i.sq)
    rw [pullW_proj, (In.sq hi).restrict_eq]
    have h := (ha _ (.axis hi)).smul (2:ℝ)⁻¹
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_ofNat, inv_mul_cancel₀ (by norm_num),
      one_smul] at h
    exact h
  · have h : (projW s).rf i = 0 := by
      ext1 j
      rw [rf_apply, hs.1 hi]
      rfl
    rw [pullW_outer, i.row_vecMul, h, outer_zero]
    exact .zero

/-! ## Interpolation theorem -/

public theorem interpolate_eventually_of_sqAffine (h : ∀ᶠ W in tail s, SqAffine s f W) :
    ∀ᶠ W in tail s, interpolate s f W = f W := by
  apply interpolate_eventually
  obtain ⟨B, hb, hh⟩ := eventually_tail.mp h
  have h' : Above s B f := fun _ hw => hh _ hw.1 hw.2
  obtain ⟨g, hg, lg, cg⟩ := h'.exists_poly hb
  have hp : IsPoly (fun V => g (pullW (projW s) (projectWidth V))) := by
    constructor
    · intro V
      rw [projectWidth_projectWidth]
    intro x hx V t
    simp only [map_add, map_smul, hx.realWidth.projectWidth_eq, pullW_add, pullW_smul]
    have hr : RealWidthIn s (pullW (projW s) (projectWidth V)) := by
      rw [pullW_proj]
      exact ⟨(realWidth_projectWidth V).restrict s, .restrict⟩
    exact along_pull cg hr.2 (fun _ => h'.along hb hg lg hr) hx t
  refine ⟨Poly.mk _ hp, ?_, ?_⟩
  · intro V
    rw [Poly.mk_apply, Poly.mk_apply, pullW_proj, pullW_proj, projectWidth_restrict,
      On.restrict_eq (In.restrict (s := s))]
  · filter_upwards [eventually_goodWidthIn s, eventually_ge hb] with V hv he
    rw [Poly.mk_apply, pullW_proj, hv.toRealWidthIn.1.projectWidth_eq, hv.2.restrict_eq]
    exact hg _ ⟨hv, he⟩

/-! ## Extrapolating down to specific widths -/

public theorem zero_of_diagAffine (hw : GoodWidthIn s W) (ha : DiagAffine s W f)
    (h : ∀ᶠ V in tail s, f V = 0) : f W = 0 := by
  by_contra hn
  let S := {V | GoodWidthIn s V ∧ ∃ d, DiagonalWidthIn s d ∧ V ≤ W + d ∧ f (W + d) ≠ 0}
  have h0 : W ∈ S := ⟨hw, 0, .zero, by rwa [add_zero, and_iff_right le_rfl]⟩
  have hs : IsGrid s S := by
    refine ⟨⟨_, h0⟩, fun _ hv => hv.1, ?_⟩
    rintro V i ⟨hv, d, hd, hle, hne⟩ hi
    let p := 2 • i.sq
    have hp : DiagonalWidthIn s p := .step hi
    have hle' : V + p ≤ W + (d + p) := by
      rw [← add_assoc]
      exact add_le_add_left hle _
    refine ⟨hv.add hp.valid, ?_⟩
    by_cases he : f (W + (d + p)) = 0
    · refine ⟨_, (hd.add hp).add hp, ?_, ?_⟩
      · rw [← add_assoc]
        exact hle'.trans (le_add_of_nonneg_right hp.nonneg)
      · rw [← add_assoc, ← add_assoc]
        intro he'
        rw [← add_assoc] at he
        apply hne
        unfold p at he he'
        simpa only [he, he', add_zero, mul_zero] using (ha hd i hi).symm
    · exact ⟨_, hd.add hp, hle', he⟩
  obtain ⟨U, hu, he⟩ := eventually_tail.mp h
  obtain ⟨n, hn⟩ := ((tendsto_tail_proj s).eventually (eventually_ge (hu.sub hw))).exists
  obtain ⟨_, d, hd, hle, hne⟩ := hs.step_proj h0 n
  exact hne (he _ (hw.add hd.valid) ((sub_le_iff_le_add'.mp hn).trans hle))

public theorem Poly.diagAffine (P : Poly) (s : Scope) (W : Width) : DiagAffine s W P := by
  intro d _ i _
  change 2 * P (W + d + 2 • outer i.row) =
    P (W + d) + P (W + d + 2 • outer i.row + 2 • outer i.row)
  rw [add_assoc (W+d), ← Nat.cast_smul_eq_nsmul ℝ, ← add_smul,
    P.affine i.sqRow, P.affine i.sqRow]
  ring

public theorem interpolate_apply_of_sqAffine (h : ∀ᶠ V in tail s, SqAffine s f V)
    (hw : GoodWidthIn s W) (ha : DiagAffine s W f) :
    interpolate s f W = f W :=
  sub_eq_zero.mp <| zero_of_diagAffine hw (((interpolate s f).diagAffine s W).sub ha)
    ((interpolate_eventually_of_sqAffine h).mono fun _ => sub_eq_zero.mpr)

end OAI.NumberTheory.BSD.EP
