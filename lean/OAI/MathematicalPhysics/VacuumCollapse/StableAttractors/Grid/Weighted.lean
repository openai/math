module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid.Decor
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleMore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobScaleControl
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid.Frame -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid.Geometry -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTest -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierOffsetAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierDist -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobScaleControlAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import Mathlib.Data.Set.Finite.List -- internal
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDSupport

-- internal

/-!
# Uniform weighted frame estimates

With Sobolev frequencies offset above the window frequency, the
frame operators are uniformly bounded to all orders, with no
grid-size loss. This also gives bounds on ordinary Sobolev spaces
with the natural polynomial loss.

We start with general auxiliary windows, with spatial derivative costs
on the order of the offset `R`; concretely we assume square-sum bounds
for their derivatives through suitable order. Both analysis and synthesis
are then controlled: at order zero by `Frame`, then recursively by
commuting differentiated fields through (in the offset norm the `R`
factor in the commutator is harmless), then by duality and interpolation.

Also: mask, coefficient-fiber helpers.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid

set_option autoImplicit false

open Torus
open scoped Real ComplexConjugate

section

variable {d : ℕ} (g : Grid d)

-- begin internal
-- Both scalar scales are weighted sequences of this form.

private structure Shape (d : ℕ) (I : Type) where
  freq : I → Z d
  rev : I → I
  inv : Function.Involutive rev
  neg i : freq (rev i) = -freq i

private abbrev fieldShape (d : ℕ) : Shape d (Z d) := ⟨id, Neg.neg, neg_neg, fun _ => rfl⟩
private abbrev tileShape : Shape d g.Idx :=
  ⟨Prod.snd, fun t => (t.1, -t.2), fun _ => Prod.ext rfl (neg_neg _), fun _ => rfl⟩

namespace Shape

variable {I J : Type} [Countable I] [Countable J]
  {R s C r : ℝ} {u : I → ℂ} {F : (I → ℂ) → J → ℂ}

private abbrev H (A : Shape d I) (R : ℝ) :=
  HScale.seq (fun i => wtR R (A.freq i)) A.rev (fun _ => one_le_wtR ..) A.inv
    (fun i => by rw [A.neg, wtR_neg])

private lemma up (A : Shape d I) (R : ℝ) :
    (A.H 1).Op s (A.H R) s id (max 1 R ^ max s 0) :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun h => ⟨h.toSq.toWtR A.freq R, trivial⟩⟩

private lemma down (A : Shape d I) (R : ℝ) :
    (A.H R).Op s (A.H 1) s id (max 1 R ^ max (-s) 0) :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun h => ⟨h.toSq.ofWtR A.freq, trivial⟩⟩

private lemma has (A : Shape d I) :
    (A.H R).Has s u ↔ (A.H 1).Has s u :=
  ⟨(A.down _).has, (A.up _).has⟩

private lemma transport (A : Shape d I) (B : Shape d J) (hR : 1 ≤ R) :
    ((A.H R).Op s (B.H R) s F C →
      (A.H 1).Op s (B.H 1) s F (C * R ^ |s|)) ∧
    ((A.H 1).Op s (B.H 1) s F C →
      (A.H R).Op s (B.H R) s F (C * R ^ |s|)) := by
  have hs : |s| = max s 0 + max (-s) 0 := (posPart_add_negPart s).symm
  have hp : 0 < R := zero_lt_one.trans_le hR
  rw [hs, Real.rpow_add hp]
  constructor
  · intro h
    have h := (B.down _).comp (h.comp (A.up _))
    rw [max_eq_right hR] at h
    exact h.mono (le_of_eq (by ring))
  · intro h
    have h := (B.up R).comp (h.comp (A.down R))
    rw [max_eq_right hR] at h
    exact h.mono (le_of_eq (by ring))

private lemma div_bd (A : Shape d I) (hR : 1 ≤ R) (h : (A.H R).Bd (s + 1) u r) :
    (A.H R).Bd s u (R⁻¹ * r) := by
  have : 0 < R := zero_lt_one.trans_le hR
  refine ⟨h.toSq.dom_weight (A.H R).one_le (by positivity) ?_, trivial⟩
  intro i
  change wtR R (A.freq i) ^ s * ‖u i‖ ≤ _ * (wtR R (A.freq i) ^ _ * ‖u i‖)
  have hp := wtR_pos R (A.freq i)
  rw [Real.rpow_add_one hp.ne', ← div_eq_inv_mul, le_div_iff₀ this, mul_right_comm]
  gcongr
  exact le_wtR ..

private def df (A : Shape d I) (i : Fin d) (u : I → ℂ) : I → ℂ :=
  fun j => Complex.I * A.freq j i * u j

omit [Countable I] in
private lemma df_norm (A : Shape d I) (i : Fin d) (j : I) :
    ‖A.df i u j‖ = |(A.freq j i : ℝ)| * ‖u j‖ := by simp [df]

private lemma df_bd (A : Shape d I) (h : (A.H R).Bd (s + 1) u r) (i : Fin d) :
    (A.H R).Bd s (A.df i u) r := by
  rw [← one_mul r]
  refine ⟨h.toSq.dom_weight (A.H R).one_le zero_le_one ?_, trivial⟩
  intro j
  change wtR R (A.freq j) ^ s * ‖A.df i u j‖ ≤ _ * (wtR R (A.freq j) ^ _ * ‖u j‖)
  have hp := wtR_pos R (A.freq j)
  erw [one_mul, df_norm, Real.rpow_add_one hp.ne', ← mul_assoc]
  gcongr
  exact (abs_apply_le_wt ..).trans (wt_le_wtR ..)

set_option backward.isDefEq.respectTransparency.types false in
private lemma raise (A : Shape d I) (hR : 1 ≤ R) (hr : 0 ≤ r)
    (h : (A.H R).Bd s u (R⁻¹ * r)) (h' : ∀ i, (A.H R).Bd s (A.df i u) r) :
    (A.H R).Bd (s + 1) u (√(d + 1) * r) := by
  refine ⟨⟨by positivity, ?_⟩, trivial⟩
  let e (s : ℝ) (u : I → ℂ) (j : I) := (wtR R (A.freq j) ^ s * ‖u j‖) ^ 2
  have he j : e (s + 1) u j = R ^ 2 * e s u j + ∑ i, e s (A.df i u) j := by
    dsimp [e]
    rw [Real.rpow_add_one (wtR_pos ..).ne', mul_right_comm, mul_pow, sq_wtR, max_eq_right hR,
      mul_add, mul_comm _ (R ^ 2), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [df_norm]
    simp only [mul_pow, sq_abs]
    ring
  intro F
  change ∑ j ∈ F, e (s + 1) u j ≤ _
  simp_rw [he]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm (t := Finset.univ)]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (h.sums F) (sq_nonneg R))
    (Finset.sum_le_sum fun i _ => (h' i).sums F)) ?_
  have hp : R ≠ 0 := (zero_lt_one.trans_le hR).ne'
  rw [← mul_pow, mul_inv_cancel_left₀ hp, mul_pow, Real.sq_sqrt (by positivity)]
  simp [add_mul, add_comm]

-- Upgrade via differentiating (with controlled commutator).

private lemma raise_op (A : Shape d I) (B : Shape d J) (hR : 1 ≤ R)
    {b : ℝ} (h : (A.H R).Op s (B.H R) s F (C * b))
    {F' : Fin d → (I → ℂ) → J → ℂ}
    (h' : ∀ i, (A.H R).Op s (B.H R) s (F' i) (C * (b * R)))
    (comm : ∀ i x, (A.H 1).Has s x → B.df i (F x) = F' i x + F (A.df i x)) :
    (A.H R).Op (s + 1) (B.H R) (s + 1) F (√(d + 1) * 2 * C * b) := by
  have hs : s ≤ s + 1 := le_add_of_nonneg_right zero_le_one
  have hp : 0 < R := zero_lt_one.trans_le hR
  refine ⟨fun hx hy => h.add (hx.lower hs) (hy.lower hs),
    fun z _ hx => h.smul z (hx.lower hs), ?_⟩
  intro x a hx
  have hb := A.div_bd hR hx
  have hn := mul_nonneg h.nonneg hx.nonneg
  rw [show √(d + 1) * 2 * C * b * a = √(d + 1) * (2 * (C * b * a)) by ring]
  apply B.raise hR (by positivity)
  · refine (h.bd hb).mono ?_
    linarith only [mul_nonneg (inv_nonneg.mpr hp.le) hn]
  intro i
  rw [comm i _ (A.has.mp hb.has)]
  refine (((h' i).bd hb).add (h.bd (A.df_bd hx i))).mono (le_of_eq ?_)
  field_simp
  ring

end Shape

private lemma field_one : (fieldShape d).H 1 = tor d := torR_one _
private lemma tile_one : g.tileShape.H 1 = g.scale := g.scaleR_one

private lemma dp_mul_fast {u v : D d} (hu : Fast u) (hv : Slow v) (i : Fin d) :
    dp i (mulD u v) = mulD (dp i u) v + mulD u (dp i v) :=
  dp_mulD i (hv.compat (hu.dp _)).symm (((hv.dp _).compat hu).symm)

private def AnalysisBounds (ψ : g.Cell → X d → ℂ) (R s C : ℝ) :=
  (torR d R).Op s (g.scaleR R) s (g.packWith ψ) C ∧
  (g.scaleR R).Op s (torR d R) s (g.unpackWith ψ) C

private lemma raise_both {ψ : g.Cell → X d → ℂ} {R s C B : ℝ}
    (hψ : ∀ c, Test (ψ c)) (hR : 1 ≤ R)
    (h : g.AnalysisBounds ψ R s (C * B))
    (h' : ∀ i, g.AnalysisBounds (fun c => pd i (ψ c)) R s (C * (B * R))) :
    g.AnalysisBounds ψ R (s + 1) (√(d + 1) * 2 * C * B) := by
  refine ⟨(fieldShape d).raise_op g.tileShape hR h.1 (fun i => (h' i).1) ?_,
    g.tileShape.raise_op (fieldShape d) hR h.2 (fun i => (h' i).2) ?_⟩
  · rw [field_one]
    intro i x hx
    funext t
    rw [Pi.add_apply, packWith, (hψ _).fc_pd, conjD_dp]
    exact congrFun (dp_mul_fast (hψ t.1).fast.conjD hx.slow i) t.2
  · rw [tile_one]
    intro i x hx
    have hx' : ((tor d).pi g.Cell).Has s (fun c k => x (c, k)) :=
      ⟨_, hx.bd.toSq, fun _ => trivial⟩
    change dp i _ = _
    unfold unpackWith
    rw [dp_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [(hψ c).fc_pd]
    exact dp_mul_fast (hψ _).fast (hx'.eval c).slow i

private lemma toR {R s C D : ℝ} {p : Torus.D d → g.Coeff} {q : g.Coeff → Torus.D d}
    (hR : 1 ≤ R)
    (hp : (tor d).Op s g.scale s p C)
    (hq : g.scale.Op s (tor d) s q D) :
    (torR d R).Op s (g.scaleR R) s p (C * R ^ |s|) ∧
    (g.scaleR R).Op s (torR d R) s q (D * R ^ |s|) :=
  ⟨((fieldShape d).transport g.tileShape hR).2 (by rwa [field_one, tile_one]),
   (g.tileShape.transport (fieldShape d) hR).2 (by rwa [field_one, tile_one])⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- Travel through levels `s → -s` (adjoint) and interpolate. -/
private lemma interp {ψ : g.Cell → X d → ℂ} {R s t C : ℝ}
    (hψ : ∀ c, Test (ψ c)) (hR : 1 ≤ R) (h : g.AnalysisBounds ψ R s C) (hst : |t| ≤ s) :
    g.AnalysisBounds ψ R t C := by
  obtain ⟨_, p⟩ := g.packWith_op hψ (-s)
  obtain ⟨_, q⟩ := g.unpackWith_op hψ (-s)
  have c := g.toR hR p q
  have e : (torR d R).mat (g.scaleR R) (g.packWith ψ) =
      HScale.adj ((g.scaleR R).mat (torR d R) (g.unpackWith ψ)) :=
    HScale.mat_adj _ fun i j => (g.packWith_pair hψ ((tor d).fast_basis j 0)
      (g.scale.fast_basis i _)).symm
  exact ⟨(h.2.improve_adj c.1 e).interp_solid_mem h.1 (abs_le.mp hst),
    (h.1.improve_adj c.2 (by rw [e, HScale.adj_adj])).interp_solid_mem h.2 (abs_le.mp hst)⟩

private lemma auxiliary_nat (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Grid d) (ψ : g.Cell → X d → ℂ), (∀ c, Test (ψ c)) →
      ∀ (R B : ℝ), 1 ≤ R → 0 ≤ B →
      (∀ w : List (Fin d), w.length ≤ n → ∀ x,
        ∑ c, ‖pds w (ψ c) x‖ ^ 2 ≤ (B * R ^ w.length) ^ 2) →
      g.AnalysisBounds ψ R n (C * B) := by
  induction n with
  | zero =>
    refine ⟨1, by norm_num, fun g ψ hψ R B hR hB h => ?_⟩
    have hb x : ∑ c, ‖ψ c x‖ ^ 2 ≤ B ^ 2 := by simpa using h [] le_rfl x
    simpa [AnalysisBounds] using
      g.toR hR (g.packWith_bessel hψ hB hb) (g.unpackWith_bessel hψ hB hb)
  | succ n ih =>
    obtain ⟨C, hC, hc⟩ := ih
    refine ⟨√(d + 1) * 2 * C, by positivity, fun g ψ hψ R B hR hB h => ?_⟩
    rw [Nat.cast_succ]
    refine g.raise_both hψ hR (hc g ψ hψ R B hR hB (fun w hw => h w (by omega))) ?_
    intro i
    apply hc _ _ (fun c => (hψ c).pd _) _ _ hR (mul_nonneg hB (zero_le_one.trans hR))
    intro w hw x
    simpa [pds_append, pds_cons, pow_succ', mul_assoc] using h (w ++ [i]) (by simpa using hw) x

-- end internal

/-- Uniform Sobolev boundedness with offset, for auxiliary windows satisfying
square-sum bounds. -/
theorem auxiliary_uniform (d : ℕ) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Grid d) (ψ : g.Cell → X d → ℂ), (∀ c, Test (ψ c)) →
      ∀ (R B : ℝ), 1 ≤ R → 0 ≤ B →
      (∀ w : List (Fin d), w.length ≤ ⌈|s|⌉₊ → ∀ x,
        ∑ c, ‖pds w (ψ c) x‖ ^ 2 ≤ (B * R ^ w.length) ^ 2) →
      (torR d R).Op s (g.scaleR R) s (g.packWith ψ) (C * B) ∧
      (g.scaleR R).Op s (torR d R) s (g.unpackWith ψ) (C * B) := /-impl-/ by
  obtain ⟨C, hC, h⟩ := auxiliary_nat (d := d) ⌈|s|⌉₊
  refine ⟨C, hC, fun g ψ hψ R B hR hB hw => ?_⟩
  exact g.interp hψ hR (h g ψ hψ R B hR hB hw) (Nat.le_ceil _)

-- begin internal

private lemma uniform_win (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Grid d) (R : ℝ), 0 ≤ R → (∀ i, g.res i ≤ R) →
      ∀ (w : List (Fin d)), w.length ≤ n → ∀ x c,
        |pds w (g.win c) x| ≤ C * R ^ w.length := by
  choose f hf h using win_pds_le (d := d)
  obtain ⟨C, hC⟩ := ((List.finite_length_le (Fin d) n).image f).bddAbove
  refine ⟨max 1 C, by positivity, fun g R hR hg w hw x c => ?_⟩
  have hf' : f w ≤ C := hC ⟨w, hw, rfl⟩
  refine (h w g c x).trans (le_trans (mul_le_mul_of_nonneg_left ?_ (hf w).le)
    (mul_le_mul_of_nonneg_right (hf'.trans (le_max_right 1 C)) (by positivity)))
  simpa using List.prod_map_le_prod_map₀ (s := w) g.res (fun _ => R)
    (fun i _ => by unfold res; positivity) (fun i _ => hg i)

private lemma square_win (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Grid d) (R : ℝ), 0 ≤ R → (∀ i, g.res i ≤ R) →
      ∀ (w : List (Fin d)), w.length ≤ n → ∀ x,
        ∑ c, ‖pds w (fun y => (g.win c y : ℂ)) x‖ ^ 2 ≤ (C * R ^ w.length) ^ 2 := by
  classical
  obtain ⟨C, hC, h⟩ := uniform_win (d := d) n
  refine ⟨√((1 + 2 * 1) ^ d) * C, by positivity, fun g R hR hg w hw x => ?_⟩
  have he c : ‖pds w (fun y => (g.win c y : ℂ)) x‖ = |pds w (g.win c) x| := by
    change ‖pds w (fun y => Complex.ofRealCLM (g.win c y)) x‖ = _
    rw [pds_clm _ _ (CAt.lower (g.win_smooth c).contDiffAt le_top)]
    simp
  simp_rw [he]
  let s := Finset.univ.filter fun c => x ∈ tsupport (g.win c)
  have hs : ∀ c ∈ s, g.center c ∈ orbit (g.box x 1) := by
    intro c hc
    obtain ⟨k, hk⟩ := g.win_tsupp c (Finset.mem_filter.mp hc).2
    refine ⟨-k, fun i => ?_⟩
    have hi := g.box_symm hk i
    rw [step_neg, Pi.add_apply, Pi.neg_apply, add_sub_right_comm, ← sub_eq_add_neg, sub_sub]
    exact hi
  rw [mul_assoc, mul_pow, Real.sq_sqrt (by positivity)]
  rw [← Finset.sum_subset (Finset.subset_univ s)]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (g.card_center_box x zero_le_one s hs)
      (sq_nonneg _))
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun c _ => pow_le_pow_left₀ (abs_nonneg _) (h g R hR hg w hw x c) _
  · intro c _ hc
    have hx : x ∉ tsupport (g.win c) := by simpa [s] using hc
    rw [pds_eq_zero_of_notMem_tsupport _ hx]; norm_num

/-- Allow frequencies a little above the offset at the cost of a polynomial
in the ratio; we'll use this to absorb subpower discrepancies. -/
private lemma weighted_slack (d : ℕ) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Grid d) (R E : ℝ), 1 ≤ R → 1 ≤ E →
      (∀ i, g.res i ≤ E * R) →
      (torR d R).Op s (g.scaleR R) s g.pack (C * E ^ ⌈|s|⌉₊) ∧
      (g.scaleR R).Op s (torR d R) s g.unpack (C * E ^ ⌈|s|⌉₊) := by
  obtain ⟨A, hA, ha⟩ := square_win (d := d) ⌈|s|⌉₊
  obtain ⟨B, hB, hb⟩ := auxiliary_uniform d s
  refine ⟨B * A, by positivity, fun g R E hR hE hg => ?_⟩
  rw [← packWith_eq, ← unpackWith_eq, mul_assoc]
  apply hb g _ g.win_test _ _ hR (by positivity)
  intro w hw x
  refine (ha g _ (by positivity) hg w hw x).trans ?_
  rw [mul_pow E, ← mul_assoc]
  gcongr

private lemma forget_offset {R s C : ℝ} (hR : 1 ≤ R)
    (h : (torR d R).Op s (g.scaleR R) s g.pack C ∧
      (g.scaleR R).Op s (torR d R) s g.unpack C) :
    (tor d).Op s g.scale s g.pack (C * R ^ |s|) ∧
      g.scale.Op s (tor d) s g.unpack (C * R ^ |s|) := by
  rw [← field_one, ← tile_one]
  exact ⟨((fieldShape d).transport g.tileShape hR).1 h.1,
    (g.tileShape.transport (fieldShape d) hR).1 h.2⟩

-- end internal

/-- Uniform Sobolev boundedness with offset above the window frequency. -/
theorem weighted_uniform (d : ℕ) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Grid d) (R : ℝ), 1 ≤ R →
      (∀ i, g.res i ≤ R) →
      (torR d R).Op s (g.scaleR R) s g.pack C ∧
      (g.scaleR R).Op s (torR d R) s g.unpack C := /-impl-/ by
  obtain ⟨C, hC, h⟩ := weighted_slack d s
  refine ⟨C, hC, fun g R hR hg => ?_⟩
  simpa using h g R 1 hR le_rfl (by simpa using hg)

/-- Removing the offset yields a polynomial loss. -/
theorem weighted_poly (d : ℕ) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Grid d) (R : ℝ), 1 ≤ R →
      (∀ i, g.res i ≤ R) →
      (tor d).Op s g.scale s g.pack (C * R ^ |s|) ∧
      g.scale.Op s (tor d) s g.unpack (C * R ^ |s|) := /-impl-/ by
  obtain ⟨C, hC, h⟩ := weighted_uniform d s
  exact ⟨C, hC, fun g R hR hg => g.forget_offset hR (h g R hR hg)⟩

theorem has_scaleR (R s : ℝ) (v : g.Coeff) :
    (g.scaleR R).Has s v ↔ g.scale.Has s v := /-impl-/ by
  rw [← tile_one]
  exact g.tileShape.has

theorem maskR_op (R s : ℝ) (A : Set g.Idx) :
    (g.scaleR R).Op s (g.scaleR R) s (g.mask A) 1 := /-impl-/ by
  refine ⟨fun _ _ => A.indicator_add .., fun z x _ => A.indicator_smul (fun _ => z) x, ?_⟩
  intro x r hx
  rw [one_mul]
  refine ⟨hx.toSq.dom (g.scaleR R).one_le ?_, trivial⟩
  intro t
  change ‖A.indicator x t‖ ≤ ‖x t‖
  change g.Idx at t
  by_cases t ∈ A <;> simp [*]

theorem mask_op (s : ℝ) (A : Set g.Idx) : g.scale.Op s g.scale s (g.mask A) 1 := /-impl-/ by
  rw [← scaleR_one]
  exact g.maskR_op ..

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem has_scaleR_pi (R s : ℝ) (v : ι → g.Coeff) :
    ((g.scaleR R).pi ι).Has s v ↔ (g.scale.pi ι).Has s v := /-impl-/ by
  simp only [HScale.pi_has_finite, has_scaleR]

/-- Fiber norm squares sum to coefficient norm squared. -/
theorem sum_fiber {s : ℝ} {v : ι → g.Coeff} (hv : (g.scale.pi ι).Has s v) :
    HasSum (fun t => (wt t.2 ^ s) ^ 2 * ∑ i, ‖g.fiber v t i‖ ^ 2)
      ((g.scale.pi ι).norm s v ^ 2) := /-impl-/ by
  rw [hv.pi_norm_sq, tsum_fintype]
  simp_rw [Finset.mul_sum, ← mul_pow]
  apply hasSum_sum
  intro i _
  rw [HScale.norm_sq]
  exact (hv.eval i).summable.hasSum

theorem maskVR_op (R s : ℝ) (A : Set g.Idx) :
    ((g.scaleR R).pi ι).Op s ((g.scaleR R).pi ι) s (g.maskV A) 1 := /-impl-/
  (g.maskR_op R s A).pi _

theorem maskV_op (s : ℝ) (A : Set g.Idx) :
    (g.scale.pi ι).Op s (g.scale.pi ι) s (g.maskV A) 1 := /-impl-/
  (g.mask_op s A).pi _

theorem pair_maskV (A : Set g.Idx) (u v : ι → g.Coeff) :
    (g.scale.pi ι).pair (g.maskV A u) v = (g.scale.pi ι).pair u (g.maskV A v) := /-impl-/ by
  refine tsum_congr ?_
  rintro ⟨i, t⟩
  change conj (A.indicator (u i) t) * v i t = conj (u i t) * A.indicator (v i) t
  change g.Idx at t
  by_cases t ∈ A <;> simp [*]

omit [Fintype ι] in
theorem fiber_diagV (a : g.Idx → Matrix ι κ ℂ) (v : κ → g.Coeff) (t) :
    g.fiber (g.diagV a v) t = (a t).mulVec (g.fiber v t) := /-impl-/
  rfl

end

open scoped Dominance

variable {d : ℕ} (g : ℋ (Grid d)) {G : Gauge} {R : ℋ ℝ}

-- begin internal

private lemma witness (hR : Ev (1 ≤ R)) (hg : ∀ i, G.Dom (g.res i) R) (s : ℝ) :
    ∃ C : ℋ ℝ, G.Dom C 1 ∧ Ev (
      (torR d R).Op s (g.scaleR R) s g.pack C ∧ (g.scaleR R).Op s (torR d R) s g.unpack C) := by
  obtain ⟨C, _, h⟩ := weighted_slack d s
  let E : ℋ ℝ := 1 + (∑ i, g.res i) / R
  have hsum : G.Dom (∑ i, g.res i) R := Gauge.Dom.sum _ fun i _ => hg i
  have he : G.Dom E 1 := by unfold E; dominance only [hsum, hR]
  refine ⟨C * E ^ ⌈|s|⌉₊, by dominance only [he], ?_⟩
  refine hR.mono fun hr => ?_
  have hp : 0 < R := zero_lt_one.trans_le hr
  have hn (i) : 0 ≤ g.res i := by unfold res; positivity
  apply h _ _ _ hr
  · exact le_add_of_nonneg_right (div_nonneg (Finset.sum_nonneg fun i _ => hn i) hp.le)
  · intro i
    dsimp only [E]
    rw [add_mul, one_mul, div_mul_cancel₀ _ hp.ne']
    exact (Finset.single_le_sum (fun i _ => hn i) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left hp.le)

-- end internal

/-- Gauge formulation: analysis bounded with offset. -/
theorem pack_opR (hR : Ev (1 ≤ R)) (hg : ∀ i, G.Dom (g.res i) R) (s : ℝ) :
    G.Op (torR d R) s (g.scaleR R) s g.pack 1 := /-impl-/ by
  obtain ⟨C, hC, h⟩ := witness g hR hg s
  exact ⟨C, hC, h.mono fun h => h.1⟩

theorem pack_op_poly (hR : Ev (1 ≤ R)) (hg : ∀ i, G.Dom (g.res i) R) (s : ℝ) :
    G.Op (tor d) s (g.scale) s g.pack (R ^ |s|) := /-impl-/ by
  obtain ⟨C, hC, h⟩ := witness g hR hg s
  exact ⟨C * R ^ |s|, by dominance only [hC], (hR.and h).mono fun h =>
    (forget_offset g h.1 h.2).1⟩

/-- Gauge formulation: synthesis bounded with offset. -/
theorem unpack_opR (hR : Ev (1 ≤ R)) (hg : ∀ i, G.Dom (g.res i) R) (s : ℝ) :
    G.Op (g.scaleR R) s (torR d R) s g.unpack 1 := /-impl-/ by
  obtain ⟨C, hC, h⟩ := witness g hR hg s
  exact ⟨C, hC, h.mono fun h => h.2⟩

theorem unpack_op_poly (hR : Ev (1 ≤ R)) (hg : ∀ i, G.Dom (g.res i) R) (s : ℝ) :
    G.Op (g.scale) s (tor d) s g.unpack (R ^ |s|) := /-impl-/ by
  obtain ⟨C, hC, h⟩ := witness g hR hg s
  exact ⟨C * R ^ |s|, by dominance only [hC], (hR.and h).mono fun h =>
    (forget_offset g h.1 h.2).2⟩

variable {ι : Type} [Countable ι]

theorem packV_opR (hR : Ev (1 ≤ R)) (hg : ∀ i, G.Dom (g.res i) R) (s : ℝ) :
    G.Op ((torR d R).pi ι) s ((g.scaleR R).pi ι) s g.packV 1 := /-impl-/ by
  exact (pack_opR g hR hg s).pi ι

theorem packV_op_poly (hR : Ev (1 ≤ R)) (hg : ∀ i, G.Dom (g.res i) R) (s : ℝ) :
    G.Op ((tor d).pi ι) s ((g.scale).pi ι) s g.packV (R ^ |s|) := /-impl-/ by
  exact (pack_op_poly g hR hg s).pi ι

theorem unpackV_opR (hR : Ev (1 ≤ R)) (hg : ∀ i, G.Dom (g.res i) R) (s : ℝ) :
    G.Op ((g.scaleR R).pi ι) s ((torR d R).pi ι) s g.unpackV 1 := /-impl-/ by
  exact (unpack_opR g hR hg s).pi ι

theorem unpackV_op_poly (hR : Ev (1 ≤ R)) (hg : ∀ i, G.Dom (g.res i) R) (s : ℝ) :
    G.Op ((g.scale).pi ι) s ((tor d).pi ι) s g.unpackV (R ^ |s|) := /-impl-/ by
  exact (unpack_op_poly g hR hg s).pi ι

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid
