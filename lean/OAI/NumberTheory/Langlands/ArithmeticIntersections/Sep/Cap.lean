module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Charge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Fits
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Factory
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.CostAPI
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.LMS.Embedding
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Quoting simultaneous apartment lines

Cost rules and zero-cost tests, graph bounds, and the metric and
centering laws of candidates.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Filter
open scoped Ac
set_option autoImplicit false

lemma fee_scale {ι : Type*} [Fintype ι] (w : Finset ι → ℝ) (v : ι → ℝ)
    {r : ℝ} (hr : 0 < r) : fee w (fun i => r * v i) = r * fee w v := by
  have l t : low (fun i => r * v i) t = low v (r⁻¹ * t) := by
    ext; simp [lt_inv_mul_iff₀ hr]
  simp_rw [fee, l]
  simpa [abs_of_pos hr] using
    MeasureTheory.Measure.integral_comp_mul_left (fun t => w (low v t)) r⁻¹

variable {F B : Type} [Field F] [NumberField F] {s : Assay F B} {U : Ultrafilter ℕ+}

namespace Floor

lemma small_charge (c : s.CostLaw U) {A : Row s.C} {ι : Type*} [Fintype ι]
    (W : Frame A ι) (h : ∀ k, s.Small (W.piece k).out) (u : ι → ℝ) :
    c.rules.charge W u = 0 := by
  have hr (t : Finset ι) : c.rules.rate W t = 0 := by
    rcases t.eq_empty_or_nonempty with rfl|ne
    · exact c.rules.rate_empty W
    obtain ⟨p,e,hp⟩ := W.collapse (fun _ p => s.Small p.out) h
      (fun _ _ _ h k => h.lift k) ne
    rw [CostRules.rate, ← e, CostRules.wt_e,
      c.zero_of_small p.proj hp, zero_div]
  simp [CostRules.charge, fee, hr]

variable [DecorKit] {S : LMS s.fabric.C} (X : Floor s S)
variable {A D : Row (decor S).C}

def lift (x : ∀ i, ℝ → X.system i A) (i) (t) := X.view i (x i t)

/-- Candidate quote. -/
structure Cap (c : s.CostLaw U) (x : ∀ i, ℝ → X.system i A) (b : ℝ) : Prop where
  zero (i) : x i 0 = 0
  bound : ∃ (ι : Type) (_ : Fintype ι) (W : Frame (s.plain A) ι) (u : ι → ℝ),
    Fits X.T W u (X.lift x) ∧ c.rules.charge W u ≤ b

variable {X} {c : s.CostLaw U}

namespace Cap
variable {x : ∀ i, ℝ → X.system i A} {b : ℝ}

lemma nonneg (h : X.Cap c x b) : 0 ≤ b := by
  obtain ⟨_,_,_,_,_,g⟩ := h.bound
  exact (c.rules.charge_nonneg ..).trans g

lemma dilate (h : X.Cap c x b) (r : ℝ) (hr : 0 < r) :
    X.Cap c (fun i t => x i (r * t)) (r * b) := by
  obtain ⟨ι,_,W,u,f,g⟩ := h.bound
  refine ⟨fun i => by rw [mul_zero, h.zero], ι, _, W, fun k => r * u k, f.scale r, ?_⟩
  rw [CostRules.charge, fee_scale _ _ hr]
  exact mul_le_mul_of_nonneg_left g hr.le

lemma mul {y : ∀ i, ℝ → X.system i D} {a : ℝ} (h : X.Cap c x b) (k : X.Cap c y a) :
    X.Cap c (fun i t => (X.system i).mul (x i t) (y i t)) (b + a) := by
  obtain ⟨ι,_,W,u,f,g⟩ := h.bound
  obtain ⟨κ,_,R,v,f',g'⟩ := k.bound
  exact ⟨fun i => by rw [h.zero, k.zero, LMS.mul_zero_zero],
    ι × κ, _, W.mul R, fun k => u k.1 + v k.2, f.mul f',
    (c.rules.charge_mul W R u v).trans (add_le_add g g')⟩

lemma dist_square (h : X.Cap c x b) (i) (t) :
    dist ((X.system i).mul (x i t) (x i t)) 0 ^ 2 =
    2 * dist (x i t) 0 ^ 2 + 2 * rk (x i t) ^ 2 := by
  obtain ⟨_,_,_,_,f,_⟩ := h.bound
  have e := (f.run (fun _ => True) (fun _ => trivial)).dist_mul i t 0
    (X.lift x i t) (X.lift x i 0)
  unfold lift at e
  rw [h.zero] at e
  change dist ((X.system i).mul _ _) ((X.system i).mul (0 : X.system i A) 0)^2 =
    dist (x i t) 0 ^ 2 + dist (x i t) 0 ^ 2 + 2 * rk (x i t) * rk (x i t) at e
  rw [LMS.mul_zero_zero] at e
  linarith only [e]

open BTMetric

lemma candidate (h : X.Cap c x b) : Candidate X.system x := by
  obtain ⟨ι,_,W,u,f,_⟩ := h.bound
  refine ⟨h.zero, ?_, ?_, ?_⟩
  · intro i t s _ _
    rw [← h.zero i]
    exact (f.run (fun _ => True) (fun _ => trivial)).ray ..
  · obtain ⟨H,hH⟩ := (Set.finite_range (fun k => |u k|)).bddAbove
    refine ⟨H, fun i t ht => ?_⟩
    rw [← h.zero i]
    exact (f.run (fun r => |r| ≤ H) (fun k => hH ⟨k,rfl⟩)).range _ _ _ ht (fun _ => id)
  · intro i t _
    rw [LMS.Centered, LMS.shift_mul_shift, dist_shift_left_sq, dist_shift_left_sq,
      LMS.mass, LMS.mass, LMS.rk_mul, LMS.rk_zero, LMS.rk_zero, h.dist_square]
    ring

end Cap

open LMS
variable (X)

omit [NumberField F] in
lemma test_raw (m : Test A) :
    ∃ (ι : Type) (_ : Fintype ι) (W : Frame (s.plain A) ι) (u : ι → ℝ),
      Fits X.T W u (X.lift (fun i => m.path (X.system i))) ∧
      ∀ k, s.Small (W.piece k).out := by
  induction m with
  | zero A =>
    refine ⟨Unit, _, .single _, fun _ => 0,
      Fits.stationary (fun i => X.view i (0 : X.system i A)) ?_, fun _ => s.small_aid⟩
    intro i j
    change rk (X.emb i _) = rk (X.emb j _)
    rw [Embedding.rk_map, Embedding.rk_map]
  | shift _ r ih =>
    obtain ⟨ι,_,W,u,f,h⟩ := ih
    exact ⟨ι, _, W, fun k => u k + r, f.speed r, h⟩
  | sum e _ _ a b =>
    obtain ⟨ι,_,W,u,f,h⟩ := a
    obtain ⟨κ,_,R,v,g,k⟩ := b
    refine ⟨ι ⊕ κ, _, W.sum R (s.plainSame e), Sum.elim u v, f.sum g (s.plainSame e), ?_⟩
    rintro (i|j)
    · exact s.small_fst.seq (h i)
    · exact s.small_snd.seq (k j)
  | act e _ a =>
    obtain ⟨ι,_,W,u,f,h⟩ := a
    exact ⟨ι, _, W.act (s.plainIso e), u, f.act (s.plainIso e),
      fun i => (s.small_plainArrow e.inv).seq (h i)⟩

variable (c)
lemma cap_test (m : Test A) : X.Cap c (fun i => m.path (X.system i)) 0 := by
  obtain ⟨ι,_,W,u,f,h⟩ := X.test_raw m
  exact ⟨fun _ => m.path_at_zero _, ι, _, W, u, f, (small_charge c W h u).le⟩

omit [NumberField F] in
private lemma fits_axis (E : Row s.C) :
    Fits X.T (.single E) (fun _ => 1) (fun _ t => shift 0 t) := by
  intro _
  exact ⟨fun _ => 0, fun _ _ => by simp, fun i t => by rw [mul_one]; exact Slot.full_matches _⟩

lemma cap_graph (a : Decor.Blank A) (d : Decor.Blank D) (h : A.Same D)
    (f : Mor (s.plain A).obj (s.plain D).obj) (b : ℝ) (hb : 0 ≤ b)
    (bound : ∀ᶠ K in U, ∀ (σ : F →+* ℂ) i j, ‖σ (s.ev f K i j)‖ ≤ Real.exp (b * K.val)) :
    X.Cap c (X.graph h f) (A.dim * b / h.sum.dim) := by
  let e := s.plainSame h
  let W := ((Frame.single _).sum (.single _) e).act (.shear e f)
  let u : Unit ⊕ Unit → ℝ := Sum.elim (fun _ => 1) (fun _ => 0)
  refine ⟨?_, _, _, W, u, ?_, ?_⟩
  · intro i
    apply X.view_injective i
    dsimp only
    rw [X.view_zero' i (a.sum d h)]
    change graphRay (X.T i) e f 0 = 0
    simp [graphRay]
  · have g := Fits.stationary (T := X.T)
      (fun i => (0 : X.T i (s.plain D))) (fun i j => by simp)
    exact ((X.fits_axis _).sum g e).act (.shear e f)
  change c.rules.charge W u ≤ _
  have i : ∀ k ∈ ({Sum.inr ()} : Finset _), u k = 0 := by simp [u]
  have n : ∀ k ∉ ({Sum.inr ()} : Finset _), u k = 1 := by
    rintro (⟨⟩|⟨⟩) <;> simp [u]
  rw [CostRules.charge, (c.rules.rules W).fee_binary i n, CostRules.rate,
    Frame.mask, Finset.sum_singleton, CostRules.wt_e]
  refine div_le_div_of_nonneg_right ?_ e.sum.dim_pos.le
  refine c.graph e (-f) (W.piece (.inr ())).proj ?_ (g := fun K _ => b*K.val) ?_ ?_
  · change (bip.shear (-f)).hom ≫ₐ bip.snd ≫ₐ aid _ = bip.desc (-f) (aid _)
    rw [Mor.seq_aid]
    apply bip.ext_out <;> simp [Mor.seq_add]
  · filter_upwards [bound] with K hk
    intro σ
    refine ⟨by positivity, ?_⟩
    simpa [Assay.ev_neg] using hk σ
  · refine (tendsto_const_nhds (x := b)).congr (fun K => ?_)
    have hk : (K.val : ℝ) ≠ 0 := by positivity
    simp [hk]

end Floor
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
