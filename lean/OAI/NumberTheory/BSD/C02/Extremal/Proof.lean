module

public import OAI.NumberTheory.BSD.C02.Extremal.API
public import OAI.NumberTheory.BSD.C02.Pair.API
import OAI.NumberTheory.BSD.C02.Extremal.Asymptotic
import OAI.NumberTheory.BSD.C02.Extremal.Excess
import OAI.NumberTheory.BSD.C02.Extremal.Reading
import OAI.NumberTheory.BSD.C02.Extremal.WebExp
import OAI.NumberTheory.BSD.C02.PriceSpace.Algebra
import OAI.NumberTheory.BSD.C02.Assign.Core
import OAI.NumberTheory.BSD.C02.Assign.Palette
import OAI.NumberTheory.HeckeWeil.AR.Displ
import OAI.NumberTheory.HeckeWeil.AR.ProductProof
import OAI.NumberTheory.HeckeWeil.AR.Revaluation

/-! # Moment proof -/

noncomputable section
namespace OAI.NumberTheory.BSD.C02.Extremal

open HeckeWeil AR G G.Optics

variable {I : Type 1} {K S : Type} [Field K] {a : Atmos I K} {C F : Catalog S}
  [CharZero K] [a.Air] (W : WOps a F) [WCore W]
  {A D : Row I} (h : Row.Match a.U A D) {r : Rack F}

local notation "p" => Row.prop a.U A D
local notation "q" => Row.prop a.U D A

/-- The diagonal used to prove grading via modularity. -/
lemma diagonal (z : W r (A+D)) :
    ∃ x y, z ⊓ W.sum h x y = W.sum h x (W.res h z) ∧
      z ⊔ W.sum h x y = W.sum h (W.pr h z) y := by
  let x := W.res₁ h z
  let y := W.pr₂ h z
  have e : W.sum h x (W.res h z) = z ⊓ W.sum h x y := by
    refine (bt_tight _).eq_of_len (bt_tight _) (le_inf (W.sum_res_le ..)
      (W.sum_mono h le_rfl (W.res_le_pr₂ ..))) ?_
    rw [WCore.len_grade h (z ⊓ _), WCore.len_sum]
    refine add_le_add
      (mul_le_mul_of_nonneg_left (len_mono ?_) (Row.prop_pos ..).le)
      (mul_le_mul_of_nonneg_left (len_mono (W.res_mono h inf_le_left)) (Row.prop_pos ..).le)
    exact (W.pr_mono h inf_le_right).trans_eq (W.pr_sum ..)
  refine ⟨x, y, e.symm, (bt_tight _).eq_of_len (bt_tight _)
    (sup_le (W.le_sum_pr ..) (W.sum_mono h (W.res₁_le_pr ..) le_rfl)) ?_⟩
  have m := len_val z (W.sum h x y)
  rw [← e, WCore.len_grade h z, WCore.len_sum, WCore.len_sum] at m
  rw [WCore.len_sum]
  linarith only [m]

/-- Probe before normalization (valuation entry). -/
def half {s : Rack F} {B : Row I} (u v : W s B) (x : W r A) :=
  (dist (W.ten u (W.o r A)) (W.ten v x) ^ 2 - dist u v ^ 2 - dist 0 x ^ 2) / 2

lemma half_sum {s : Rack F} {B : Row I} (u v : W s B) (x : W r A) (y : W r D) :
    half W u v (W.sum h x y) = p * half W u v x + q * half W u v y := by
  have e (u v : W (s*r) (B*(A+D))) :
      dist u v = dist (W.perm (Row.prodSum B A D) u) (W.perm (Row.prodSum B A D) v) :=
    (WCore.dist_act (.perm a (Row.prodSum B A D)) u v).symm
  unfold half WOps.o
  rw [← W.sum_zero r h, e, WAlgebra.ten_sum, WAlgebra.ten_sum, WCore.dist_sq_sum,
    WCore.dist_sq_sum, Row.prop_mul_left, Row.prop_mul_left]
  linear_combination dist u v ^ 2 / 2 * h.prop_add

variable [Nonempty I]

/-- Curried version of a reading at W. -/
structure Dial where
  Y : Web (RowWeb.frame I F)
  [lat : Lat Y]
  [tight : AllTight Y]
  f {r : Rack F} {A : Row I} : W r A → Y (r, A)
  continuous {r : Rack F} {A : Row I} : Continuous (f (r := r) (A := A))
  ten {r s : Rack F} {A B : Row I} (x : W r A) (y : W s B) : f (W.ten x y) = f x ⊗ᵍ f y
  zero {r : Rack F} {A : Row I} : f (0 : W r A) = 0
  sh {r : Rack F} {A : Row I} (x : W r A) (t : ℝ) : f (shift x t) = shift (f x) t
  inf {r : Rack F} {A : Row I} (x y : W r A) : f (x ⊓ y) = f x ⊓ f y
  sup {r : Rack F} {A : Row I} (x y : W r A) : f (x ⊔ y) = f x ⊔ f y
  call_le {r : Rack F} {A : Row I} (x y : W r A) (t : ℝ) : call (f x) (f y) t ≤ 2 * call x y t

attribute [local instance] Dial.lat Dial.tight

variable {W} (P : Dial W)

lemma Dial.mono : Monotone (P.f (r := r) (A := A)) :=
  fun _ _ h => inf_eq_left.mp ((P.inf ..).symm.trans (congrArg P.f (inf_eq_left.mpr h)))

def UsesProbe : Prop :=
  ∃ (s : Rack F) (B : Row I) (u v : W s B) (M : ℝ), 0 < M ∧
    ∀ {r : Rack F} {A : Row I} (x : W r A), M * len (P.f x) = half W u v x

lemma grade (hp : UsesProbe P) (z : W r (A+D)) :
    len (P.f z) = p * len (P.f (W.pr h z)) + q * len (P.f (W.res h z)) := by
  have sum (x : W r A) (y : W r D) :
      len (P.f (W.sum h x y)) = p * len (P.f x) + q * len (P.f y) := by
    obtain ⟨s, B, u, v, M, hM, e⟩ := hp
    apply mul_left_cancel₀ hM.ne'
    rw [e, half_sum, ← e, ← e]
    ring
  obtain ⟨x, y, e, g⟩ := diagonal W h z
  have m := len_val (P.f z) (P.f (W.sum h x y))
  rw [← P.inf, ← P.sup, e, g, sum, sum, sum] at m
  linarith only [m]

lemma grade_call (hp : UsesProbe P) (x y : W r (A+D)) (t : ℝ) :
    p * call (P.f (W.pr h x)) (P.f (W.pr h y)) t +
      q * call (P.f (W.res h x)) (P.f (W.res h y)) t ≤
      1 * call (P.f x) (P.f y) t := by
  simp only [call, gap, one_mul, ← P.sh, ← P.inf, ← W.pr_shift, ← W.res_shift]
  rw [grade h P hp y, grade h P hp (y ⊓ shift x t), mul_sub, mul_sub,
    sub_add_sub_comm]
  refine sub_le_sub le_rfl (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_left (len_mono (P.mono (le_inf
      (W.pr_mono h inf_le_left) (W.pr_mono h inf_le_right)))) (Row.prop_pos ..).le
  · rw [W.res_inf]

attribute [local instance] displAPI revalAPI productDisplAPI

lemma axis (hp : UsesProbe P) (z : W r (A+D)) (t : ℝ) :
    p * t^2 + 2 * p * t * len (P.f (W.pr h z)) ≤
      dist (P.f z) (P.f (W.sum h (shift 0 (-t)) 0))^2 := by
  have g := dist_combine (grade_call h P hp z (W.sum h (shift 0 (-t)) 0))
    (grade_call h P hp _ z)
  rw [one_mul, W.pr_sum, P.sh, P.zero, dist_sq_shift_right, Lat.rate_one, len_zero] at g
  refine le_trans ?_ g
  refine le_trans ?_ (le_add_of_nonneg_right
    (mul_nonneg (Row.prop_pos ..).le (sq_nonneg _)))
  linarith only [mul_nonneg (Row.prop_pos a.U A D).le (sq_nonneg (dist (P.f (W.pr h z)) 0))]

variable [PairAPI] {L : Panel a C} {R : Panel a F} (B : Bilateral L R) [B.Sound]
  (N : B.paint.Recovery W)
  {w : Rack C} {x : L.T w A} {y z : R.T r A}

/-- Amplify the bound on priced calls along the dial. -/
lemma priced (align : B.Aligned x y) (hz : B.Gen z) :
    MGF (P.f (N.rep y)) (P.f (N.rep z)) (fun j => B.Qr j x z) := by
  intro J hJ
  let Rel {i} (u v : P.Y i) (k : ℝ) :=
    ∃ (w : Rack C) (x : L.T w i.2) (y z : R.T i.1 i.2), B.Aligned x y ∧ B.Gen z ∧
    u = P.f (N.rep y) ∧ v = P.f (N.rep z) ∧ k = B.Qr J x z
  refine mgf_bound hJ 2 Rel ?_ ?_ ((B.effects.trend align.left hz).Qr_pos hJ).le
    ⟨w, x, y, z, align, hz, rfl, rfl, rfl⟩
  · rintro i u v k ⟨w, x, y, z, ha, hz, rfl, rfl, rfl⟩
    refine ⟨_, _, _, R.ten z z, B.effects.aligned_ten ha ha,
      (Paint.Valid.stbGen (N := B.paint)).ten hz hz, ?_, ?_, ?_⟩
    · rw [N.rep_ten ha.right ha.right, P.ten]
    · rw [N.rep_ten hz hz, P.ten]
    · exact (pow_two _).trans (B.effects.Qr_ten hJ ha.left hz ha.left hz).symm
  · rintro i u v k ⟨w, x, y, z, ha, hz, rfl, rfl, rfl⟩ t
    have cb := (P.call_le (N.rep y) (N.rep z) t).trans (mul_le_mul_of_nonneg_left
      ((N.call_le ha.right hz t).trans (B.effects.fold ha hz hJ t)) (by norm_num))
    refine (mul_le_mul_of_nonneg_left cb (Real.exp_pos _).le).trans_eq ?_
    rw [neg_div, Real.exp_neg]
    field_simp

lemma length_bound (hz : B.Gen z) :
    len (P.f (N.rep z)) ≤ len (N.rep z) := by
  have ha := B.effects.aligned_o 1 r A
  have g := (priced P B N ha hz).mean_le (Lat.rate_one _)
    (B.effects.trend ha.left hz).tendsto_exposure
  have e : len (N.rep (R.o r A)) = B.v (R.o r A) := N.len_rep ha.right
  rw [N.rep_o, len_zero] at e
  rw [N.rep_o, P.zero, len_zero, sub_zero] at g
  rw [N.len_rep hz]
  refine g.trans_eq ?_
  change _ = B.v z
  linarith only [B.effects.aligned_v ha, e]

def Average (P Q : Dial W) :=
  ∀ {r A} (x : W r A), len (P.f x) + len (Q.f x) = 2 * len x

lemma length_exact {Q : Dial W} (hav : Average P Q) (hz : B.Gen z) :
    len (P.f (N.rep z)) = len (N.rep z) := by
  linarith only [length_bound P B N hz, length_bound Q B N hz, hav (N.rep z)]

variable {V : WOps a C} [WCore V] {E : B.op.paint.Recovery V}

/-- Probe projection lengths by moving along a priced axis. -/
lemma pr_bound (left : Tested B.op E) (hp : UsesProbe P) {Q : Dial W}
    (hav : Average P Q) {z : R.T r (A+D)} (hz : B.Gen z) :
    len (P.f (W.pr h (N.rep z))) ≤ len (W.pr h (N.rep z)) := by
  obtain ⟨c, hc⟩ := reading_bound B N left 1 hz
  apply (mul_le_mul_iff_right₀ (mul_pos (by norm_num : (0:ℝ) < 2) (Row.prop_pos a.U A D))).mp
  by_contra! g
  have big {x y : ℝ} (g : x < y) (k : ℝ) : ∃ t, 0 ≤ t ∧ k < t * (y-x) := by
    obtain ⟨t, ht⟩ := exists_gt (max 0 (k / (y-x)))
    rw [max_lt_iff, div_lt_iff₀ (sub_pos.mpr g)] at ht
    exact ⟨t, ht.1.le, ht.2⟩
  obtain ⟨t, ht, g⟩ := big g (dist (N.rep z) 0^2 + c)
  have ha := B.effects.aligned_o 1 r A
  have hs := B.effects.aligned_shift ha (-t)
  have hd := B.effects.aligned_o 1 r D
  have hy := B.effects.aligned_sum h hs hd
  have bnd := hc hy (Lat.rate_one _) (priced P B N hy hz)
    (by rw [length_exact P B N hav hz, length_exact P B N hav hy.right,
       N.len_rep hy.right, N.len_rep hz]; rfl)
  rw [N.rep_sum h hs.right hd.right, N.rep_shift ha.right, N.rep_o, N.rep_o] at bnd
  rw [dist_comm, dist_comm (W.sum ..)] at bnd
  have bound := (axis h P hp (N.rep z) t).trans (bnd.trans
    (add_le_add (W.axis_upper h (N.rep z) ht) le_rfl))
  linarith only [g, bound]

include N in
lemma complete (left : Tested B.op E) (hp : UsesProbe P) {Q : Dial W}
    (hq : UsesProbe Q) (hav : Average P Q) (x : W r A) :
    len (P.f x) = len x := by
  refine N.induct (fun x => len (P.f x) = len x) ?_ ?_ ?_ x
  · intro A
    exact isClosed_eq (continuous_len.comp P.continuous) continuous_len
  · intro A D h z hz
    have hav' : Average Q P := fun x => (add_comm ..).trans (hav x)
    linarith only [hav (W.pr h (N.rep z)), pr_bound h P B N left hp hav hz,
      pr_bound h Q B N left hq hav' hz]
  · intro A D h z hz hpr
    rw [grade h P hp z, WCore.len_grade h z, hpr] at hz
    exact mul_left_cancel₀ (Row.prop_pos ..).ne' (add_left_cancel hz)


section Convert

omit [PairAPI] in
def toDial (R : Reading W.toRowWeb.web) : Dial W where
  Y := R.Y
  f {r A} := R.f (A := (r, A))
  continuous {r A} := R.continuous (r, A)
  ten {r s A B} := R.map_ten (A := (r, A)) (B := (s, B))
  zero {r A} := R.map_zero (r, A)
  sh {r A} := R.map_shift (A := (r, A))
  inf {r A} := R.map_inf (A := (r, A))
  sup {r A} := R.map_sup (A := (r, A))
  call_le {r A} := R.call_le (A := (r, A))

omit [PairAPI] in
lemma dial_probe {R : Reading W.toRowWeb.web} (h : R.Probed) :
    UsesProbe (toDial R) := by
  obtain ⟨⟨r, A⟩, u, v, M, hm, e⟩ := h
  exact ⟨r, A, u, v, M, hm, fun {r A} => e (B := (r, A))⟩

lemma tested : Tested B N :=
  fun ha hz => priced (toDial (Reading.id _)) B N ha hz

include N in
lemma center (left : Tested B.op E) : TrivialCenter W.toRowWeb.web := by
  apply center_by_readings
  rintro R S hr hs hav ⟨r, A⟩ x
  exact complete (toDial R) B N left (dial_probe hr) (dial_probe hs)
    (fun {r A} => hav (A := (r, A))) x

lemma moment (left : Tested B.op E) : B.Moment N where
  mgf ha hz _ hj := tested B N ha hz _ hj
  jet_lim := jet_limit B N left (tested B N)
  jet_bound := jet_bound B N left
  sq {r s A A'} x x' y y' := by
    have := center B N left
    exact @dist_sq_ten_dev (RowWeb.frame I F) (r, A) (s, A') W.toRowWeb.web _ x x' (center_dev _) (center_dev _) y y'

end Convert

public theorem result [RecoveryAPI] : MomentAPI := by
  constructor
  intro I K S _ a C F L R _ _ B _ W _ N
  obtain ⟨i, _⟩ := Filter.nonempty_of_mem (f := (a.U : Filter I)) Filter.univ_mem
  have : Nonempty I := ⟨i⟩
  obtain ⟨V, _, ⟨E⟩⟩ := RecoveryAPI.exists_recovery B.op.paint
  exact moment B N (tested B.op E)

end OAI.NumberTheory.BSD.C02.Extremal
