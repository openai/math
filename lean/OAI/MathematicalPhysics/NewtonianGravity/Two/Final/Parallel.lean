module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Session
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Parallel.Grammar.GrammarProof
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Calls
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Parallel.Program
import OAI.MathematicalPhysics.NewtonianGravity.NC.NCAlgIterate
import OAI.MathematicalPhysics.NewtonianGravity.NC.DerivativeAnalytic
import OAI.MathematicalPhysics.NewtonianGravity.Est
import Mathlib.Analysis.Calculus.MeanValue
import OAI.MathematicalPhysics.NewtonianGravity.Chart
import OAI.MathematicalPhysics.NewtonianGravity.NC.Implicit
import OAI.MathematicalPhysics.NewtonianGravity.NC.At
import OAI.MathematicalPhysics.NewtonianGravity.NC.Power
import OAI.MathematicalPhysics.NewtonianGravity.NC.List
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticBound
import OAI.MathematicalPhysics.NewtonianGravity.KickNC

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Parallel

open Renewal NC Grammar
open scoped FastNormed FastBox FastCoord

variable {d : ℕ} {m : Machine d} {D : Session m}
open Filter Metric

variable {α : Type} {C : Ctx α} {i j : α → ℕ}

/-! ### Discrete words -/

section
variable {B : ℕ} (b : 0 < B)

def digits (i j : ℕ) : List (Fin B) :=
  .ofFn (fun k : Fin i => ⟨j / B ^ (i - (k.val + 1)) % B, Nat.mod_lt _ b⟩)

lemma digits_length (i j) : (digits b i j).length = i :=
  List.length_ofFn

lemma num_digits (i j) : num (digits b i j) = j % B ^ i := by
  induction i with
  | zero => rw [digits, List.ofFn_zero, num, pow_zero, Nat.mod_one]
  | succ i ih =>
    have eq : digits b (i + 1) j =
        (⟨j / B ^ i % B, Nat.mod_lt _ b⟩ : Fin B) :: digits b i j := by
      simp only [digits, List.ofFn_succ, Fin.val_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub,
        Nat.sub_zero]
    rw [eq, num, digits_length, ih, pow_succ, Nat.mod_mul, Nat.add_comm, Nat.mul_comm]

lemma digits_runs (hi : Runs .nc C i) (bi : C.Poly i) (hj : Runs .nc C j) :
    Runs .nc C (fun a => digits b (i a) (j a)) := by
  unfold digits
  refine hi.ofFn bi (fun e _ hk => Runs.finMk
    (((hj.lift e).div ((.const B : Runs ..).pow
      ((hi.lift e).sub (hk.add (.const 1)))
      ((e.poly bi).mono (Eventually.of_forall fun _ => Nat.sub_le ..)))).mod (.const B)))

end

lemma finiteLinear {S : Type} [Finite S] [Encode S] (g : S → S → S) : LinearSize g := by
  obtain ⟨r, hr⟩ := (Set.finite_range (fun x : S => (code x).size)).bddAbove
  exact ⟨r, fun x y => (hr ⟨_, rfl⟩).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))⟩

/-- A finite-state computation, by parallel product. -/
lemma transducer {S E : Type} [Finite S] [Finite E] [Encode S] {w : α → List S}
    (hw : Runs .nc C w) (δ : E → S → E) (e : E) (P : E → Prop) :
    Runs .nc C (fun a => P ((w a).foldl δ e)) := by
  obtain ⟨_, ⟨eq⟩⟩ := Finite.exists_equiv_fin (E → E)
  let : Encode (E → E) := ⟨fun x => (eq x).val, Fin.val_injective.comp eq.injective⟩
  have hm : Runs .nc C (fun a => (w a).map (fun s e => δ e s)) :=
    hw.map (fun _ _ _ _ _ hr _ => hr.finite (fun s e => δ e s))
  let act (l : List (E → E)) (x : E) := l.foldl (fun y g => g y) x
  have h := hm.list_fold act (fun f g => g ∘ f) (fun _ => rfl)
    (fun _ _ => funext fun _ => List.foldl_append)
    (fun hf hg => (hf.pair hg).finite (fun z => z.2 ∘ z.1))
    (finiteLinear _)
  exact ((h.finite (fun f => P (f e))).congr
    (Eventually.of_forall fun _ => congrArg P List.foldl_map))

def pushEdge (h : D.Valid) (e : m.Edge) (k : Digit D) : m.Edge :=
  (D.s.sub e)[k.val]'(by rw [h.planned.length]; exact k.isLt)

/-- Atom found by following the substitution address. -/
lemma label (h : D.Valid) (w : List (Digit D)) (e) :
    (D.word w.length e)[num w]? = some (D.atom (w.foldl (pushEdge h) e)) := by
  induction w generalizing e with
  | nil => rfl
  | cons k w ih =>
    have hk : k.val < (D.s.sub e).length := (h.planned.length e).symm ▸ k.isLt
    have split := List.take_append_drop k.val (D.s.sub e)
    rw [List.drop_eq_getElem_cons hk] at split
    have len := h.flat_length w.length ((D.s.sub e).take k.val)
    rw [List.length_take_of_le hk.le] at len
    rw [List.length_cons, Session.word, num]
    beta_reduce
    rw [← split,
      List.flatMap_append, List.flatMap_cons,
      List.getElem?_append_right (len.trans_le (Nat.le_add_right ..)), len,
      Nat.add_sub_cancel_left, List.getElem?_append_left, ih]
    · rfl
    · rw [h.word_length]
      exact num_lt w

lemma runs_letter (h : D.Valid) (e) (A : Atom d)
    (hi : Runs .nc C i) (bi : C.Poly i) (hj : Runs .nc C j) :
    Runs .nc C (fun a => (D.word (i a) e)[j a]? = some A) := by
  have := h.regular.finite_edge
  have hs := transducer (digits_runs h.len_pos hi bi hj) (pushEdge h) e
    (fun f => some (D.atom f) = some A)
  refine ((hj.lt ((Runs.const D.s.len).pow hi bi)).and hs).congr
    (Eventually.of_forall fun a => propext ?_)
  rcases lt_or_ge (j a) (D.s.len ^ i a) with hlt | hge
  · have he := label h (digits h.len_pos (i a) (j a)) e
    rw [digits_length, num_digits, Nat.mod_eq_of_lt hlt] at he
    rw [he, and_iff_right hlt]
  · rw [List.getElem?_eq_none ((h.word_length _ _).trans_le hge)]
    exact iff_of_false (fun hx => hge.not_gt hx.1) (by simp)

/-! ### Direct sampling -/

lemma runs_tau_inv (D : Session m) (hi : Runs .nc C i) (bi : C.Poly i) :
    RunsR .nc C (fun a => (D.τ (i a))⁻¹) := by
  simp only [Session.τ, inv_inv]
  exact RunsR.pow_nat (by unfold Session.M; nc) hi bi

private lemma undamp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
    {x : α → E} (D : Session m) (hi : Runs .nc C i) (bi : C.Poly i)
    (hx : RunsR .nc C (fun a => damp D (i a) • x a)) : RunsR .nc C x :=
  (((runs_tau_inv D hi bi).pow 3).smul hx).congr (Eventually.of_forall fun a => by
    beta_reduce
    rw [damp, inv_pow, inv_smul_smul₀ (pow_ne_zero _ (D.τ_pos _).ne')])

namespace Certified

variable (h : Certified D)
include h

lemma chart_wide (a) :
    ∃ r > 0, DepthNC (fun i => D.chartMap i a) (D.patch ×ˢ thickening r m.disk) := by
  obtain ⟨r, hr, fast⟩ := h.fast
  refine ⟨r, hr, ?_⟩
  intro α C i x hi bi hx hxK
  apply undamp D hi bi
  exact (fast (.chart a) (digits_runs h.len_pos hi bi (.const 0)) hx hxK).fst.congr
    (Eventually.of_forall fun z => by
      change damp D _ • D.chartMap _ a (x z) = _
      rw [digits_length])

lemma runs_chart (a) :
    DepthNC (fun i => (D.anchor i a).push.f) (D.patch ×ˢ m.disk) := by
  obtain ⟨_, hr, fast⟩ := h.chart_wide a
  intro α C i x hi bi hx hxK
  exact fast hi bi hx (hxK.mono fun _ hz => ⟨hz.1, self_subset_thickening hr _ hz.2⟩)

lemma table_wide (e : m.Edge) (b) :
    ∃ r > 0, DepthNC (fun i (x : Loc d) => orient b (D.table i x.1 e) x.2)
      (D.patch ×ˢ thickening r e.K) := by
  obtain ⟨r, hr, fast⟩ := h.fast
  refine ⟨r, hr, ?_⟩
  intro α C i x hi bi hx hxK
  have err := (fast (.err e b) (digits_runs h.len_pos hi bi (.const 0)) hx hxK).fst
  exact (err.add hx.snd).congr (Eventually.of_forall fun z => by
    change error D e b _ (x z) + (x z).2 = _
    rw [digits_length, error, sub_add_cancel])

lemma runs_table (e : m.Edge) :
    DepthNC (fun i (x : Loc d) => D.table i x.1 e x.2) (D.patch ×ˢ e.K) := by
  obtain ⟨_, hr, fast⟩ := h.table_wide e false
  intro α C i x hi bi hx hxK
  exact fast hi bi hx (hxK.mono fun _ hz => ⟨hz.1, self_subset_thickening hr _ hz.2⟩)

lemma table_nc (e : m.Edge) (i) (x : Loc d) (hx : x ∈ D.patch ×ˢ e.K) :
    NCAt (fun y : Loc d => D.table i y.1 e y.2) x := by
  have err := (h.sound.ncAt (.err e false) (digits h.len_pos i 0) x hx).fst
  exact (err.add (.snd .id)).congr (Eventually.of_forall fun y => by
    change error D e false _ y + y.2 = _
    rw [digits_length, error, sub_add_cancel]
    rfl)

lemma runs_raw (e : m.Edge) {x : α → Loc d}
    (hi : Runs .nc C i) (bi : C.Poly i) (hj : Runs .nc C j)
    (hx : RunsR .nc C x) (hxK : ∀ᶠ a in C.l, x a ∈ D.patch ×ˢ e.K) :
    RunsR .nc C (fun a => raw (D.trip (i a) e) (j a) (x a)) := by
  obtain ⟨r, hr, fast⟩ := h.fast
  have sample b := fast (.path e b) (digits_runs h.len_pos hi bi hj) hx
    (hxK.mono fun _ hz => ⟨hz.1, self_subset_thickening hr e.K hz.2⟩)
  apply undamp D hi bi
  refine (RunsR.ite (hj.lt ((Runs.const D.s.len).pow hi bi))
    (sample false) (sample true)).congr (Eventually.of_forall fun a => ?_)
  beta_reduce
  split
  · rename_i hlt
    change _ • raw _ (idx _ false) _ = _
    rw [idx, num_digits, Nat.mod_eq_of_lt hlt, digits_length]
  · rename_i hge
    have len := h.toValid.trip_length (i a) e
    change _ • raw _ (idx _ true) _ = _
    rw [idx, digits_length, ← len, raw_of_ge (len.trans_le (not_lt.mp hge))]

/-! ### Scales -/

lemma runs_calibration :
    DepthNC (fun i p => D.s.factor (D.table i p)) D.patch := by
  intro α C i p hi bi hp hpK
  have probe {z : Probe m} (hz : DyadPoint z.site ∧ z.site ∈ interior z.edge.K) :
      RunsR .nc C (fun a => D.table (i a) (p a) z.edge z.site - z.site) :=
    (h.runs_table z.edge hi bi (hp.pair (hz.1.nc C))
      (hpK.mono fun _ hk => ⟨hk, interior_subset hz.2⟩)).sub (hz.1.nc C)
  have q := (probe h.planned.cal_q).fst.apply D.s.cal.axis
  have p' := (probe h.planned.cal_p).snd.apply D.s.cal.axis
  exact RunsR.add (by nc) (RunsR.mul (by nc)
    ((h.planned.coeff.nc C).mul (q.add p')))

lemma runs_scale : DepthNC D.S D.patch := by
  intro α C i p hi bi hp hpK
  unfold Session.S
  refine (NCAt.ncOn h.root.compact (fun z hz => (h.root.scale z hz).2)
    hp hpK).mul (RunsR.prod_range hi bi ?_)
  intro β C' f he j hj hjlt
  exact ((nc_M_inv D C').pow 2).mul
    ((h.runs_calibration hj ((he.poly bi).mono (hjlt.mono fun _ => Nat.le_of_lt))
      (hp.lift he) (he.tendsto.eventually hpK)).pow 2)

private lemma runs_factor : DepthNC D.factor D.patch := by
  intro α C i p hi bi hp hpK
  simp only [Session.factor, div_eq_mul_inv, ← inv_pow]
  exact (h.runs_scale hi bi hp hpK).mul ((runs_tau_inv D hi bi).pow 2)

/-- Exponential convergence: read a polynomial-depth approximation instead. -/
lemma runs_limit : NCOn D.χ D.patch := by
  obtain ⟨_, hr, M, hM, bound⟩ :=
    h.rate.bound (fun i => (pow_pos (D.τ_pos i) _).le)
  obtain ⟨n, hn⟩ :=
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually (eventually_gt_atTop M)).exists
  intro α C p hp hpK
  apply RunsR.of_approx
  intro k
  let i (a : α) := n + (C.n a + 2) ^ k
  have hi : Runs .nc C i := by unfold i; nc
  refine ⟨_, h.runs_factor hi (IsPoly.add (.const n) (IsPoly.base k)) hp hpK,
    hpK.mono fun a ha => ?_⟩
  rw [dist_comm, dist_eq_norm]
  refine ((bound (i a) _ ha).norm_le hr).trans ?_
  refine (mul_le_mul hn.le ((h.rate_le _).trans (h.τ_le _))
    (pow_nonneg (D.τ_pos _).le _) (pow_nonneg zero_le_two _)).trans ?_
  unfold i
  rw [pow_add, mul_inv, mul_inv_cancel_left₀ (pow_ne_zero _ two_ne_zero)]
  exact le_rfl

/-! ### Reading backwards

We need NC inversion at actual outputs for any allowed input. At
sufficiently late depths such a query goes directly to the inverse
field (on its thickened domain), by closeness of through tables to
the identity. For the finitely many early depths we use ordinary
analytic NC inversion.
-/

omit h in
lemma perm_nc {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Coord F]
    {f : E → F ≃ F} {x : E × F}
    (hf : NCAt (fun y : E × F => f y.1 y.2) x)
    (hi : (fderiv ℝ (f x.1) x.2).IsInvertible) :
    NCAt (fun y : E × F => (f y.1).symm y.2) (x.1, f x.1 x.2) := by
  have hr : NCAt (fun z : (E × F) × F => f z.1.1 z.2 - z.1.2) ((x.1, f x.1 x.2), x.2) :=
    (hf.fun_comp (x := ((x.1, f x.1 x.2), x.2))
      (f := fun z => (z.1.1, z.2)) (by nc)).sub (by nc)
  obtain ⟨_, _, hg, hs, _⟩ := hr.exists_implicit (sub_self _) (by rwa [fderiv_sub_const])
  exact hg.congr (hs.mono fun z hz =>
    (f z.1).eq_symm_apply.mpr (sub_eq_zero.mp hz))

lemma fixed_back (e : m.Edge) (j : ℕ) :
    NCOn (fun y : Loc d => (D.table j y.1 e).symm y.2)
      ((fun x => (x.1, D.table j x.1 e x.2)) '' (D.patch ×ˢ e.K)) := by
  refine NCAt.ncOn ((h.root.compact.prod (h.regular.edge e).compact).image_of_continuousOn
    (fun x hx => (NCAt.pair (.fst .id) (h.table_nc e j x hx)).continuousAt.continuousWithinAt))
    ?_
  rintro _ ⟨x, hx, rfl⟩
  have hp := (((h.safe j _ hx.1).regular e false).preserves _ hx.2).self_of_nhds
  rw [one_smul] at hp
  exact perm_nc (f := fun p => D.table j p e) (h.table_nc _ _ _ hx)
    (hp.isInvertible (isSymp_std d))

lemma late (e : m.Edge) {r : ℝ} (hr : 0 < r) :
    ∃ n, ∀ i ≥ n, ∀ x ∈ D.patch ×ˢ e.K, D.table i x.1 e x.2 ∈ thickening r e.K := by
  obtain ⟨_, hs, M, _, hm⟩ := error_bound h.toValid e false
  have ht := ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).inv_tendsto_atTop).const_mul M
  rw [mul_zero] at ht
  exact eventually_atTop.mp ((ht.eventually (gt_mem_nhds hr)).mono fun i hi x hx =>
    mem_thickening_iff.mpr ⟨x.2, hx.2, by
      rw [dist_eq_norm]
      exact ((hm i x hx).norm_le hs).trans_lt hi⟩)

variable {p : α → Param}

lemma table_iff (e : m.Edge) {x : α → PC d}
    (hi : Runs .nc C i) (bi : C.Poly i) (hp : RunsR .nc C p)
    (hx : ∀ᶠ a in C.l, (p a, x a) ∈ D.patch ×ˢ e.K) :
    RunsR .nc C x ↔ RunsR .nc C (fun a => D.table (i a) (p a) e (x a)) := by
  have forth (hx' : RunsR .nc C x) := h.runs_table e hi bi (hp.pair hx') hx
  refine ⟨forth, fun hy => ?_⟩
  obtain ⟨r, hr, back⟩ := h.table_wide e true
  obtain ⟨n, hn⟩ := h.late e hr
  let key a : Fin (n + 1) := ⟨min (i a) n, Nat.lt_succ_of_le (min_le_right ..)⟩
  have hk : Runs .nc C key := Runs.finMk (by nc)
  refine RunsR.finite_cases hk (fun k => ?_)
  let S := {a | key a = k}
  have he := Ext.on C S
  have hz := (hp.pair hy).on S
  have hk' : ∀ᶠ a in (C.on S).l, min (i a) n = k.val :=
    (C.mem_on (s := S)).mono fun _ ha => congrArg Fin.val ha
  have hs := hk'.and (he.tendsto.eventually hx)
  rcases lt_or_ge k.val n with hl | hl
  · have early := hk'.mono fun a ha => show i a = k.val by omega
    have fixed : RunsR .nc (C.on S) (fun a => (p a, D.table k.val (p a) e (x a))) :=
      hz.congr (early.mono fun a ha => by beta_reduce; rw [ha])
    have r := h.fixed_back e k fixed
      (hs.mono fun a ha => ⟨(p a, x a), ha.2, rfl⟩)
    exact r.congr (Eventually.of_forall fun a => (D.table _ (p a) e).symm_apply_apply _)
  · have r := back (hi.on S) (he.poly bi) hz (hs.mono fun a ha =>
      ⟨ha.2.1, hn (i a) (hl.trans (ha.1.symm.trans_le (min_le_left ..))) (p a, x a) ha.2⟩)
    exact r.congr (Eventually.of_forall fun a => (D.table _ (p a) e).symm_apply_apply _)

omit h in
lemma dilate {c : α → ℝ} (hc : RunsR .nc C c) (hpos : ∀ᶠ a in C.l, 1 / 2 < c a)
    (x : α → PC d) : RunsR .nc C x ↔ RunsR .nc C (fun a => dil (c a) (x a)) := by
  have pos : (0 : ℝ) < 1 / 2 := half_pos one_pos
  have he := hpos.mono fun _ ha => (pos.trans ha).ne'
  have guard : Guarded C (fun a => ‖c a‖) :=
    (Guarded.const pos).mono (hpos.mono fun _ ha => ha.le.trans (le_abs_self _))
  refine ⟨fun hx => (hc.smul hx).congr (he.mono fun _ h => (dil_apply h _).symm),
    fun hy => ((hc.inv guard).smul hy).congr ?_⟩
  filter_upwards [he] with a ha
  rw [dil_apply ha, inv_smul_smul₀ ha]

/-- Embedding, by execution of its (forward-reading) correction script.
Input known iff output known. -/
lemma embedding (q : m.Phase) {x : α → PC d}
    (hi : Runs .nc C i) (bi : C.Poly i) (hp : RunsR .nc C p)
    (hx : ∀ᶠ a in C.l, (p a, x a) ∈ D.patch ×ˢ m.disk) :
    RunsR .nc C x ↔ RunsR .nc C (fun a => D.s.emb (D.table (i a) (p a)) q (x a)) := by
  let t a := D.table (i a) (p a)
  let y l a := run (D.s.move (t a)) l (x a)
  suffices iter : ∀ l, l <+: D.s.correct q → (RunsR .nc C x ↔ RunsR .nc C (y l)) from
    (iter _ List.prefix_rfl).trans ((placementRapid (h.planned.base q)).runs _)
  intro l hl
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l j ih =>
    refine (ih ((List.prefix_append ..).trans hl)).trans ?_
    have eq : y (l ++ [j]) = fun a => D.s.move (t a) j (y l a) := by
      funext a
      unfold y
      rw [run_append]
      rfl
    rw [eq]
    rcases List.mem_cons.mp (hl.subset (List.mem_append_right _ (List.mem_singleton_self j)))
        with rfl | hj
    · exact dilate (h.runs_calibration hi bi hp (hx.mono fun _ ha => ha.1))
        (hx.mono fun a ha => (h.safe (i a) (p a) ha.1).factor.1) _
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hj
    have rb := placementRapid (h.planned.chart q r hr)
    refine (rb.runs _).trans ?_
    have read := h.table_iff r.edge (x := fun a => r.before (y l a)) hi bi hp
      (hx.mono fun a ha => ⟨ha.1, interior_subset
        (((h.safe (i a) (p a) ha.1).correct q l r false hl).1 ha.2)⟩)
    refine read.trans (Iff.trans ?_ (rb.runs _).symm)
    simp only [Scheme.move, orient_false, Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl

end Certified

/-! ### Integration

A fixed-tube integral by reuse of the exponentially long analytic iterator.
We take Riemann sums — a special case of Euler steps.
-/

section
open Set

def tick (n : ℕ) (f : ℝ → ℝ) (x : ℝ × ℝ) :=
  x + (n : ℝ)⁻¹ • ((1 : ℝ), f x.1)

def steps (n : ℕ) (f : ℝ → ℝ) (i : ℕ) : ℝ × ℝ :=
  (tick n f)^[i] 0

lemma succ (n f i) : steps n f (i + 1) = tick n f (steps n f i) :=
  Function.iterate_succ_apply' ..

lemma time (n f i) : (steps n f i).1 = (i : ℝ) / n := by
  induction i with
  | zero => rw [Nat.cast_zero, zero_div]; rfl
  | succ i ih =>
    rw [succ, tick, Prod.fst_add, Prod.smul_fst, ih, smul_eq_mul, Nat.cast_succ, add_div,
      one_div, mul_one]

variable {r M : ℝ} {n : ℕ} {f : ℝ → ℝ}

lemma range_time (hn : 0 < n) {j : ℕ} (hj : j ≤ n) : (steps n f j).1 ∈ Icc 0 1 := by
  rw [time]
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (Nat.cast_le.mpr hj)⟩

lemma step_bound (hr : 0 < r) {x : ℝ × ℝ} (h : ABound r f x.1 M) :
    ABound r (fun y => tick n f y - y) x ((n : ℝ)⁻¹ * max 1 M) := by
  have b : ABound r (fun y => f y.1) x M :=
    h.comp (f := Prod.fst) ABound.sub_center.fst hr
  have c := (ABound.const (n : ℝ)⁻¹).smul ((ABound.const (1 : ℝ)).prodMk b)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹), norm_one] at c
  simp only [tick, add_sub_cancel_left]
  exact c

lemma riemann (hr : 0 < r) (hn : 0 < n) (hf : ∀ t ∈ Icc 0 1, ABound r f t M) :
    dist (∫ t in (0 : ℝ)..1, f t) (steps n f n).2 ≤ (M / r) * (n : ℝ)⁻¹ := by
  let L := M / r
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hL : 0 ≤ L := div_nonneg ((hf _ h0).nonneg hr) hr.le
  have hn' : (0 : ℝ) < n := by positivity
  have hd t ht := ((hf t ht).analyticAt hr).differentiableAt
  have int {a b} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
      IntervalIntegrable f MeasureTheory.volume a b :=
    ContinuousOn.intervalIntegrable fun t ht =>
      have ht' : t ∈ Icc 0 1 :=
        ⟨(le_min ha.1 hb.1).trans ht.1, ht.2.trans (max_le ha.2 hb.2)⟩
      (hd t ht').continuousAt.continuousWithinAt
  suffices claim : ∀ j ≤ n,
      dist (∫ t in (0 : ℝ)..(steps n f j).1, f t) (steps n f j).2 ≤
        L * (n : ℝ)⁻¹ * (steps n f j).1 by
    have h := claim n le_rfl
    rwa [time, div_self hn'.ne', mul_one] at h
  intro j hj
  induction j with
  | zero =>
    rw [show steps n f 0 = (0,0) from rfl]
    simp only [intervalIntegral.integral_same, dist_self, mul_zero, le_refl]
  | succ j ih =>
    let a := (steps n f j).1
    let b := (steps n f (j + 1)).1
    have ha : a ∈ Icc 0 1 := range_time hn (Nat.le_of_succ_le hj)
    have hb : b ∈ Icc 0 1 := range_time hn hj
    have hba : b - a = (n : ℝ)⁻¹ := by
      dsimp only [a, b]
      rw [time, time, Nat.cast_succ, add_div, add_sub_cancel_left, one_div]
    have hab : a ≤ b := sub_nonneg.mp (hba.symm ▸ inv_nonneg.mpr hn'.le)
    have bound t (ht : t ∈ uIoc a b) : ‖f t - f a‖ ≤ L * (n : ℝ)⁻¹ := by
      rw [uIoc_of_le hab] at ht
      refine ((convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_fderiv_le hd
        (fun t ht => (hf t ht).norm_fderiv_le hr)
        ha ⟨ha.1.trans ht.1.le, ht.2.trans hb.2⟩).trans (mul_le_mul_of_nonneg_left ?_ hL)
      est [ht.1, ht.2, hba]
    have err := intervalIntegral.norm_integral_le_of_norm_le_const bound
    rw [intervalIntegral.integral_sub (int ha hb) intervalIntegrable_const,
      intervalIntegral.integral_const, abs_of_nonneg (sub_nonneg.mpr hab),
      ← dist_eq_norm, hba] at err
    have out : (steps n f (j + 1)).2 = (steps n f j).2 + (n : ℝ)⁻¹ • f a := by rw [succ]; rfl
    rw [← intervalIntegral.integral_add_adjacent_intervals (int h0 ha) (int ha hb), out]
    refine ((dist_add_add_le ..).trans (add_le_add (ih (Nat.le_of_succ_le hj)) err)).trans ?_
    rw [← mul_add, show (steps n f j).1 + _ = b from (sub_eq_iff_eq_add'.mp hba).symm]

/-- Fixed-tube integration in NC from uniform analytic bounds. -/
lemma integrate {g : α → ℝ → ℝ}
    (hr : 0 < r)
    (hg : RunsROn .nc C g (fun _ => thickening r (Icc 0 1)))
    (hb : ∀ᶠ a in C.l, ∀ t ∈ Icc 0 1, ABound r (g a) t M) :
    RunsR .nc C (fun a => ∫ t in (0 : ℝ)..1, g a t) := by
  obtain ⟨s, hs⟩ :=
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually
      (eventually_ge_atTop (M / r))).exists
  apply RunsR.of_approx
  intro k
  let N a : ℕ := 2 ^ (s + (C.n a + 2) ^ k)
  have pos a : 0 < N a := pow_pos (by decide) _
  have inv : RunsR .nc C (fun a => (N a : ℝ)⁻¹) := by
    simp only [N, Nat.cast_pow, ← inv_pow]
    nc
  have hN : Runs .nc C N := by unfold N; nc
  suffices run : RunsR .nc C (fun a => steps (N a) (g a) (N a)) by
    refine ⟨_, run.snd, hb.mono fun a h => (riemann hr (pos a) h).trans ?_⟩
    refine (mul_le_mul_of_nonneg_right hs (inv_nonneg.mpr (Nat.cast_nonneg _))).trans ?_
    dsimp only [N]
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_add, mul_inv,
      mul_inv_cancel_left₀ (pow_ne_zero _ two_ne_zero)]
    exact le_rfl
  refine RunsR.iterate_analytic_path hr hN .zero ?_
    (fun a => (N a : ℝ)⁻¹ * max 1 M) (max 1 M) ?_
  · intro β C' p he y hy hy'
    refine hy.add ((inv.lift he).smul (RunsR.pair .one (hg he hy.fst ?_)))
    filter_upwards [hy'] with b hb
    obtain ⟨i, hi, hb⟩ := hb
    exact mem_thickening_iff.mpr
      ⟨_, range_time (pos (p b)) hi.le, (le_max_left ..).trans_lt hb⟩
  · exact hb.mono fun a h => ⟨fun i hi => step_bound hr
      (h _ (range_time (pos a) hi.le)),
      (mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (pos a).ne') _).le⟩

end

/-! ### Sampling the chart scalar

We have fixed-tube access to the reduced chart. Thus derivative evaluation
along any ray is NC too. This suffices for the radial integral.
-/

open Set

def action (g : ℝ → PC d) (x : PC d) (s t : ℝ) : ℝ :=
  Prim.bil (epochPrim d).wt (g t) (fderiv ℝ g t 1) -
    s * Prim.bil 0 (t • x) x

lemma action_bound {r : ℝ} (hr : 0 < r) (M R S : ℝ) :
    ∃ B, ∀ {g : ℝ → PC d} {x : PC d} {s t : ℝ}, t ∈ Icc 0 1 →
      ‖x‖ ≤ R → ‖s‖ ≤ S → ABound r g t M → ABound (r / 2) (action g x s) t B :=
  ⟨_, fun {g x s t} ht hx hs hg =>
    have X := (ABound.const (x := t) (r := r / 2) x).mono hx
    have ht' : ABound (r / 2) (fun u => u) t (1 + r / 2) :=
      ABound.id.mono (by est [ht.1, ht.2])
    ((hg.shrink (half_le_self hr.le)).bilin (Prim.bil (epochPrim d).wt)
      ((hg.fderiv (half_lt_self hr)).clm_apply (.const 1))).sub
        (((ABound.const s).mono hs).mul ((ht'.smul X).bilin (Prim.bil 0) X))⟩

lemma bil {x y : α → PC d} (hx : RunsR .nc C x) (hy : RunsR .nc C y)
    {w : Rn d} (hw : RunsR .nc C (fun _ => w)) :
    RunsR .nc C (fun a => Prim.bil w (x a) (y a)) := by
  simp only [Prim.bil_apply]
  nc

lemma action_integral {g : α → ℝ → PC d} {x : α → PC d} {s : α → ℝ}
    {r M R S : ℝ} (hr : 0 < r) (hx : RunsR .nc C x) (hs : RunsR .nc C s)
    (hg : RunsROn .nc C g (fun _ => thickening r (Icc 0 1)))
    (hb : ∀ᶠ a in C.l, ‖x a‖ ≤ R ∧ ‖s a‖ ≤ S ∧ ∀ t ∈ Icc 0 1, ABound r (g a) t M) :
    RunsR .nc C (fun a => ∫ t in (0 : ℝ)..1, action (g a) (x a) (s a) t) := by
  obtain ⟨B, bound⟩ := action_bound (d := d) hr M R S
  refine integrate (half_pos hr) ?_ (hb.mono fun _ h t ht => bound ht h.1 h.2.1 (h.2.2 t ht))
  intro β C' p he t ht ht'
  have hwt : RunsR .nc C' (fun _ => (epochPrim d).wt) := by
    simp only [epochPrim, Prim.cut]
    nc
  have val := hg he ht (ht'.mono fun _ h =>
    thickening_mono (half_le_self hr.le) _ h)
  have jac : RunsR .nc C' (fun b => fderiv ℝ (g (p b)) (t b)) := by
    refine ht.fderiv_analytic (hg.lift he) (.const (half_pos hr)) (.const M) ?_
    filter_upwards [he.tendsto.eventually hb, ht'] with b hb ht
    obtain ⟨u, hu, hd⟩ := mem_thickening_iff.mp ht
    refine ⟨fun v hv => mem_thickening_iff.mpr ⟨u, hu, ?_⟩,
      (hb.2.2 u hu).move (by est [hd])⟩
    est [dist_triangle v (t b) u, hd, mem_ball.mp hv]
  exact (bil val (jac.clm_apply .one) hwt).sub
    ((hs.lift he).mul (bil (ht.smul (hx.lift he)) (hx.lift he) .zero))

def ray (x : Loc d) (t : ℝ) : Loc d := (x.1, t • x.2)

lemma deriv_ray (x : Loc d) (t : ℝ) : HasDerivAt (ray x) (0, x.2) t := by
  have h := (hasDerivAt_id' t).smul_const x.2
  rw [one_smul] at h
  exact (hasDerivAt_const t x.1).prodMk h

lemma along {x : Loc d} (hx : x ∈ D.patch ×ˢ m.disk) {t} (ht : t ∈ Icc (0 : ℝ) 1) :
    ray x t ∈ D.patch ×ˢ m.disk :=
  ⟨hx.1, mem_closedBall_zero_iff.mpr ((norm_smul_le ..).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (by est [ht.1, ht.2])).trans
      (mem_closedBall_zero_iff.mp hx.2)))⟩

lemma radial (f : Loc d → PC d) (x : Loc d) (s : Param → ℝ)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ f (ray x t)) :
    (∫ t in (0 : ℝ)..1, action (f ∘ ray x) x.2 (s x.1) t) =
      radialK f (.level s) (epochPrim d) x := by
  refine intervalIntegral.integral_congr ?_
  rw [uIcc_of_le zero_le_one]
  intro t ht
  have hd := ((hf t ht).hasFDerivAt.comp_hasDerivAt t (deriv_ray x t)).deriv
  simp only [action, fderiv_apply_one_eq_deriv, hd, Prim.beta, epochPrim, Prim.cut, one_smul]
  rfl

lemma ray_bound (x : Loc d) {R s : ℝ} (hx : ‖x.2‖ ≤ R) (hs : 0 < s) (t) :
    ABound s (fun u => ray x u - ray x t) t (s * R) := by
  have hR := (norm_nonneg _).trans hx
  have b := ABound.sub_center (x := t) (r := s)
  have h := (ABound.zero (F := Param)).prodMk (b.smul ((ABound.const x.2).mono hx))
  rw [max_eq_right (mul_nonneg hs.le hR)] at h
  refine h.congr ?_
  intro u _
  simp only [ray, Prod.mk_sub_mk, sub_self, sub_smul]

lemma Certified.runs_chart_K (h : Certified D) (q) :
    DepthNC (fun i => (D.anchor i q).push.K) (D.patch ×ˢ m.disk) := by
  obtain ⟨r, hr, fast⟩ := h.chart_wide q
  obtain ⟨t, ht, M, _, red⟩ := (h.pred.red q).one
  obtain ⟨_, ht', N, hN, bound⟩ :=
    h.toValid.S.bound (fun i => (pow_pos (D.τ_pos i) _).le)
  have bn i p hp : ‖D.S i p‖ ≤ N :=
    ((bound i p hp).norm_le ht').trans (mul_le_of_le_one_right hN.le
      (pow_le_one₀ (D.τ_pos i).le (D.τ_le_one i)))
  obtain ⟨s, hs, hsr, hst⟩ : ∃ s > 0, s * m.radius < r ∧ s * m.radius ≤ t := by
    have hp := h.radius_pos
    exact ⟨min (r / 2) t / m.radius, by positivity,
      by rw [div_mul_cancel₀ _ hp.ne']; est [hr],
      by rw [div_mul_cancel₀ _ hp.ne']; exact min_le_right ..⟩
  intro α C i x hi bi hx hxK
  let g a := D.chartMap (i a) q ∘ ray (x a)
  have scale := h.runs_scale hi bi hx.fst (hxK.mono fun _ ha => ha.1)
  have gh : RunsROn .nc C g (fun _ => thickening s (Icc 0 1)) := by
    intro β C' p he u hu hu'
    have y := hx.lift he
    have z : RunsR .nc C' (fun b => ray (x (p b)) (u b)) :=
      y.fst.pair (hu.smul y.snd)
    suffices incl : ∀ᶠ b in C'.l, ray (x (p b)) (u b) ∈ D.patch ×ˢ thickening r m.disk from
      fast (hi.lift he) (he.poly bi) z incl
    filter_upwards [he.tendsto.eventually hxK, hu'] with b hb hub
    obtain ⟨v, hv, hd⟩ := mem_thickening_iff.mp hub
    have bd := (ray_bound _ (mem_closedBall_zero_iff.mp hb.2) hs v).bound (u b) hd
    exact ⟨hb.1, mem_thickening_iff.mpr
      ⟨_, (along hb hv).2, (le_max_right ..).trans_lt
        (((dist_eq_norm ..).trans_le bd).trans_lt hsr)⟩⟩
  have result := action_integral hs hx.snd scale gh (hxK.mono fun a ha =>
    ⟨mem_closedBall_zero_iff.mp ha.2, bn _ _ ha.1, fun v hv =>
      (red (i a) _ (along ha hv)).comp
        ((ray_bound _ (mem_closedBall_zero_iff.mp ha.2) hs v).mono hst) ht⟩)
  exact result.congr (hxK.mono fun a ha =>
    radial (D.chartMap (i a) q) (x a) (D.S (i a)) fun v hv =>
      ((red _ _ (along ha hv)).analyticAt ht).differentiableAt)

variable {x : α → Loc d}

/-! ### Using both directions -/

-- Given either the input or the output, run both.
lemma both {y : α → PC d}
    (h : RunsR .nc C x ∨ RunsR .nc C (fun a => ((x a).1, y a)))
    (k : RunsR .nc C (fun a => (x a).1) →
        (RunsR .nc C (fun a => (x a).2) ↔ RunsR .nc C y)) :
    RunsR .nc C x ∧ RunsR .nc C (fun a => ((x a).1, y a)) := by
  rcases h with h | h
  · exact ⟨h, h.fst.pair ((k h.fst).mp h.snd)⟩
  · exact ⟨h.fst.pair ((k h.fst).mpr h.snd), h⟩

lemma backwards {t : ℕ → Trip d} {s : ℕ → Set (Loc d)}
    (h : Trip.FastOn t false s) :
    Trip.FastOn t true (fun n => (t n).go⁻¹.eval ⁻¹' s n) := by
  intro α C i x hi bi hx hm
  let y a := (t (i a)).go⁻¹.eval (x a)
  have e : (fun a => (t (i a)).go.eval (y a)) =ᶠ[C.l] x :=
    .of_forall fun _ => Arr.eval_eval_inv ..
  exact (h (x := y) hi bi (hx.elim (fun z => Or.inr (z.congr e.symm)) Or.inl) hm).flip.congr .rfl e

namespace Certified

variable (h : Certified D)
include h

lemma anchored (q) (hi : Runs .nc C i) (bi : C.Poly i) (hx : RunsR .nc C x)
    (hm : ∀ᶠ a in C.l, x a ∈ D.patch ×ˢ m.disk) :
    Trip.Anchored C (fun a => D.anchor (i a) q) x :=
  ⟨hx, hx.fst.pair (h.runs_chart q hi bi hx hm), h.runs_chart_K q hi bi hx hm⟩

/-! ### Elementary throughs -/

lemma query (e : m.Edge) {j : α → ℕ} (hi : Runs .nc C i) (bi : C.Poly i)
    (hx : RunsR .nc C x) (hm : ∀ᶠ a in C.l, x a ∈ D.patch ×ˢ e.K) (hj : Runs .nc C j) :
    Trip.Query C (fun a => D.trip (i a) e) x j := by
  have r := h.runs_raw e hi bi hj hx hm
  have k := h.runs_chart_K e.src hi bi hx
    (hm.mono fun _ ha => ⟨ha.1, h.edge_disk e ha.2⟩)
  exact ⟨fun A => runs_letter h.toValid e A hi bi hj, hx.fst.pair r.fst,
    (r.snd.add k).congr (.of_forall fun _ => sub_add_cancel _ _)⟩

lemma trip (e : m.Edge) :
    Trip.FastOn (fun i => D.trip i e) false (fun _ => D.patch ×ˢ e.K) := by
  intro α C i x hi bi hx hm
  obtain ⟨left, right⟩ := both (y := fun a => (D.trip (i a) e).go.red (x a).1 (x a).2) hx (by
    simp only [h.trip_red]
    exact fun hp => (h.table_iff e hi bi hp hm).trans ((edgeRapid h.toValid e).runs _))
  refine Trip.RunsAt.of_dstK (.of_forall fun _ => rfl) left right
    (h.runs_chart_K e.tgt hi bi right (hm.mono fun a ha => ⟨ha.1, ?_⟩)) ?_ ?_
  · change (D.trip (i a) e).go.red (x a).1 (x a).2 ∈ m.disk
    rw [h.trip_red]
    exact interior_subset ((h.safe _ _ ha.1).actual_in e ha.2)
  · exact ((Runs.const _).pow hi bi).congr (.of_forall fun _ => (h.trip_length _ _).symm)
  · intro β C' p j f hj
    exact h.query e (hi.lift f) (f.poly bi) (left.lift f) (f.tendsto.eventually hm) hj

/-! ### Links -/

omit h in
def entry (D : Session m) (b : Bool) (i) :=
  if b then D.rise i (m.port b) else D.dip i (m.port b)

omit h in
lemma entry_red (D : Session m) (b i p) :
    ((entry D b i).map b).red p = D.s.emb (D.table i p) (m.port b) := by
  cases b
  · exact D.dip_red ..
  · rw [entry, ite_eq_left rfl, Trip.map_true, D.rise_go, inv_inv, D.dip_red]

lemma entry_fast (b) :
    Trip.FastOn (entry D b) b (fun _ => D.patch ×ˢ D.q.band D.M) := by
  intro α C i x hi bi hx hm
  have disk := hm.mono fun a ha =>
    show x a ∈ D.patch ×ˢ m.disk from ⟨ha.1, h.band_disk ha.2⟩
  dsimp only [Arr.eval, Arr.f] at hx
  simp only [entry_red] at hx
  obtain ⟨left, right⟩ := both hx (fun hp => h.embedding _ hi bi hp disk)
  have first := h.anchored (m.port b) (hi.add (.const 1)) bi.succ left disk
  have last := h.anchored m.cut hi bi right (disk.mono fun _ ha =>
    ⟨ha.1, interior_subset ((h.safe _ _ ha.1).emb_in _ ha.2)⟩)
  cases b <;> exact Trip.RunsDir.empty (.of_forall fun _ => rfl)
    (.of_forall fun _ => by rw [Arr.eval, Arr.f, entry_red]) first last

lemma fast_link (b) :
    Trip.FastOn (fun i => D.link i b) b (fun _ => D.patch ×ˢ D.q.band D.M) := by
  have ne := List.length_pos_iff.mp (h.planned.link_length b).1
  cases b
  · have tour := Session.fast_tour h.toValid h.pred h.trip h.planned.send ne
    simp only [D.link_false]
    change Trip.FastOn (fun i => (entry D false i).concat false
      (D.tour i m.cut (D.s.linkPath false) m.gate)) _ _
    refine Trip.FastOn.concat (h.entry_fast false) tour (fun _ => rfl) ?_
    intro i z hz
    rw [Arr.eval, Arr.f, entry_red]
    exact ⟨hz.1, fun u e he => interior_subset
      ((h.safe i _ hz.1).link_read false u e he |>.1 hz.2)⟩
  · have tour := Session.fast_tour h.toValid h.pred h.trip h.planned.recv ne
    simp only [D.link_true]
    change Trip.FastOn (fun i => (entry D true i).concat true
      (D.tour i (m.next m.gate) (D.s.linkPath true) m.cut)) _ _
    refine Trip.FastOn.concat (h.entry_fast true) (backwards tour) (fun _ => rfl) ?_
    intro i z hz
    rw [Set.mem_preimage, Arr.eval, Arr.f, Arr.eval, Arr.f, entry_red, Arr.red_inv,
      Pi.inv_apply, h.tour_red i h.planned.recv]
    exact ⟨hz.1, fun u e he => interior_subset
      ((h.safe i _ hz.1).link_read true u e he |>.1 hz.2)⟩

end Certified
end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Parallel

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final
open Parallel

public theorem parallelSpec : ParallelSpec := by
  intro d m D valid predictive
  have h := certification valid predictive Grammar.grammarSpec
  exact ⟨h.runs_scale, h.runs_limit, h.runs_chart, h.runs_chart_K, h.trip, h.fast_link⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final
