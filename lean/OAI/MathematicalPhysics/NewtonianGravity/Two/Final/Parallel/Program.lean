module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Session.SessionTour
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.AAll
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Parallel.Grammar
public import OAI.MathematicalPhysics.NewtonianGravity.FastCoord
import OAI.MathematicalPhysics.NewtonianGravity.KickNC
import OAI.MathematicalPhysics.NewtonianGravity.NC.At
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticBound
import OAI.MathematicalPhysics.NewtonianGravity.Est

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Parallel

open Renewal NC Grammar Set Metric
open scoped FastNormed FastBox FastCoord

variable {d : ℕ} {m : Machine d}

@[expose] public section

/-! ### Addresses (block digits, most significant first) -/

section
variable {B : ℕ}

def num : List (Fin B) → ℕ
  | [] => 0
  | k :: w => k.val * B ^ w.length + num w

lemma num_lt (w : List (Fin B)) : num w < B ^ w.length := by
  induction w with
  | nil => exact Nat.zero_lt_succ _
  | cons k w ih =>
    rw [num, List.length_cons, pow_succ']
    exact lt_of_lt_of_le (Nat.add_lt_add_left ih _) <|
      (Nat.succ_mul _ _).symm.trans_le (Nat.mul_le_mul_right _ k.isLt)

/-- The flag selects the final endpoint (true) or addressed prefix (false). -/
def idx (w : List (Fin B)) : Bool → ℕ
  | false => num w
  | true => B ^ w.length

private lemma idx_le (w : List (Fin B)) (b : Bool) : idx w b ≤ B ^ w.length := by
  cases b
  · exact (num_lt w).le
  · exact le_rfl

private lemma idx_cons (k : Fin B) (b : Bool) : ∃ j < B, ∀ w,
    idx (k :: w) b = j * B ^ w.length + idx w b := by
  cases b
  · exact ⟨k, k.isLt, fun w => rfl⟩
  · cases B
    · exact Fin.elim0 k
    · refine ⟨_, Nat.lt_succ_self _, fun w => ?_⟩
      rw [idx, List.length_cons, pow_succ', Nat.succ_mul, idx]

end

/-! ### Raw prefix data -/

abbrev Data (d : ℕ) := PC d × ℝ

/-- Through-prefix output; excludes the lift of the initial anchor. -/
def raw (t : Trip d) (n : ℕ) (x : Loc d) : Data d :=
  ((t.pref n).f x, (t.pref n).K x - t.src.push.K x)

section
variable {t s : Trip d} {x y : Loc d} {n : ℕ}

private lemma raw_mul {A : Arr d} (h : t.pref n = A * t.src.push) :
    raw t n x = (A.f (t.src.push.eval x), A.K (t.src.push.eval x)) := by
  rw [raw, h, Arr.K_mul, add_sub_cancel_left]
  rfl

private lemma raw_congr (hw : t.word = s.word) (hx : t.src.push.eval x = s.src.push.eval y) :
    raw t n x = raw s n y := by
  rw [raw_mul (Trip.pref.eq_def ..), raw_mul (Trip.pref.eq_def ..), hx, hw]

lemma raw_of_ge (h : t.word.length ≤ n) : raw t n = raw t t.word.length := by
  funext z
  rw [raw, Trip.pref_of_ge h]
  rfl

private lemma raw_left (h : n ≤ t.word.length) : raw (t.append s) n = raw t n := by
  funext z
  rw [raw, Trip.pref_append_left h]
  rfl

/-- Concatenate data from one trip and a prefix of the next. -/
private def join (a b : Data d) : Data d := (b.1, a.2 + b.2)

private lemma smul_join (r : ℝ) (a b : Data d) : r • join a b = join (r • a) (r • b) :=
  Prod.ext rfl (mul_add r _ _)

private lemma raw_right (h : t.dst = s.src) (n : ℕ) (x : Loc d) :
    raw (t.append s) (t.word.length + n) x =
      join (raw t t.word.length x) (raw s n (t.go.eval x)) := by
  rw [raw, raw, raw, Trip.pref_append_right h, Trip.src_append, Trip.pref_length,
    h, Arr.K_mul, Arr.K_mul, join]
  refine Prod.ext rfl ?_
  simp only
  est

end

/-! ### Fields -/

inductive Tag (m : Machine d)
  | err (e : m.Edge) (b : Bool)
  | chart (a : m.Phase)
  | path (e : m.Edge) (last : Bool)

private lemma finite_tag (h : m.Regular) : Finite (Tag m) := by
  have := h.finite
  have := h.finite_edge
  let f : m.Phase ⊕ (m.Edge × Bool) ⊕ (m.Edge × Bool) → Tag m :=
    Sum.elim .chart (Sum.elim (fun x => .err x.1 x.2) (fun x => .path x.1 x.2))
  refine Finite.of_surjective f ?_
  rintro (_ | _ | _)
  · exact ⟨.inr (.inl (_, _)), rfl⟩
  · exact ⟨.inl _, rfl⟩
  · exact ⟨.inr (.inr (_, _)), rfl⟩

variable (D : Session m)

abbrev Digit := Fin D.s.len

def damp (i : ℕ) : ℝ := D.τ i ^ 3

private lemma damp_zero : damp D 0 = 1 := by rw [damp, Session.τ, pow_zero, inv_one, one_pow]

private lemma damp_succ (i : ℕ) : damp D (i + 1) = D.M⁻¹ ^ 3 * damp D i := by
  unfold damp Session.τ
  rw [pow_succ _ i, mul_inv_rev, mul_pow]

def error (e : m.Edge) (b : Bool) (i : ℕ) (x : Loc d) : PC d :=
  orient b (D.table i x.1 e) x.2 - x.2

/-- Program. -/
def prog : Model (Digit D) (Tag m) Param (PC d) (Data d) where
  patch := D.patch
  dom
    | .err e _ => e.K
    | .chart _ => m.disk
    | .path e _ => e.K
  f
    | .err e b, w, x => (error D e b w.length x, 0)
    | .chart a, w, x => damp D w.length • (D.chartMap w.length a x, 0)
    | .path e b, w, x => damp D w.length • raw (D.trip w.length e) (idx w b) x

private def Step (t : Tag m) (k : Digit D) : Prop :=
  ∃ a, (prog D).Term t a ∧ ∀ w p x, (prog D).f t (k :: w) (p, x) = a (some (w, p)) x

structure Certified : Prop extends D.Valid where
  pred : D.Predictive
  sound : (prog D).Valid
  fast : (prog D).Fast

end

variable {D : Session m}

/-! ### Domain checks -/

private lemma reorder_le {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (f : ι → ℝ)
    {r : ℝ} (hr : 0 ≤ r) :
    ‖Coord.reorder e f‖ ≤ r ↔ ∀ i, ‖f i‖ ≤ r :=
  (pi_norm_le_iff_of_nonneg hr).trans (e.forall_congr_left (p := fun i => ‖f i‖ ≤ r)).symm

private lemma rn_le (x : Rn d) {r : ℝ} (hr : 0 ≤ r) :
    ‖Coord.e (Rn d) x‖ ≤ r ↔ ‖x‖ ≤ r := by
  rw [pi_norm_le_iff_of_nonneg (x := x) hr]
  refine (reorder_le (Coord.rowIndex _ 1) (fun ij => x ij.1) hr).trans ?_
  exact ⟨fun h i => h (i, 0), fun h ij => h ij.1⟩

private lemma pc_norm (x : PC d) : ‖Coord.e (PC d) x‖ = ‖x‖ := by
  have le (r : ℝ) (hr : 0 ≤ r) : ‖Coord.e (PC d) x‖ ≤ r ↔ ‖x‖ ≤ r := by
    rw [Prod.norm_def, max_le_iff, ← rn_le x.1 hr, ← rn_le x.2 hr,
      pi_norm_le_iff_of_nonneg (x := Coord.e _ x.1) hr,
      pi_norm_le_iff_of_nonneg (x := Coord.e _ x.2) hr]
    exact (reorder_le finSumFinEquiv (Sum.elim (Coord.e _ x.1) (Coord.e _ x.2)) hr).trans
      Sum.forall
  exact le_antisymm ((le _ (norm_nonneg _)).2 le_rfl) ((le _ (norm_nonneg _)).1 le_rfl)

private lemma domains (h : D.Valid) (t) :
    IsCompact ((prog D).dom t) ∧ (prog D).dom t ⊆ closure (interior ((prog D).dom t)) := by
  cases t with
  | err e _ | path e _ =>
    have he := h.regular.edge e
    refine ⟨he.compact, ?_⟩
    change e.K ⊆ _
    exact subset_closure.trans
      (he.convex.closure_interior_eq_closure_of_nonempty_interior he.nonempty).symm.subset
  | chart _ =>
    refine ⟨isCompact_closedBall .., ?_⟩
    change m.disk ⊆ closure (interior m.disk)
    rw [Machine.disk, interior_closedBall _ h.radius_pos.ne', closure_ball _ h.radius_pos.ne']

/-! ### Seed fields: fixed analytic NC data -/

private lemma seed (h : D.Valid) (t) : ∀ x ∈ (prog D).patch ×ˢ (prog D).dom t,
    NCAt ((prog D).f t []) x := by
  intro x hx
  cases t with
  | err e b =>
    exact .pair ((h.root.tableNC e b _ hx).sub (.snd .id)) .zero
  | chart a =>
    change NCAt (fun y => damp D 0 • (D.rootMap a y, (0 : ℝ))) x
    simp only [damp_zero, one_smul]
    exact .pair (h.root.nc a x hx) .zero
  | path e b =>
    change NCAt (fun y => damp D 0 • raw (D.trip 0 e) (idx [] b) y) x
    simp only [damp_zero, one_smul]
    have hs := h.root.nc e.src x ⟨hx.1, h.edge_disk e hx.2⟩
    cases b
    · refine (hs.pair (.zero (X := ℝ))).congr ?_
      apply Filter.Eventually.of_forall
      intro y
      beta_reduce
      rw [raw, idx, num, Trip.pref_zero, sub_self]
      rfl
    · have ha := (h.root.legit e).nc _ (h.root.core e x hx)
      unfold Arr.NCAt at ha
      have hf : NCAt (fun y : Loc d => (y.1, D.rootMap e.src y)) x := .pair (.fst .id) hs
      refine (ha.fun_comp (f := fun y : Loc d => (y.1, D.rootMap e.src y)) hf).congr ?_
      have hp : (D.trip 0 e).pref (idx (B := D.s.len) [] true) =
          (D.atom e).map * (D.trip 0 e).src.push := by
        rw [idx, List.length_nil, pow_zero, ← Trip.pref_zero]
        exact Trip.pref_succ (i := 0) rfl
      exact Filter.Eventually.of_forall fun y => (raw_mul hp).symm

/-! ### Decay estimates -/

private lemma fee_raw {t : Trip d} {r M B : ℝ} {x : Loc d}
    (hc : t.Fee false x r M B) (n : ℕ) :
    ABound r (raw t n) x (max M (B + B)) := by
  have he := hc.eval (.mark n)
  rw [Trip.toStop_false] at he
  have hk i : ABound r (t.pref i).K x B := by
    have h := hc.K (.mark i)
    rw [Trip.toStop_false] at h
    exact h
  have hs := hk 0
  rw [Trip.pref_zero] at hs
  exact he.snd.prodMk ((hk n).sub hs)

private lemma damp_bound (h : D.Valid) {r C : ℝ} (hC : 0 < C) {x : Loc d}
    {f : Loc d → Data d} {i : ℕ}
    (hf : ABound r f x (C * (D.τ i ^ 2)⁻¹)) :
    ABound r (fun y => damp D i • f y) x (C * (2 ^ i)⁻¹) := by
  refine ((ABound.const _).smul hf).mono ?_
  rw [damp, Real.norm_of_nonneg (pow_nonneg (D.τ_pos i).le _)]
  est [D.τ_pos i, h.τ_le i, hC]

private lemma budget {C : ℝ} (hC : 0 < C) (D : Session m) (i : ℕ) :
    C ≤ C * (D.τ i ^ 2)⁻¹ :=
  le_mul_of_one_le_right hC.le
    (one_le_inv₀ (pow_pos (D.τ_pos i) _) |>.mpr <|
      pow_le_one₀ (D.τ_pos i).le (D.τ_le_one i))

public lemma error_bound (h : D.Valid) (e) (b) :
    ∃ r > 0, ∃ C > 0, ∀ i, ∀ x ∈ D.patch ×ˢ e.K,
      ABound r (error D e b i) x (C * (2 ^ i)⁻¹) := by
  obtain ⟨r, hr, C, hC, hrate⟩ := (h.table e b).rate.bound (fun i => (pow_pos (D.τ_pos i) _).le)
  simp only [orient_nominal] at hrate
  exact ⟨r, hr, C, hC, fun i x hx => (hrate i x hx).mono
    (mul_le_mul_of_nonneg_left ((h.rate_le i).trans (h.τ_le i)) hC.le)⟩

private lemma decay (h : D.Valid) (p : D.Predictive) (t) :
    ∃ r > 0, ∃ C > 0, ∀ w, ∀ x ∈ D.patch ×ˢ (prog D).dom t,
      ABound r ((prog D).f t w) x (C * (2 ^ w.length)⁻¹) := by
  cases t with
  | err e b =>
    obtain ⟨r, hr, C, hC, hb⟩ := error_bound h e b
    exact ⟨r, hr, C, hC, fun w x hx =>
      ((hb _ x hx).prodMk .zero).mono (max_le le_rfl (by positivity))⟩
  | chart a =>
    obtain ⟨r, hr, C, hC, hb⟩ := (p.red a).one
    exact ⟨r, hr, C, hC, fun w x hx =>
      damp_bound h hC (((hb _ x hx).prodMk .zero).mono
        ((max_le le_rfl hC.le).trans (budget hC _ _)))⟩
  | path e b =>
    obtain ⟨r, hr, C, hC, hc⟩ := (p.trip e).cost
    refine ⟨r, hr, C + C, add_pos hC hC, fun w x hx => damp_bound h (add_pos hC hC) ?_⟩
    have fee := Filter.eventually_top.mp (eventually_wide.mp hc) w.length x hx
    exact (fee_raw fee (idx w b)).mono
      (max_le ((le_add_of_nonneg_right hC.le).trans (budget (add_pos hC hC) _ _))
        (add_mul ..).symm.le)

/-!
## One-step recurrence of the program

All three fields write as terms of the contracting-read grammar.

* For the right errors this is just the script in `Renewal.Output`.
* For reduced charts we read once after embedding.
* For prefix data we read one prefix per through along the substitution.

The expressions include **all** corrections and calibration. We use the
hypotheses of `Scheme.Safe` directly for every nonconstant read argument,
including contraction in the nominal run. The algebraic identities for
expressions hold even outside these domains.
-/

/-! ### Primitive operations -/

public section

/-- Fixed permutation, both directions global NC and analytic. -/
structure Rapid (f : PC d ≃ PC d) : Prop where
  germ (x) : NCAt f x
  back (x) : NCAt f.symm x
  runs {α : Type} {C : Ctx α} (x : α → PC d) :
    RunsR .nc C x ↔ RunsR .nc C (fun a => f (x a))

lemma Rapid.id : Rapid (.refl (PC d)) :=
  ⟨fun _ => .id, fun _ => .id, fun _ => Iff.rfl⟩

lemma Rapid.trans {f g : PC d ≃ PC d} (hf : Rapid f) (hg : Rapid g) : Rapid (f.trans g) :=
  ⟨fun _ => (hg.germ _).comp (hf.germ _),
    fun _ => (hf.back _).comp (hg.back _), fun _ => (hf.runs _).trans (hg.runs _)⟩

private lemma wordRapid {w : Word d} (hw : w.Dyadic) : Rapid w.equiv :=
  ⟨hw.ncAt_act, hw.rev.ncAt_act, fun _ =>
    ⟨fun h => h.word_act hw,
      fun h => (h.word_act hw.rev).congr (Filter.Eventually.of_forall fun _ => w.rev_act_act _)⟩⟩

lemma edgeRapid (h : D.Valid) (e : m.Edge) : Rapid e.G :=
  wordRapid (h.regular.edge e).dyadic

lemma nc_M_inv (D : Session m) : NCConst D.M⁻¹ := by unfold Session.M; nc

private lemma dilRapid {c : ℝ} (hc : c ≠ 0) (h : NCConst c) :
    Rapid (dil c : PC d ≃ PC d) := by
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
  · rw [show ⇑(dil c : PC d ≃ PC d) = _ from funext (dil_apply hc)]
    exact .smul (.const h) .id
  · rw [show ⇑(dil c : PC d ≃ PC d).symm = _ from funext (dil_symm_apply hc)]
    exact .smul ((NCAt.const h).inv_const) .id
  · simp only [dil_apply hc]
    exact ⟨fun hx => (h _).smul hx, fun hx => ((h _).inv_const.smul hx).congr
      (Filter.Eventually.of_forall fun _ => inv_smul_smul₀ hc _)⟩

lemma placementRapid {f : PC d ≃ PC d} (hf : IsPlacement D.M f) : Rapid f := by
  obtain ⟨u, v, hu, hv, rfl⟩ := hf
  exact ((wordRapid hu).trans
    (dilRapid (inv_ne_zero D.M_pos.ne') (nc_M_inv D))).trans (wordRapid hv)

end

/-! ### Through errors and embedding -/

open Filter Set Model

abbrev Params (D : Session m) := Env (Digit D) Param

def tab (D : Session m) : Params D → Table m
  | none => nominal
  | some (w, p) => D.table w.length p

variable (h : D.Valid) {t : Tag m}

include h in
lemma safe (v) (hv : (prog D).ok v) : D.s.Safe D.q D.M (1 / 10) (tab D v) := by
  cases v
  · exact h.safe_nominal
  · exact h.safe _ _ hv

/-- A valid argument expression for a read on K. -/
structure Arg (t : Tag m) (X : Params D → PC d → PC d) (K : Set (PC d)) : Prop where
  term : (prog D).Term t X
  maps : ∀ v, (prog D).ok v → MapsTo (X v) ((prog D).dom t) K
  bound : ∀ x ∈ (prog D).dom t, ‖fderiv ℝ (X none) x‖ ≤ 1 / 10

variable {X : Params D → PC d → PC d}

lemma Arg.err {e : m.Edge} (ha : Arg t X e.K) (b : Bool) :
    (prog D).Term t (fun v x => orient b (tab D v e) (X v x) - X v x) := by
  refine (ha.term.read (.err e b) ha.maps ha.bound).fst.congr (fun v x => ?_)
  cases v
  · rw [tab, orient_nominal, Equiv.refl_apply, sub_self]
    rfl
  · rfl

lemma Arg.call {e : m.Edge} (ha : Arg t X e.K) (b : Bool) :
    (prog D).Term t (fun v x => orient b (tab D v e) (X v x)) :=
  ((ha.err b).add ha.term).congr (fun _ _ => sub_add_cancel _ _)

lemma probe {z : Probe m} (hz : DyadPoint z.site ∧ z.site ∈ interior z.edge.K) :
    (prog D).Term t (fun v _ => tab D v z.edge z.site - z.site) := by
  have ha : Arg (D := D) t (fun _ _ => z.site) z.edge.K :=
    ⟨.const hz.1.nc, fun _ _ _ _ => interior_subset hz.2, fun x _ => by
      rw [fderiv_fun_const, Pi.zero_apply, norm_zero]
      positivity⟩
  exact ha.err false

include h in
lemma factor : (prog D).Term t (fun v _ => D.s.factor (tab D v)) := by
  let c := D.s.cal
  have hc : NCConst c.coeff := h.planned.coeff.nc
  exact Term.op (probe h.planned.cal_q) (probe h.planned.cal_p)
    (fun y => 1 + (1 / 2) * (c.coeff * (y.1.1 c.axis + y.2.2 c.axis)))
    (fun _ _ _ _ => by nc)

lemma germ_dil (b) (z : ℝ × PC d) (hz : z.1 ≠ 0) :
    NCAt (fun y : ℝ × PC d => orient b (dil y.1) y.2) z := by
  have hn := continuous_fst.continuousAt.eventually_ne hz
  cases b
  · refine (NCAt.smul (.fst .id) (.snd .id)).congr ?_
    exact hn.mono fun _ h => (dil_apply h _).symm
  · refine (NCAt.smul ((NCAt.fst .id).inv hz) (.snd .id)).congr ?_
    exact hn.mono fun _ h => (dil_symm_apply h _).symm

include h

lemma moves {g : PC d ≃ PC d} (hg : Rapid g) {K} (hk : (prog D).dom t ⊆ K)
    {l : List (Move m)} (std : ∀ a ∈ l, a.Standard D.M g)
    (cl : ∀ v, (prog D).ok v → D.s.Clear (tab D v) l K (1 / 10)) :
    (prog D).Term t (fun v x => run (D.s.move (tab D v)) l x) := by
  induction l using List.reverseRecOn with
  | nil => exact .input
  | append_singleton l a ih =>
    obtain ⟨std, last⟩ := List.forall_mem_append.mp std
    have pre := ih std (fun v hv u r b hu =>
      cl v hv u r b (hu.trans (List.prefix_append ..)))
    have ha := last a (List.mem_singleton_self _)
    simp only [run_append]
    cases a with
    | read r b =>
      have hr : Rapid r.before := placementRapid ha
      have arg : Arg t (fun v x => r.before (run (D.s.move (tab D v)) l x)) r.edge.K :=
        ⟨pre.mapG _ hr.germ,
          fun v hv _ hx => interior_subset ((cl v hv _ _ _ List.prefix_rfl).1 (hk hx)),
          fun x hx => ((cl none trivial _ _ _ List.prefix_rfl).2.2 x (hk hx)).le⟩
      exact (arg.call b).mapG _ hr.back
    | inflate f b =>
      have hr : Rapid f := by
        rcases ha with rfl | rfl
        · exact .id
        · exact hg
      exact (Term.op (factor h) (pre.mapG _ hr.germ)
          (fun y => orient b (dil y.1) y.2)
          (fun v hv _ _ => germ_dil b _
            ((half_pos one_pos).trans (safe h v hv).factor.1).ne')).mapG _ hr.back

lemma err_step (e : m.Edge) (b k) : Step D (.err e b) k := by
  have script := moves h (edgeRapid h e) (t := .err e b) (K := e.K) Subset.rfl
    (h.planned.script_standard e b) (fun v hv => (safe h v hv).script e b)
  refine ⟨_, (script.sub .input).pair .zero, fun w p x => ?_⟩
  rw [h.planned.run_script, tab, ← D.table_succ]
  rfl

lemma embed (hk : (prog D).dom t ⊆ m.disk) (a) :
    Arg t (fun v x => D.s.emb (tab D v) a x) m.disk :=
  ⟨(moves h .id hk (h.planned.correct_standard a)
      (fun v hv => (safe h v hv).correct a)).mapG _ (placementRapid (h.planned.base a)).germ,
    fun v hv _ hx => interior_subset ((safe h v hv).emb_in a (hk hx)),
    fun x hx => (h.safe_nominal.emb_contracts a x (hk hx)).le⟩

omit h in
private lemma ratio : (prog D).Term t (fun _ _ => D.M⁻¹ ^ 3) :=
  .const (fun _ C => (nc_M_inv D C).pow 3)

lemma chart_step (a k) : Step D (.chart a) k := by
  have arg := embed h (t := .chart a) Subset.rfl a
  refine ⟨_, ratio.smul (arg.term.read (.chart m.cut) arg.maps arg.bound), fun w p x => ?_⟩
  change damp D (w.length + 1) • _ = _
  rw [damp_succ, mul_smul]
  rfl

/-! ### Address field

To address a prefix of a child trip, the leading digit singles out an
edge in its substitution (or the last edge if requesting the endpoint).
After embedding, we read the parents up to and including that edge.
-/

variable {e f : m.Edge} {u : List m.Edge} {b : Bool}

def place (D : Session m) (e : m.Edge) (u : List m.Edge) (v : Params D) (x : PC d) : PC d :=
  D.s.place (tab D v) e u x

omit h in
lemma place_next (v x) :
    place D e (u ++ [f]) v x = (tab D v).act f (place D e u v x) := by
  rw [place, Scheme.place, run_append]
  rfl

lemma place_arg (hu : u ++ [f] <+: D.s.sub e)
    (ht : (prog D).Term (.path e b) (place D e u)) :
    Arg (.path e b) (place D e u) f.K :=
  ⟨ht, fun v hv _ hx => interior_subset (((safe h v hv).through e u f hu).1 hx),
    fun x hx => ((h.safe_nominal.through e u f hu).2.2 x hx).le⟩

lemma advance (ha : Arg t (place D e u) f.K) :
    (prog D).Term t (place D e (u ++ [f])) :=
  ((ha.call false).mapG _ (edgeRapid h f).germ).congr fun v x => (place_next v x).symm

lemma advance_eval (w : List (Digit D)) (p x) :
    (D.trip w.length f).go.eval (p, place D e u (some (w, p)) x) =
      (p, place D e (u ++ [f]) (some (w, p)) x) := by
  rw [place_next]
  change (p, (D.trip w.length f).go.red p _) = _
  rw [h.trip_red]
  rfl

/-- Read a prefix of a substitution, up to edge f and a requested
address there. The edge list is split as
`u` (already processed), `l` (yet to process), `f`, then `r`.
`place` is our state after u: where to continue reading, as a
function of the original input. -/
lemma scan {l r} {a}
    (hs : u ++ (l ++ f :: r) = D.s.sub e) (hl : m.Trail a (l ++ f :: r) m.cut)
    (ht : (prog D).Term (.path e b) (place D e u)) :
    ∃ g, (prog D).Term (.path e b) g ∧ ∀ (w : List (Digit D)) p x,
      damp D w.length • raw (D.tour w.length a (l ++ f :: r) m.cut)
        (l.length * D.s.len ^ w.length + idx w b) (p, place D e u (some (w, p)) x) =
        g (some (w, p)) x := by
  induction l generalizing a u with
  | nil =>
    rw [List.nil_append] at hs hl ⊢
    rw [Machine.Trail] at hl
    have pre : u ++ [f] <+: D.s.sub e := ⟨r, by rw [List.append_assoc]; exact hs⟩
    have arg := place_arg h pre ht
    refine ⟨_, arg.term.read (.path f b) arg.maps arg.bound, fun w p x => ?_⟩
    rw [List.length_nil, Nat.zero_mul, Nat.zero_add, hl.1, D.tour_cons,
      raw_left ((idx_le w b).trans (h.trip_length _ f).symm.le)]
    rfl
  | cons j l ih =>
    rw [List.cons_append] at hs hl ⊢
    rw [Machine.Trail] at hl
    have hs' : (u ++ [j]) ++ (l ++ f :: r) = D.s.sub e := by rw [List.append_assoc]; exact hs
    have arg := place_arg h (f := j) ⟨_, hs'⟩ ht
    obtain ⟨g, tg, eq⟩ := ih hs' hl.2 (advance h arg)
    refine ⟨_, Term.op (arg.term.read (.path j true) arg.maps arg.bound) tg
      (fun y => join y.1 y.2) (fun _ _ _ _ => by unfold join; nc), fun w p x => ?_⟩
    have len := h.trip_length w.length j
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm (_ * _), Nat.add_assoc,
      hl.1, D.tour_cons]
    have ix (n : ℕ) : D.s.len ^ w.length + n = (D.trip w.length j).word.length + n := by
      rw [len]
    rw [ix]
    rw [raw_right rfl, smul_join, advance_eval h, eq, len]
    rfl

omit h in
lemma split_edge {α : Type} {s : List α} {j : ℕ} (hj : j < s.length) :
    ∃ (l : List α) (x : α) (r : List α), l.length = j ∧ l ++ x :: r = s := by
  have eq := List.take_append_drop j s
  rw [List.drop_eq_getElem_cons hj] at eq
  exact ⟨_, _, _, List.length_take_of_le hj.le, eq⟩

lemma path_step (e b k) : Step D (.path e b) k := by
  obtain ⟨j, hj, idx_k⟩ := idx_cons k b
  obtain ⟨l, f, r, rfl, hs⟩ := split_edge ((h.planned.length e).symm ▸ hj)
  have trail := h.planned.trail e
  rw [← hs] at trail
  obtain ⟨g, tg, eq⟩ := scan h (u := []) hs trail (b := b)
    (embed h (t := .path e b) (h.edge_disk e) e.src).term
  refine ⟨_, ratio.smul tg, fun w p x => ?_⟩
  change damp D (w.length + 1) • raw (D.trip (w.length + 1) e) (idx (k :: w) b) (p, x) =
    _ • g _ x
  rw [damp_succ, mul_smul, idx_k, ← eq, hs]
  apply congrArg
  apply congrArg
  -- Finally, use that substitution preserves physical input.
  exact raw_congr rfl rfl

public theorem certification (p : D.Predictive) (grammar : Grammar.Spec) :
    Certified D := by
  have step : ∀ t k, Step D t k := by
    rintro (_ | _ | _)
    · exact err_step h _ _
    · exact chart_step h _
    · exact path_step h _ _
  have valid : (prog D).Valid :=
    ⟨h.root.compact, fun t => (domains h t).1, fun t => (domains h t).2, pc_norm,
      seed h, step, decay h p⟩
  have := finite_tag h.regular
  exact ⟨h, p, valid, grammar _ valid⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Parallel
