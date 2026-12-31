module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Day
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.CartoonExec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonExec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecMatAccess
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecFD
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ChPhaseGap
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# Calculating the stationary center

Accessible data of a clean day; array search for the center
via a residual meter. The meter does not have to evaluate optical quantities at
wild arguments: a succession of gates, readable by soft branching, keeps
us in the requisite patches before testing residuals. `Success.meter`
for the asymptotic calculation (small residual forces proximity to the
center); `View.score` for computation and `View.visit` for conclusion.

From here dig further into the roll:

* phase, Hessian matrix, scalar components;
* slot factors, at the center and in the scaled stationary box.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow Ultra.UPar
open Ultra Param Ch Micro
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Normed
  FastInstances.Elementwise ContDiff Topology
sb_fix_matrix

local notation "yc" => Budget.level YY

open Cal Stab Bichar Feas

namespace Meter

def latch (x y : ℝ) := min 1 (max x y)

def peak (n : ℕ) (f : ℕ → ℝ) := (Finset.range (n+1)).sup' (by simp) f

lemma peak_le {n : ℕ} {f : ℕ → ℝ} {s : ℝ} :
    peak n f ≤ s ↔ ∀ i ≤ n, f i ≤ s := by simp [peak]

section
variable {n : ℕ} (N : Negative n) (h : ℝ) (z : W) (y : Y n)

def first := |y .u - z .v| / h - 1

def gate :=
  max (peak (n+1) fun i => 1000 * rad (N.x z y i) - 130)
    (peak n fun i => 4 - ‖y.k i‖ / h)

def core :=
  max (max ‖N.leftErr z y‖ (‖y.k 0 - N.leftSlope z y‖ / h - 1))
    (peak n fun i =>
      max ‖N.pred z y i - N.x z y i‖
        (if i < n then ‖N.p z y i - y.k (i+1)‖ / h
         else ‖N.p z y i - N.rightSlope z y‖ / h - 1))

def score := latch (first h z y) (latch (gate N h z y) (core N h z y))

structure Clear : Prop where
  rad : ∀ i ≤ n+1, rad (N.x z y i) ≤ 0.132
  k : ∀ i ≤ n, h ≤ ‖y.k i‖

structure Reading (s : ℝ) : Prop extends Clear N h z y where
  u : |y .u - z .v| ≤ 3 * h
  src : ‖y.k 0 - N.leftSlope z y‖ ≤ 3 * h
  dst : ‖N.p z y n - N.rightSlope z y‖ ≤ 3 * h
  left : |N.leftErr z y| ≤ s
  pred : ∀ i ≤ n, ‖N.pred z y i - N.x z y i‖ ≤ s
  link : ∀ i < n, ‖N.p z y i - y.k (i+1)‖ ≤ s * ‖y.k i‖

variable {N h z y} (p : 0 < h)
include p

lemma early (e : first h z y ≤ 2) : |y .u - z .v| ≤ 3 * h :=
  (div_le_iff₀ p).mp ((sub_le_iff_le_add.mp e).trans (by norm_num))

lemma clear (e : gate N h z y ≤ 2) : Clear N h z y where
  rad i hi := by linarith only [peak_le.mp (max_le_iff.mp e).1 i hi]
  k i hi := by
    have e := peak_le.mp (max_le_iff.mp e).2 i hi
    exact (one_le_div p).mp (by linarith only [e])

lemma read {s : ℝ} (e : score N h z y ≤ s) (l : s < 1) :
    Reading N h z y s := by
  simp only [score, latch, min_le_iff, l.not_ge, false_or, max_le_iff, core, peak_le] at e
  obtain ⟨f, g, ⟨a, b⟩, c⟩ := e
  have m := l.le.trans one_le_two
  have t {x : ℝ} (e : x/h-1 ≤ s) : x ≤ 3*h :=
    (div_le_iff₀ p).mp (by linarith only [m, e])
  have v := clear p (g.trans m)
  refine ⟨v, t f, t b, t ?_, a, fun i e => (c i e).1, fun i e => ?_⟩
  · simpa using (c n le_rfl).2
  · have d := (c i e.le).2
    rw [ite_eq_left e] at d
    exact ((div_le_iff₀ p).mp d).trans (mul_le_mul_of_nonneg_left (v.k i e.le)
      ((norm_nonneg _).trans a))

lemma exact_score (u : |y .u - z .v| ≤ h)
    (x : ∀ i ≤ n+1, rad (N.x z y i) ≤ 0.12891)
    (k : ∀ i ≤ n, 4*h ≤ ‖y.k i‖)
    (a : N.leftErr z y = 0)
    (b : ∀ i ≤ n, N.pred z y i = N.x z y i)
    (c : ∀ i < n, N.p z y i = y.k (i+1))
    (l : ‖y.k 0 - N.leftSlope z y‖ ≤ h)
    (r : ‖N.p z y n - N.rightSlope z y‖ ≤ h) :
    score N h z y = 0 := by
  have v : score N h z y ≤ 0 := by
    simp only [score, latch, min_le_iff, max_le_iff, gate, core, peak_le, first, sub_nonpos,
      div_le_one p, le_div_iff₀ p]
    refine .inr ⟨u, .inr ⟨⟨fun i e => by linarith only [x i e], k⟩, ⟨by simp [a], l⟩,
      fun i e => ⟨by simp [b i e], ?_⟩⟩⟩
    rcases e.lt_or_eq with e|rfl
    · simp [e, c i e]
    · simp [div_le_one p, r]
  exact v.antisymm ((abs_nonneg _).trans (read p le_rfl (v.trans_lt one_pos)).left)

end
open FacePatch

def spot (f : Hy Face) (t : Hy ℝ) (x : Hy (V 3)) :=
  t - f.center 0 ≺[yc] 1 ∧ ‖x - sp f.center‖ ≺[yc] 1

section
variable {f : Hy Face} {t : Hy ℝ} {x k : Hy (V 3)}

lemma spot.near (h : spot f t x) : ‖tx t x - f.center‖ ≺[yc] 1 := by
  simpa only [tx_sub, tx_sp] using small_tx h.1 h.2

lemma spot.sight {q : Hy ℝ} (h : spot f t x) (a : SharpFace f) (e : q - 1 ≺[yc] 1)
    (d : ‖k - q • covGrad f t x‖ ≺[yc] 1) :
    ‖k‖ ≐[yc] 1 ∧ sightGap f (x, k) ≺[yc] 1 := by
  let r : Hy (V 3) := covGrad f t x
  let s : Hy (V 3) := covGrad f (f.center 0) (sp f.center)
  have b : ‖r‖ ≐[yc] 1 := by
    simpa using a.covGrad.halo h.near
  have c : ‖r-s‖ ≺[yc] 1 := by
    simpa using a.covGrad_close h.near
  have v : ‖k-r‖ ≺[yc] 1 := by
    refine small_trans d ?_
    simpa only [sub_smul, one_smul] using show ‖(q-1) • r‖ ≺[yc] 1 by
      simp only [norm_smul, Real.norm_eq_abs]
      ugrow [e, b]
  have m : ‖k‖ ≐[yc] 1 := (Budget.SameOrder.norm_of_close (v.trans_bound b.2)).trans b
  have g : ‖(x, k) - (sp f.center, s)‖ ≺[yc] 1 := by
    apply Budget.Bound.trans_strict _ (h.2.add (small_trans v c))
    exact .of_le (.of_forall (norm_nonneg _)) (.of_forall (max_le
      (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))))
  have p := PhaseGap.of_diff (e := (x, k)) (f := (sp f.center, s)) le_rfl m.2 g .rfl
  exact ⟨m, p.normed_gap.trans_strict g⟩

end

structure Spot (z : Hy W) : Prop where
  q : z .q - 1 ≺[yc] 1
  v : z .v ≺[yc] 1
  l : z (.src 0) ≺[yc] 1
  r : z (.dst 0) ≺[yc] 1
  src : ‖sp (pose z).1‖ ≺[yc] 1
  dst : ‖sp (pose z).2‖ ≺[yc] 1

section
variable {z : Hy W}

lemma Spot.mk' [Scale] (h : ‖z-mark‖ ≺[yc] 1) : Spot z := by
  have e (i : Arg) : z i - mark i ≺[yc] 1 :=
    by
      have a : |z i - mark i| ≺[yc] 1 := ((Mic.of_zero h).map (.proj i)).tiny
      ugrow [a]
  have g (i : Arg) (a : mark i = 0) : z i ≺[yc] 1 := by simpa [a] using e i
  refine ⟨e _, g _ rfl, g _ rfl, g _ rfl, ?_, ?_⟩
  · apply small_sp
    simpa [mark] using (((Mic.of_zero h).map poseL).map (.fst ..)).tiny
  · apply small_sp
    simpa [mark] using (((Mic.of_zero h).map poseL).map (.snd ..)).tiny

variable {n : Hy ℕ} {y : Family (Y n)} {N : Family (Negative n)}

lemma Spot.src_near (h : Spot z) (a : SharpFace N.src) (u : y .u ≺[yc] 1) :
    spot N.src (N.time z 0) (N.x z y 0) := by
  constructor
  · simpa using h.l
  · simpa only [Negative.x_zero, Negative.left] using a.pos_small h.l (small_tx u h.src)

lemma Spot.dst_near (h : Spot z) (a : SharpFace N.dst) :
    spot N.dst (N.time z (n+1)) (N.x z y (n+1)) := by
  constructor
  · simpa using h.r
  · simpa only [Negative.x_last, Negative.right] using a.pos_small h.r h.dst

lemma Spot.tube (h : Spot z) {u r : Hy ℝ} (b : Ev (|u - z .v| ≤ 3*r))
    (s : r ≺[yc] 1) : u ≺[yc] 1 := by ugrow [h.v, b, s]

lemma Spot.residual [Scale] (h : Spot z)
    {r η s : Hy ℝ} (p : Ev (0 < r)) (b : r ≺[yc] 1) (d : Ev (Reading N r z y s))
    (l : SharpFace N.src) (v : SharpFace N.dst)
    (e : Std YY η) (g : Ev (0 < η)) (tiny : s ≺[sub] 1) :
    Negative.Residual N η z y s := by
  have u := h.tube (d.mono fun t => t.u) b
  have k : 3*r ≺[yc] 1 := by ugrow [b]
  have a : ‖y.k 0 - N.leftSlope z y‖ ≺[yc] 1 :=
    Budget.Bound.trans_strict (.of_le (.of_forall (norm_nonneg _)) (d.mono fun t => t.src)) k
  have c : ‖N.p z y n - N.rightSlope z y‖ ≺[yc] 1 :=
    Budget.Bound.trans_strict (.of_le (.of_forall (norm_nonneg _)) (d.mono fun t => t.dst)) k
  obtain ⟨q, w⟩ := (h.src_near l u).sight l h.q a
  have m := ((h.dst_near (y:=y) v).sight v h.q c).2
  have threshold {x : Hy ℝ} (h : x ≺[yc] 1) := (OnPatch.small_lt h e g).mono fun e => e.le
  refine ⟨tiny, threshold (by ugrow [u]), threshold w, threshold m, d.mono (fun t i e =>
    (t.rad i e).trans (by norm_num)), filter_all _ => fun i e => norm_pos_iff.mp
      ((¡p).trans_le ((¡d).k i e)), q, ?_, fun {i} e => ?_, fun {i} e => ?_⟩
  · have g := d.mono fun t => t.left
    ugrow [g]
  · exact .of_le (.of_forall (norm_nonneg _)) (filter_all _ => (¡d).pred i ¡e)
  · exact .of_le (.of_forall (norm_nonneg _)) (filter_all _ => (¡d).link i ¡e)

end

end Meter

namespace Day

open Meter
variable [Device] [Cal.Program] [Built] [Bench] [Stock] [Scope] [Gait] [Master] [Session]

section
variable [Point] {o : Hy ℝ} {D : Hy Day} {n : Hy ℕ} {z : Hy W}
variable (h : Success o D n)
include h

lemma Success.mod_wave (p : Precision) : D.h ≐[(plan p).poly] 1 := by
  ugrow [h.h, level_le_sub.trans p.sub_le, p.hh_same]

lemma Success.tiny : D.h ≺[yc] 1 := by
  ugrow [h.h, level_le_sub, session_ok.strict]

lemma Success.buffer {x : Hy ℝ} (e : x ≲[sub] hh ^ (1+overshoot)) : Ev (|x| ≤ D.h) := by
  have u := (session_ok.rpow_lt_rpow (a:=1+overshoot) (by upar) (.const 1)).mpr (by upar)
  simp only [Real.rpow_one] at u
  ugrow [e, u, h.h, level_le_sub, h.pos]

lemma Success.zero (c : Negative.Contact (D.film n) D.δ z (D.center n z)) (d : Ev (D.δ = 0)) :
    Ev (score (D.film n) D.h z (D.center n z) = 0) := by
  have k : Ev (∀ i ≤ n, 4 * D.h ≤ ‖(D.center n z).k i‖) := by
    refine ev_forall.mpr fun i => ev_imp.mpr fun e => ?_
    have b : Ev (0 ≤ ‖(D.center n z).k i‖) := .of_forall (norm_nonneg _)
    ugrow [b, c.freq e, h.h, level_le_sub, session_ok.strict]
  filter_upwards [h.pos, h.buffer c.label, d, c.inner, k, c.leftErr, c.pred, c.link, h.buffer c.left,
    h.buffer c.right] with _ p l d x k a b c l' r
  rw [d, add_zero] at l
  exact exact_score p l x k a b c ((le_abs_self _).trans l') ((le_abs_self _).trans r)

lemma Success.meter [NegAPI] (d : Ev (D.δ = 0)) (g : ‖z-mark‖ ≺[yc] 1) (p : Precision) :
    ‖D.center n z‖ ≲[(plan p).poly] 1 ∧ Ev (score (D.film n) D.h z (D.center n z) = 0) ∧
    ∀ y : Family (Y n), score (D.film n) D.h z y ≺[(plan p).poly] 1 →
      ‖y - D.center n z‖ ≺[(plan p).poly] 1 := by
  obtain ⟨_, s, t, a⟩ := NegAPI.clean h.base
  have f := a z (Aperture.marked s t g)
  refine ⟨?_, h.zero f.contact d, fun y e => ?_⟩
  · simpa [center] using f.jet.val.mono p.sub_le
  · have tiny : score (D.film n) D.h z y ≺[sub] 1 := fun b => e (b.mono p.sub_le)
    have l : Ev (score (D.film n) D.h z y < 1) := by ugrow [tiny]
    exact ((f.stable ((Spot.mk' g).residual h.pos h.tiny
      (filter_all _ => Meter.read ¡h.pos le_rfl ¡l) h.base.src h.base.dst s t tiny)).mono
        p.sub_le).trans_strict e

end
end Day

open Meter

section
open SmoothBranching.Extensions
variable [Session]

abbrev Count (p : Precision) (w : Work) (n : Var ℕ) := Comp (plan p) w (E := ℝ) n

def list (n : ℕ) : Listing (Ix n) :=
  .sum (.fixed Unit) (.sum (.prod (.fin (n+1)) (.fin 3)) (.prod (.fin n) (.fin 3)))

def Size (p : Precision) (w : Work) (n : Var ℕ) :=
  Count p w n ∧ Here w ((list n).n ≤ model.base ^ 5)

def Access (p : Precision) (w : Work) {n : Var ℕ} (y : Slice (Y n)) :=
  VecAccess (plan p) w (list n) y

variable {p : Precision} {w v : Work} {e : Var ℤ} {D : Var Day} {n : Var ℕ} {z : Var W}
variable {i : Var ℕ} {y : Slice (Y n)}

lemma Size.dim (h : Size p w n) : Count p w (list n).n :=
  (Comp.nat _).nat_add (((h.1.nat_add (Comp.nat 1)).nat_mul (Comp.nat 3)).nat_add
    (h.1.nat_mul (Comp.nat 3)))

lemma Access.mono (a : Access p w y) (e : v ⊒[model] w) : Access p v y :=
  VecAccess.mono a e

lemma Access.u (a : Access p w y) : Comp (plan p) w (y .u) :=
  a .rfl .u ((Comp.nat (P := plan p) _).safe.run)

lemma Access.k (a : Access p w y) (ci : Count p w i) (s : Here w (i ≤ n)) :
    Comp (plan p) w (y.k i) := by
  refine Comp.pi_fixed fun d => ?_
  let j : Slice (Ix n) := if l : i < n+1 then .k ⟨i, l⟩ d else .u
  have c : Count p w ((list n).rank j) := by
    refine ((Comp.nat (Listing.fixed Unit).n).nat_add ((Comp.nat d).nat_add
      ((Comp.nat 3).nat_mul ci))).congr (s.map fun s => ?_)
    simp only [j, dite_eq_left (Nat.lt_succ_of_le s)]
    rfl
  refine (a .rfl j c.safe.run).congr (s.map fun s => ?_)
  simp only [j, Y.k, dite_eq_left (Nat.lt_succ_of_le s)]

lemma Access.x (a : Access p w y) (cn : Count p w n) (ci : Count p w i)
    (s : Here w (0 < i ∧ i ≤ n)) (N : Slice (Negative n)) (z : Var W) :
    Comp (plan p) w (N.x z y i) := by
  refine Comp.pi_fixed fun d => ?_
  have l := s.map fun h => show i - 1 < n by omega
  let j : Slice (Ix n) := if l : i - 1 < n then .x ⟨_, l⟩ d else .u
  have c : Count p w ((list n).rank j) := by
    refine ((Comp.nat (Listing.fixed Unit).n).nat_add
      (((cn.nat_add (Comp.nat 1)).nat_mul (Comp.nat 3)).nat_add ((Comp.nat d).nat_add
        ((Comp.nat 3).nat_mul (ci.nat_sub (Comp.nat 1)))))).congr (l.map fun l => ?_)
    simp only [j, dite_eq_left l]; rfl
  refine (a .rfl j c.safe.run).congr ((s.and l).map fun h => ?_)
  simp only [Negative.x, ite_eq_right h.1.1.ne', j, dite_eq_left h.2]

variable {E : Hy Type} [∀ [UIdx], Coords E] {x : Vars E}

lemma Count.split (ci : Count p w i) (cn : Count p w n) (b : Here w (i ≤ n+1))
    (l : ∀ ⦃v⦄, v ⊒[model] w → Here v (i = 0) → Comp (plan p) v x)
    (r : ∀ ⦃v⦄, v ⊒[model] w → Here v (i = n+1) → Comp (plan p) v x)
    (m : ∀ ⦃v⦄, v ⊒[model] w → Here v (0 < i ∧ i ≤ n) → Comp (plan p) v x) :
    Comp (plan p) w x := by
  refine Comp.branch (ci.safe.run.eq Runs.zero) (l (.cut _) (here_cut _)) ?_
  have s := Ref.cut (M:=model) (W:=w) (¬ i = 0)
  refine Comp.branch ((ci.safe.run.le cn.safe.run).mono s)
    (m ((Ref.cut _).trans s) ?_) (r ((Ref.cut _).trans s) ?_)
  · exact here_all ⟨Nat.pos_of_ne_zero ¿((here_cut _).mono (Ref.cut (M:=model) _)), ¿(here_cut _)⟩
  · exact here_all Nat.le_antisymm ¿(b.mono ((Ref.cut _).trans s)) (Nat.lt_of_not_ge ¿(here_cut _))

lemma latch_comp {a b : Var ℝ} (ca : Comp (plan p) w a)
    (cb : ∀ ⦃v⦄, v ⊒[model] w → Here v (a ≤ 2) → Comp (plan p) v b) :
    Comp (plan p) w (latch a b) := by
  apply (ca.sub Comp.one).soft_branch
  · exact Comp.one.min ((ca.mono (.cut _)).max (cb (.cut _) ((here_cut _).map fun h =>
      (sub_lt_iff_lt_add.mp h).le.trans (by norm_num))))
  · exact Comp.one.congr ((here_cut _).map fun h =>
      (min_eq_left ((sub_pos.mp h).le.trans (le_max_left ..))).symm)

lemma peak_comp (cn : Count p w n) (f : Var (ℕ → ℝ))
    (h : ∀ ⦃v⦄, v ⊒[model] w → ∀ i : Var ℕ, Count p v i → Here v (i ≤ n) → Comp (plan p) v (f i)) :
    Comp (plan p) w (peak n f) :=
  Comp.of_max_range _ ((cn.nat_add (Comp.nat 1)).safe.run) f
    (.of_all fun i e => peak_le.mp le_rfl i (Nat.le_of_lt_succ e))
    (.of_all (by
      intro _ _
      obtain ⟨i, e, g⟩ := Finset.exists_mem_eq_sup' (s:=Finset.range (n+1)) (by simp) f
      exact ⟨i, Finset.mem_range.mp e, g.symm⟩))
    (fun _ s i c e =>
      let b := e.map Nat.le_of_lt_succ
      h s i ((cn.mono s).smaller_nat c b) b)

lemma tx_comp {k : ℕ} {t : Var ℝ} {x : Var (V k)} (a : Comp (plan p) w t)
    (b : Comp (plan p) w x) : Comp (plan p) w (tx t x) :=
  Comp.pi_fixed (Fin.cases a fun i => b.app i)

lemma sp_comp {k : ℕ} {x : Var (V (k+1))} (a : Comp (plan p) w x) :
    Comp (plan p) w (sp x) :=
  Comp.pi_fixed fun i => a.app i.succ

lemma pose_comp (a : Comp (plan p) w z) : Comp (plan p) w (pose z) :=
  (Comp.pi_fixed fun i => a.app (.src i)).pair (tx_comp (a.app (.dst 0))
    (tx_comp (a.app .v) (sp_comp (Comp.pi_fixed fun i => a.app (.dst i)))))

open ContinuousLinearMap

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [Coords F]
variable {t : Var ℝ} {r : Var (V 3)}

structure Probe (p : Precision) (w : Work) (f : Var (V 3 → F)) (r : Var (V 3)) : Prop where
  val : Comp (plan p) w (f r)
  diff : Here w (DifferentiableAt ℝ f r)
  pd (i : Fin 3) : Comp (plan p) w (pd i f r)

open FacePatch

lemma push_tiny [Point] {x : Hy ℝ} (p : Precision)
    (h : x ≺[Budget.level (plan p).stage] 1) : x ≺[yc] 1 :=
  fun b => h (b.mono (Budget.level_mono YY_le_TicketLvl))

lemma probe [CoordSpace F] (c : Var (V 4)) (f : Var (V 4 → F))
    (jet : ∀ [Point], Active w → ∀ x : Hy (V 4), ‖x - c‖ ≺[yc] 1 → JetAt yc 2 1 f x)
    (sample : ∀ x : Var (V 4), Comp (plan p) w (x - c) →
      (∀ [Point], Active w → ‖x - c‖ ≺[yc] 1) → Comp (plan p) w (f x))
    (a : Comp (plan p) w (tx t r - c))
    (h : ∀ [Point], Active w → ‖tx t r - c‖ ≺[yc] 1) :
    Probe p w (fun x => f (tx t x)) r := by
  have d : Here w (DifferentiableAt ℝ f (tx t r)) :=
    .of fun u => (jet u _ (h u)).cd.mono fun g => g.differentiableAt (by decide)
  refine ⟨sample _ a h, d.map (fun g => g.comp _
    ((differentiableAt_const _).tx differentiableAt_id)), fun i => ?_⟩
  have tiny [Point] (u : Active w) (y : Hy (V 4)) (e : ‖y‖ ≺[yc] 1) :
      ‖tx t r + y - c‖ ≺[yc] 1 :=
    small_trans (by simpa using e) (h u)
  have single : Comp (plan p) w (E:=V 4) (Pi.single i.succ 1) := by
    refine Comp.pi_fixed fun j => ?_
    rcases eq_or_ne j i.succ with rfl|ne
    · simpa using Comp.one
    · simp [Pi.single_eq_of_ne ne, Comp.zero]
  exact (Comp.fderiv (x:=tx t r) f single
    (fun u y e => (jet u _ (tiny u y (push_tiny p e))).mono_budget (level_le_sub.trans p.sub_le))
    (fun y b e => sample _ ((a.add b).congr (.of_all (sub_add_eq_add_sub ..)))
      (fun u => tiny u y (push_tiny p (e u))))).congr (d.map fun g => (pd_tx_right g i).symm)

variable {o : Var ℝ} {f : Var Face}

lemma cov_comp (cf : Face.Exec p w o f) (sf : ∀ [Point], Active w → SharpFace f)
    (t' : Comp (plan p) w (t - o)) (r' : Comp (plan p) w r)
    (h : ∀ [Point], Active w → Meter.spot f t r) :
    Comp (plan p) w (covGrad f t r) := by
  have g : Probe p w (fun x => f.phase (tx t x)) r := by
    refine probe f.center f.phase (fun u x h => ((sf u).phase.halo h).of_le (by upar))
      (fun x c e => (cf.phase.app c e).congr (.of_all (by intro; simp)))
      ?_ (fun u => (h u).near)
    have a : Comp (plan p) w (tx t r - tx o 0) := by simpa [←tx_sub] using tx_comp t' r'
    simpa using a.sub cf.center
  exact Comp.pi_fixed g.pd

lemma pos_comp (cf : Face.Exec p w o f) (sf : ∀ [Point], Active w → SharpFace f)
    (t' : Comp (plan p) w t) (r' : Comp (plan p) w r)
    (h : ∀ [Point], Active w → t ≺[yc] 1) (e : ∀ [Point], Active w → ‖r‖ ≺[yc] 1) :
    Probe p w (f.pos t) r := by
  suffices Probe p w (fun x => f.pos (tx t x 0) (sp (tx t x))) r by simpa
  refine probe 0 (fun z => f.pos (z 0) (sp z)) (fun u x h =>
    ((sf u).pos.halo h).of_le (by upar)) ?_ (by simpa using tx_comp t' r') (fun u => by
      simpa using small_tx (h u) (e u))
  intro x c a
  simp only [sub_zero] at c a
  simpa only [Face.shift, sub_add_sub_cancel, sp_sub, sp_tx, sub_zero, Face.loc] using
    sp_comp ((cf.shift.app c a).add cf.center)

end

namespace Day
variable [Device] [Cal.Program] [Built] [Bench] [Stock] [Scope] [Gait] [Master] [Session]

structure Input (p : Precision) (w : Work) (e : Var ℤ) (D : Var Day) (n : Var ℕ) : Prop where
  success [Point] : Active w → Success (cal.time e) D n
  delta : Here w (D.δ = 0)
  size : Size p w n
  trial : Trial.Feasible p w D.τ
  src : Face.Exec p w (cal.time e) D.bow.src
  dst : Face.Exec p w (cal.time e) D.bow.dst
  tick : ∀ ⦃v⦄, v ⊒[model] w → ∀ i : Var ℕ, Count p v i → Here v (0 < i ∧ i ≤ n) →
    Comp (plan p) v (D.tick i - cal.time e)
  h : Comp (plan p) w D.h
  K : Comp (plan p) w D.K
  cost [Point] : Active w → ExactCost (-1) D.K
  ask : Comp (plan p) w D.ask
  imp : Few model w D.imp

structure View (p : Precision) (w : Work) (e : Var ℤ) (D : Var Day) (n : Var ℕ) (z : Var W) :
    Prop extends Input p w e D n where
  data : Comp (plan p) w z
  tiny [Point] : Active w → ‖z - mark‖ ≺[yc] 1

variable {p : Precision} {w v : Work} {e : Var ℤ} {D : Var Day} {n : Var ℕ} {z : Var W}
variable {i : Var ℕ} {y : Slice (Y n)}

lemma Input.mono (h : Input p w e D n) (s : v ⊒[model] w) : Input p v e D n :=
  ⟨fun a => h.success (a.up s), h.delta.mono s, ⟨h.size.1.mono s, h.size.2.mono s⟩, h.trial.mono s,
    h.src.mono s, h.dst.mono s, fun _ r => h.tick (r.trans s), h.h.mono s, h.K.mono s,
    fun a => h.cost (a.up s), h.ask.mono s, h.imp.mono s⟩

namespace View
open FacePatch

variable (h : View p w e D n z)
include h

lemma mono (s : v ⊒[model] w) : View p v e D n z :=
  ⟨h.toInput.mono s, h.data.mono s, fun a => h.tiny (a.up s)⟩

lemma spot [Point] (a : Active w) : Spot z :=
  .mk' (h.tiny a)

lemma sep [Point] (a : Active w) : 1 ≲[(plan p).poly] D.h :=
  ((h.success a).mod_wave p).2

lemma cuts [Point] (a : Active w) :
    Negative.Cuts (D.film n) (cal.time e) z :=
  (h.success a).cuts _ (by simpa [show pose mark = 0 by simp [mark]] using
    ((Mic.of_zero (h.tiny a)).map poseL).tiny)

lemma time (ci : Count p w i) (b : Here w (i ≤ n+1)) :
    Comp (plan p) w ((D.film n).time z i - cal.time e) := by
  refine Count.split ci h.size.1 b ?_ ?_ ?_
  · intro _ s g
    refine (((h.src.center.app 0).add (h.data.app (.src 0))).mono s).congr (g.map fun g => ?_)
    rw [g, Negative.time_zero, ← sub_add_eq_add_sub]
    rfl
  · intro _ s g
    refine (((h.dst.center.app 0).add (h.data.app (.dst 0))).mono s).congr (g.map fun g => ?_)
    rw [g, Negative.time_last, ← sub_add_eq_add_sub]
    rfl
  · intro _ s g
    exact (h.tick s i (ci.mono s) g).congr
      (g.map fun g => by rw [Negative.time_mid _ _ g.1 g.2]; rfl)

lemma probe {u : Var ℝ} (c : Comp (plan p) w u)
    (s : ∀ [Point], Active w → u ≺[yc] 1) :
    Probe p w (D.bow.src.pos (z (.src 0))) (tx u (sp (pose z).1)) :=
  pos_comp h.src (fun a => (h.success a).base.src) (h.data.app _)
    (tx_comp c (sp_comp (pose_comp h.data).fst)) (fun a => (h.spot a).l)
    (fun a => small_tx (s a) (h.spot a).src)

lemma left {u : Var ℝ} (c : Comp (plan p) w u)
    (s : ∀ [Point], Active w → u ≺[yc] 1) :
    Comp (plan p) w ((D.film n).left z u) :=
  (h.probe c s).val

lemma right : Comp (plan p) w ((D.film n).right z) :=
  (pos_comp h.dst (fun a => (h.success a).base.dst) (h.data.app (.dst 0))
    (sp_comp (pose_comp h.data).snd) (fun a => (h.spot a).r)
    (fun a => (h.spot a).dst)).val

end View

structure Visit (p : Precision) (w : Work) (e : Var ℤ) (D : Var Day) (n : Var ℕ) (z : Var W)
    (y : Slice (Y n)) : Prop extends View p w e D n z where
  access : Access p w y
  short [Point] : Active w → y .u ≺[yc] 1

namespace Visit
variable (h : Visit p w e D n z y)
include h

lemma mono (s : v ⊒[model] w) : Visit p v e D n z y :=
  ⟨h.toView.mono s, h.access.mono s, fun a => h.short (a.up s)⟩

lemma x (ci : Count p w i) (b : Here w (i ≤ n+1)) :
    Comp (plan p) w ((D.film n).x z y i) :=
  Count.split ci h.size.1 b
    (fun _ s g => ((h.left h.access.u h.short).mono s).congr
      (g.map fun g => by rw [g, Negative.x_zero]))
    (fun _ s g => (h.right.mono s).congr (g.map fun g => by rw [g, Negative.x_last]))
    (fun _ s g => (h.access.mono s).x (h.size.1.mono s) (ci.mono s) g _ _)

lemma leftErr : Comp (plan p) w ((D.film n).leftErr z y) := by
  have a := h.probe h.access.u h.short
  refine (h.data.app _).sub (Comp.dot
    ((a.pd 0).congr (a.diff.map fun d => (hasDerivAt_tx_left d).deriv.symm))
    (h.access.k (Comp.nat 0) (.of_all (Nat.zero_le _))))

lemma leftSlope : Comp (plan p) w ((D.film n).leftSlope z y) :=
  have i := Comp.nat (P:=plan p) (W:=w) 0
  have b : Here w (0 ≤ n+1) := .of_all (Nat.zero_le _)
  (h.data.app _).smul (cov_comp h.src (fun a => (h.success a).base.src)
    (h.time i b) (h.x i b)
    (fun a => (h.spot a).src_near (h.success a).base.src (h.short a)))

lemma rightSlope : Comp (plan p) w ((D.film n).rightSlope z y) :=
  have i := h.size.1.nat_add (Comp.nat 1)
  have b : Here w (n+1 ≤ n+1) := .of_all le_rfl
  (h.data.app _).smul (cov_comp h.dst (fun a => (h.success a).base.dst)
    (h.time i b) (h.x i b) (fun a => (h.spot a).dst_near (h.success a).base.dst))

lemma gate : Comp (plan p) w (Meter.gate (D.film n) D.h z y) := by
  refine Comp.max (peak_comp (h.size.1.nat_add (Comp.nat 1)) _ ?_) (peak_comp h.size.1 _ ?_)
  · intro _ s i ci b
    have x := (h.mono s).x ci b
    exact (Comp.ofNat.mul (x.dot x).sqrt).sub Comp.ofNat
  · intro _ s i ci b
    have v := h.mono s
    exact Comp.ofNat.sub ((v.access.k ci b).norm.div v.h v.sep)

variable [MasterSym] [CartoonExec]

omit [Device] [Cal.Program] [Built] [Bench] [Stock] [Scope] [Gait] [Session] [CartoonExec] h in
private lemma hom {c : Coeff} {s t r : ℝ} {x k : V 3} (hr : 0 < r) :
    (front c).p s t x (r • k) = r • (front c).p s t x k := by
  have e : (fun z => front c s t z (r • k)) = r • (fun z => front c s t z k) :=
    funext fun _ => phase_smul hr
  funext i
  rw [Pi.smul_apply, Band.p, Band.p, e, pd, fderiv_const_smul_field]
  rfl

lemma slot (c : Here w (Clear (D.film n) D.h z y))
    (ci : Count p w i) (b : Here w (i ≤ n)) :
    Comp (plan p) w ((D.film n).pred z y i) ∧ Comp (plan p) w ((D.film n).p z y i) := by
  let j : Var ℕ := i+1
  have l : Here w (j ≤ n+1) := b.map Nat.succ_le_succ
  have cj : Count p w j := ci.nat_add (Comp.nat 1)
  have t := h.time ci (b.map Nat.le_succ_of_le)
  let r : Var ℝ := ‖y.k i‖
  have k := h.access.k ci b
  have g : Here w (D.h ≤ r) := here_all (¿c).k i ¿b
  have p' : Here w (0 < r) := .of fun a => filter_all _ => (¡(h.success a).pos).trans_le ¡(g.ev a)
  have s := (k.norm.inv (fun a => (h.sep a).trans
    (.of_le ((h.success a).pos.mono le_of_lt) (g.ev a)))).smul k
  have v : CartVisit p w e ((D.film n).time z i) ((D.film n).time z j)
      ((D.film n).x z y j) (r⁻¹ • y.k i) := by
    refine ⟨fun a => ⟨?_, ?_, ?_⟩, h.x cj l, s, t, h.time cj l⟩
    · filter_upwards [(h.cuts a).short, b.ev a] with _ d b
      rw [abs_of_pos (d i b).1]; exact (d i b).2
    · exact .of_le (.of_forall (norm_nonneg _))
        (filter_all _ => (norm_le_rad _).trans (((¡(c.ev a)).rad j ¡(l.ev a)).trans (by norm_num)))
    · refine .of_ev_eq ((p'.ev a).mono fun e => ?_)
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr e).le, inv_mul_cancel₀ e.ne']
  have f := v.front h.trial
  refine ⟨f.y.congr (p'.map fun e => y_smul (inv_pos.mpr e)), (k.norm.smul f.p).congr
    (p'.map fun e => ?_)⟩
  change r • (front _).p _ _ _ (r⁻¹ • _) = _
  rw [hom (inv_pos.mpr e), smul_inv_smul₀ e.ne']
  rfl

lemma core (c : Here w (Clear (D.film n) D.h z y)) :
    Comp (plan p) w (Meter.core (D.film n) D.h z y) := by
  have a := h.access.k (Comp.nat 0) (.of_all (Nat.zero_le _))
  refine Comp.max (h.leftErr.norm.max (((a.sub h.leftSlope).norm.div h.h h.sep).sub Comp.one))
    (peak_comp h.size.1 _ ?_)
  intro v s j cj b
  have t := h.mono s
  have ⟨u, p'⟩ := t.slot (c.mono s) cj b
  refine (u.sub (t.x cj (b.map Nat.le_succ_of_le))).norm.max
    (Comp.branch (cj.safe.run.lt t.size.1.safe.run) ?_ ?_)
  · have r := Ref.cut (M:=model) (W:=v) (j < n)
    have g := t.mono r
    exact ((((p'.mono r).sub (g.access.k ((cj.mono r).nat_add (Comp.nat 1)) (here_cut _))).norm.div
      g.h g.sep)).congr ((here_cut _).map fun l => (ite_eq_left l).symm)
  · exact ((((p'.sub t.rightSlope).norm.div t.h t.sep).sub Comp.one).mono (.cut _)).congr
      ((here_cut _).map fun l => (ite_eq_right l).symm)

end Visit

lemma View.score [MasterSym] [CartoonExec] (h : View p w e D n z) (a : Access p w y) :
    Comp (plan p) w (Meter.score (D.film n) D.h z y) := by
  refine latch_comp (((a.u.sub (h.data.app _)).abs.div h.h h.sep).sub Comp.one) ?_
  intro v s c
  have g := h.mono s
  have t : Visit p v e D n z y :=
    ⟨g, a.mono s, fun a => (g.spot a).tube
      (filter_all _ => early ¡(g.success a).pos ¡(c.ev a)) (g.success a).tiny⟩
  refine latch_comp t.gate (fun _ r c => (t.mono r).core ?_)
  exact .of fun a => filter_all _ => clear ¡(t.success (a.up r)).pos ¡(c.ev a)

lemma View.visit [MasterSym] [CartoonExec] [NegAPI] (h : View p w e D n z) :
    Visit p w e D n z (D.center n z) := by
  have m [Point] (a : Active w) := (h.success a).meter (h.delta.ev a) (h.tiny a) p
  refine ⟨h, VecAccess.of_root _ h.size.dim.safe.run h.size.2
    (fun y => Meter.score (D.film n) D.h z y) (fun _ s _ => (h.mono s).score)
    (fun a => (m a).1) (.of fun a => ?_) (fun a y _ => (m a).2.2 y), fun a => ?_⟩
  · ugrow [(m a).2.1]
  · exact (h.spot a).tube (filter_all _ =>
      (Meter.read ¡(h.success a).pos (¡(m a).2.1).le one_pos).u) (h.success a).tiny

end Day

/-! ## Reading further into the roll -/

section
variable [Session]

def pinpoint {X : Type} [NormedAddCommGroup X] (w : Work) (x y : Var X) :=
  ∀ [Point], Active w → Speck x y

/-- Accessible phase-like germ at `x`. -/
structure Glow (p : Precision) (w : Work) (f : Var (Patch → ℝ)) (x : Var Patch) : Prop where
  jet [Point] : Active w → ∀ y : Hy Patch, Speck x y → AllJetAt (plan p).poly 1 f y
  sample : ∀ y : Var Patch, Comp (plan p) w y → pinpoint w x y → Comp (plan p) w (f y)

variable {p : Precision} {w : Work}

namespace Glow
variable {f : Var (Patch → ℝ)} {x u v : Var Patch}

lemma step (h : Glow p w f x) (b : Comp (plan p) w v) :
    Glow p w (fun y => fderiv ℝ f y v) x := by
  constructor
  · intro _ a y e
    simpa using (h.jet a y e).fderiv.clm_apply_const (b.bound_norm a)
  intro y c e
  refine Comp.fderiv_ball f b Session.wave (fun _ => p.hh_same.2) ?_ ?_
  · intro _ a z s
    refine h.jet a _ ((e a).trans ?_) 2
    simpa only [Speck, add_sub_cancel_left] using
      (show ‖z‖ ≺[sub] 1 from fun e => s (e.mono p.sub_le))
  · intro z d r
    exact h.sample _ (c.add d) (fun a => (e a).trans (by
      simp only [Speck, add_sub_cancel_left]; ugrow [r.ev a, session_ok.strict]))

lemma val (h : Glow p w f x) (c : Comp (plan p) w x) : Comp (plan p) w (f x) :=
  h.sample _ c (fun _ => .refl _)

lemma second (h : Glow p w f x) (c : Comp (plan p) w x) (a : Comp (plan p) w u)
    (b : Comp (plan p) w v) :
    Comp (plan p) w (fderiv ℝ (fderiv ℝ f) x u v) := by
  refine (((h.step b).step a).val c).congr (.of fun s => ?_)
  have d := ((h.jet s x (.refl _)).fderiv 1).cd
  exact d.mono (fun t => by
    have g := (t.differentiableAt (by decide)).hasFDerivAt
    dsimp only
    rw [(g.clm_apply (hasFDerivAt_const ..)).fderiv]
    simp)

lemma cloud (h : Glow p w f x) (c : Comp (plan p) w x) (b : Comp (plan p) w v)
    (e : pinpoint w x (x+v)) :
    Comp (plan p) w (Negative.cloud f x v) := by
  simp only [Negative.cloud_eq]
  exact (h.sample _ (c.add b) e).sub (((h.val c).add ((h.step b).val c)).add
    ((Comp.ofNat.inv (fun _ => by ugrow [])).mul (h.second c b b)))

end Glow
variable {n i : Var ℕ} {y : Slice (Y n)}

structure Bit (p : Precision) (w : Work) (n i : Var ℕ) : Prop where
  count : Count p w i
  fits : Here w (i ≤ n)

lemma Access.coord (a : Access p w y) (cn : Count p w n) (ci : Count p w i)
    (b : Here w (i ≤ n+1)) : Comp (plan p) w (y.x i) := by
  refine Count.split ci cn b (fun _ _ e => Comp.zero.congr (e.map fun e => by simp [Y.x, e]))
    (fun _ _ e => Comp.zero.congr (e.map fun e => by simp [Y.x, e])) ?_
  intro _ s e
  exact ((a.mono s).x (cn.mono s) (ci.mono s) e default 0).congr (e.map fun e => by
    simp [Negative.x, Y.x, e.1.ne', show i-1<n by omega])

lemma Access.crop (a : Access p w y) (cn : Count p w n) (e : Bit p w n i) :
    Comp (plan p) w (focusP i y) := by
  refine Comp.pi_fixed fun b => ?_
  rcases b with ⟨⟩|j|j|j
  · exact Comp.ite (e.count.safe.run.eq Runs.zero) a.u Comp.zero
  · exact (a.k e.count e.fits).app j
  · exact (a.coord cn e.count (e.fits.map Nat.le_succ_of_le)).app j
  · exact (a.coord cn (e.count.nat_add (Comp.nat 1)) (e.fits.map Nat.succ_le_succ)).app j

lemma Bit.cord (e : Bit p w n i) (cn : Count p w n) {a : Slice (Ix n)}
    (c : Runs model w ((list n).rank a)) : Comp (plan p) w (Roll.cord i a) := by
  refine Access.crop ?_ cn e
  intro _ s j d
  exact ((Comp.ite (Feas.Flag.of_rank_eq d (c.mono s)) Comp.one Comp.zero).congr
    (.of_all (by intro _ _; simp [Pi.single_apply])))

lemma xjac {f : Var Face} {t : Var ℝ} {x : Var (V 3)} (h : Probe p w (f.pos t) x) :
    Comp (plan p) w (f.xjac t x) := by
  unfold Face.xjac
  exact Comp.abs (Comp.det (Comp.matrix_fixed fun i j => (h.pd j).app i))

end

namespace Day
variable [Device] [Cal.Program] [Built] [Bench] [Stock] [Scope] [Gait] [Master] [Session]

structure Tap (p : Precision) (w : Work) (e : Var ℤ) (D : Var Day) (n : Var ℕ) (z : Var W)
    (i : Var ℕ) : Prop extends View p w e D n z, Bit p w n i

variable {p : Precision} {w v : Work} {e : Var ℤ} {D : Var Day} {n : Var ℕ} {z : Var W}
variable {i : Var ℕ} {y : Slice (Y n)}

local instance fact [Point] : Fact Scale.Ok := ⟨session_ok⟩

lemma View.scene [NegAPI] (h : View p w e D n z) [Point] (a : Active w) :
    Scene (cal.time e) D n z :=
  (h.success a).scene.mark (h.tiny a)

namespace Tap
variable (h : Tap p w e D n z i)
include h

lemma pulse : Feas.Flag model w ((D.white n).pulse i = true) :=
  ((h.imp.test (· = true)).and (h.count.safe.run.eq Runs.zero)).congr
    (.of_all (by intro _ _; simp [Roll.pulse, white, roll]))

lemma timer : Comp (plan p) w ((D.film n).timer z i) :=
  ((h.time (h.count.nat_add (Comp.nat 1)) (h.fits.map Nat.succ_le_succ)).sub
    (h.time h.count (h.fits.map Nat.le_succ_of_le))).congr
    (.of_all (sub_sub_sub_cancel_right ..))

variable {x : Var Patch}
variable (c : Comp (plan p) w x) (s : pinpoint w ((D.white n).p z i) x)
include c

omit [Device] [Program] [Built] [Bench] [Stock] [Scope] [Gait] [Master] h in
lemma k : Comp (plan p) w x.k := Comp.pi_fixed fun _ => c.app _

lemma snd : Comp (plan p) w ((D.film n).snd z i x) :=
  Comp.ite (h.count.safe.run.eq h.size.1.safe.run) h.right (Comp.pi_fixed fun _ => c.app _)

variable [NegAPI] [MasterSym] [CartoonExec]

omit c in
lemma crop : Comp (plan p) w ((D.white n).p z i) :=
  h.visit.access.crop h.size.1 h.toBit

include s

lemma probe : Probe p w (D.bow.src.pos (z (.src 0))) (tx x.u (sp (pose z).1)) := by
  refine h.toView.probe (c.app _) (fun a => ?_)
  have r := h.visit.short a
  let v : Hy ℝ := ((D.white n).p z i).u
  have t : v ≺[yc] 1 := by
    have b : Ev (|v| ≤ |D.center n z .u|) := .of_forall (by
      intro; simp only [v, Roll.p, focusP_u]; split
      · exact le_rfl
      · simp)
    ugrow [r, b]
  have g : |x.u - v| ≺[yc] 1 := ((s a).mic.map Patch.getU).tiny
  ugrow [g, t]

lemma pull : Comp (plan p) w ((D.film n).pull z i x) :=
  Comp.ite (h.count.safe.run.eq Runs.zero) (xjac (h.probe c s)) Comp.one

lemma fst : Comp (plan p) w ((D.film n).fst z i x) :=
  Comp.ite (h.count.safe.run.eq Runs.zero) (h.probe c s).val (Comp.pi_fixed fun _ => c.app _)

variable [Tempo] [BuiltOK]

omit [MasterSym] [CartoonExec] in
lemma cart : CartVisit p w e ((D.film n).time z i) ((D.film n).time z (i+1))
    ((D.film n).snd z i x) x.k :=
  ⟨fun a => ((h.scene a).white.toRig.frame (h.fits.ev a) (s a)).ready.asking,
    h.snd c, k c, h.time h.count (h.fits.map Nat.le_succ_of_le),
    h.time (h.count.nat_add (Comp.nat 1)) (h.fits.map Nat.succ_le_succ)⟩

lemma flare : Comp (plan p) w ((D.film n).flare z i x) :=
  (Comp.ite (h.count.safe.run.eq Runs.zero) ((h.data.app _).mul (c.app _)) Comp.zero).add
    (((h.cart c s).front h.trial).phase.sub ((h.fst c s).dot (k c)))

omit [Tempo] [BuiltOK] in
lemma slot {A : Var Cast} (t : ∀ imp : Bool,
    Comp (plan p) w (A imp ((D.film n).mix z i x))) :
    Comp (plan p) w ((D.white n).slot z A i x) := by
  refine Comp.smul ?_ ((h.pull c s).smul ?_)
  · exact (Comp.one.mul Comp.one).mul Comp.one
  · exact ((Comp.ite (P:=plan p) h.pulse (t true) (t false)).congr (.of_all (by
      intro _ _
      dsimp only
      cases (D.white n).pulse i <;> rfl)))

omit c s

lemma glow : Glow p w ((D.film n).flare z i) ((D.white n).p z i) where
  jet a _ e k := (((h.scene a).white.lens.flare (h.fits.ev a) e).restrict.sharp.atOne
    (.const k)).mono_budget p.sub_le
  sample _ d v := h.flare d v

lemma light : Comp (plan p) w ((D.white n).light z i) :=
  ((((h.cart h.crop (fun _ => .refl _)).front h.trial).J).log (fun a =>
    ((h.scene a).white.toRig.j (h.fits.ev a)).2.mono (level_le_sub.trans p.sub_le))).add h.timer

lemma dim : Comp (plan p) w (Real.exp (-(D.white n).light z i)) :=
  h.light.neg.exp (fun a => (((h.scene a).white.lens.exp
    (h.fits.ev a)).val.real_one).mono p.sub_le)

lemma seed : Comp (plan p) w (D.seeds n z i) :=
  h.dim.smul (h.slot h.crop (fun _ => .refl _) (fun imp =>
    ((h.cart h.crop (fun _ => .refl _)).front h.trial).lead imp))

omit [MasterSym] in
include c s in
lemma swSlot {m : Var Fld} (b : ReadExec p w (cal.time e) m) (imp : Bool) :
    Comp (plan p) w (D.sw m imp ((D.film n).mix z i x)) :=
  (h.cart c s).swatch h.trial h.h (fun a => ⟨(h.success a).pos,
    (h.success a).h.mono level_le_sub⟩) b imp

end Tap

variable [NegAPI] [Tempo] [BuiltOK]

namespace View
variable (h : View p w e D n z)
include h

lemma R : Comp (plan p) w (D.white n).reel.R :=
  h.K.rpow Comp.decimal.neg (.of fun a => (h.scene a).white.lens.K_pos)
    (fun a => by
      have c := (h.cost a).same.2
      simp only [Real.rpow_neg_one] at c
      ugrow [c, p.hh_same, p.sub_le])
    (fun a => (((h.scene a).white.lens.R.mono (by upar)).real_one).mono p.sub_le)

variable [MasterSym] [CartoonExec]

lemma fringe : Comp (plan p) w ((D.white n).reel.fringe z) := by
  have d : Comp (plan p) w D.δ := Comp.zero.congr (h.delta.map Eq.symm)
  exact (h.K.mul ((h.data.app _).mul (h.visit.access.u.sub ((h.data.app _).add d)))).congr
    (.of fun a => (h.scene a).white.lens.fringe_eq.mono Eq.symm)

lemma H : MatAccess (plan p) w (list n) ((D.white n).reel.H z) := by
  intro v s i j ci cj
  have t := h.mono s
  refine ((t.size.1.nat_add (Comp.nat 1)).sum_range'
    (fun a => (D.white n).second a z (Roll.cord a j) (Roll.cord a i)) ?_).congr
      (.of fun b => (t.scene b).white.lens.focus.mono fun f => (Roll.hess _ f ..).symm)
  intro u r a ca g
  have l : Tap p u e D n z a := ⟨t.mono r, ca, g.map Nat.lt_succ_iff.mp⟩
  exact l.glow.second l.crop (l.cord l.size.1 (cj.mono r)) (l.cord l.size.1 (ci.mono r))

end View
end Day

section
variable {P : Plan} {w : Work}

lemma dye {b : Var ℂ} {x : Var Proc} (t : Comp P w b) (m : Comp P w x) :
    Comp P w (b • x) :=
  Comp.matrix_fixed fun i j => t.mul_complex (m.entry i j)

lemma tint {x : Var ℝ} (c : Comp P w x) : Comp P w (cis x) := by
  simpa only [cis, mul_comm _ Complex.I] using c.exp_I

end

namespace Roll
variable {n : ℕ} (D : Roll n) (a : Cast) (z : W) (i : ℕ) (x : Patch)

lemma tinted_tile :
    (D.tinted a).reel.tile z i x =
      D.reel.shade z i x • D.slot z D.cast i (D.reel.atP z i x) := rfl

lemma tinted_tilt :
    (D.tinted a).reel.tilt z i x =
      D.reel.shade z i x • D.slot z a i (D.reel.atP z i x) := rfl

end Roll

namespace Day.Tap
variable [Device] [Cal.Program] [Built] [Bench] [Stock] [Scope] [Gait] [Master] [Session]
attribute [local instance] fact
variable [NegAPI] [Tempo] [BuiltOK] [MasterSym] [CartoonExec]
variable {p : Precision} {w v : Work} {e : Var ℤ} {D : Var Day} {n : Var ℕ} {z : Var W}
variable {i : Var ℕ} {y : Slice (Y n)}

lemma tile (h : Tap p w e D n z i) {m : Var Fld} (b : ReadExec p w (cal.time e) m)
    {x : Var Patch} (c : Comp (plan p) w x) (cx : ∀ [Point], Active w → Cost 0 x) :
    Comp (plan p) w ((D.roll n m).reel.tile z i x) ∧
    Comp (plan p) w ((D.roll n m).reel.tilt z i x) := by
  have r := h.R.smul c
  have s : pinpoint w ((D.white n).p z i) ((D.white n).reel.atP z i x) :=
    fun a => (h.scene a).white.lens.speck (cx a)
  have g : Comp (plan p) w ((D.white n).reel.atP z i x) := h.crop.add r
  have q := (tint (h.K.mul (h.glow.cloud h.crop r s))).mul_complex h.dim.ofReal
  have a : ReadExec p w (cal.time e) 0 := ⟨.zero, fun _ => .zero⟩
  have q₀ : Comp (plan p) w ((D.white n).reel.shade z i x) := q
  have c₁ := dye q₀ (h.slot (A:=D.sw 0) g s (fun d => h.swSlot g s a d))
  have c₂ := dye q₀ (h.slot (A:=D.sw m - D.sw 0) g s
    (fun d => (h.swSlot g s b d).sub (h.swSlot g s a d)))
  exact ⟨c₁.congr (.of_all (by
    intro _ _
    dsimp only
    rw [D.roll_eq n m, Roll.tinted_tile]
    rfl)), c₂.congr (.of_all (by
      intro _ _
      dsimp only
      rw [D.roll_eq n m, Roll.tinted_tilt]))⟩

end Day.Tap

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass
