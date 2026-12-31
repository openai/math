module

import Mathlib.Analysis.SpecialFunctions.Sqrt

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Leading

/-!
# Bridge: the four tracks and their changes of lead

Use a bridge pencil with top label width set by grazing, and overlay
three new pencils (**mates**) on it. The mates have the following roles:

* bury the bridge before it encounters the wall;
* separate the two contacts with the wall among different mates. Adjacent
  mates change places (as to which one is higher) while safely buried
  inside the corresponding wall arm.

To this end we compute fully explicit meridian parameters and verify
the necessary crossing inequalities. `Board` fixes constants before any
years run; `Board.plate` gives rectangle and ruling parameters.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped KArith RealLinear TrigBox

open Real Set

abbrev Track := Fin 4

structure Board where
  p : ℝ
  pos : 0 < p
  small : p ≤ 1e-20
  y₁ : ℝ
  y₂ : ℝ
  loc₁ : y₁ ∈ Icc 0.5667 0.5670
  loc₂ : y₂ ∈ Icc 0.5691 0.5694

namespace Board

variable (b : Board)

lemma ppos (m : ℕ) : 0 < b.p ^ m := pow_pos b.pos m

lemma prev (n m : ℕ) (h : Nat.ble (n+1) m = true) : b.p ^ m ≤ 1e-20 * b.p ^ n := by
  apply le_trans (pow_le_pow_of_le_one b.pos.le (by rlinear [b.small]) (Nat.le_of_ble_eq_true h))
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right b.small (b.ppos n).le

lemma firstpow : b.p ^ 1 = b.p := pow_one b.p

meta section
open Lean Elab Meta Tactic

/-- `pencil b [h, ...]` applies rlinear with diminishing-power hints about `b.p`. -/
scoped syntax "pencil" ppSpace term:max (colGt &" report")? (colGt " [" term,* "]")? : tactic

elab_rules : tactic
| `(tactic| pencil $b:term $[report%$r]? $[[$hs,*]]?) => do
  closeMainGoalUsing `pencil fun goal _ => do
    let e ← elabTerm b (some (mkConst ``Board))
    let facts ← (hs.map (·.getElems) |>.getD #[]).mapM (fun t => elabTerm t none)
    let (_,pows) ← StateT.run (s:= #[1]) do
      for g in (← facts.mapM (fun x => inferType x)).push goal do
        (← instantiateMVars g).forEach fun t => do
          if t.isAppOfArity ``HPow.hPow 6 then
            if let some p := t.appArg!.nat? then
              if p > 1 && !(← get).contains p then modify (·.push p)
    let mut facts := (facts.push (mkApp (mkConst ``small) e)).push (mkApp (mkConst ``firstpow) e)
    let mut n := 1
    let rfl ← mkEqRefl (toExpr true)
    for m in pows.qsort (· ≤ ·) do
      if n < m then
        facts := facts.push (mkApp4 (mkConst ``prev) e (toExpr n) (toExpr m) rfl)
        n := m
    RealLinear.prove goal (facts.push (mkApp2 (mkConst ``ppos) e (toExpr n))) #[] r.isSome

end

lemma budget : b.p ∈ Icc 0 0.001 := by pencil b

/-! ## The meridian model -/

def turn : Fin 3 → ℝ
| 0 => 0.49
| 1 => b.y₁
| 2 => b.y₂

def weight (k : Fin 3) : ℝ := if k = 0 then b.p^4 else b.p^5

def pitch (i : Track) : ℝ := 0.5 + i.val * b.p^7

def graph (i : Track) (c y : ℝ) : ℝ :=
  Fin.induction
    (c + (0.24 - c) * cosh (lap c y))
    (fun k s => s + b.weight k * sinh (lap c y - lap c (b.turn k))) i

/-- Its lap-time derivative. -/
def vel (i : Track) (c y : ℝ) : ℝ :=
  Fin.induction
    ((0.24 - c) * sinh (lap c y))
    (fun k s => s + b.weight k * cosh (lap c y - lap c (b.turn k))) i

/-- Radial height of the top ruling at given latitude. -/
def top (i : Track) (y : ℝ) : ℝ := b.graph i (b.pitch i) y

def slope (i : Track) (y : ℝ) : ℝ :=
  b.vel i (b.pitch i) y * lapRate (b.pitch i) y

lemma pitch_zero : b.pitch 0 = 0.5 := by simp [pitch]

lemma top_zero (y : ℝ) : b.top 0 y = ridge 0.24 y := by
  rw [top, b.pitch_zero]
  rfl

lemma graph_succ (k : Fin 3) (c y : ℝ) :
    b.graph k.succ c y =
      b.graph k.castSucc c y + b.weight k * sinh (lap c y - lap c (b.turn k)) := by
  simp only [graph, Fin.induction_succ]

lemma vel_succ (k : Fin 3) (c y : ℝ) :
    b.vel k.succ c y =
      b.vel k.castSucc c y + b.weight k * cosh (lap c y - lap c (b.turn k)) := by
  simp only [vel, Fin.induction_succ]

lemma top_one (y : ℝ) : b.top 1 y = first b.p y := by
  rw [top, show b.pitch 1 = 0.5+b.p^7 by simp [pitch]]
  rfl

/-- Rotating reference latitude. -/
lemma shift (i : Track) (c z y : ℝ) :
    let t := lap c y - lap c z
    b.graph i c y =
      c + (b.graph i c z - c)*cosh t + b.vel i c z*sinh t ∧
    b.vel i c y = (b.graph i c z - c)*sinh t + b.vel i c z*cosh t := by
  dsimp only
  induction i using Fin.induction with
  | zero =>
    simp only [graph, vel, Fin.induction_zero]
    generalize lap c y = x
    generalize lap c z = w
    obtain ⟨u,rfl⟩ : ∃ u, x = w+u := ⟨x-w,by karith⟩
    rw [cosh_add, sinh_add, add_sub_cancel_left w]
    constructor <;> karith
  | succ k ih =>
    simp only [graph_succ, vel_succ, ih.1, ih.2]
    rw [show lap c y - lap c (b.turn k) =
      lap c y - lap c z + (lap c z - lap c (b.turn k)) by karith, sinh_add, cosh_add]
    constructor <;> karith

lemma weight_bounds (k : Fin 3) : b.weight k ∈ Icc (b.p^5) (b.p^4) := by
  unfold weight
  pencil b

lemma weight_box (k : Fin 3) : b.weight k ∈ Icc 0 0.000001 := by
  pencil b [b.weight_bounds k]

lemma turn_bounds (k : Fin 3) : b.turn k ∈ Icc 0.49 0.5694 := by
  fin_cases k
  · change (0.49:ℝ) ∈ _
    rlinear
  · change b.y₁ ∈ _
    rlinear [b.loc₁]
  · change b.y₂ ∈ _
    rlinear [b.loc₂]

lemma pitch_close (i : Track) : b.pitch i ∈ Icc 0.5 (0.5 + 3*b.p^7) := by
  unfold pitch
  fin_cases i <;> norm_num <;> pencil b

lemma pitch_bounds (i : Track) : b.pitch i ∈ Icc (-0.501) 0.501 := by
  pencil b [b.pitch_close i]

lemma pitch_sep {i j : Track} (h : i < j) : b.pitch i + b.p^7 ≤ b.pitch j := by
  have : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast Fin.lt_def.mp h
  unfold pitch
  karith [this * b.ppos 7]

/-! ### Stability on changing pitch -/

private def BddJet (f : ℝ → ℝ) (x r : ℝ) :=
  ∃ u, HasDerivAt f u x ∧ u ∈ Icc (-r) r

private theorem BddJet.step {f g : ℝ → ℝ} {x r : ℝ}
    (h : BddJet f x r) (k : BddJet g x 1) :
    BddJet (fun t => f t + g t) x (r+1) := by
  obtain ⟨_,hu,hb⟩ := h
  obtain ⟨_,hv,hc⟩ := k
  exact ⟨_,hu.add hv, by rlinear [hb,hc]⟩

variable {c x y : ℝ}

private theorem lap_pitch (hc : c ∈ Icc (-0.501) 0.501) (hy : y ∈ Icc (-0.97) 0.97) :
    BddJet (lap · y) c 100 := by
  have e : HasDerivAt (fun t : ℝ => t^2) (2*c) c := by
    simpa using (hasDerivAt_id' c).fun_pow 2
  have d := (e.const_sub 1).sqrt (ne_of_gt (by trigbox [hc]))
  refine ⟨_, (hasDerivAt_arcsin (lap_arg hc hy).1.ne' (lap_arg hc hy).2.ne).comp c
    ((hasDerivAt_const _ (sin y)).div d (ne_of_gt (by trigbox [hc]))), ?_⟩
  trigbox [hc,hy]

private theorem rate_pitch (hc : c ∈ Icc (-0.501) 0.501) (hy : y ∈ Icc (-0.97) 0.97) :
    BddJet (lapRate · y) c 100 := by
  have e : HasDerivAt (fun t : ℝ => t^2) (2*c) c := by
    simpa using (hasDerivAt_id' c).fun_pow 2
  have d := (e.const_sub (cos y ^ 2)).sqrt (ne_of_gt (by trigbox [hc,hy]))
  refine ⟨_, (hasDerivAt_const _ (cos y)).div d (ne_of_gt (by trigbox [hc,hy])), ?_⟩
  trigbox [hc,hy]

private theorem graph_pitch (hc : c ∈ Icc (-0.501) 0.501) (hy : y ∈ Icc (-0.97) 0.97)
    (i : Track) :
    BddJet (b.graph i · y) c (1000+i.val) ∧
    BddJet (fun t => b.vel i t y * lapRate t y) c (1000+i.val) := by
  obtain ⟨_,dl,l⟩ := lap_pitch hc hy
  obtain ⟨_,dr,r⟩ := rate_pitch hc hy
  have v := lap_bounds hc hy
  have q := lapRate_bounds hc hy
  induction i using Fin.induction with
  | zero =>
    simp only [Fin.val_zero, Nat.cast_zero, add_zero]
    have d := hasDerivAt_id' c
    exact ⟨⟨_, d.add ((d.const_sub _).mul dl.cosh), by trigbox [hc,l,v]⟩,
      ⟨_, ((d.const_sub _).fun_mul dl.sinh).mul dr, by trigbox [hc,l,r,v,q]⟩⟩
  | succ k ih =>
    have ht : b.turn k ∈ Icc (-0.97) 0.97 := by rlinear [b.turn_bounds k]
    obtain ⟨_,ds,s⟩ := lap_pitch hc ht
    have u := lap_bounds hc ht
    have d := dl.fun_sub ds
    simp only [graph_succ, vel_succ, add_mul, Fin.val_succ, Nat.cast_add, Nat.cast_one,
      ← add_assoc]
    exact ⟨ih.1.step ⟨_, d.sinh.const_mul _, by trigbox [b.weight_box k,v,u,l,s]⟩,
      ih.2.step ⟨_, (d.cosh.const_mul _).mul dr, by trigbox [b.weight_box k,v,u,l,s,r,q]⟩⟩

private theorem pitch_error (f : ℝ → ℝ) (i j : Track) {r : ℝ} (hr : r ≤ 2000)
    (h : ∀ t ∈ Icc (-0.501) 0.501, BddJet f t r) :
    |f (b.pitch i) - f (b.pitch j)| ≤ 6000*b.p^7 := by
  wlog hij : b.pitch j ≤ b.pitch i generalizing i j
  · rw [abs_sub_comm]; exact this j i (le_of_not_ge hij)
  have hh := Icc_subset_Icc (b.pitch_bounds j).1 (b.pitch_bounds i).2
  obtain ⟨t,ht,e⟩ := secant (f' := deriv f) (f := f) hij (fun t ht => by
    obtain ⟨_,d,_⟩ := h t (hh ht)
    rwa [d.deriv])
  obtain ⟨u,d,l⟩ := h t (hh ht)
  rw [e, d.deriv, abs_mul]
  have : |b.pitch i - b.pitch j| ≤ 3 * b.p^7 := by
    rlinear [b.pitch_close i, b.pitch_close j]
  apply (mul_le_mul (show |u| ≤ 2000 by rlinear [l,hr]) this (abs_nonneg _) (by rlinear)).trans
  karith

theorem patch (hy : y ∈ Icc (-0.97) 0.97) (i j : Track) :
    |b.top i y - b.graph i (b.pitch j) y| ≤ 6000*b.p^7 ∧
    |b.slope i y - b.vel i (b.pitch j) y * lapRate (b.pitch j) y| ≤ 6000*b.p^7 := by
  have hi : (i.val : ℝ) < 4 := by exact_mod_cast i.isLt
  have q : (1000 : ℝ) + i.val ≤ 2000 := by rlinear [hi]
  exact ⟨b.pitch_error (b.graph i · y) i j q (fun _ ht => (b.graph_pitch ht hy i).1),
    b.pitch_error (fun t => _) i j q (fun _ ht => (b.graph_pitch ht hy i).2)⟩

/-! ### Comparison at common pitch -/

theorem weak_mul {a x d e : ℝ} (ha : |a| ≤ d) (hx : |x| ≤ e) : |a*x| ≤ d*e := by
  rw [abs_mul]
  exact mul_le_mul ha hx (abs_nonneg _) ((abs_nonneg _).trans ha)

variable (hy : y ∈ Icc (-0.97) 0.97)
include hy

lemma turn_edge (k : Fin 3) :
    (b.turn k ≤ y →
      b.top k.castSucc y + b.weight k * (y - b.turn k) - 6000*b.p^7 ≤ b.top k.succ y) ∧
    (y ≤ b.turn k →
      b.top k.succ y ≤ b.top k.castSucc y - b.weight k * (b.turn k - y) + 6000*b.p^7) := by
  have g := (b.patch hy k.castSucc k.succ).1
  rw [show b.top k.succ y = b.graph _ _ _ from rfl, graph_succ]
  have hc := b.pitch_bounds k.succ
  have ht : b.turn k ∈ Icc (-0.97) 0.97 := by rlinear [b.turn_bounds k]
  have w := (b.weight_box k).1
  constructor <;> intro h
  · have l := lap_strong hc hy ht h
    rlinear [g, mul_le_mul_of_nonneg_left (l.trans (self_le_sinh_iff.mpr
      ((sub_nonneg.mpr h).trans l))) w]
  · have l := lap_strong hc ht hy h
    have v := mul_le_mul_of_nonneg_left (l.trans (self_le_sinh_iff.mpr
      ((sub_nonneg.mpr h).trans l))) w
    rw [← neg_sub (lap _ y), sinh_neg, mul_neg] at v
    rlinear [g,v]

lemma sandwich (k : Fin 3) :
    (b.turn k + b.p ≤ y →
      b.top k.castSucc y + 0.5*b.p^6 ≤ b.top k.succ y) ∧
    (y ≤ b.turn k - b.p →
      b.top k.succ y ≤ b.top k.castSucc y - 0.5*b.p^6) := by
  have lo {v : ℝ} (h : b.p ≤ v) : b.p^6 ≤ b.weight k * v := by
    rw [pow_succ]
    exact mul_le_mul (b.weight_bounds k).1 h b.pos.le (b.weight_box k).1
  constructor <;> intro h
  · pencil b [(b.turn_edge hy k).1, h, lo (v := y - b.turn k) (by rlinear [h])]
  · pencil b [(b.turn_edge hy k).2, h, lo (v := b.turn k - y) (by rlinear [h])]

lemma close_step (k : Fin 3) :
    |b.top k.succ y - b.top k.castSucc y| ≤ 10*b.weight k ∧
    |b.slope k.succ y - b.slope k.castSucc y| ≤ 32*b.weight k := by
  obtain ⟨g,r⟩ := b.patch hy k.castSucc k.succ
  have hc := b.pitch_bounds k.succ
  have ht : b.turn k ∈ Icc (-0.97) 0.97 := by rlinear [b.turn_bounds k]
  have v := lap_bounds hc hy
  have s := lap_bounds hc ht
  have w : |b.weight k| ≤ b.weight k := by rlinear [(b.weight_box k).1]
  constructor
  · have q : |sinh (lap (b.pitch k.succ) y - lap (b.pitch k.succ) (b.turn k))| ≤ 7 := by
      trigbox [v,s]
    rw [top, graph_succ]
    pencil b [g, weak_mul w q, (b.weight_bounds k).1]
  · have q : |cosh (lap (b.pitch k.succ) y - lap (b.pitch k.succ) (b.turn k)) *
        lapRate (b.pitch k.succ) y| ≤ 30 := by
      trigbox [v,s,lapRate_bounds hc hy]
    rw [slope, vel_succ, add_mul, mul_assoc]
    pencil b [r, weak_mul w q, (b.weight_bounds k).1]

lemma three :
    (|b.top 1 y - b.top 0 y| ≤ 10*b.p^4 ∧
      |b.slope 1 y - b.slope 0 y| ≤ 32*b.p^4) ∧
    (|b.top 2 y - b.top 1 y| ≤ 10*b.p^5 ∧
      |b.slope 2 y - b.slope 1 y| ≤ 32*b.p^5) ∧
    (|b.top 3 y - b.top 2 y| ≤ 10*b.p^5 ∧
      |b.slope 3 y - b.slope 2 y| ≤ 32*b.p^5) :=
  ⟨b.close_step hy 0, b.close_step hy 1, b.close_step hy 2⟩

omit hy in
lemma tracks (i : Track) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide

omit hy in
lemma slope_zero (y : ℝ) : b.slope 0 y = rate 0.24 y := by
  rw [slope, b.pitch_zero]
  rfl

lemma near (i : Track) :
    |b.top i y - ridge 0.24 y| ≤ 11*b.p^4 ∧
    |b.slope i y - rate 0.24 y| ≤ 33*b.p^4 := by
  rw [← b.top_zero, ← b.slope_zero]
  rcases tracks i with rfl|rfl|rfl|rfl <;> pencil b [b.three hy]

lemma near_one (i : Track) (h : i ≠ 0) : |b.top i y - b.top 1 y| ≤ 20*b.p^5 := by
  rcases (tracks i).resolve_left h with rfl|rfl|rfl <;> pencil b [(b.three hy).2]

lemma change (i : Track) (h : i ≠ 0) :
    (0.4901 ≤ y → b.top 0 y + 0.00009*b.p^4 ≤ b.top i y) ∧
    (y ≤ 0.4899 → b.top i y ≤ b.top 0 y - 0.00009*b.p^4) := by
  have q :
      (0.49 ≤ y → b.top 0 y + b.p^4*(y-0.49) - 6000*b.p^7 ≤ b.top 1 y) ∧
      (y ≤ 0.49 → b.top 1 y ≤ b.top 0 y - b.p^4*(0.49-y) + 6000*b.p^7) :=
    b.turn_edge hy 0
  have l {v : ℝ} (hv : 0.0001 ≤ v) := mul_le_mul_of_nonneg_left hv (b.ppos 4).le
  constructor <;> intro e
  · pencil b [q.1, e, l (v := y-0.49) (by rlinear [e]), b.near_one hy i h]
  · pencil b [q.2, e, l (v := 0.49-y) (by rlinear [e]), b.near_one hy i h]

/-- A slope comparison allowing for launch depth differences near a contact. -/
def boost (i : Track) (y r : ℝ) := b.slope i y - r*b.top i y

private lemma boost_patch (i j : Track) {r : ℝ} (hr : |r| ≤ lapRate (b.pitch j) y) :
    |b.boost i y r - (b.vel i (b.pitch j) y * lapRate (b.pitch j) y -
      r*b.graph i (b.pitch j) y)| ≤ 30000*b.p^7 := by
  obtain ⟨g,u⟩ := b.patch hy i j
  have q := weak_mul (hr.trans (lapRate_bounds (b.pitch_bounds j) hy).2) g
  rw [mul_sub] at q
  unfold boost
  rlinear [u,q]

omit hy in
private lemma lor_boost {x r l : ℝ} (hx : x ∈ Icc (-2.54) 2.54)
    (hl : 1 ≤ l) (hr : |r| ≤ l) : 0.06 ≤ cosh x*l - r*sinh x := by
  have c : cosh x + |sinh x| ∈ Icc 1 15 := by
    constructor
    · rlinear [one_le_cosh x]
    · trigbox [hx]
  have d : 0.06 ≤ cosh x - |sinh x| := by
    apply le_of_mul_le_mul_right _ (show 0 < cosh x + |sinh x| by rlinear [c])
    karith [sq_abs (sinh x), cosh_sq_sub_sinh_sq x, c.2]
  have q : r*sinh x ≤ l*|sinh x| :=
    le_trans (le_abs_self _) (weak_mul hr le_rfl)
  karith [mul_le_mul_of_nonneg_right d (by rlinear [hl] : 0 ≤ l), hl, q]

lemma boost_step (k : Fin 3) (j : Track) {r : ℝ} (hr : |r| ≤ lapRate (b.pitch j) y) :
    b.boost k.castSucc y r + 0.05*b.p^5 ≤ b.boost k.succ y r := by
  have hc := b.pitch_bounds j
  have ht : b.turn k ∈ Icc (-0.97) 0.97 := by rlinear [b.turn_bounds k]
  have l := mul_le_mul (b.weight_bounds k).1
    (lor_boost (x := lap (b.pitch j) y - lap (b.pitch j) (b.turn k))
      (by rlinear [lap_bounds hc hy, lap_bounds hc ht]) (lapRate_bounds hc hy).1 hr)
    (by rlinear) (b.weight_box k).1
  have p := (abs_le.mp (b.boost_patch hy k.castSucc j hr)).2
  have q := (abs_le.mp (b.boost_patch hy k.succ j hr)).1
  rw [vel_succ, graph_succ] at q
  karith [p,q,l,b.prev 5 7 (by decide), b.ppos 5]

lemma boost_gap {i j : Track} (h : i < j) (n : Track) {r : ℝ}
    (hr : |r| ≤ lapRate (b.pitch n) y) :
    b.boost i y r + 0.05*b.p^5 ≤ b.boost j y r := by
  have mono : Monotone (fun m : Track => b.boost m y r) :=
    Fin.monotone_iff_le_succ.mpr fun k => by pencil b [b.boost_step hy k n hr]
  let i' : Fin 3 := ⟨i.val, lt_of_lt_of_le (Fin.lt_def.mp h) (Nat.le_of_lt_succ j.isLt)⟩
  exact (b.boost_step hy i' n hr).trans (mono (show i'.succ ≤ j from h))

end Board

/-! ## The launch plate -/

/-- Launch latitude, pitch and trial radial velocity, in oriented variables
(moving with increasing oriented latitude). -/
structure Plate where
  lat : ℝ
  pitch : ℝ
  vel : ℝ

namespace Plate

variable (g : Plate)

def eq : Plate := ⟨0,0.5,0⟩

noncomputable instance : DecidableEq Plate := Classical.typeDecidableEq _

structure Ready : Prop where
  lat : g.lat ∈ Icc 0 0.65
  pitch : g.pitch ∈ Icc 0.499 0.501
  vel : g.vel ∈ Icc (-1) 1

/-- Zero of the affine label corresponds to this start lap. -/
def start := lap g.pitch g.lat

lemma eq_start : eq.start = 0 := lap_zero _

/--
Use a common rectangle:
* R launch ∈ [.06,.252];
* start lap + affine label ∈ [−1.25,1.25].

`latAt` gives ideal oriented latitude in terms of total lap.
-/
def latAt (t : ℝ) : ℝ := arcsin (Real.sqrt (1 - g.pitch^2) * sin t)

def span (y : ℝ) : ℝ := lap g.pitch y - g.start

/-- Leading R as a function of launch label and affine time. -/
def trial (a u : ℝ) : ℝ :=
  g.pitch + (a - g.pitch)*cosh u + g.vel*sinh u

/-- Thus leading R in terms of oriented latitude y. -/
def orbit (a y : ℝ) : ℝ := g.trial a (g.span y)

def slope (a y : ℝ) : ℝ :=
  ((a - g.pitch)*sinh (g.span y) + g.vel*cosh (g.span y)) * lapRate g.pitch y

/-- Inverse launch label and affine time, at radius R and latitude y. -/
def label (R y : ℝ) : ℝ :=
  g.pitch + (R - g.pitch - g.vel*sinh (g.span y)) / cosh (g.span y)

/-- Radial slope, at radius R and latitude y. -/
def speed (R y : ℝ) : ℝ := g.slope (g.label R y) y

lemma orbit_sub (a b y : ℝ) :
    g.orbit a y - g.orbit b y = (a-b) * cosh (g.span y) := by unfold orbit trial; karith

lemma orbit_label (R y : ℝ) : g.orbit (g.label R y) y = R := by
  rw [orbit, label, trial, add_sub_cancel_left, div_mul_cancel₀ _ (cosh_pos _).ne']
  karith

lemma eq_span (y : ℝ) : eq.span y = lap 0.5 y := by rw [span,eq_start,sub_zero]; rfl

lemma eq_orbit (a y : ℝ) : eq.orbit a y = ridge a y := by
  rw [orbit, trial, eq_span, show eq.vel = 0 from rfl, zero_mul, add_zero]
  rfl

lemma eq_slope (a y : ℝ) : eq.slope a y = rate a y := by
  rw [slope, eq_span, show eq.vel = 0 from rfl, zero_mul, add_zero]
  rfl

def gain (y : ℝ) : ℝ :=
  lapRate g.pitch y * (sinh (g.span y) / cosh (g.span y))

lemma slope_sub (a b y : ℝ) :
    g.slope a y - g.slope b y = g.gain y * (g.orbit a y - g.orbit b y) := by
  rw [orbit_sub]
  unfold slope gain
  have := (cosh_pos (g.span y)).ne'
  field_simp
  karith

lemma speed_at (a R y : ℝ) :
    g.speed R y = g.slope a y + g.gain y * (R - g.orbit a y) := by
  rw [speed, ← sub_eq_iff_eq_add', slope_sub, orbit_label]

namespace Ready

variable {g} (h : g.Ready)
include h

lemma band : g.pitch ∈ Icc (-0.501) 0.501 := by rlinear [h.pitch]

lemma start_bounds : g.start ∈ Icc 0 0.78 := by
  constructor
  · have u := lap_strong h.band (by rlinear [h.lat]) (by rlinear) h.lat.1
    rw [lap_zero] at u
    unfold start
    rlinear [u,h.lat]
  · unfold start lap
    trigbox [h.lat,h.pitch]

variable {x y t : ℝ}

lemma latAt_bounds (ht : t ∈ Icc (-1.25) 1.25) :
    g.latAt t ∈ Icc (-0.966) 0.966 := by
  unfold latAt
  trigbox [ht,h.pitch]

lemma lap_latAt (ht : t ∈ Icc (-1.25) 1.25) :
    lap g.pitch (g.latAt t) = t := by
  rw [lap, latAt, sin_arcsin, mul_div_cancel_left₀, arcsin_sin] <;>
    first | trigbox [ht,h.pitch] | exact ne_of_gt (by trigbox [h.pitch])

lemma lap_box (hy : y ∈ Icc (-0.96) 0.96) :
    lap g.pitch y ∈ Icc (-1.243) 1.243 := by
  unfold lap
  trigbox [hy,h.pitch]

lemma span_bounds (hy : y ∈ Icc (-0.97) 0.97) :
    g.span y ∈ Icc (-2.05) 1.27 := by
  unfold span
  rlinear [lap_bounds h.band hy,h.start_bounds]

/-- Along the ideal great circle, horizontal projection onto
the launch longitude stays positive. -/
lemma longitude (ht : t ∈ Icc (-1.25) 1.25) :
    0.04 ≤ cos g.lat * cos (t-g.start) -
      sin g.lat * (Real.sqrt (1-g.pitch^2)*cos g.start/cos g.lat) * sin (t-g.start) := by
  let A := Real.sqrt (1-g.pitch^2)
  have hA : 0 < 1-g.pitch^2 := by trigbox [h.pitch]
  have sq : A^2 = 1-g.pitch^2 := Real.sq_sqrt hA.le
  have eq : sin g.lat = sin g.start * A :=
    ((eq_div_iff (Real.sqrt_pos.mpr hA).ne').mp
      (sin_lap h.band (by rlinear [h.lat]))).symm
  have norm : cos g.lat ^ 2 = 1 - (sin g.start*A)^2 := by
    rw [← eq]; karith [sin_sq_add_cos_sq g.lat]
  have e : cos g.lat * cos (t-g.start) -
      sin g.lat * (A*cos g.start/cos g.lat) * sin (t-g.start) =
      (cos t * cos g.start + sin t * g.pitch^2 * sin g.start) / cos g.lat := by
    have : 0 < cos g.lat := by trigbox [h.lat]
    rw [eq, cos_sub, sin_sub]
    field_simp
    rw [norm]
    karith [sin_sq_add_cos_sq g.start * (A^2*sin g.start*sin t), sq * (sin g.start*sin t)]
  rw [e]
  trigbox [ht,h.lat,h.start_bounds,h.pitch]

lemma gain_bound (hy : y ∈ Icc (-0.97) 0.97) :
    |g.gain y| ≤ lapRate g.pitch y := by
  have hL := (lapRate_bounds h.band hy).1
  rw [gain, abs_mul, abs_of_nonneg (show 0 ≤ lapRate _ _ by rlinear [hL])]
  apply mul_le_of_le_one_right (by rlinear [hL])
  rw [abs_div, abs_of_pos (cosh_pos _), div_le_one (cosh_pos _)]
  exact abs_le.mpr (by
    rlinear [cosh_sub_sinh (g.span y), cosh_add_sinh (g.span y),
      exp_pos (g.span y), exp_pos (-g.span y)])

lemma gain_box (hy : y ∈ Icc (-0.97) 0.97) : |g.gain y| ≤ 4 :=
  (h.gain_bound hy).trans (lapRate_bounds h.band hy).2

lemma stretch (hy : y ∈ Icc (-0.97) 0.97) :
    cosh (g.span y) ∈ Icc 1 4 :=
  ⟨one_le_cosh _, by trigbox [h.span_bounds hy]⟩

lemma slope_bound (hy : y ∈ Icc (-0.97) 0.97) {a : ℝ} (ha : a ∈ Icc 0 1) :
    |g.slope a y| ≤ 25 := by
  unfold slope
  trigbox [ha,h.vel,h.pitch,h.span_bounds hy,lapRate_bounds h.band hy]

lemma deriv (hy : y ∈ Icc (-0.97) 0.97) (a : ℝ) :
    HasDerivAt (g.orbit a) (g.slope a y) y := by
  have d : HasDerivAt g.span _ y := (lap_deriv h.band hy).sub_const _
  apply (((d.cosh.const_mul _).const_add _).fun_add (d.sinh.const_mul _)).congr_deriv
  unfold slope
  karith

end Ready
end Plate

namespace Board

variable (b : Board) (i : Track)

def launch : Track → ℝ
| 0 => 0
| 1 => 0.53
| 2 => 0.568
| 3 => 0.65

/-- Top and bottom launch label (before grazing variations). -/
def hi : ℝ := b.top i (launch i)
def lo : ℝ := if i = 0 then 0.072 else b.hi i - b.p^3

def plate : Plate := ⟨launch i, b.pitch i, b.vel i (b.pitch i) (launch i)⟩

lemma launch_mate (h : i ≠ 0) : launch i ∈ Icc 0.53 0.65 := by
  rcases (tracks i).resolve_left h with rfl|rfl|rfl <;> simp [launch] <;> rlinear

lemma launch_box : launch i ∈ Icc 0 0.65 := by
  by_cases h : i = 0
  · rw [h,launch]; rlinear
  · rlinear [launch_mate i h]

lemma hi_zero : b.hi 0 = 0.24 := by rw [hi,top_zero,launch,ridge_zero]

lemma lo_zero : b.lo 0 = 0.072 := rfl

lemma lo_mate (h : i ≠ 0) : b.lo i = b.hi i - b.p^3 := ite_eq_right h

lemma plate_zero : b.plate 0 = Plate.eq := by
  simp only [plate, pitch_zero, launch, vel, Fin.induction_zero, lap_zero, sinh_zero, mul_zero]
  rfl

lemma plate_eq_iff : b.plate i = Plate.eq ↔ i = 0 := by
  constructor
  · intro h
    have : launch i = 0 := congrArg Plate.lat h
    by_contra hi
    rlinear [this, launch_mate i hi]
  · rintro rfl
    exact b.plate_zero

variable {y : ℝ}

lemma orbit_hi (y : ℝ) : (b.plate i).orbit (b.hi i) y = b.top i y :=
  (b.shift i (b.pitch i) (launch i) y).1.symm

lemma slope_hi (y : ℝ) : (b.plate i).slope (b.hi i) y = b.slope i y :=
  congrArg (· * lapRate (b.pitch i) y) (b.shift i (b.pitch i) (launch i) y).2.symm

lemma depth (a y : ℝ) :
    b.top i y - (b.plate i).orbit a y =
      (b.hi i-a) * cosh ((b.plate i).span y) := by
  rw [← b.orbit_hi, Plate.orbit_sub]

lemma speed (R y : ℝ) :
    (b.plate i).speed R y = b.slope i y + (b.plate i).gain y * (R - b.top i y) := by
  rw [Plate.speed_at _ (b.hi i), orbit_hi, slope_hi]

lemma ready : (b.plate i).Ready := by
  unfold plate
  refine ⟨launch_box _, show b.pitch i ∈ _ by pencil b [b.pitch_close i], ?_⟩
  have hx : launch i ∈ Icc (-0.97) 0.97 := by rlinear [launch_box i]
  have l : rate 0.24 (launch i) ∈ Icc (-0.9) 0.9 := by
    unfold rate lap lapRate
    trigbox [launch_box i]
  have v : |b.vel i (b.pitch i) (launch i)| ≤ |b.slope i (launch i)| := by
    rw [slope, abs_mul]
    exact le_mul_of_one_le_right (abs_nonneg _)
      ((lapRate_bounds (b.pitch_bounds i) hx).1.trans (le_abs_self _))
  change b.vel _ _ _ ∈ _
  pencil b [v,l,(b.near hx i).2]

lemma top_bound (hy : y ∈ Icc 0.42 0.97) : b.top i y ≤ 0.22 := by
  have : ridge 0.24 y ≤ 0.219 := by unfold ridge lap; trigbox [hy]
  pencil b [this, (b.near (y := y) (by rlinear [hy]) i).1]

lemma roof (hy : y ∈ Icc (-0.97) 0.97) : b.top i y ≤ 0.24 := by
  have h : b.top 0 y ≤ 0.24 := by rw [top_zero]; exact ridge_bound (by rlinear) _
  by_cases z : i = 0
  · rwa [z]
  rcases le_total y 0.42 with a|a
  · pencil b [a,h,(b.change hy i z).2]
  · rlinear [b.top_bound i ⟨a,hy.2⟩]

lemma rise_le (x : ℝ) : rise b.p x ≤ 0.24 := by
  have u : min (sin 0.96) |x| ∈ Icc 0 (sin 0.96) :=
    ⟨le_min (by trigbox) (abs_nonneg _), min_le_left _ _⟩
  have v : arcsin (min (sin 0.96) |x|) ∈ Icc (-0.97) 0.97 := by trigbox [u]
  rw [rise, peak, ← b.top_zero, ← b.top_one]
  exact max_le (b.roof _ v) (b.roof _ v)

lemma hi_box : b.hi i ∈ Icc 0.145 0.24 := by
  have l : 0.146 ≤ ridge 0.24 (launch i) := by
    unfold ridge lap
    trigbox [launch_box i]
  have h : launch i ∈ Icc (-0.97) 0.97 := by rlinear [launch_box i]
  unfold hi
  pencil b [l,(b.near h i).1,b.roof i h]

lemma lo_box : b.lo i ∈ Icc 0.072 (b.hi i - b.p^3) := by
  unfold lo
  pencil b [b.hi_box i]

variable {i} {j : Track}

lemma incident_left {R : ℝ} (hy : y ∈ Icc (-0.97) 0.97) (h : i < j)
    (hR : |R - b.top i y| ≤ b.p^6) :
    (b.plate i).speed R y + 0.04*b.p^5 ≤ (b.plate j).speed R y := by
  have a := b.boost_gap hy h j ((b.ready j).gain_bound hy)
  have e : |((b.plate i).gain y - (b.plate j).gain y)*(R - b.top i y)| ≤ 8*b.p^6 :=
    weak_mul (by rlinear [(b.ready i).gain_box hy,(b.ready j).gain_box hy]) hR
  have p : 8*b.p^6 ≤ 0.01*b.p^5 := by pencil b
  unfold boost at a
  rw [speed,speed]
  karith [a, (abs_le.mp e).2, p]

lemma incident_right {R : ℝ} (hy : y ∈ Icc (-0.97) 0.97) (h : i < j)
    (hR : |R - b.top j y| ≤ b.p^6) :
    (b.plate i).speed R y + 0.04*b.p^5 ≤ (b.plate j).speed R y := by
  have a := b.boost_gap hy h i ((b.ready i).gain_bound hy)
  have e : |((b.plate i).gain y - (b.plate j).gain y)*(R - b.top j y)| ≤ 8*b.p^6 :=
    weak_mul (by rlinear [(b.ready i).gain_box hy,(b.ready j).gain_box hy]) hR
  have p : 8*b.p^6 ≤ 0.01*b.p^5 := by pencil b
  unfold boost at a
  rw [speed,speed]
  karith [a,(abs_le.mp e).2,p]

/-! ## Intervals on which the tracks can be highest -/

def highest (i : Track) (y : ℝ) : Prop :=
  ∀ j, b.top j y ≤ b.top i y + 0.1*b.p^6

def stretch (y : ℝ) : Track → Prop
| 0 => y ≤ 0.49+b.p
| 1 => 0.49-b.p ≤ y ∧ y ≤ b.y₁+b.p
| 2 => b.y₁-b.p ≤ y ∧ y ≤ b.y₂+b.p
| 3 => b.y₂-b.p ≤ y

lemma on_stretch (hy : y ∈ Icc (-0.97) 0.97) (h : b.highest i y) : b.stretch y i := by
  have lo (k : Fin 3) (e : i = k.succ) : b.turn k - b.p ≤ y := by
    subst i
    pencil b [(b.sandwich hy k).2, h k.castSucc]
  have hi (k : Fin 3) (e : i = k.castSucc) : y ≤ b.turn k + b.p := by
    subst i
    pencil b [(b.sandwich hy k).1, h k.succ]
  rcases tracks i with rfl|rfl|rfl|rfl
  · exact hi 0 rfl
  · exact ⟨lo 0 rfl, hi 1 rfl⟩
  · exact ⟨lo 1 rfl, hi 2 rfl⟩
  · exact lo 2 rfl

lemma stretch_overlap (h : i < j)
    (hi : b.stretch y i) (hj : b.stretch y j) :
    i.val+1 = j.val ∧ launch i + 0.0005 ≤ y ∧ y ≤ launch j - 0.0005 := by
  rcases tracks i with rfl|rfl|rfl|rfl <;> rcases tracks j with rfl|rfl|rfl|rfl <;>
    try exact (absurd h (by decide))
  all_goals
    simp only [stretch] at hi hj
    try refine ⟨rfl, ?_⟩
    simp only [launch]
    pencil b [hi,hj,b.loc₁,b.loc₂]

end Board

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge
