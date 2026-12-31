module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Printing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CA.Book
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Predictor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecLocal

/-!
# Printer software: extraction and dithering

Extraction: given countably many executable requests (all years past a
date, possibly many requests per year), produce one program at the
program-size level, meeting all requests. Even if distinct requests in a
year have identical inputs, we get the same output word for them.
This uses a workload with every request made repeatedly.

We will use two stages of extraction for the printer. The first extracts
a program to evaluate the desired bit density at each site. This file
also gives a lemma for calling such programs. The second extracts the
whole command issuer; we also take care of word width and epoch timing.
The resulting press implements all feasible printing requests (Vg–Vh).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section
open scoped FilterAll

section
namespace Exec.Program

/-! ## Composition of programs -/

private def pushTwo (g : ℕ → Program) : ℕ → Program
  | 0 => .var 0
  | 1 => .var 1
  | i+2 => .drop 2 (g i)

private def sub (g : ℕ → Program) : Program → Program
  | .var i => g i
  | .zero => .zero
  | .succ p => .succ (sub g p)
  | .mux p q t e => .mux (sub g p) (sub g q) (sub g t) (sub g e)
  | .drop n p => sub (fun i => g (n + i)) p
  | .scan p q => .scan (sub g p) (sub (pushTwo g) q)

private lemma eval_sub (p : Program) (g : ℕ → Program) {w : ℕ} (x : ℕ → Word w) :
    (sub g p).eval x = p.eval (fun i => (g i).eval x) := by
  have pushTwo_eval (g : ℕ → Program) (x : ℕ → Word w) (i a) :
      (fun j => (pushTwo g j).eval (push i (push a x))) =
      push i (push a (fun j => (g j).eval x)) := by
    funext j
    match j with
    | 0 => simp only [pushTwo, eval, push]
    | 1 => simp only [pushTwo, eval, push]
    | j+2 =>
      simp only [pushTwo, eval, push, Nat.add_comm 2]
  induction p generalizing g x <;> simp only [sub, eval, *]

private lemma run_sub (p : Program) (g : ℕ → Program) (w : ℕ) (x : ℕ → ℕ) :
    (sub g p).run w x = p.run w (fun i => (g i).run w x) := by
  simp only [run, eval_sub, Fin.ofNat_val_eq_self]

variable {n : ℕ}

def stream {α : Type} (z : α) (x : Fin n → α) (i : ℕ) : α :=
  if h : i < n then x ⟨i, h⟩ else z

/-- On finite tuples, with zero padding. -/
def go (p : Program) (w : ℕ) (x : Fin n → ℕ) : ℕ :=
  p.run w (stream 0 x)

theorem go_lt (p : Program) (w : ℕ) (x : Fin n → ℕ) : p.go w x < 2^w := bound ..

def asFn (p : Program) (n : ℕ) : Fn n 1 :=
  fun _ x _ => p.eval (stream 0 x)

theorem tiny_asFn (p : Program) (n : ℕ) : Tiny (p.asFn n) := by
  apply p.tiny
  intro i
  unfold stream
  by_cases h : i < n
  · simp only [dite_eq_left h]
    exact .proj _
  · simp only [dite_eq_right h]
    exact .zero

theorem asFn_val (p : Program) (w : ℕ) (x : Fin n → ℕ) :
    (p.asFn n w (fun j => Fin.ofNat _ (x j)) 0).val = p.go w x := by
  unfold asFn go run
  congr 2
  funext i
  unfold stream
  split <;> rfl

open Feas Ultra

variable {M : Model} {W : Work}

private lemma bundle {x : Var (Fin n → ℕ)} (hx : ∀ i : Fin n, Runs M W (x i)) :
    ∃ g : Hy (Fin n → Program), Allows M g ∧ Tail W (∀ i, (g i).run M.width W.inputs = x i) := by
  induction n with
  | zero =>
    exact ⟨Fin.elim0, .const _, (Here.of_all (fun i => Fin.elim0 i)).tail⟩
  | succ n ih =>
    obtain ⟨p, hp, tp⟩ := (hx 0).2
    obtain ⟨g, hg, tg⟩ := ih (x := fun i => x i.succ) (fun i => hx i.succ)
    refine ⟨Fin.cons p g, fun h => (hp h).map₂ (hg h) (Fin.cons (α := fun _ => Program)),
      (tp.and tg).mp (here_all fun e i => Fin.cases ?_ ?_ i)⟩
    · dsimp only; rw [Fin.cons_zero]; exact e.1
    · intro j; dsimp only; rw [Fin.cons_succ]; exact e.2 _

theorem runs {p : Hy Program} {x : Var (Fin n → ℕ)}
    (hp : Std M.stage p) (hx : ∀ i : Fin n, Runs M W (x i)) :
    Runs M W (p.go M.width x) := by
  obtain ⟨g, hg, ht⟩ := bundle hx
  refine ⟨.of_all (go_lt ..), sub (stream .zero g) p, fun h => ?_, ht.mp (.of_all ?_)⟩
  · ustd [hp, hg h]
  intro _ _ he
  dsimp only
  rw [run_sub, go]
  congr 1
  funext i
  unfold stream
  split
  · exact he _
  · exact run_zero ..

end Exec.Program
end

section
namespace Code.Paper

open Feas CPU Param Ultra Exec
open Cal hiding Program

section
variable [Device]

/-- CA word width at this year. -/
def paperWidth : Hy (ℕ → ℕ) := fun y => cal.base y ^ 8

structure Round [Session] (W : Work) (y : Var ℕ) : Prop where
  year : YearHere W y
  index : Here W (model.index = cal.level y)

theorem Round.mono [Session] {W V : Work} {y : Var ℕ} (h : Round W y) (e : V ⊒[model] W) :
    Round V y :=
  ⟨h.year.mono e, h.index.mono e⟩

theorem Round.base [Session] {W : Work} {y : Var ℕ} (h : Round W y) :
    Here W (model.base = cal.base y) :=
  h.index.map (by intro _ _ e; rw [Calendar.base_eq]; exact congrArg (2 ^ ·) e)

theorem Round.width [Session] {W : Work} {y : Var ℕ} (h : Round W y) :
    Here W (model.width = paperWidth y) :=
  h.base.map (fun e => congrArg (· ^ 8) e)

variable {n : ℕ} {α : Type*} [Countable α] [Nonempty α]

omit [Device] in
private theorem repeated_seat : ∃ f : ℕ → α, ∀ k a, ∃ d ≥ k, f d = a := by
  obtain ⟨g, hg⟩ := exists_surjective_nat α
  refine ⟨fun d => g d.unpair.1, fun k a => ?_⟩
  obtain ⟨i, rfl⟩ := hg a
  exact ⟨Nat.pair i k, Nat.right_le_pair i k, by simp only [Nat.unpair_pair]⟩

/-- A single program for a countable family of requests over all years
past a date m. The request allows arbitrary responses meeting `answer`. -/
theorem extract [DeviceOK] {m : Hy ℕ} (hm : LateYear m)
    (valid : Hy (ℕ → α → Prop)) (inputs : Hy (ℕ → α → Fin n → ℕ))
    (answer : Hy (ℕ → α → ℕ → Prop))
    (issue : ∀ [Session] (W : Work) (y : Var ℕ) (a : Var α),
      Round W y → Here W (m ≤ y) → Here W (valid y a) →
      (∀ i : Fin n, Runs model W (inputs y a i % model.cap)) →
      ∃ r : Var ℕ, Runs model W r ∧ Here W (answer y a r)) :
    ∃ p : Hy Program, Std TicketLvl p ∧ Ev (∀ y ≥ m, ∀ a, valid y a →
      answer y a (p.go (paperWidth y) (inputs y a))) := by
  obtain ⟨seat, seat_ok⟩ := repeated_seat (α := ℕ × α)
  let y : Var ℕ := max m (seat row).1
  let a : Var α := (seat row).2
  let idx : Var ℕ := cal.level y
  let : Session :=
    { index := idx
      full := false
      late := fun _ hc => filter_all _ => (¡(hm.gt hc)).trans_le
        ((le_max_left ..).trans (Nat.le_mul_of_pos_left _ cal.b_pos))
      wave := (((2^idx : ℕ) : ℝ) ^ 256)⁻¹
      valid_wave := ⟨.of_forall (by intro; positivity), .rfl, .rfl⟩ }
  let W : Work := ⟨valid y a, Program.stream 0 (inputs y a)⟩
  have hm' : Here W (m ≤ y) := .of_all (le_max_left ..)
  have ei : Here W (model.index = cal.level y) := .of_all rfl
  have h : Round W y := ⟨YearHere.of_index ei (fun w => hm.mono (hm'.ev w)), ei⟩
  have hv : Here W (valid y a) := filter_all _ => fun h => h
  have hi (i : Fin n) : Runs model W (inputs y a i % model.cap) :=
    (Runs.var_mod i).congr (.of_all (by
      intro _ _
      change Program.stream 0 (inputs y a) i % _ = _
      rw [Program.stream, dite_eq_left i.isLt]))
  obtain ⟨r, ⟨-, p, hp, k, ht⟩, ha⟩ := issue W y a h hm' hv hi
  have he : Here W (k ≤ row → answer y a (p.go (paperWidth y) (inputs y a))) :=
    here_all fun hrow => by
      rw [← ¿h.width]
      exact Eq.mpr (congrArg (answer y a) ((¿ht) hrow)) (¿ha)
  refine ⟨p, hp rfl, ?_⟩
  filter_upwards [he] with u he
  intro z hz v hv
  obtain ⟨d, hk, hd⟩ := seat_ok k (z, v)
  let : Query u := ⟨d⟩
  have ey : y = z := by change max m (seat d).1 = _; rw [hd]; exact max_eq_right hz
  have ea : a = v := congrArg Prod.snd hd
  rw [← ey, ← ea] at hv ⊢
  exact he hv hk

/-! ## Density approximation -/

section

def eps : Hy (ℕ → ℝ) := fun y => cal.h y ^ (40 * (A : ℝ))

def res : Hy (ℕ → ℕ) := fun y => 2 * (cal.base y) ^ (256 * (40 * A))

lemma res_pos [UIdx] (y : ℕ) : 0 < res y :=
  Nat.mul_pos (by decide) (Nat.pow_pos (cal.base_pos y))

lemma res_eps [UIdx] (y : ℕ) : 1 / (res y : ℝ) = eps y / 2 := by
  unfold res eps Calendar.h Calendar.H
  push_cast
  rw [mul_comm (2:ℝ), one_div, mul_inv, div_eq_mul_inv, pow_mul,
    show 40 * (A : ℝ) = ((40 * A : ℕ) : ℝ) from by push_cast; rfl,
    Real.rpow_natCast, inv_pow]

omit [Device] in
private lemma std_A : Std ReaderLvl A :=
  (std_giant (by decide)).mono (by decide)

lemma eps_small [DeviceOK] {y : Hy ℕ} (hy : LateYear y) : Ev (eps y ≤ 1/2) := by
  have hp : Ev (0 < 40 * (A : ℝ)) :=
    ((not_std_iff.mp (not_std_giant (by decide : 0 < 1200))) 0 (.const _)).mono
      fun h => mul_pos (by norm_num) (Nat.cast_pos.mpr h)
  have h := hy.huge_H.rpow ((std_A.mono (by decide)).map (fun a => 40 * (a : ℝ))) hp
  filter_upwards [hy.huge_H.pos, h.const_lt 2] with _ h0 h2
  rw [eps, Calendar.h, Real.inv_rpow h0.le, one_div]
  exact inv_anti₀ (by norm_num) h2.le

variable [Session] {W : Work} {y : Var ℕ}

lemma Round.comp_res (h : Round W y) : Comp (plan .low) W (E := ℝ) (res y) := by
  refine (Comp.mul (.ofNat (n := 2)) (Comp.base_pow (std_A.map (fun a => 256 * (40 * a))))).congr ?_
  exact here_all by dsimp [res]; push_cast; rw [¿h.base]

omit [Session] [Device] in
set_option backward.isDefEq.respectTransparency.types false in
private lemma comp_density {P : Plan} {i : Var ℕ} {z : Var ℂ}
    (hi : Runs P W i) (hz : Comp P W z) : Comp P W (density i z) := by
  have hc : Comp P W ((-Complex.I) ^ (i : ℤ)) := by
    refine (Comp.sum (Finset.range 4) (fun k => if k = i % 4 then (-Complex.I)^k else 0)
      (fun k _ => Comp.ite ((Runs.const k).eq (hi.mod (.const _)))
        (.pow_complex (.neg .I) k) .zero)).congr ?_
    refine here_all ?_
    dsimp only
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (Nat.mod_lt _ (by decide))),
      zpow_natCast, ← pow_eq_pow_mod]
    rw [Even.neg_pow (by decide : Even 4), Complex.I_pow_four]
  have h : Comp P W (E := ℂ) 0.01 := by
    convert Comp.rat_complex (P := P) (W := W) 0.01 using 1
  exact Comp.add (.div_two .one) (.mul .ofNat ((h.mul_complex hc).mul_complex hz).re)

omit [Session] [Device] in
lemma safe_word {M : Model} {i j : Var ℕ}
    (hi : Runs M W (i % M.cap)) (hj : Safe M W j) (e : Here W (i ≤ j)) :
    Safe M W i :=
  hj.down (hi.of_mod (here_all (¿e).trans_lt ¿hj.run.bound)) e

omit [Session] [Device] in
private lemma clamp_good {r n : ℕ} {d : ℝ} (hr : 0 < r) (hd : |d - 1/2| ≤ 0.04)
    (e : |r * d - n| < 1) :
    |(min r n : ℕ) / (r : ℝ) - d| ≤ 1 / r := by
  have hp : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have hle : d ≤ 1 := by linarith only [(abs_le.mp hd).2]
  have h : (n : ℝ) < r + 1 := by
    linarith only [(abs_lt.mp e).1, mul_le_of_le_one_right hp.le hle]
  rw [min_eq_right (Nat.le_of_lt_succ (by exact_mod_cast h)), div_sub' hp.ne',
    abs_div, abs_of_pos hp, abs_sub_comm]
  exact div_le_div_of_nonneg_right e.le hp.le

end

def inkQuery (ix : ℕ) (s : Fin 3) (i : ℕ) : Fin 3 → ℕ := ![ix, s, i]

def ink : Hy (Program → ℕ → ℕ → Fin 3 → ℕ → ℝ) :=
  fun p y ix s i =>
    ((min (res y) (p.go (paperWidth y) (inkQuery ix s i)) : ℕ) : ℝ) / res y

variable [DeviceOK] {g : Hy (ℤ → ℝ → ℂ)} {m : Hy ℕ}

theorem ink_extract (hm : LateYear m) (hg : PayloadFEAS g) :
    ∃ p : Hy Program, Std TicketLvl p ∧ Ev (∀ y ≥ m, ∀ a, y = cal.yearOfMacro a →
      ∀ i < grid.count y,
      |ink p y (cal.labelMacro a).ix (cal.slot a) i - density i (g a (grid.point y i))| ≤
        eps y / 2) := by
  refine (extract hm
    (fun y (ai : ℤ × ℕ) => y = cal.yearOfMacro ai.1 ∧ ai.2 < grid.count y)
    (fun _ ai => inkQuery (cal.labelMacro ai.1).ix (cal.slot ai.1) ai.2)
    (fun y ai r => |(min (res y) r : ℕ) / (res y : ℝ) -
      density ai.2 (g ai.1 (grid.point y ai.2))| ≤ eps y / 2)
    ?_).imp fun p ⟨hp, e⟩ => ⟨hp, filter_all _ => fun y hy a he i hi => (¡e) y hy (a,i) ⟨he, hi⟩⟩
  intro _ W y ai h _ hv hi
  let a : Var ℤ := ai.1
  let i : Var ℕ := ai.2
  have hy := h.year.congr hv.left
  have hs : SlotHere W a :=
    ⟨⟨hy, .of_all (cal.valid_labelMacro a),
      safe_word (hi 0) hy.finalPlate (.of_all (cal.valid_labelMacro a))⟩,
      safe_word (hi 1) (.const 3) (.of_all (cal.slot a).isLt.le)⟩
  have hi' : Safe model W i := safe_word (hi 2) h.year.count (hv.right.map fun e => e.le)
  have hq : Comp (plan .low) W (grid.point y i) :=
    h.year.point (by simpa only [Int.cast_natCast] using ExactRat.nat hi')
      (here_all ⟨Int.natCast_nonneg i, Int.ofNat_lt.mpr ¿hv.right⟩)
  have hd := comp_density (P := plan .low) hi'.run (hg.comp hs _ hq)
  have hd' : Here W (|density i (g a (grid.point y i)) - 1/2| ≤ 0.04) :=
    .of fun w => (hg.bound (hy.alive w).late).mono fun e => density_bound _ (e _)
  obtain ⟨r, hr, he⟩ := (h.comp_res.mul hd).round_nat (hd'.map fun e => mul_nonneg
    (Nat.cast_nonneg _) (by linarith only [(abs_le.mp e).1])) 1 (by norm_num)
  exact ⟨r, hr.safe.run, here_all (clamp_good (res_pos y) ¿hd' ¿he).trans (res_eps y).le⟩

end

/-! ## Executable dither -/

section Dither
open scoped Ultra.LocalTactic

open Predictor

variable {M : Model} {W : Work}

private lemma exact_sum {f : Var (ℕ → ℝ)}
    (h : ∀ i : Hy ℕ, Std M.stage i → ExactRat M W (f i))
    (n : Hy ℕ) (hn : Std M.stage n) :
    ExactRat M W (∑ i ∈ Finset.range n, f i) := by
  have loc : Local M.stage (fun k : Hy ℕ => ExactRat M W (∑ i ∈ Finset.range k, f i)) := by
    show_local [loc_exact M]
  refine loc.induction ?_ ?_ n hn
  · simp only [Finset.range_zero, Finset.sum_empty]
    exact .zero
  · intro k hk ih
    simp only [Finset.sum_range_succ]
    exact ih.add (h k hk)

variable {p : Hy Predictor} {r w : Var ℕ} {ρ : Var ℝ}

private lemma half : ExactRat M W (1 / 2) := .div .one .ofNat

private lemma score_exact (hp : Std M.stage p) (hr : Safe M W r)
    (hw : Safe M W w) (hd : ExactRat M W ρ) : ExactRat M W (p.score r ρ w) :=
  hd.sub (exact_sum (f := fun i => (p.c i : ℝ) * decode r (digit r w (4 * (i+1) - 1)))
    (fun i hi => (ExactRat.rat_std (by ustd [hp, hi])).mul
      (((ExactRat.nat ((hw.div ((hr.add .one).pow (by ustd [hi]))).mod (hr.add .one))).div
        (.nat hr)).sub half))
    _ (hp.map Predictor.n))

private lemma digitFor_safe (hr : Safe M W r) (h : ExactRat M W ρ) :
    Safe M W (digitFor r ρ) := by
  have hb : ExactRat M W (nearBit ρ).toNat :=
    (ExactRat.ite (half.le h) .one .zero).congr (here_all by
      dsimp only
      split_ifs with e <;> simp [nearBit, e, -one_div])
  exact ((((hb.sub h).add half).mul (.nat hr)).floor).mod (hr.add .one)

set_option backward.isDefEq.respectTransparency.types false in
theorem bit_exec (hp : Std M.stage p) (hr : Safe M W r) (d : Var (ℕ → ℝ))
    (hd : ∀ {V : Work}, V ⊒[M] W → ∀ i : Var ℕ, Runs M V i → ExactRat M V (d i))
    {i : Var ℕ} (hi : Runs M W i) : Feas.Flag M W (p.bit r d i) := by
  have hcap : Safe M W (p.cap r) :=
    (hr.add .one).pow (hp.map (fun p => 4 * p.n))
  have hs : Runs M W (p.state r d i) := by
    refine hi.loop (p.state r d) .zero ?_
    intro V e j hj _ hs
    have hw := (hcap.mono e).down hs (.of_all (p.state_lt r d j).le)
    have hv := hr.mono e
    simp only [state, stepWord]
    exact (((digitFor_safe hv (score_exact hp hv hw (hd e j hj))).add
      ((hv.add .one).mul hw)).mod (hcap.mono e)).run
  have hx := score_exact hp hr (hcap.down hs (.of_all (p.state_lt ..).le)) (hd .rfl i hi)
  exact (half.le hx).congr (here_all by simp only [bit, nearBit, decide_eq_true_eq, atTile])

end Dither

/-! ## The pages -/

variable [Device]

abbrev Page := ℕ → ℕ → Fin 3 → ℕ → Bool

def PageExec (f : Hy Page) : Prop :=
  ∀ [Session] {W : Work} {y b i : Var ℕ} {s : Var (Fin 3)}, Round W y →
    Runs model W b → Runs model W s.val → Runs model W i → Feas.Flag model W (f y b s i)

def page : Hy (Predictor → Program → Page) :=
  fun predictor p y b s => predictor.bit (res y) (ink p y b s)

theorem page_exec {predictor : Hy Predictor} {p : Hy Program}
    (hp : Std TicketLvl predictor) (he : Std TicketLvl p) :
    PageExec (page predictor p) := by
  intro _ W y b i s h hb hs hi
  have hr := h.comp_res.safe
  refine bit_exec hp hr (ink p y b s) ?_ hi
  intro V e j hj
  have hk : Runs model V (p.go (paperWidth y) (inkQuery b s j)) := by
    refine (Program.runs (x := inkQuery b s j) he ?_).congr ?_
    · intro k
      fin_cases k
      · exact hb.mono e
      · exact hs.mono e
      · exact hj
    · exact (h.width.mono e).map fun z => by rw [z]
  have hv := hr.mono e
  exact (ExactRat.nat (hv.down (hv.run.min hk) (.of_all (min_le_left ..)))).div (.nat hv)

theorem exists_page [DeviceOK] {predictor : Hy Predictor} (hp : Std TicketLvl predictor)
    (hb : Ev (predictor.Bound 0.55)) {g : Hy (ℤ → ℝ → ℂ)} (hg : PayloadFEAS g)
    {m : Hy ℕ} (hm : LateYear m) :
    ∃ f : Hy Page, PageExec f ∧ Ev (∀ y ≥ m, ∀ a, cal.yearOfMacro a = y →
      predictor.shape.Good grid y (eps y) (g a)
        (fun i => f y (cal.plateOfMacro a) (cal.slot a) i.toNat)) := by
  obtain ⟨p, he, hi⟩ := ink_extract hm hg
  refine ⟨page predictor p, page_exec hp he, ev_forall.mpr fun y =>
    ev_imp.mpr fun hy => ev_forall.mpr fun a => ev_imp.mpr fun h => ?_⟩
  have late := hm.mono hy
  have hs := hg.bound (late.mono (h.mono Eq.ge))
  filter_upwards [hs, hb, hi, h, hy, eps_small late] with _ hs hb hi h hy hε
  refine Predictor.good _ hb (res_pos y) _ _ hε (res_eps y).le _ _
    (fun _ _ => hs _) (hi _ hy _ h.symm) ?_
  intro i _
  simp only [Int.toNat_natCast]
  rfl

end Code.Paper
end

section
namespace CA.Book

variable (r : Book)

/-! ## Sufficient numerical bounds -/

/-- Scalars (apart from the huge dates) fit in the CA word with room to spare;
width large compared to grid refinement factor. -/
structure Fit : Prop where
  same : r.c.b = r.x.b
  year : 0 < r.y
  wide : r.d ≤ r.w
  lo : r.lo r.last < 2 ^ r.w
  hi : r.hi r.last < 2 ^ r.w
  room : (1 + r.n*3) * r.n < 2 ^ r.w

namespace Fit

variable {r} (h : r.Fit)
include h

omit h in
private lemma area : r.w * r.w = r.logM := r.w_mul

private lemma width : 6 ≤ r.w := r.d_min.trans h.wide

private lemma mul : r.w ≤ r.logM :=
  area (r := r) ▸ (Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le (by decide) h.width))

omit h in
private lemma twiceM : 2 * r.logM ≤ r.logNextM := by
  unfold logM logNextM
  rw [r.c.base_eq, r.c.base_eq, ← pow_mul, ← pow_mul, ← pow_succ']
  apply Nat.pow_le_pow_right (by decide)
  unfold Calendar.level
  rw [Nat.mul_succ _ r.y, add_mul]
  have := r.c.b_pos
  omega

private lemma tape : 2 * r.logNextM ≤ r.n := by
  rw [logNextM, r.c.base_eq, ← pow_mul, ← pow_succ', r.n_eq]
  apply Nat.pow_le_pow_right (by decide)
  rw [bitsN, Calendar.level, h.same, mul_right_comm]
  apply Nat.succ_le_succ
  have hx := r.x.tile_ge
  have he := r.x.edge_le
  calc
    _ ≤ r.x.b * 16 * (2 * r.y) := Nat.mul_le_mul_left _ (by have := h.year; omega)
    _ = r.x.b * 16 * 2 * r.y := (mul_assoc ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

private lemma lower : 2 ^ r.logM * r.lo r.last < 2 ^ r.logNextM := by
  have := twiceM (r := r)
  have := h.mul
  exact (Nat.mul_lt_mul_of_pos_left h.lo (by positivity)).trans_le
    (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))

private lemma short : r.finish < 2 ^ r.n := by
  rw [← r.anchor_last, r.anchor_shift le_rfl]
  refine (Nat.add_lt_add_left h.lower _).trans_le ?_
  rw [← Nat.mul_succ]
  refine (Nat.mul_le_mul_left _ h.hi).trans ?_
  have := twiceM (r := r)
  have := h.mul
  have := h.tape
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma ok : r.OK where
  year := h.year
  big := by rw [r.M_eq]; exact h.width.trans (h.mul.trans Nat.lt_two_pow_self.le)
  short := h.short
  align := by
    have hn := (Nat.le_mul_of_pos_left _ (by omega)).trans h.room.le
    rw [r.n_eq] at hn
    rw [r.n_eq, r.M_eq]
    exact pow_dvd_pow _
      ((le_of_not_gt (fun e => (Nat.pow_lt_pow_right (by decide) e).not_ge hn)).trans h.mul)
  separate := by
    rw [← r.anchor_send, r.anchor_shift (Nat.le_succ _), Book.hi,
      ite_eq_right (show r.final+1 ≠ r.last from Nat.ne_of_lt (Nat.lt_succ_self _)), mul_zero, zero_add]
    simpa only [Book.lo, min_self,
      min_eq_right (show r.final + 1 ≤ r.last from Nat.le_succ _)] using h.lower
  room := by
    rw [area]
    have := twiceM (r := r)
    have := h.tape
    omega
  wide := h.wide
  repeatW := by
    have := h.wide
    rw [d, r.x.d_eq, w, r.c.base_eq, ← pow_mul] at this
    rw [d, r.x.d_eq, nextW, r.c.base_eq, ← pow_mul]
    apply pow_dvd_pow
    exact (le_of_not_gt (fun e => (Nat.pow_lt_pow_right (by decide) e).not_ge this)).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ _)))

lemma enough {z : Build} (hk : z.reserve ≤ r.w) (he : z.exponent < r.w) : r.Enough z where
  reserve := hk
  gap := by
    let t := (2 ^ r.w) ^ z.exponent
    have ht : 0 < t := by unfold t; positivity
    calc
      (1 + r.n * (t + 2)) * r.n
          ≤ (t + r.n * (t * 3)) * r.n :=
            Nat.mul_le_mul_right _ (Nat.add_le_add ht (Nat.mul_le_mul_left _ (by omega)))
      _ = t * ((1 + r.n * 3) * r.n) := by ring
      _ < t * (2 ^ r.w) := Nat.mul_lt_mul_of_pos_left h.room ht
      _ ≤ r.M := by
        rw [r.M_eq, ← area, pow_mul, ← pow_succ]
        exact Nat.pow_le_pow_right (by positivity) he

end Fit
end CA.Book
end

section
namespace Code.Paper

open CA SmoothBranching.CPU CA.CPU Param Ultra Cal Feas

variable [Device]

def book : Hy (ℕ → Book) := fun y => ⟨cal, grid, y⟩

namespace Round

variable [Session] {W : Feas.Work} {y b : Var ℕ} (h : Round W y)
include h

lemma cap : Here W (model.cap = 2 ^ (book y).w) :=
  h.width.map fun e => congrArg (2 ^ ·) e

lemma lt_width {n : Hy ℕ} (hn : Std TicketLvl n) : Here W (n < (book y).w) :=
  here_all (¡(model.lt_base hn)).trans ((¡model.base_lt_width).trans_le (¿h.width).le)

variable [DeviceOK]

lemma final : Safe model W (book y).final := h.year.finalPlate

lemma last : Safe model W (book y).last := h.final.add (.const 2)

lemma lo (hb : Runs model W b) : Safe model W ((book y).lo b) :=
  h.year.prev.safe_macroCycles.add
    ((h.final.add .one).down (hb.min (h.final.add .one).run) (.of_all (min_le_right ..)))

lemma hi (hb : Runs model W b) : Safe model W ((book y).hi b) :=
  .ite (hb.eq h.last.run) h.year.next.safe_macroCycles .zero

lemma fit : Here W (book y).Fit := by
  have hn : Safe model W (book y).n := h.year.count
  have hd := h.lt_width ((std_grid.mono (by decide)).map Grid.d)
  have hlo := h.lo h.last.run
  have hhi := h.hi h.last.run
  have hroom := (Safe.one.add (hn.mul (.const 3))).mul hn
  exact here_all ⟨rfl, ¿h.year.pos, (¿hd).le,
    (¿hlo.run.bound).trans_le (¿h.cap).le,
    (¿hhi.run.bound).trans_le (¿h.cap).le,
    (¿hroom.run.bound).trans_le (¿h.cap).le⟩

end Round

variable [DeviceOK]

private theorem check_late {z : Hy ℕ} (hz : LateYear z) (P : Hy (ℕ → Prop))
    (h : ∀ [Session] (W : Feas.Work) (y : Var ℕ), Round W y → Here W (P y)) :
    Ev (P z) := by
  obtain ⟨_, _, e⟩ := extract (n := 0) hz (fun _ (_ : Unit) => True) (fun _ _ _ => 0)
    (fun y _ _ => P y) (fun W y _ hy _ _ _ => ⟨0, .zero, h W y hy⟩)
  exact e.mono fun he => he z le_rfl () trivial

lemma place {z : Hy ℕ} (hz : LateYear z) {b : Hy Build} (hb : Std TicketLvl b) :
    Ev ((book z).OK ∧ (book z).Enough b) :=
  check_late hz (fun y => (book y).OK ∧ (book y).Enough b)
    (fun _ _ h => here_all ⟨(¿h.fit).ok, (¿h.fit).enough
      (¿(h.lt_width (hb.map Build.reserve))).le
      ¿(h.lt_width (hb.map Build.exponent))⟩)

end Code.Paper
end

section
namespace Code.Paper

open CA Param Ultra Feas
open SmoothBranching.CPU
open Cal hiding Program

/-! ## Packet execution -/

variable [Session] {W : Feas.Work}

/-- Branching on finite data. -/
def Lit {R : Type} (W : Feas.Work) (x : Var R) : Prop :=
  ∀ f : Var (R → ℕ), (∀ t : R, Runs model W (f t)) → Runs model W (f x)

namespace Lit

variable {R S : Type} {x y : Var R}

theorem congr (h : Lit W x) (e : Here W (x = y)) : Lit W y :=
  fun f hf => (h f hf).congr (e.map fun he => congrArg _ he)

theorem const (x : R) : Lit W x := fun _ hf => hf x

theorem ap {g : Var (R → S)} (hg : Lit W g) (hx : Lit W x) : Lit W (g x) :=
  fun f hf => hg (fun g => f (g x)) fun g => hx (fun x => f (g x)) fun x => hf (g x)

theorem pi {x : Var (R → S)} [Fintype R] [Nonempty S]
    (h : ∀ r : R, Lit W (x r)) : Lit W x := by
  classical
  have h' (s : Finset R) : Lit W (fun r => if r ∈ s then x r else Classical.ofNonempty) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.notMem_empty, ↓reduceIte]; exact const _
    | @insert i s _ ih =>
      refine (((const (fun z (f : R → S) r => if r = i then z else f r)).ap (h i)).ap ih).congr ?_
      exact here_all by funext r; by_cases e : r = i <;> simp [e]
  simpa using h' Finset.univ

theorem ite {p : Var Prop} [∀ [i : UIdx] [Query i], Decidable p] (hp : Flag model W p)
    (hx : Lit W x) (hy : Lit W y) : Lit W (if p then x else y) :=
  fun f hf => (hp.ite (hx f hf) (hy f hf)).congr (here_all (apply_ite ..).symm)

/-- Branch under an application. -/
theorem branch {p : Var Prop} [∀ [i : UIdx] [Query i], Decidable p] (hp : Flag model W p)
    (g : Var (R → S)) (hx : Lit W (g x)) (hy : Lit W (g y)) :
    Lit W (g (if p then x else y)) :=
  (ite hp hx hy).congr (here_all (apply_ite ..).symm)

theorem dec {p : Var Prop} [∀ [i : UIdx] [Query i], Decidable p] (hp : Flag model W p) :
    Lit W (decide p) :=
  (ite hp (const true) (const false)).congr (here_all by simp)

theorem bool {x : Var Bool} (hp : Flag model W x) : Lit W x :=
  (dec hp).congr (here_all by simp)

theorem test {a r : Var ℕ} (ha : Runs model W a) (hr : Runs model W r) :
    Lit W (a.testBit r) := by
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  exact dec (((ha.div_two_pow hr).mod (.const _)).eq (.const _))

theorem rom {a r : Var ℕ} {src : Var (Op → ℕ)}
    (ha : Runs model W a) (hs : ∀ o : Op, Runs model W (src o)) (hr : Runs model W r) :
    Lit W (romSeed a src r) :=
  (((const (ROM.mk true)).ap (dec ((hr.mod (.const 2)).eq .zero))).ap (test ha hr)).ap
    (pi fun o => test (hs o) hr)

theorem bootSite_lit {d n w a i : Var ℕ} {src : Var (Op → ℕ)}
    (hd : Runs model W d) (hn : Runs model W n) (hw : Runs model W w)
    (ha : Runs model W a) (hs : ∀ o : Op, Runs model W (src o)) (hi : Runs model W i) :
    Lit W (bootSite d n w a src i) :=
  (((const Boot.mk).ap (dec (hi.lt hd))).ap (dec ((hn.sub hd).le hi))).ap
    (ite ((hi.div hw).lt hw) (rom ha hs (hi.div hw)) (const 0))

theorem boot_lit {d n w a : Var ℕ} {i : Var ℤ} {src : Var (Op → ℕ)}
    (hd : Runs model W d) (hn : Safe model W n) (hw : Runs model W w)
    (ha : Runs model W a) (hs : ∀ o : Op, Runs model W (src o)) (hi : ExactRat model W i) :
    Lit W (boot d n w a src i) := by
  refine ite (?_) (bootSite_lit hd hn.run hw ha hs hi.toNat.run) (const 0)
  exact ((ExactRat.zero.le hi).and (hi.lt (.nat hn))).congr
    (here_all by dsimp only; norm_cast)

end Lit

variable [Device]

def bits : Hy (Page → ℕ → Book.Bits) := fun page y => ⟨page y, grid.guardBit y⟩

variable [DeviceOK] {y i b : Var ℕ} {page : Hy Page}

namespace Round

variable (h : Round W y)
include h

lemma wire {src : Var (Op → ℕ)} (hs : ∀ o : Op, Runs model W (src o)) (hi : Safe model W i) :
    Lit W ((book y).wire src i) := by
  have hd : Safe model W grid.d :=
    .std ((std_grid.mono (by decide : 1030 ≤ TicketLvl)).map Grid.d)
  have hw : Safe model W (book y).nextW := h.year.next.safe_base.pow (.const _)
  refine Lit.boot_lit hd.run h.year.next.count hw.run h.year.next.safe.run hs ?_
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast]
  exact ((ExactRat.nat hi).sub (.nat h.year.offset)).mul (.nat hd)

lemma guardWidth : ExactRat model W (grid.guardWidth y) := by
  refine (ExactRat.nat (h.year.safe_base.pow (.const 128))).inv.congr (here_all ?_)
  dsimp only
  rw [Calendar.base_eq, ← pow_mul, Grid.guardWidth, Calendar.level]
  rw [mul_comm _ 128, mul_assoc]
  push_cast
  rfl

lemma guardBit (hi : Safe model W i) : Lit W (grid.guardBit y i) := by
  have hi' : ExactRat model W (Int.cast i) := by simpa using ExactRat.nat hi
  refine Lit.dec ((Flag.of_here (here_all Int.natCast_nonneg i)).and (Flag.and ?_ (Flag.and ?_ ?_)))
  · exact (hi.run.lt h.year.count.run).congr (here_all Int.ofNat_lt.symm)
  · exact ((hi.run.mod (.const 4)).eq .zero).congr (here_all by dsimp only; omega)
  · exact ((((h.year.exact_point hi').sub .one).abs.sub h.year.next.exact_radius).abs).le
      h.guardWidth

lemma ask (p : PageExec page) (hb : Runs model W b) (hi : Runs model W i) (j : Fin 4) :
    Lit W ((bits page y).get i ((book y).askSlot b j)) := by
  have some_slot {v : Var ℕ} (hv : Runs model W v) (s : Fin 3) :
      Lit W ((bits page y).get i (some (v,s))) :=
    Lit.bool (p (s := s) h hv (.const _) hi)
  unfold Book.askSlot
  refine Lit.branch (hb.le h.final.run) (fun a => (bits page y).get i a) ?_ ?_
  · by_cases e : j.val = 0
    · simp only [ite_eq_left e]
      exact Lit.branch (hb.eq .zero) (fun a => (bits page y).get i a)
        (.const false) (some_slot (hb.sub .one) _)
    · simp only [ite_eq_right e]
      exact some_slot hb _
  · refine Lit.branch (hb.eq (h.final.add .one).run) (fun a => (bits page y).get i a)
      (some_slot h.final.run _) ?_
    by_cases e : j.val < 2
    · simp only [ite_eq_left e]
      exact some_slot h.final.run _
    · simp only [ite_eq_right e]
      exact Lit.const false

lemma slot (p : PageExec page) (hb : Runs model W b) (hi : Safe model W i)
    {src : Var (Op → ℕ)} (hs : ∀ o : Op, Runs model W (src o)) (j : Fin 4) :
    Lit W (((book y).job (bits page y) src).slot b i j) := by
  have fm : Flag model W ((book y).sending b j) := by
    have fj : Flag model W (j.val = 2) := (Runs.const _).eq (.const _)
    exact ((hb.eq (h.final.add .one).run).and fj).congr
      (here_all by simp [Book.sending])
  exact (((Lit.const Out.mk).ap (h.ask p hb hi.run j)).ap
    (((Lit.const (fun a b => a && b)).ap (Lit.bool fm)).ap (h.guardBit hi))).ap
      (.ite fm (h.wire hs hi) (.const 0))

omit [DeviceOK] in
lemma bitsN : Safe model W (book y).bitsN :=
  let hr : Safe model W (grid.tile - grid.edge) :=
    .std ((std_grid.mono (by decide : 1030 ≤ TicketLvl)).map (fun x => x.tile - x.edge))
  (hr.mul h.year.safe).add .one

lemma date (hb : Runs model W b) (hi : Safe model W i)
    (hl : Here W (b ≤ (book y).last)) : Lit W (((book y).date b).testBit i) := by
  have k := (hi.add h.bitsN).run
  have lm : Runs model W (book y).logM := (h.year.safe_base.pow (.const _)).run
  have ln : Runs model W (book y).logNextM := (h.year.next.safe_base.pow (.const _)).run
  exact (Lit.ite (k.lt ln)
    (.ite (k.lt lm) (.const false) (.test (h.lo hb).run (k.sub lm)))
    (.test (h.hi hb).run (k.sub ln))).congr (here_all ((¿h.fit).ok.date_bit ¿hl i).symm)

lemma packet (p : PageExec page)
    {src : Var (Op → ℕ)}
    (v : Here W (b ≤ (book y).last ∧ i < (book y).n ∧ ∀ o, src o < 2 ^ paperWidth y))
    (g : ∀ j : Fin arity, Runs model W (input y src b i (field j) % model.cap)) :
    Runs model W ((((book y).job (bits page y) src).packet b i).encode) := by
  have g' (t : Field) : Runs model W (input y src b i t % model.cap) := by
    simpa only [Equiv.apply_symm_apply] using g (field.symm t)
  have hb : Runs model W b := (safe_word (g' .event) h.last v.left).run
  have hi : Safe model W i := safe_word (g' .site) h.year.count (v.right.left.map fun e => e.le)
  have hs (o : Op) : Runs model W (src o) :=
    (g' (.code o)).of_mod (here_all ((¿v).2.2 o).trans_le (¿h.cap).ge)
  have hp : Lit W (((book y).job (bits page y) src).packet b i) :=
    (((Lit.const Packet.mk).ap (h.date hb hi v.left)).ap (.dec (hb.eq h.last.run))).ap
      (Lit.pi (h.slot p hb hi hs))
  exact hp Packet.encode fun t => .const t.encode

end Round
end Code.Paper
end

/-! ## Stationary variant

Extend the CA by a single sentinel symbol, printing true; a grid
of zeroes and sentinels is stationary. Old trajectories are unaffected.
Thus in frozen mode (for VI), since there is just one page request
index, we can bypass all the scheduling after finding the page.
-/

section
namespace Code

namespace Aut
variable (a : Aut)

def sentinel : ℕ := a.syms.sup id + 1

lemma sentinel_fresh : a.sentinel ∉ a.syms :=
  fun h => (Nat.not_succ_le_self _) (Finset.le_sup (f := id) h)

def enlarged : Aut where
  syms := insert a.sentinel a.syms
  boots := a.boots
  step v := if ∀ j, v j ∈ a.syms then a.step v else v 1
  print i := if i ∈ a.syms then a.print i else true
  guard i := if i ∈ a.syms then a.guard i else false
  tx i := if i ∈ a.syms then a.tx i else 0
  zero_mem := Finset.mem_insert_of_mem a.zero_mem
  boots_sub _ h := Finset.mem_insert_of_mem (a.boots_sub h)
  boot_ne := a.boot_ne
  step_zero := (ite_eq_left (fun _ => a.zero_mem)).trans a.step_zero
  step_mem h := by
    split
    · next old => exact Finset.mem_insert_of_mem (a.step_mem old)
    · exact h 1
  tx_mem _ := by
    split
    · exact a.tx_mem ‹_›
    · exact .inl rfl
  obs_zero {s} h := by
    have m : s ∈ a.syms := h.elim (fun e => e.symm ▸ a.zero_mem) (fun h => a.boots_sub h)
    simpa only [ite_eq_left m] using a.obs_zero h

def mark (b : Bool) := if b then a.sentinel else 0

lemma marked (b) :
    a.mark b ∈ a.enlarged.syms ∧
    a.enlarged.print (a.mark b) = b ∧
    a.enlarged.guard (a.mark b) = false ∧ a.enlarged.tx (a.mark b) = 0 := by
  cases b
  · exact ⟨a.enlarged.zero_mem, a.enlarged.obs_zero (.inl rfl)⟩
  · exact ⟨Finset.mem_insert_self _ _, ite_eq_right a.sentinel_fresh,
      ite_eq_right a.sentinel_fresh, ite_eq_right a.sentinel_fresh⟩

lemma step_mark (b : Fin 3 → Bool) :
    a.enlarged.step (fun j => a.mark (b j)) = a.mark (b 1) := by
  dsimp only [enlarged]
  split
  · next h =>
      have z (j) : a.mark (b j) = 0 := by
        specialize h j
        generalize b j = bit at *
        cases bit
        · rfl
        · exact (a.sentinel_fresh h).elim
      simp only [z]
      exact a.step_zero
  · rfl

end Aut

lemma lift_valid {a : Aut} {F : Frames} {c x s y ε g gd}
    (h : F.Valid c x a s y ε g gd) :
    F.Valid c x a.enlarged s y ε g gd := by
  refine { h with
    mem := fun t i => Finset.mem_insert_of_mem (h.mem t i)
    step := ?_
    print := ?_
    print_off := ?_
    guard := ?_
    guard_off := ?_
    tx := ?_
    tx_off := ?_ }
  all_goals simp only [Aut.enlarged, h.mem, implies_true, ite_true]
  · exact h.step
  · exact h.print
  · exact h.print_off
  · exact h.guard
  · exact h.guard_off
  · exact h.tx
  · exact h.tx_off

def markBit (c : Calendar) (x : Grid) (p : Paper.Page) (y : ℕ) (i : ℤ) : Bool :=
  if c.stop = some y ∧ (0 ≤ i ∧ i < x.count y) then p y 1 1 i.toNat else false

def stationary (c : Calendar) (x : Grid) (a : Aut) (p : Paper.Page) : Frames :=
  ⟨fun y _ i => a.mark (markBit c x p y i)⟩

lemma stationary_valid {c : Calendar} {z} (hs : c.stop = some z)
    (x : Grid) (a : Aut) (p : Paper.Page) {s : FilterShape} {y ε} {g : ℤ → ℝ → ℂ} {gd}
    (dither : ∀ k, c.yearOfMacro k = y → s.Good x y ε (g k)
      (fun i => p y (c.plateOfMacro k) (c.slot k) i.toNat)) :
    (stationary c x a p).Valid c x a.enlarged s y ε g gd := by
  have contra (hr : c.stop = none) : False := by rw [hs] at hr; cases hr
  refine {
    mem := fun _ _ => (a.marked _).1
    band := ?_
    off := fun hr => (contra hr).elim
    boot := fun hr => (contra hr).elim
    edges := fun hr => (contra hr).elim
    step := ?_
    print := ?_
    print_off := ?_
    guard := fun hr => (contra hr).elim
    guard_off := fun _ _ => (a.marked _).2.2.1
    tx := fun hr => (contra hr).elim
    tx_off := fun _ _ => (a.marked _).2.2.2 }
  · intro t i
    dsimp only [stationary, markBit]
    split
    · next hi => exact fun _ => hi.2
    · exact fun ne => (ne rfl).elim
  · intro t _ i
    dsimp only [stationary]
    rw [a.step_mark (fun j => markBit c x p y (i+nbr j)), show nbr 1 = 0 from rfl, add_zero]
  · intro t h
    have hd := dither _ h
    rw [c.plateOfMacro_stop hs, c.slot_stop hs] at hd
    obtain ⟨e,b,l⟩ := hd
    have hy : c.stop = some y := hs.trans (congrArg _ ((c.yearOfMacro_stop hs _).symm.trans h))
    refine ⟨e,b,fun i u v => ?_⟩
    dsimp only [stationary]
    rw [(a.marked _).2.1, markBit, ite_eq_left ⟨hy,u,v⟩]
    exact l i u v
  · intro t h i
    exact (a.marked _).2.1.trans
      (ite_eq_right (fun hy => h (c.yearOfMacro_stop hy.1 _)))

end Code
end

section
namespace Code.Paper

open CA SmoothBranching.CPU CA.CPU Param Ultra Cal

section

variable [Device] [DeviceOK] {page : Hy Page} {m : Hy ℕ}

lemma command (hp : PageExec page) (hm : LateYear m) :
    ∃ f : Hy Command, Std TicketLvl f ∧ Ev (Exec.Tiny f) ∧
      Ev (∀ y ≥ m, ∀ b i src,
        b ≤ (book y).last ∧ i < (book y).n ∧ (∀ o, src o < 2 ^ paperWidth y) →
        (book y).Issued (bits page y) src f b i) := by
  obtain ⟨s, hs, e⟩ := extract hm
    (fun y (q : ℕ × ℕ × (Op → ℕ)) =>
      q.1 ≤ (book y).last ∧ q.2.1 < (book y).n ∧ ∀ o, q.2.2 o < 2 ^ paperWidth y)
    (fun y q j => input y q.2.2 q.1 q.2.1 (field j))
    (fun y q r => r = (((book y).job (bits page y) q.2.2).packet q.1 q.2.1).encode)
    (fun _ _ _ h _ v g => ⟨_, h.packet hp v g, .of_all rfl⟩)
  refine ⟨s.asFn arity, hs.map (·.asFn arity), .of_forall (s.tiny_asFn _), ?_⟩
  filter_upwards [e] with _ e
  intro y hy b i src v
  exact (s.asFn_val _ (fun j => input y src b i (field j))).trans (e y hy (b,i,src) v)

lemma source_size {b : Hy Build} (hb : Std TicketLvl b) (hm : LateYear m) :
    Ev (∀ o, source b.prog o < 2 ^ paperWidth m) := by
  refine ev_forall.mpr fun o => check_late hm (fun y => source b.prog o < 2 ^ paperWidth y)
    (fun _ _ h => ?_)
  have ho : Std TicketLvl o :=
    .of_mem_finite (.const Set.univ) (.of_forall (Set.finite_univ)) (.of_forall trivial)
  exact (h.lt_width (hb.map₂ ho (fun b => source b.prog))).map fun e =>
    e.trans Nat.lt_two_pow_self

end

/-! ## Press and printing guarantee -/

def gears : Hy Kit := (universal grid.d).choose

lemma gears_spec : Ev (gears.Universal grid.d) :=
  .of_forall (universal grid.d).choose_spec

def brush : Hy Predictor := (Predictor.exists_order_bound cpOrder).choose

lemma brush_spec : Ev (brush.shape.Order cpOrder ∧ brush.Bound 0.55) :=
  .of_forall (Predictor.exists_order_bound cpOrder).choose_spec

lemma std_brush : Std YY brush :=
  ((std_giant (by decide : 0 < 1220)).mono (by decide)).map
    (fun n => (Predictor.exists_order_bound n).choose)

public def automaton : Hy Aut := gears.aut.enlarged
public def shape : Hy FilterShape := brush.shape

@[instance_reducible, expose] public def press : Press where
  aut := automaton
  shape := shape

section
attribute [local instance] press

public lemma press_ok : @PressOK press where
  std_aut := std_grid.map fun x => (universal x.d).choose.aut.enlarged
  std_shape := std_brush.map Predictor.shape
  order := brush_spec.left

variable [Device] [DeviceOK]

public lemma printing_ok : PrintingOK := by
  refine printingOK_of fun g hg m hm => ?_
  obtain ⟨page, hp, hd⟩ := exists_page (std_brush.mono YY_le_TicketLvl)
    brush_spec.right hg hm
  rcases running_or_frozen.symm with hf | hr
  · exact hd.mono fun hd =>
      ⟨stationary cal grid gears.aut page, fun y hy =>
        stationary_valid frozen_stop _ _ _ (hd y hy)⟩
  obtain ⟨f, hf, ht, hc⟩ := command hp hm
  obtain ⟨b, hb, he⟩ := (hf.map (fun f b => Build.Correct b f)).ev_exists.mp
    (ht.mono fun ht => compile ht)
  refine ev_exists.mpr ⟨Book.frames cal grid gears b, ev_forall.mpr fun y =>
    ev_imp.mpr fun hy => ?_⟩
  have h := hm.mono hy
  filter_upwards [hy, place h hb, gears_spec, he, hd, hc, source_size hb h]
    with _ hy hfit hu he hd hc hs
  let : (book y).c.Runs := inferInstanceAs cal.Runs
  apply lift_valid
  refine Book.valid (p := bits page y) hfit.1 hu he hfit.2
    (fun z i hz hi => hc y hy z i _ ⟨hz, hi, hs⟩) ?_ (hd y hy)
  intro i hi
  exact decide_eq_false (fun e => hi ⟨e.1, e.2.1⟩)

end

end Code.Paper
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Code.Paper.press SmoothBranching.Code.Paper.press_ok
  SmoothBranching.Code.Paper.printing_ok

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
