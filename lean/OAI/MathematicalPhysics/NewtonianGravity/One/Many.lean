module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Many.Estimates
import OAI.MathematicalPhysics.NewtonianGravity.NC.NCAlgIterate
import OAI.MathematicalPhysics.NewtonianGravity.NC.Bridges
import OAI.MathematicalPhysics.NewtonianGravity.NC.Elementary
import OAI.MathematicalPhysics.NewtonianGravity.NC.List
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.Trop.Tactic
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Many

open NC Filter Metric
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed

section

variable {R D : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-! ## Scaling -/

def scale (b : ℝ × ℝ) (p : R × D) : R × D :=
  (b.1 • p.1, b.2 • p.2)

section
variable {b : ℝ × ℝ} {z : U → R × D}

lemma scale_inv (h : Positive b) (p : R × D) :
    scale b (scale b⁻¹ p) = p :=
  Prod.ext (smul_inv_smul₀ h.1.ne' _) (smul_inv_smul₀ h.2.ne' _)

lemma scale_box (h : Positive b) (hz : A z 8) : Box (fun x => scale b (z x)) (8 * b) := by
  rw [mul_comm]
  exact ⟨mulA h.1.le hz.fst, mulA h.2.le hz.snd⟩

lemma scale_within (h : Positive b) {p : R × D} (hp : ‖p‖ ≤ 8) :
    Within (scale b p) (8 * b) :=
  (scale_box (U := ℝ) h ((ABound.const p).mono hp)).within

lemma Box.unscale (hz : Box z b) (h : Positive b) :
    A (fun x => scale b⁻¹ (z x)) 1 := by
  have h₁ := mulA (inv_nonneg.mpr h.1.le) hz.fst
  have h₂ := mulA (inv_nonneg.mpr h.2.le) hz.snd
  exact (h₁.prodMk h₂).mono (by rw [inv_mul_cancel₀ h.1.ne', inv_mul_cancel₀ h.2.ne', max_self])

end

variable {F : R × D → R × D} {S : Set (R × D)} {K : ℝ}

def zoom (F : R × D → R × D) (l : ℝ) (x : R × D) : R × D :=
  scale (l, 1)⁻¹ (F (scale (l, 1) x))

lemma zoom_iter {l : ℝ} (hl : 0 < l) (p : R × D) (j : ℕ) :
    (zoom F l)^[j] (scale (l, 1)⁻¹ p) = scale (l, 1)⁻¹ (F^[j] p) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', zoom,
      scale_inv ⟨hl, one_pos⟩]

/-- Patch of radius `1 / K` with position measured in units `l`. -/
structure Patch (F : R × D → R × D) (S : Set (R × D)) (K l : ℝ) (p : R × D) : Prop where
  cover : ∀ x ∈ ball (scale (l, 1)⁻¹ p) (1 / K), scale (l, 1) x ∈ S
  step : ABound (1 / K) (fun x => zoom F l x - x) (scale (l, 1)⁻¹ p) (K / l)

/-! ## Scripts -/

/-- Block schedule, budgets, and nominal orbit. -/
structure Script (R D : Type) where
  m : ℕ
  cut : ℕ → ℕ
  b : ℕ → ℝ × ℝ
  y : ℕ → R × D

def Script.len (s : Script R D) (i : ℕ) : ℕ := s.cut (i + 1) - s.cut i

/-- Tracking and block patches suffice. -/
structure Valid (F : R × D → R × D) (S : Set (R × D)) (K : ℝ) (s : Script R D) : Prop where
  zero : s.cut 0 = 0
  mono : Monotone s.cut
  tracks (U : Type) [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U] :
    Tracks F (s.cut s.m) s.b (fun j (_ : U) => s.y j)
  patch : ∀ i < s.m, ∀ j, s.cut i ≤ j → j < s.cut (i + 1) →
    ∀ p, Within (p - s.y j) (8 * s.b j) → Patch F S K (s.len i + 1) p

namespace Script

abbrev Row (s : Script R D) := Fin (s.m + 1) → R × D

def idx (s : Script R D) (i : ℕ) : Fin (s.m + 1) :=
  ⟨i % (s.m + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩

def jump (s : Script R D) (F : R × D → R × D) (i : ℕ) (p : R × D) : R × D :=
  let w := scale (s.b (s.cut i)) p
  F^[s.len i] (s.y (s.cut i) + w) - s.y (s.cut (i + 1)) - w

def predict (s : Script R D) (F : R × D → R × D) (x : s.Row) : s.Row :=
  fun a => scale (s.b (s.cut a))⁻¹
    (∑ i ∈ Finset.range a.val, s.jump F i (x (s.idx i)))

def err (s : Script R D) (F : R × D → R × D) (i : ℕ) : R × D :=
  F^[s.cut i] (s.y 0) - s.y (s.cut i)

def actual (s : Script R D) (F : R × D → R × D) : s.Row :=
  fun a => scale (s.b (s.cut a))⁻¹ (s.err F a)

end Script

namespace Valid

variable {s : Script R D} (h : Valid F S K s)
include h

lemma pos {i : ℕ} (hi : i ≤ s.m) : Positive (s.b (s.cut i)) :=
  (h.tracks ℝ).pos _ (h.mono hi)

lemma actual_bound : ‖s.actual F‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => ?_)
  have hi := Nat.le_of_lt_succ i.isLt
  exact (((h.tracks ℝ).path (h.mono hi)).unscale (h.pos hi)).norm_le one_pos

lemma actual_jump {i : ℕ} (hi : i < s.m) :
    s.jump F i (s.actual F (s.idx i)) = s.err F (i + 1) - s.err F i := by
  have hidx : (s.idx i).val = i := Nat.mod_eq_of_lt (Nat.lt_succ_of_lt hi)
  unfold Script.jump Script.actual
  rw [hidx, scale_inv (h.pos hi.le)]
  simp only [Script.err, add_sub_cancel, ← Function.iterate_add_apply, Script.len,
    Nat.sub_add_cancel (h.mono (Nat.le_succ i))]

lemma fixed : s.actual F = s.predict F (s.actual F) := by
  funext a
  refine congrArg (scale _) ?_
  rw [Finset.sum_congr rfl (fun i hi => h.actual_jump
    (lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.le_of_lt_succ a.isLt)))]
  rw [Finset.sum_range_sub, show s.err F 0 = 0 by
    rw [Script.err, h.zero, Function.iterate_zero_apply, sub_self], sub_zero]

lemma prefix_box [FiniteDimensional ℝ U]
    {x : U → s.Row} (hx : A x 8) {a : ℕ} (ha : a ≤ s.m) :
    Box (fun u => ∑ i ∈ Finset.range a, s.jump F i (x u (s.idx i))) (s.b (s.cut a)) := by
  induction a with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact Box.zero.mono (h.pos ha).nonneg
  | succ i ih =>
    simp only [Finset.sum_range_succ]
    have hi := Nat.le_of_succ_le ha
    have hj := (h.tracks U).block (h.mono (Nat.le_succ i)) (h.mono ha)
      (scale_box (h.pos hi) (hx.apply (s.idx i)))
    have := (ih hi).add hj
    rw [add_sub_cancel] at this
    exact this

lemma small [FiniteDimensional ℝ R] [FiniteDimensional ℝ D] :
    ABound 8 (s.predict F) 0 1 := by
  rw [unit_iff (by norm_num)]
  have hx := (unit_iff (by norm_num : (0 : ℝ) < 8)).mp
    (ABound.id (x := (0 : s.Row)))
  rw [norm_zero, zero_add] at hx
  refine ABound.pi zero_le_one (fun i => ?_)
  have hi := Nat.le_of_lt_succ i.isLt
  exact (h.prefix_box hx hi).unscale (h.pos hi)

lemma along {i : ℕ} (hi : i < s.m)
    {w : R × D} (hw : Within w (8 * s.b (s.cut i))) {a : ℕ} (ha : a < s.len i) :
    Patch F S K (s.len i + 1) (F^[a] (s.y (s.cut i) + w)) := by
  have ha' : s.cut i + a < s.cut (i + 1) := by unfold Script.len at ha; omega
  refine h.patch i hi _ (Nat.le_add_right _ a) ha' _ ?_
  have hc := (h.tracks ℝ).block (Nat.le_add_right _ a)
    (ha'.le.trans (h.mono hi)) hw.box
  have hd := hc.add hw.box
  simp only [Nat.add_sub_cancel_left, sub_add_cancel] at hd
  refine (hd.mono ?_).within
  calc
    _ ≤ 8 * (s.b (s.cut i + a) - s.b (s.cut i)) + 8 * s.b (s.cut i) :=
      add_le_add (le_mul_of_one_le_left hc.nonneg (by norm_num)) le_rfl
    _ = _ := by rw [← mul_add, sub_add_cancel]

end Valid

/-! ## Computation: a single block -/

variable [Coord R] [Coord D] {α : Type} {C : Ctx α}

@[elab_without_expected_type]
lemma run_scale {b : α → ℝ × ℝ} {p : α → R × D}
    (hb : RunsR .nc C b) (hp : RunsR .nc C p) :
    RunsR .nc C (fun a => scale (b a) (p a)) := by
  unfold scale
  nc

/-- Fast iteration on patches, in zoomed coordinates. -/
lemma run_block (hF : NCOn F S) (hK : 0 < K)
    {n : α → ℕ} {p : α → R × D} (hn : Runs .nc C n) (hp : RunsR .nc C p)
    (h : ∀ᶠ a in C.l, ∀ i < n a, Patch F S K (n a + 1) (F^[i] (p a))) :
    RunsR .nc C (fun a => F^[n a] (p a)) := by
  let l (a : α) : ℝ := n a + 1
  have hl (a) : 0 < l a := by unfold l; positivity
  have one : RunsR .nc C (fun _ => (1 : ℝ)) := by
    simpa only [Nat.cast_one] using
      RunsR.real_natCast (show Runs .nc C (fun _ => 1) by nc)
  have rl : RunsR .nc C l := (RunsR.real_natCast hn).add one
  have rb := rl.pair one
  have ri : RunsR .nc C (fun a => (l a, (1 : ℝ))⁻¹) := by
    change RunsR .nc C (fun a => ((l a)⁻¹, (1 : ℝ)⁻¹))
    rw [inv_one]
    have hg : Guarded C (fun a => |l a|) :=
      (Guarded.const one_pos).mono (.of_forall fun a => by unfold l; est)
    exact (rl.real_inv hg).pair one
  have rz : RunsR .nc C (fun a => (zoom F (l a))^[n a] (scale (l a, 1)⁻¹ (p a))) := by
    refine RunsR.iterate_analytic_path (one_div_pos.mpr hK) hn (run_scale ri hp) ?_
      (fun a => K / l a) K ?_
    · intro β C' q e x hx hx'
      have hd : ∀ᶠ b in C'.l, scale (l (q b), 1) (x b) ∈ S := by
        filter_upwards [hx', e.tendsto.eventually h] with b hb hp
        obtain ⟨i, hi, hi'⟩ := hb
        rw [zoom_iter (hl _)] at hi'
        exact (hp i hi).cover _ hi'
      exact run_scale (ri.lift e) (hF.runsR (run_scale (rb.lift e) hx) hd)
    · filter_upwards [h] with a ha
      refine ⟨fun i hi => ?_, by unfold l; est [hK]⟩
      rw [zoom_iter (hl _)]
      exact (ha i hi).step
  refine (run_scale rb rz).congr (.of_forall fun a => ?_)
  dsimp only
  rw [zoom_iter (hl _), scale_inv ⟨hl _, one_pos⟩]

/-! ## The NC solver -/

/-- Scripts with polynomially many blocks; NC access to schedule and
nominal data; patch and tracking estimates. -/
structure Executable (F : R × D → R × D) (S : Set (R × D)) (K : ℝ) (C : Ctx α)
    (s : α → Script R D) : Prop where
  ncOn : NCOn F S
  pos : 0 < K
  valid : ∀ᶠ a in C.l, Valid F S K (s a)
  size : Runs .nc C (fun a => (s a).m)
  poly : C.Poly (fun a => (s a).m)
  read : ∀ ⦃β : Type⦄ ⦃C' : Ctx β⦄ ⦃q⦄, Ext C C' q →
    ∀ ⦃i⦄, Runs .nc C' i →
      Runs .nc C' (fun a => (s (q a)).cut (i a)) ∧
      RunsR .nc C' (fun a => (s (q a)).y ((s (q a)).cut (i a))) ∧
      RunsR .nc C' (fun a => (s (q a)).b ((s (q a)).cut (i a))) ∧
      RunsR .nc C' (fun a => ((s (q a)).b ((s (q a)).cut (i a)))⁻¹)

namespace Executable

variable {s : α → Script R D} (h : Executable F S K C s)
include h

lemma lift {β : Type} {C' : Ctx β} {q} (e : Ext C C' q) :
    Executable F S K C' (fun b => s (q b)) :=
  ⟨h.ncOn, h.pos, e.tendsto.eventually h.valid, h.size.lift e, e.poly h.poly,
    fun _ _ _ e' _ hi => h.read (e.trans e') hi⟩

lemma size' : Runs .nc C (fun a => (s a).m + 1) := by nc [h.size]
lemma poly' : C.Poly (fun a => (s a).m + 1) := h.poly.add (by nc)

variable {x : ∀ a, (s a).Row}

lemma jump {i} (hi : Runs .nc C i) (him : ∀ᶠ a in C.l, i a < (s a).m)
    (hx : RunsV .nc C x) (hb : ∀ᶠ a in C.l, x a ∈ ball 0 8) :
    RunsR .nc C (fun a => (s a).jump F (i a) (x a ((s a).idx (i a)))) := by
  have hi' : Runs .nc C (fun a => i a + 1) := by nc
  obtain ⟨hc, hy, hb₀, -⟩ := h.read (.refl C) hi
  obtain ⟨hc', hy', -⟩ := h.read (.refl C) hi'
  have hw := run_scale hb₀
    (show RunsR .nc C (fun a => x a ((s a).idx (i a))) from
      hx.applyFin h.size' h.poly' (fun a => (s a).idx (i a)) (hi.mod h.size') (.const _))
  have hn : Runs .nc C (fun a => (s a).len (i a)) := hc'.sub hc
  refine ((run_block h.ncOn h.pos hn (hy.add hw) ?_).sub hy').sub hw
  filter_upwards [him, hb, h.valid] with a hi hb hv
  exact fun _ hj => hv.along hi
    (scale_within (hv.pos hi.le)
      ((norm_le_pi_norm (x a) _).trans (mem_ball_zero_iff.mp hb).le)) hj

lemma entry (i : ∀ a, Fin ((s a).m + 1)) (hi : Runs .nc C (fun a => (i a).val))
    (hx : RunsV .nc C x) (hb : ∀ᶠ a in C.l, x a ∈ ball 0 8) :
    RunsR .nc C (fun a => (s a).predict F (x a) (i a)) := by
  have him (a) := Nat.le_of_lt_succ (i a).isLt
  have hi' := h.poly.mono (.of_forall him)
  have hs : RunsR .nc C (fun a => ∑ j ∈ Finset.range (i a).val,
      (s a).jump F j (x a ((s a).idx j))) := by
    refine RunsR.sum_range hi hi' ?_
    intro β C' q e j hj hji
    exact (h.lift e).jump hj (hji.mono fun _ hlt => lt_of_lt_of_le hlt (him _))
      (hx.lift e) (e.tendsto.eventually hb)
  exact run_scale (h.read (.refl C) hi).2.2.2 hs

lemma predict (hx : RunsV .nc C x) (hb : ∀ᶠ a in C.l, x a ∈ ball 0 8) :
    RunsV .nc C (fun a => (s a).predict F (x a)) := by
  refine RunsV.piFin h.size' h.poly' ?_ (.const _)
  intro β C' q e i hi
  exact (h.lift e).entry i hi (hx.lift e) (e.tendsto.eventually hb)

lemma actual : RunsV .nc C (fun a => (s a).actual F) := by
  have := Coord.finiteDimensional R
  have := Coord.finiteDimensional D
  have hg : GoodDim .nc C (fun a => (s a).Row) :=
    (GoodDim.const _).piFin h.size' h.poly'
  have hp : RunsVOn .nc C (fun a => (s a).predict F) (fun _ => ball 0 8) := by
    intro β C' q e x hx hb
    exact (h.lift e).predict hx hb
  refine RunsV.fixed_analytic_zero hg (r := fun _ => 8) (.const (by norm_num)) (.const _) hp ?_
  exact h.valid.mono fun _ hv =>
    ⟨hv.small.mono (by norm_num), hv.actual_bound.trans_lt (by norm_num), hv.fixed⟩

/-- The block solver. -/
theorem run : RunsR .nc C (fun a => F^[(s a).cut (s a).m] ((s a).y 0)) := by
  have he : RunsR .nc C (fun a => (s a).actual F (Fin.last _)) :=
    h.actual.applyFin h.size' h.poly' (fun _ => Fin.last _) h.size (.const _)
  obtain ⟨-, hy, hb, -⟩ := h.read (.refl C) h.size
  refine (hy.add (run_scale hb he)).congr (h.valid.mono fun a hv => ?_)
  simp only [Script.actual, Fin.val_last, scale_inv (hv.pos le_rfl), Script.err,
    add_sub_cancel]

end Executable

/-! ## Adaptive grid

Given horizon `n` and finitely many marked times, make blocks such that
`block length + 1 = O(distance to mark + 1)` throughout the block, for
each mark. Cut at powers of two away from marks; sort into a schedule
with repetitions, using parallel comparisons.
-/

namespace Grid

def top (xs : List ℕ) : ℕ := xs.toFinset.sup id

lemma top_le {xs : List ℕ} {a : ℕ} : top xs ≤ a ↔ ∀ x ∈ xs, x ≤ a := by
  simp only [top, Finset.sup_le_iff, List.mem_toFinset, id_eq]

lemma run_top {xs : α → List ℕ} (h : Runs .nc C xs) :
    Runs .nc C (fun a => top (xs a)) := by
  refine h.list_fold top max ?_ ?_ (by nc) ?_
  · intro x; simp [top]
  · intro xs ys
    rw [top, List.toFinset_append, Finset.sup_union]
    rfl
  · refine ⟨1, fun x y => ?_⟩
    rcases le_total x y with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega

def rank (xs : List ℕ) (x : ℕ) : ℕ := xs.countP (· ≤ x)

lemma rank_mono (xs : List ℕ) {x y : ℕ} (h : x < y) :
    rank xs x ≤ rank xs y ∧ (y ∈ xs → rank xs x < rank xs y) := by
  induction xs with
  | nil => simp [rank]
  | cons a xs ih =>
    unfold rank at *
    simp only [List.countP_cons, decide_eq_true_eq, List.mem_cons]
    have h₀ : (if a ≤ x then 1 else 0) ≤ (if a ≤ y then 1 else 0) := by
      split_ifs <;> omega
    refine ⟨Nat.add_le_add ih.1 h₀, ?_⟩
    rintro (rfl | hy)
    · rw [ite_eq_right h.not_ge, ite_eq_left le_rfl]; omega
    · exact add_lt_add_of_lt_of_le (ih.2 hy) h₀

/-- Largest point with rank at most i (or zero). -/
def cut (xs : List ℕ) (i : ℕ) := top (xs.filter (rank xs · ≤ i))

lemma cut_le {xs : List ℕ} {i a : ℕ} :
    cut xs i ≤ a ↔ ∀ x ∈ xs, rank xs x ≤ i → x ≤ a := by
  simp only [cut, top_le, List.mem_filter, decide_eq_true_eq, and_imp]

lemma run_cut {xs : α → List ℕ} {i : α → ℕ} (h : Runs .nc C xs) (hi : Runs .nc C i) :
    Runs .nc C (fun a => cut (xs a) (i a)) := by
  unfold cut rank
  apply run_top
  nc

lemma zero (xs : List ℕ) : cut xs 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine cut_le.mpr fun x hx hr => le_of_not_gt fun h => ?_
  exact (rank_mono xs h).2 hx |>.not_ge (hr.trans (Nat.zero_le _))

lemma mono (xs : List ℕ) : Monotone (cut xs) :=
  fun _ _ hij => cut_le.mpr fun x hx hi => cut_le.mp le_rfl x hx (hi.trans hij)

lemma excludes {xs : List ℕ} {x i : ℕ} (hx : x ∈ xs) :
    x ≤ cut xs i ∨ cut xs (i + 1) ≤ x := by
  rcases le_or_gt (rank xs x) i with h | h
  · exact .inl (cut_le.mp le_rfl x hx h)
  · exact .inr (cut_le.mpr fun y hy hr => le_of_not_gt fun hxy =>
      ((rank_mono xs hxy).2 hy).not_ge (hr.trans h))

def points (n : ℕ) (marks : List ℕ) : List ℕ :=
  n :: ((List.range n.size).flatMap fun k =>
    marks.flatMap fun t => [min n (t + 2 ^ k), min n (t - 2 ^ k)])

lemma run_points {n : α → ℕ} {marks : α → List ℕ}
    (hn : Runs .nc C n) (hm : Runs .nc C marks) :
    Runs .nc C (fun a => points (n a) (marks a)) := by
  unfold points
  refine hn.cons (hn.size.flatMap_range hn.polySize ?_)
  intro β C' q e i hi hin
  have hp := (e.poly hn.polySize).mono (hin.mono fun _ h => h.le)
  nc

variable {n i j : ℕ} {marks : List ℕ}

lemma le (n i : ℕ) (marks : List ℕ) : cut (points n marks) i ≤ n := by
  refine cut_le.mpr fun x hx _ => ?_
  simp only [points, List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | ⟨_, _, _, _, rfl | rfl⟩
  · exact le_rfl
  · exact min_le_left ..
  · exact min_le_left ..

lemma last (n : ℕ) (marks : List ℕ) : cut (points n marks) (points n marks).length = n :=
  le_antisymm (le ..) (cut_le.mp le_rfl n List.mem_cons_self List.countP_le_length)

/-- Mark estimate on a block. -/
lemma near (h₁ : cut (points n marks) i ≤ j) (h₂ : j < cut (points n marks) (i + 1))
    {t : ℕ} (ht : t ∈ marks) :
    (↑(cut (points n marks) (i + 1) - cut (points n marks) i) : ℝ) + 1 ≤
    8 * (1 + |(j : ℝ) - t|) := by
  let d := 1 + ((t - j) + (j - t))
  have hd : (d : ℝ) = 1 + |(j : ℝ) - t| := by
    rcases le_total t j with h | h
    · simp only [d, Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_add, Nat.cast_one, Nat.cast_sub h]
      rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
    · simp only [d, Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_add, Nat.cast_one, Nat.cast_sub h]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  rw [← hd]
  norm_cast
  have hn := le n (i + 1) marks
  by_cases h : 2 * d ≤ n
  · let k := (2 * d).log2
    have hp : 2 * d ≠ 0 := by omega
    have hkl : d < 2 ^ k := by
      have : 2 * d < 2 ^ (k + 1) := Nat.lt_log2_self
      rw [pow_succ] at this
      omega
    have hku : 2 ^ k ≤ 2 * d := Nat.log2_self_le hp
    have hk : k < n.size := (Nat.log2_lt hp).mpr (h.trans_lt (Nat.size_le.mp le_rfl))
    have mem (x) (hx : x ∈ [min n (t + 2 ^ k), min n (t - 2 ^ k)]) : x ∈ points n marks :=
      List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk,
        List.mem_flatMap.mpr ⟨t, ht, hx⟩⟩)
    have hp₁ := excludes (i := i) (mem _ List.mem_cons_self)
    have hp₂ := excludes (i := i) (mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    rw [min_le_iff, le_min_iff] at hp₁ hp₂
    omega
  · omega

end Grid

/-- Pointwise conditions for NC evaluation using the adaptive grid. -/
structure Supports (F : R × D → R × D) (S : Set (R × D)) (K : ℝ) (marks : List ℕ)
    (n : ℕ) (p : R × D) (b : ℕ → ℝ × ℝ) (y : ℕ → R × D) : Prop where
  init : y 0 = p
  tracks (U : Type) [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U] :
    Tracks F n b (fun j (_ : U) => y j)
  patch (j : ℕ) (hj : j < n) (l : ℝ) (hl : 1 ≤ l)
      (near : ∀ t ∈ marks, l ≤ 8 * (1 + |(j : ℝ) - t|))
      (z : R × D) (hz : Within (z - y j) (8 * b j)) :
    Patch F S K l z

open Grid

/-- Evaluate via blocks. -/
theorem run {marks : α → List ℕ} {n : α → ℕ} {p : α → R × D}
    (hF : NCOn F S) (hK : 0 < K) (hm : Runs .nc C marks) (hn : Runs .nc C n)
    (b : α → ℕ → ℝ × ℝ) (y : α → ℕ → R × D)
    (h : ∀ᶠ a in C.l, Supports F S K (marks a) (n a) (p a) (b a) (y a))
    (hr : ∀ ⦃β : Type⦄ ⦃C' : Ctx β⦄ ⦃q⦄, Ext C C' q →
      ∀ ⦃j⦄, Runs .nc C' j →
        RunsR .nc C' (fun a => y (q a) (j a)) ∧
        RunsR .nc C' (fun a => b (q a) (j a)) ∧
        RunsR .nc C' (fun a => (b (q a) (j a))⁻¹)) :
    RunsR .nc C (fun a => F^[n a] (p a)) := by
  let xs a := points (n a) (marks a)
  have rx : Runs .nc C xs := run_points hn hm
  let s : α → Script R D := fun a => ⟨(xs a).length, cut (xs a), b a, y a⟩
  have he (a) : (s a).cut (s a).m = n a := last _ _
  have hs : Executable F S K C s := by
    refine ⟨hF, hK, h.mono ?_, rx.length, rx.polyLength, ?_⟩
    · intro a ha
      refine ⟨zero _, mono _, ?_, ?_⟩
      · rw [he]
        exact ha.tracks
      · intro i _ j h₁ h₂
        exact ha.patch j (h₂.trans_le (Grid.le ..)) _
          (le_add_of_nonneg_left (Nat.cast_nonneg _))
          (fun _ => Grid.near (i := i) (marks := marks a) h₁ h₂)
    · intro β C' q e i hi
      have hc := run_cut (rx.lift e) hi
      exact ⟨hc, hr e hc⟩
  refine hs.run.congr (h.mono fun a ha => ?_)
  dsimp only
  rw [he, show (s a).y 0 = p a from ha.init]

end

variable {R D : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
  [NormedAddCommGroup D] [NormedSpace ℝ D] {d : ℕ} {ι : Type}
  {M : Model R D d ι} {K : Set D} {k Q c : ℝ}

/-! ## Patch estimates -/

private lemma patch_unit {F : R × D → R × D} {S : Set (R × D)} {k l : ℝ} {p : R × D}
    (hr : 0 < 1 / k) :
    let v := scale (l, 1)⁻¹ p
    let u x := v + (1 / k) • x
    (∀ x ∈ ball 0 1, scale (l, 1) (u x) ∈ S) →
    A (fun x => zoom F l (u x) - u x) (k / l) →
    Patch F S k l p := by
  intro v u hc hs
  refine ⟨fun x hx => ?_, (unit_iff hr).mpr hs⟩
  let y := (1 / k)⁻¹ • (x - v)
  have he : u y = x := by unfold u y; rw [smul_inv_smul₀ hr.ne', add_sub_cancel]
  rw [← he]
  apply hc
  rw [mem_ball_zero_iff]
  unfold y
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← dist_eq_norm]
  exact (inv_mul_lt_iff₀ hr).mpr (by rw [mul_one]; exact hx)

def isoDomain (M : Model R D d ι) (K : Set D) (k : ℝ) :=
  {z | (∃ b ∈ K, dist z.2 b ≤ 1 / k) ∧ k ≤ M.s z}

def domain (M : Model R D d ι) (K : Set D) (k : ℝ) :=
  {z | (∃ b ∈ K, dist z.2 b ≤ 1 / k) ∧ k ≤ M.s z ∧ ∀ i, k ≤ ‖M.gap i z.1‖}

def reserve (Q l : ℝ) := max Q (l / Q ^ (4 : ℕ))

private lemma zoom_bound {F : R × D → R × D} (H : Setup M K k Q c)
    {l : ℝ} (hl : 1 ≤ l) (u : R × D → R × D) :
    let z x := scale (l, 1) (u x)
    A (fun x => (z x).2) Q →
    A (fun x => F (z x) - M.free (z x)) (Q ^ (12 : ℕ) / l) →
    A (fun x => zoom F l (u x) - u x) (Q ^ (16 : ℕ) / l) := by
  intro z hd hf
  have hl' := one_pos.trans_le hl
  have hr := mulA (inv_nonneg.mpr hl'.le) (hf.fst.add (post H.W hd))
  refine fit (hr.prodMk hf.snd) (fun x => ?_) ?_
  · simp only [z, zoom, Model.free, scale, Prod.fst_inv, Prod.snd_inv]
    vector [hl']
  · trop [hl, H.nums]

variable [FiniteDimensional ℝ R] [FiniteDimensional ℝ D]

lemma Setup.patch (H : Setup M K k Q c) {l : ℝ} (hl : 1 ≤ l)
    {p : R × D} {b : D} (hb : b ∈ K)
    (hd : ‖p.2 - b‖ ≤ 1 / (2 * k)) (ha : reserve Q l ≤ ‖M.active p.1‖) :
    Patch M.iso (isoDomain M K k) (Q ^ (16 : ℕ)) l p ∧
    ((∀ i, reserve Q l ≤ ‖M.gap i p.1‖) →
      Patch M.step (domain M K k) (Q ^ (16 : ℕ)) l p) := by
  let r := 1 / Q ^ (16 : ℕ)
  let u x := scale (l, 1)⁻¹ p + r • x
  let z x := scale (l, 1) (u x)
  have hl' := one_pos.trans_le hl
  have hr : 0 < r := by unfold r; trop [H.nums]
  have hs : 2 * k ≤ reserve Q l ∧ l / Q ^ (4 : ℕ) ≤ reserve Q l := by
    unfold reserve; trop [H.nums, hl]
  have hd' : A (fun x => (z x).2 - b) (1 / k) := by
    refine fit ((ABound.const (p.2 - b)).add (mulA hr.le (unitA (U := R × D)).snd))
      (fun x => ?_) ?_
    · simp only [z, u, scale, Prod.snd_inv]
      vector
    · have hr' : r ≤ 1 / (2 * k) := by unfold r; trop [H.nums]
      est [hd, hr', H.two_le]
  have hzd : A (fun x => (z x).2) Q := by
    refine fit (hd'.add ((ABound.const b).mono (H.bound _ hb)))
      (fun _ => (sub_add_cancel ..).symm) ?_
    trop [H.nums]
  have gap {L : R →L[ℝ] V d} (hL : ‖L‖ ≤ k) (hp : reserve Q l ≤ ‖L p.1‖) :
      A (fun x => L (z x).1 - L p.1) (‖L p.1‖ / k) := by
    refine fit (post hL (mulA hl'.le (mulA hr.le (unitA (U := R × D)).fst))) (fun x => ?_) ?_
    · simp only [z, u, scale, Prod.fst_inv]
      vector [hl']
    · unfold r; trop [hs, hp, hl, H.nums]
  have far {L : R →L[ℝ] V d} (hL : ‖L‖ ≤ k) (hp : reserve Q l ≤ ‖L p.1‖)
      {x} (hx : x ∈ ball 0 1) : k ≤ ‖L (z x).1‖ := by
    est [(gap hL hp).bound x hx, hs.1.trans hp, H.two_le]
  have hs' : k ≤ reserve Q l := by trop [hs, H.two_le]
  have hz {x} (hx : x ∈ ball 0 1) : z x ∈ isoDomain M K k :=
    ⟨⟨b, hb, by rw [dist_eq_norm]; exact hd'.bound x hx⟩, far H.active ha hx⟩
  have hiso := H.iso hb _ (hs'.trans ha) z hd' (gap H.active ha)
  constructor
  · refine patch_unit hr (fun _ hx => hz hx) (zoom_bound H hl u hzd (hiso.mono ?_))
    trop [hl, H.nums, hs, ha]
  · intro hg
    refine patch_unit hr (fun _ hx => ⟨(hz hx).1, (hz hx).2,
      fun i => far (H.gap i) (hg i) hx⟩) (zoom_bound H hl u hzd ?_)
    have hstep := H.step hb _ (hs'.trans ha) (fun i => M.gap i p.1) _ hs' hg z hd'
      (gap H.active ha) (fun i => gap (H.gap i) (hg i))
    have h := hstep.add hiso
    simp only [sub_add_sub_cancel] at h
    exact h.mono (by trop [hl, H.nums, hs, ha])

/-! ## Computing budgets -/

variable {α : Type} {C : Ctx α}

lemma guard_one {f : α → ℝ} (h : ∀ᶠ a in C.l, 1 ≤ f a) : Guarded C (fun a => ‖f a‖) :=
  (Guarded.const one_pos).mono (h.mono fun _ ha => ha.trans (le_abs_self _))

lemma run_budget {s ρ γ L : α → ℝ} {j : α → ℕ}
    (hs : RunsR .nc C s) (hρ : RunsR .nc C ρ) (hγ : RunsR .nc C γ)
    (hj : Runs .nc C j) (hL : RunsR .nc C L)
    (h : ∀ᶠ a in C.l, 1 ≤ s a ∧ 0 < L a ∧ (L a)⁻¹ ≤ ρ a ∧ 0 ≤ γ a) :
    let b a := budget (s a) (ρ a) (γ a) (j a)
    RunsR .nc C b ∧ RunsR .nc C (fun a => (b a)⁻¹) := by
  intro b
  have hb : RunsR .nc C b := by
    have hg : Guarded C (fun a => ‖s a + j a‖) :=
      guard_one (h.mono fun _ ha => ha.1.trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))
    unfold b budget
    nc
  have hmod : Moderate C L := hL.moderate.mono (.of_forall fun _ => le_abs_self _)
  have hg : Guarded C ρ :=
    (hmod.guarded_inv (h.mono fun _ ha => ha.2.1)).mono (h.mono fun _ ha => ha.2.2.1)
  have he : ∀ᶠ a in C.l, (ρ a, ρ a) ≤ b a := by
    filter_upwards [h, hg.pos] with a ha hp
    exact budget_ge ha.1 hp ha.2.2.2 _
  exact ⟨hb, (hb.fst.real_inv (hg.mono (he.mono fun _ ha => ha.1.trans (le_abs_self _)))).pair
    (hb.snd.real_inv (hg.mono (he.mono fun _ ha => ha.2.trans (le_abs_self _))))⟩

/-! ## Isolated flight -/

omit [FiniteDimensional ℝ R] [FiniteDimensional ℝ D] in
lemma Setup.reserve (H : Setup M K k Q c) {p : R × D} (hp : Launch M K k c p)
    {j : ℕ} {l : ℝ} (h : l ≤ 8 * (1 + |(j : ℝ) - ((0 : ℕ) : ℝ)|)) :
    reserve Q l ≤ (M.s p + j) / (2 * k) := by
  rw [Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)] at h
  unfold Many.reserve
  trop [H.nums, hp.far, h, Nat.cast_nonneg (α := ℝ) j]

lemma supports_iso (H : Setup M K k Q c) {p : R × D} (hp : Launch M K k c p) (n : ℕ) :
    Supports M.iso (isoDomain M K k) (Q ^ (16 : ℕ)) [0] n p
      (budget (M.s p) (Q ^ (4 : ℕ) / M.s p) 0) (fun j => M.line j p) := by
  refine ⟨Model.line_zero, fun _ _ _ _ => (Family.const H hp).tracks n, ?_⟩
  intro j _ l hl hn z hz
  have h := Family.const (U := ℝ) H hp
  obtain ⟨hd, ha⟩ := h.point (y := fun _ => z) (h.safe (j := j) hz.box)
  exact (H.patch hl hp.data hd ((H.reserve hp (hn 0 List.mem_cons_self)).trans ha)).1

section

variable [Coord R] [Coord D]

omit [FiniteDimensional ℝ R] [FiniteDimensional ℝ D] in
lemma run_s (N : StepNC M K k) {p : α → R × D} (hp : RunsR .nc C p) :
    RunsR .nc C (fun a => M.s (p a)) :=
  (N.active.runsR hp.fst (.of_forall fun _ => Set.mem_univ _)).norm

lemma run_iso (H : Setup M K k Q c) (N : StepNC M K k) (hQ : RunsR .nc C (fun _ => Q))
    {p : α → R × D} {n : α → ℕ} (hp : RunsR .nc C p) (hn : Runs .nc C n)
    (h : ∀ᶠ a in C.l, Launch M K k c (p a)) :
    RunsR .nc C (fun a => M.iso^[n a] (p a)) := by
  refine run (S := isoDomain M K k) N.iso (by trop [H.nums]) (.const [0]) hn
    (fun a => budget (M.s (p a)) (Q ^ (4 : ℕ) / M.s (p a)) 0)
    (fun a j => M.line j (p a)) (h.mono fun _ ha => supports_iso H ha _) ?_
  have hw := N.W.runsR hp.snd (.of_forall fun _ => Set.mem_univ _)
  have hs := run_s N hp
  have hsg : Guarded C (fun a => ‖M.s (p a)‖) :=
    guard_one (h.mono fun _ ha => by trop [H.nums, ha.far])
  have hρ : RunsR .nc C (fun a => Q ^ (4 : ℕ) / M.s (p a)) := by nc
  intro β C' q e j hj
  constructor
  · unfold Model.line
    nc
  · refine run_budget (hs.lift e) (hρ.lift e) (by nc) hj (hs.lift e) ?_
    filter_upwards [e.tendsto.eventually h] with a ha
    trop [H.nums, ha.far]

end

/-! ## Exterior marks -/

/-- Mark target, from velocity at the end of the simulated isolated flight.
Can lie beyond the horizon. We place an actual integer mark within one. -/
def Model.target (M : Model R D d ι) (Q : ℝ) (p : R × D) (n : ℕ) (i : ι) : ℝ :=
  ‖M.gap i p.1‖ / max (1 / Q) ‖M.gap i (M.W (M.iso^[n] p).2)‖

/-- Distance to this type of target is controlled by the length of the
affine gap, via reverse triangle. The speed floor is allowed as long as
even elapsed steps times this floor would not erase the initial gap. -/
private lemma mark_dist {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j : ℝ} {x v : E} (hj : 0 ≤ j) (hq : 0 < Q) (hx : j * (1 / Q) ≤ ‖x‖) :
    |j - ‖x‖ / max (1 / Q) ‖v‖| ≤ Q * ‖x + j • v‖ := by
  let w := max (1 / Q) ‖v‖
  have hw : 1 / Q ≤ w := le_max_left ..
  have h₁ : |j * ‖v‖ - ‖x‖| ≤ ‖x + j • v‖ := by est [hj]
  have h₂ : |j * w - ‖x‖| ≤ ‖x + j • v‖ := by unfold w; est [hj, hx, h₁]
  change |j - ‖x‖ / w| ≤ _
  have hw' : 0 < w := by trop [hw, hq]
  rw [show j - ‖x‖ / w = (j * w - ‖x‖) / w by vector [hw'], abs_div]
  trop [h₂, hw, hq]

omit [FiniteDimensional ℝ R] in
lemma exterior_reserve (H : Setup M K k Q c) {p : R × D} {n : ℕ} {B : ℝ}
    (hp : Flight M K k c n B p)
    {j : ℕ} (hj : j < n) {i : ι} {t : ℕ}
    (ht : |t - M.target Q p n i| ≤ 1)
    {l : ℝ} (hl : l ≤ 8 * (1 + |(j : ℝ) - t|)) :
    reserve Q l ≤ ‖M.gap i (M.straight j p)‖ / 2 := by
  have : CompleteSpace D := FiniteDimensional.complete ℝ D
  have hj₀ : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
  have hj₁ : (j : ℝ) ≤ n := Nat.cast_le.mpr hj.le
  let x := M.gap i p.1
  let v := M.gap i (M.W (M.iso^[n] p).2)
  let a := x + (j : ℝ) • v
  let g := M.gap i (M.straight j p)
  have ha : |j - M.target Q p n i| ≤ Q * ‖a‖ := by
    refine mark_dist hj₀ (by trop [H.nums]) ?_
    exact le_trans (by trop [H.nums, hj₀, hj₁]) (hp.initial i)
  have hm : |(j : ℝ) - t| ≤ Q * ‖a‖ + 1 := by est [ha, ht]
  have hdiff : ‖g - a‖ ≤ Q ^ (6 : ℕ) := by
    have hf := Family.const (U := ℝ) H hp.toLaunch
    have h := (mulA hj₀ (post (H.gap i) (post H.W (hf.limit n).1))).norm_le one_pos
    rw [show g - a = (j : ℝ) • M.gap i (M.W (M.limit p - (M.iso^[n] p).2)) by
      unfold g a x v Model.straight
      vector]
    exact h.trans (by trop [hf.nums, hj₀, hj₁])
  have hg : ‖a‖ ≤ ‖g‖ + Q ^ (6 : ℕ) := by est [hdiff]
  have hB : B ≤ ‖g‖ := hp.predicted j hj.le i
  change max _ _ ≤ ‖g‖ / 2
  trop [hl, hm, hg, hB, H.nums, hp.nums]

lemma supports_step (H : Setup M K k Q c) {p : R × D} {n : ℕ} {B : ℝ}
    (hp : Flight M K k c n B p) {ts : List ℕ}
    (ht : ∀ i, ∃ t ∈ ts, |t - M.target Q p n i| ≤ 1) :
    Supports M.step (domain M K k) (Q ^ (16 : ℕ)) (0 :: ts) n p
      (budget (M.s p) (Q ^ (4 : ℕ) * (n / B ^ (2 : ℕ))) (1 / n))
      (fun j => M.iso^[j] p) := by
  have : CompleteSpace D := FiniteDimensional.complete ℝ D
  refine ⟨rfl, fun _ _ _ _ => (Tube.const H hp).tracks, ?_⟩
  intro j hj l hl hn z hz
  have h := Tube.const (U := ℝ) H hp
  obtain ⟨hd, ha, hg⟩ := h.point (y := fun _ => z) hj.le hz.box
  refine (H.patch hl hp.data hd (le_trans ?_ ha)).2 (fun i => ?_)
  · exact H.reserve hp.toLaunch (hn 0 List.mem_cons_self)
  · obtain ⟨t, hmem, ht⟩ := ht i
    exact (exterior_reserve H hp hj ht (hn t (List.mem_cons_of_mem _ hmem))).trans (hg i)

lemma round_many {x : ι → α → ℝ} [Fintype ι] (hx : ∀ i, RunsR .nc C (x i))
    (hpos : ∀ i a, 0 ≤ x i a) :
    ∃ ts : α → List ℕ, Runs .nc C ts ∧
      ∀ᶠ a in C.l, ∀ i, ∃ t ∈ ts a, |t - x i a| ≤ 1 := by
  choose y hy hy' using fun i => (hx i).intNear
  have hr (l : List ι) : Runs .nc C (fun a => l.map fun i => (y i a).toNat) := by
    induction l with
    | nil => exact .const _
    | cons i l ih => exact Runs.cons (by nc [hy i]) ih
  refine ⟨_, hr Finset.univ.toList, eventually_all.mpr (fun i => ?_)⟩
  filter_upwards [hy' i] with a ha
  refine ⟨_, List.mem_map.mpr ⟨i, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩, ?_⟩
  rw [show ((y i a).toNat : ℝ) = max (y i a : ℝ) 0 by norm_cast; omega]
  est [ha, hpos i a]

/-! ## Full flight -/

/-- We need some clearance parameter to compute full budgets, but not the
actual minimal gap along straight prediction; the smallest allowed
parameter, depending only on the horizon, always works. -/
def clearance (n : ℕ) := Real.sqrt (Real.sqrt ((n : ℝ) ^ (3 : ℕ)))

omit [FiniteDimensional ℝ R] [FiniteDimensional ℝ D] in
lemma Flight.lower {p : R × D} {n : ℕ} {B : ℝ}
    (hp : Flight M K k c n B p) : Flight M K k c n (clearance n) p := by
  have hn : 0 < (n : ℝ) := hp.pos.trans_le hp.le
  have h₁ : 0 < clearance n := by unfold Many.clearance; positivity
  have h₂ : (clearance n) ^ (4 : ℕ) = (n : ℝ) ^ (3 : ℕ) := by
    unfold Many.clearance
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
  have h₃ : clearance n ≤ B := by trop [hp.nums, h₁, h₂]
  exact { hp with
    pos := h₁
    le := h₃.trans hp.le
    large := le_of_eq h₂.symm
    predicted := fun j hj i => h₃.trans (hp.predicted j hj i) }

variable [Coord R] [Coord D]

lemma run_marks [Fintype ι] (H : Setup M K k Q c) (N : StepNC M K k)
    (hQ : RunsR .nc C (fun _ => Q))
    {p : α → R × D} {n : α → ℕ} (hp : RunsR .nc C p) (hn : Runs .nc C n)
    (h : ∀ᶠ a in C.l, Launch M K k c (p a)) :
    ∃ ts : α → List ℕ, Runs .nc C ts ∧
      ∀ᶠ a in C.l, ∀ i, ∃ t ∈ ts a, |t - M.target Q (p a) (n a) i| ≤ 1 := by
  have hw := N.W.runsR (run_iso H N hQ hp hn h).snd (.of_forall fun _ => Set.mem_univ _)
  have hq : 0 < 1 / Q := by trop [H.nums]
  refine round_many (x := fun i a => M.target Q (p a) (n a) i) (fun i => ?_) (fun i a => ?_)
  · have hx := ((N.gap i).runsR hp.fst (.of_forall fun _ => Set.mem_univ _)).norm
    have hv := ((N.gap i).runsR hw (.of_forall fun _ => Set.mem_univ _)).norm
    have hh : RunsR .nc C (fun _ => 1 / Q) := by nc
    exact hx.div (hh.max hv) ((Guarded.const hq).mono (.of_forall fun _ =>
      (le_max_left ..).trans (le_abs_self _)))
  · exact div_nonneg (norm_nonneg _) (le_trans hq.le (le_max_left ..))

lemma run_step [Fintype ι] (H : Setup M K k Q c) (N : StepNC M K k)
    (hQ : RunsR .nc C (fun _ => Q))
    {p : α → R × D} {n : α → ℕ} {B : α → ℝ}
    (hp : RunsR .nc C p) (hn : Runs .nc C n) (hB : RunsR .nc C B)
    (h : ∀ᶠ a in C.l, Flight M K k c (n a) (B a) (p a)) :
    RunsR .nc C (fun a => M.step^[n a] (p a)) := by
  have hl := h.mono fun _ ha => ha.toLaunch
  obtain ⟨ts, hm, ht⟩ := run_marks H N hQ hp hn hl
  let ρ a := Q ^ (4 : ℕ) * (n a / B a ^ (2 : ℕ))
  let γ a := 1 / (n a : ℝ)
  refine run (S := domain M K k) (K := Q ^ (16 : ℕ)) N.step (by trop [H.nums])
    ((Runs.const 0).cons hm) hn (fun a => budget (M.s (p a)) (ρ a) (γ a))
    (fun a j => M.iso^[j] (p a)) ((h.and ht).mono fun _ ha => supports_step H ha.1 ha.2) ?_
  have hρ : RunsR .nc C ρ := by
    have hg : Guarded C (fun a => ‖B a ^ (2 : ℕ)‖) :=
      guard_one (h.mono fun _ ha => by trop [H.nums, ha.nums])
    unfold ρ; nc
  have hγ : RunsR .nc C γ := by
    have hg : Guarded C (fun a => ‖(n a : ℝ)‖) :=
      guard_one (h.mono fun _ ha => by trop [H.nums, ha.nums])
    unfold γ; nc
  have hs := run_s N hp
  intro β C' q e j hj
  constructor
  · exact run_iso H N (hQ.lift e) (hp.lift e) hj (e.tendsto.eventually hl)
  · refine run_budget (hs.lift e) (hρ.lift e) (hγ.lift e) hj (RunsR.real_natCast (hn.lift e)) ?_
    filter_upwards [e.tendsto.eventually h] with a ha
    unfold ρ γ
    trop [H.nums, ha.nums]

public theorem algorithm : Algorithm := by
  intro R D _ _ _ _ _ _ _ _ d ι _ M K k h N
  obtain ⟨q, hq⟩ := h.eventually_setup
  filter_upwards [hq] with c H
  intro α C p n hp hn h
  have hB : RunsR .nc C (fun a => clearance (n a)) := by unfold clearance; nc
  refine run_step H N (RunsR.real_natCast (.const q)) hp hn hB ?_
  filter_upwards [h] with a ha
  obtain ⟨_, ha⟩ := ha
  exact ha.lower

end OAI.MathematicalPhysics.NewtonianGravity.One.Many
