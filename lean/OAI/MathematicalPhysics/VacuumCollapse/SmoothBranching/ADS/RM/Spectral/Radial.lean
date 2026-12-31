module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsBealsAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoWeight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.BudgetScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolAlgebraDivision
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolSubstitution
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpectralRadial

/-!
# Laplacian multipliers and RadialAPI
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Spectral

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix

open Micro
open S3 (deg)
open Ultra Filter Topology
open scoped ContDiff Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-!
## Touch-word calculus for Laplacian multipliers

* In estimating a word of commutators of a product, we isolate
  the term with all commutators falling on the left factor.
* Schur: for the commutator estimates of a diagonal operator,
  it's enough to bound each input block, by finite band structure.
-/

section

open Touch

variable {I : Type}
local notation "X" => COp I I

abbrev Label := ℤ × ℤ

def label (q : CIdx × I) : Label := (q.1.1, deg q.1.2)

def near (n : ℕ) (q p : Label) : Prop :=
  |q.1 - p.1| ≤ (n : ℤ) ∧ |q.2 - p.2| ≤ (n : ℤ)

structure Band (n : ℕ) (T : X) : Prop where
  row : T.RowFin
  supp {q p} : T.get q p ≠ 0 → near n (label q) (label p)

theorem Band.mul {n m} {S T : X} (hs : Band n S) (ht : Band m T) :
    Band (n + m) (S ⊚ T) where
  row := hs.row.mul ht.row
  supp := by
    intro q p h
    have : ∃ k, S.get q k ≠ 0 ∧ T.get k p ≠ 0 := by
      by_contra! hc
      apply h
      rw [MatOp.mul_get, ← (hs.row.hasSum ..).tsum_eq]
      exact (tsum_congr fun k => mul_eq_zero.mpr (or_iff_not_imp_left.mpr (hc k))).trans tsum_zero
    obtain ⟨k, hk, hk'⟩ := this
    obtain ⟨ha, hb⟩ := hs.supp hk
    obtain ⟨hc, hd⟩ := ht.supp hk'
    unfold near
    simp only [abs_le] at *
    omega

theorem Band.sub {n} {S T : X} (hs : Band n S) (ht : Band n T) : Band n (S - T) where
  row := hs.row.sub ht.row
  supp := by
    intro q p
    contrapose!
    intro h
    rw [MatOp.sub_get, not_ne_iff.mp (mt hs.supp h), not_ne_iff.mp (mt ht.supp h), sub_self]

section

variable [Period] [BaseAPI]

theorem touchBand (u : Touch) : Band 1 (u.op : X) := by
  cases u with
  | frame i =>
    refine ⟨rowFin_frameOp i, fun {q p} h => ?_⟩
    have he := frameOp_support i h
    simp only [cBlock, Prod.mk.injEq] at he
    simp [near, label, he]
  | coord i =>
    refine ⟨(SPoly.coord i).rowFin, fun {q p} h => ?_⟩
    have he := scalarOp_coord i h
    simp only [near, label, abs_le]
    omega
  | clock f =>
    let k : ℤ := if f then 1 else -1
    change Band 1 (scalarOp (I := I) ((Period.rad : ℂ) • fun x => tchar k x.1))
    rw [map_smul]
    refine ⟨(rowFin_scalarOp_tchar k).smul _, fun {q p} h => ?_⟩
    rw [scalarOp_tchar, MatOp.smul_get, MatOp.reindex_get] at h
    have hp : ((q.1.1-k, q.1.2), q.2) = p := by
      by_contra hn
      rw [unit_of_ne hn, smul_zero] at h
      contradiction
    subst p
    cases f <;> simp [near, label, k]

theorem testBand (l : List Touch) (d) : Band l.length (test l (MatOp.diag d) : X) := by
  induction l with
  | nil =>
    rw [test_nil]
    refine ⟨.diag _, fun {q p} h => ?_⟩
    have : q = p := by
      by_contra hn
      rw [MatOp.diag_get, unit_of_ne hn, mul_zero] at h
      contradiction
    simp [this, near]
  | cons u l ih =>
    rw [test_cons]
    exact Band.sub (by rw [List.length_cons, add_comm]; exact (touchBand u).mul ih)
      (ih.mul (touchBand u))

end

section

variable [Period]

def word (l : List Touch) : X →ₗ[ℂ] X where
  toFun := test l
  map_add' S T := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [test_cons, test_cons, test_cons, ih]
      unfold ad
      rw [MatOp.mul_add, MatOp.add_mul]
      abel
  map_smul' c S := by
    rw [RingHom.id_apply]
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [test_cons, test_cons, ih]
      unfold ad
      rw [MatOp.mul_smul, MatOp.smul_mul, smul_sub]

theorem word_last (l : List Touch) (u : Touch) (S : X) :
    word (l ++ [u]) S = word l (u.ad S) := by
  simp only [word, LinearMap.coe_mk, AddHom.coe_mk, test, List.foldr_append]
  rfl

theorem word_nil (S : X) : word [] S = S := test_nil _

theorem word_one {l : List Touch} (h : l ≠ []) : word l (1 : X) = 0 := by
  induction l using List.reverseRecOn with
  | nil => contradiction
  | append_singleton =>
    rw [word_last, ad, MatOp.mul_one, MatOp.one_mul, sub_self, map_zero]

def error (l : List Touch) (S T : X) : X :=
  word l (S ⊚ T) - word l S ⊚ T

theorem error_last [BaseAPI] (l : List Touch) (u : Touch) {S : X} (hr : S.RowFin) (T : X) :
    error (l ++ [u]) S T =
    error l (u.ad S) T + (error l S (u.ad T) + word l S ⊚ u.ad T) := by
  have : u.ad (S ⊚ T) = u.ad S ⊚ T + S ⊚ u.ad T := by
    rw [ad, ad, ad, MatOp.mul_sub, MatOp.sub_mul, hr.mul_assoc, hr.mul_assoc,
      (touchBand u).row.mul_assoc]
    abel
  rw [error, error, error, word_last, word_last, this, map_add]
  abel

end

local notation:max "OK" b:arg A:arg m:arg => Shift b A m Lane.F Lane.F

theorem steps_last (l) (u : Touch) : steps (l ++ [u]) = steps l + u.gain := by simp [steps]

variable [HPeriod] {b : Budget} {A : Hy ℝ} {m : ℝ}

theorem error_good [BaseAPI] [RoughAPI] [Fintype I] {n : ℝ} {S T : Hy X}
    (hr : Ev S.RowFin)
    (ht : ∀ k, OK b 1 (n - steps k) (word k T))
    (l : List Touch)
    (hs : ∀ k : List Touch, k.length < l.length → OK b A (m - steps k) (word k S)) :
    OK b A (m + n - steps l) (error l S T) := by
  induction l using List.reverseRecOn generalizing S T m n with
  | nil =>
    simp only [error, word_nil, sub_self]
    exact .zero
  | append_singleton l u ih =>
    have hu : Ev (u.ad S).RowFin := by
      filter_upwards [hr] with _ hr
      exact ((touchBand u).row.mul hr).sub (hr.mul (touchBand u).row)
    have hx (k : List Touch) (hk : k.length < l.length) :
        OK b A (m - u.gain - steps k) (word k (u.ad S)) := by
      simp only [← word_last]
      exact (hs _ (by simpa using hk)).order (by rw [steps_last]; linarith)
    have hy (k : List Touch) : OK b 1 (n - u.gain - steps k) (word k (u.ad T)) := by
      simp only [← word_last]
      exact (ht _).order (by rw [steps_last]; linarith)
    have hy0 : OK b 1 (n - u.gain) (u.ad T) := by simpa [word_nil, steps] using hy []
    have x := ih hu ht hx
    have y := ih (m := m) hr hy (fun k hk => hs k (lt_trans hk (by simp)))
    have z := (hs l (by simp)).mul hy0
    simp only [mul_one] at z
    rw [steps_last]
    refine ((x.order ?_).add ((y.order ?_).add (z.order ?_))).congr ?_
    · linarith
    · linarith
    · linarith
    · exact hr.mono fun hr => (error_last _ _ hr _).symm

omit [HPeriod] in
theorem edge (n : ℕ) : OSchur b (edgeMass (near n)) 1 := by
  have aux (p : Hy Label) (s : Hy (Finset Label)) (h : Ev (∀ q ∈ s, near n q p)) :
      ↑s.card ≲[b] 1 := by
    let K := Finset.Icc (-(n : ℤ)) n
    refine .trans (.of_abs_le ?_) (.const ((K ×ˢ K).card : ℝ))
    filter_upwards [h] with _ h
    simp only [Nat.abs_cast, Nat.cast_le]
    refine Finset.card_le_card_of_injOn (fun q => q - p) ?_ (sub_left_injective.injOn)
    intro q hq
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp (h _ hq).1),
      Finset.mem_Icc.mpr (abs_le.mp (h _ hq).2)⟩
  refine rSchur_edgeMass (fun p s h => aux p s ?_) aux
  exact h.mono fun h q hq => by
    rw [near, abs_sub_comm, abs_sub_comm q.2]
    exact h _ hq

def block (k : Label) : X := MatOp.proj {q | label q = k}

theorem of_block {T : Hy X} {n} (h : Ev (Band n T))
    (hk : ∀ k : Hy Label, OK b A m (T ⊚ block k)) :
    OK b A m T := by
  constructor
  intro s
  refine RTestBd.bd ?_ (.of_forall fun {_} => MatOp.byRows ..)
  conv => rhs; ext; rw [← mul_one A]
  refine .of_edges (p := label) (q := label) (edge n) ?_ ?_
  · exact h.mono fun h j i => by rw [MatOp.mat_run]; exact h.supp
  intro l k _
  refine RBd.test (RBd.congr (RBd.tile ((hk k).bound s) label label l k) ?_)
  filter_upwards [h] with _ h
  apply LinearMap.ext
  intro x
  rw [h.row.run_mul, block, MatOp.run_proj]
  change partOp label l (T (partOp label k (partOp label k x))) = _
  rw [part_idem]
  rfl

end

/-!
## Laplacian multipliers

Spacetime multiplier given on each time mode × degree by a profile at
the joint eigenvalues of two elementary differential operators (time,
spatial Laplacian). Such a multiplier has the expected principal
symbol.

Subtract the profile value at prescribed frequencies and **divide**
by coordinate differences. This key trick works for both

* Smooth estimates: induct on touch-word length; having frozen the input
  mode × degree, at least one commutator must hit a difference.
* Principal symbol identification: induct on jet order via `substitution`.
-/

section

theorem powers (b : Budget) : b.StdPowers 0 := by
  intro d hd x hx
  obtain ⟨n, hn⟩ := std_zero_iff.mp hd
  have hp : x ^ n ≲[b] 1 := by simpa using hx.pow n
  exact (Budget.Bound.of_ev_eq (hn.mono fun h => congrArg (x ^ ·) h)).trans hp

theorem lapSize_pos (x y) : 0 < lapSize x y := by unfold lapSize; positivity

namespace Lap

abbrev Func := ℝ → ℝ → ℂ

variable {I : Type} {b : Budget} {A : Hy ℝ} {m : ℝ} {f : Hy Func}
local notation "X" => COp I I

def d : Bool → ℝ
  | false => 1
  | true => 2

def coord : Bool → ℝ → ℝ → ℝ
  | false, t, _ => t
  | true, _, z => z

def times (i : Bool) (f : Func) : Func := fun t z => coord i t z • f t z

def delta (t z : ℝ) (i : Bool) (f : Func) : Func :=
  times i f - coord i t z • f

theorem divide [SymbolDivision] (h : LapSymbol b A m f) (t z : Hy ℝ) :
    ∃ g h : Hy (Bool → Func),
      (∀ i, LapSymbol b (A / lapSize t z ^ d i) m (g i)) ∧
      (∀ i, LapSymbol b (A * lapSize t z ^ (m - d i)) 0 (h i)) ∧
      Ev (f = (fun _ _ => f t z) + ∑ i, (delta t z i (g i) + delta t z i (h i))) := by
  obtain ⟨gt, gz, ht, hz, ag, bg, ah, bh, e⟩ := h.divide t z
  refine ⟨fun i => cond i gz gt, fun i => cond i hz ht, ?_, ?_, ?_⟩
  · rintro (_|_)
    · simpa only [d, cond, Real.rpow_one] using ag
    · simpa only [d, cond, Real.rpow_two] using bg
  · rintro (_|_)
    · exact ah
    · exact bh
  · filter_upwards [e] with _ e
    funext x y
    simp [delta, times, coord]
    rw [← sub_eq_iff_eq_add', e]
    simp only [Complex.real_smul, Complex.ofReal_sub]
    ring

theorem val (h : LapSymbol b A m f) (t z : Hy ℝ) : ‖f t z‖ ≲[b] A * lapSize t z ^ m := by
  simpa using (h t z).val

section
variable [Period]

def time (k : Label) := tau k.1
def square (k : Label) : ℝ := ((k.2 : ℝ) + 1)^2
def scale (k : Label) : ℝ := lapSize (time k) (square k)

def op : Func →ₗ[ℝ] X where
  toFun := lapOp
  map_add' _ _ := MatOp.diag.map_add ..
  map_smul' c _ := MatOp.diag.map_smul_of_tower c _

def elementary (i : Bool) : X := op fun t z => coord i t z

theorem op_const (c : ℂ) : op (I := I) (fun _ _ => c) = c • 1 := by
  ext
  rw [MatOp.smul_get, MatOp.one_get]
  exact MatOp.diag_get ..

theorem op_times (i) (f) : op (I := I) (times i f) = op f ⊚ elementary i := by
  change MatOp.diag _ = MatOp.diag _ ⊚ MatOp.diag _
  rw [MatOp.diag_mul_diag]
  congr 1
  funext
  rw [times, Complex.real_smul, Pi.mul_apply, mul_comm]

theorem elementary_block (i k) :
    elementary (I := I) i ⊚ block k = coord i (time k) (square k) • block k := by
  ext q p
  change (MatOp.diag _ ⊚ _).get _ _ = _
  rw [MatOp.diag_mul_get, MatOp.smul_get, block, MatOp.proj_eq, MatOp.diag_get]
  by_cases h : label q = k
  · subst k
    simp [label, slam, time, square]
  · simp [h]

theorem hit (f i k l) :
    error l (op (I := I) f) (elementary i) ⊚ block k =
      word l (op (delta (time k) (square k) i f)) ⊚ block k := by
  have hr : (block (I := I) k).ColFin := by rw [block, MatOp.proj_eq]; exact .diag _
  rw [error, delta, map_sub, map_smul, map_sub, LinearMap.map_smul_of_tower, op_times,
    MatOp.sub_mul, MatOp.sub_mul, MatOp.smul_mul, hr.mul_assoc, elementary_block, MatOp.mul_smul]

theorem elementary_time :
    (Complex.I • frameOp 0 : X) = elementary false := by
  rw [frameOp_zero, ← map_smul]
  change MatOp.diag _ = MatOp.diag _
  congr 1
  funext
  rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  rfl

theorem elementary_square [BaseAPI] :
    (1 - ∑ i : Fin 3, frameOp i.succ ⊚ frameOp i.succ : X) = elementary true := by
  have h := frameOp_lap (I := I)
  rw [Fin.sum_univ_succ, add_comm, ← sub_sub, sub_eq_iff_eq_add] at h
  rw [h, MatOp.weight_eq, frameOp_zero, MatOp.diag_mul_diag, ← map_add]
  change MatOp.diag _ = MatOp.diag _
  congr 1
  funext p
  simp [coord]
  rw [full_apply, Real.rpow_two, lam_sq]
  push_cast
  linear_combination (tau p.1.1 : ℂ)^2 * Complex.I_mul_I

end

def t (p : V 4) := -p 0
def z (p : V 4) := space p ⬝ᵥ space p
def valence (i : Bool) (p : V 4) := coord i (t p) (z p)

section

variable [HPeriod] [Fintype I] [DecidableEq I]
variable [BaseAPI] [RoughAPI] [SymbolAPI]

theorem principal_coord (i) :
    Principal b 1 (d i) (elementary (I := I) i) (fun _ p => valence i p • 1) := by
  cases i
  · have h := (principal_frameOp (I := I) b 0).smul Complex.I
    simp only [Complex.norm_I, mul_one, elementary_time] at h
    refine h.congr (.of_forall rfl) (.of_forall fun q p _ => ?_)
    rw [Pi.smul_apply, Pi.smul_apply, smul_smul, ← mul_assoc, Complex.I_mul_I]
    simp [valence, coord, t]
  · let a (i : Fin 3) : FSym I I := fun _ p => ((p i.succ : ℂ) * p i.succ) • 1
    have hi (i : Fin 3) :
        Principal b 1 2 (frameOp i.succ ⊚ frameOp i.succ) (-a i) := by
      have h := principal_frameOp (I := I) b i.succ
      have g := h.mul h
      rw [show (1 : ℝ) + 1 = 2 by norm_num] at g
      simp only [one_mul] at g
      refine g.congr (.of_forall rfl) (.of_forall fun q p _ => ?_)
      simp only [a, smul_mul_assoc, one_mul, smul_smul, Pi.neg_apply]
      rw [mul_mul_mul_comm, Complex.I_mul_I, neg_one_mul, neg_smul]
    have hs := Principal.sum (s := Finset.univ) (T := fun i : Fin 3 => frameOp i.succ ⊚ frameOp i.succ)
      (a := fun i => -a i) (fun i _ => hi i)
    have h : Principal b 1 2 (fun [UIdx] => (1 : X)) 0 :=
      Smooth.principal_zero ((Principal.one (I := I)).smooth.order (by norm_num))
    refine (h.sub hs).congr (.of_forall elementary_square) (.of_forall fun q p _ => ?_)
    simp [a, Finset.sum_apply, valence, coord, z, dotProduct, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.ofReal_mul, Complex.coe_smul]
    rfl

end

open Touch

local notation:max "OK" b:arg A:arg m:arg => Shift b A m Lane.F Lane.F

section
variable [HPeriod]

theorem scale_lam (q : Hy (CIdx × I)) (m : ℝ) :
    lam q.1 ^ m ≐[b] scale (label q) ^ m := by
  refine Budget.SameOrder.rpow ?_ (powers _) (.const m)
    (.of_forall (lam_pos _)) (.of_forall (lapSize_pos ..))
  have h : Ev (lam q.1 ≤ scale (label q) ∧ scale (label q) ≤ 2 * lam q.1) := by
    refine .of_forall ?_
    intro
    have hs : scale (label q) ^ 2 = 1 + lam q.1 ^ 2 := by
      rw [lam_sq, scale, lapSize, Real.sq_sqrt (by positivity)]
      simp [time, square, label, slam, add_assoc]
    constructor
    · exact le_of_sq_le_sq (by rw [hs]; simp) (lapSize_pos ..).le
    · apply le_of_sq_le_sq _ (by have := lam_pos q.1; positivity)
      rw [hs]
      nlinarith [one_le_lam q.1]
  refine ⟨.of_le (.of_forall (lam_pos _).le) (h.mono fun h => h.1),
    b.of_bound ⟨2, by norm_num, h.mono fun h => ?_⟩⟩
  rw [abs_of_pos (lam_pos _), abs_of_pos (show 0 < scale (label q) from lapSize_pos ..)]
  exact h.2

theorem block_shift (k : Hy Label) (r : ℝ) :
    OK b (scale k ^ r) (-r) (block (I := I) k) := by
  constructor
  intro s
  simp only [block, MatOp.proj_eq]
  refine RMB.diag (fun q => ?_)
  by_cases h : Ev (label q = k)
  · have g : lam q.1 ^ r ≲[b] scale k ^ r :=
      (scale_lam q r).1.trans (.of_ev_eq (h.mono fun h => by rw [h]))
    refine .trans (.of_ev_eq ?_) (.mul g .rfl)
    · filter_upwards [h] with _ h
      simp [h, Lane.wt, full_apply]
      rw [← Real.rpow_add (lam_pos _), add_left_comm r, add_neg_cancel, add_zero]
  · exact .trans (.of_ev_eq ((ev_not.mpr h).mono fun h => by simp [h])) .zero

section

variable [RoughAPI] [Fintype I]

theorem const_block (hf : LapSymbol b A m f) (l) (k : Hy Label) :
    OK b A (m - steps l)
      (word l (op (I := I) fun _ _ => f (time k) (square k)) ⊚ block k) := by
  simp only [op_const, map_smul, MatOp.smul_mul]
  by_cases h : l = []
  · subst l
    simp only [word_nil, MatOp.one_mul]
    refine ((block_shift k (-m)).smul _).adjust ?_ (by simp [steps])
    refine .trans (.mul (val hf _ _) .rfl) (.of_ev_eq (.of_forall ?_))
    intro
    rw [scale, mul_assoc, ← Real.rpow_add (lapSize_pos ..), add_neg_cancel,
      Real.rpow_zero, mul_one]
  · exact Shift.zero.congr (.of_forall fun {_} => by rw [word_one h, MatOp.zero_mul, smul_zero])

variable [BaseAPI] [BealsAPI] [SymbolAPI] [SymbolDivision]

theorem touch_op (hf : LapSymbol b A m f) (l : List Touch) :
    OK b A (m - steps l) (word l (op (I := I) f)) := by
  classical
  induction l using (measure List.length).wf.induction generalizing A m f with
  | h l ih =>
    refine of_block (.of_forall (testBand l _)) (fun k => ?_)
    have hit_one (i) {B : Hy ℝ} {n : ℝ} {a : Hy Func} (ha : LapSymbol b B n a)
        (hb : B * scale k ^ (n + d i - m) ≲[b] A) :
        OK b A (m - steps l)
          (word l (op (I := I) (delta (time k) (square k) i a)) ⊚ block k) := by
      have coord := (principal_coord (I := I) (b := b) i).smooth.touches
      have g := error_good (S := op a) (.of_forall (.diag _)) coord l (fun l' hl => ih l' hl ha)
      simp only [← hit]
      exact (g.mul (block_shift k (n + d i - m))).adjust hb (by linarith)
    obtain ⟨g, h, hg, hh, e⟩ := divide hf (time k) (square k)
    let a : Hy (Bool → X) := fun i =>
      word l (op (delta (time k) (square k) i (g i) + delta (time k) (square k) i (h i))) ⊚ block k
    have ha (i) : OK b A (m - steps l) (a i) := by
      simp only [a, map_add, MatOp.add_mul]
      refine (hit_one i (hg i) (.of_ev_eq (.of_forall ?_))).add
        (hit_one i (hh i) (.of_ev_eq (.of_forall ?_)))
      · intro
        rw [scale, add_sub_cancel_left, div_mul_cancel₀]
        exact (Real.rpow_pos_of_pos (lapSize_pos ..) _).ne'
      · intro
        rw [scale, zero_add, mul_assoc, ← Real.rpow_add (lapSize_pos ..), sub_add_sub_cancel,
          sub_self, Real.rpow_zero, mul_one]
    refine ((const_block hf l k).add (.sum («X» := a) (s := Finset.univ) (fun i _ => ha i))).congr ?_
    filter_upwards [e] with _ e
    conv => rhs; rw [e, map_add, map_add, MatOp.add_mul, map_sum, map_sum, MatOp.sum_mul]

theorem smooth (hf : LapSymbol b A m f) :
    Smooth b A m (op (I := I) f) := .of_touches (touch_op hf)

end
end

theorem dot_split (p) : p ⬝ᵥ p = t p ^ 2 + z p := by
  rw [dotProduct, Fin.sum_univ_succ, t, neg_sq, sq]
  rfl

theorem at_phase (p) : lapSize (t p) (z p) = brk p := by
  rw [lapSize, abs_of_nonneg (show 0 ≤ z p from
    by unfold z dotProduct; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _), brk, add_assoc, ← dot_split]
  simp [dotProduct, sq]

theorem valence_symbol (i) (x p : Hy (V 4)) :
    SymbolAt b 1 (d i) (fun y => valence i y.2) x p := by
  let g : Hy (PS 4 → V 4) := fun h => p + brk p • h.2
  have hg : AllJetAt b (brk p) g 0 := by
    refine .add (.const (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_brk _)))) ?_
    exact ((AllJetAt.id (.const _)).snd.const_smul .rfl).mono (by simp; exact .rfl)
  unfold SymbolAt
  cases i
  · simp only [d, one_mul, Real.rpow_one]
    exact (hg.apply 0).neg
  · simp only [d, one_mul, Real.rpow_two, sq]
    exact AllJetAt.sum (s := Finset.univ) (f := fun i : Fin 3 => fun h => g h i.succ * g h i.succ)
      (fun i _ => (hg.apply i.succ).mul (hg.apply i.succ))

def expected [DecidableEq I] (f : Func) : FSym I I := fun _ p => f (t p) (z p) • 1

variable [HPeriod] [Fintype I] [DecidableEq I]

theorem expectedSymbol (hf : LapSymbol b A m f) : Symbol b A m (expected (I := I) f) where
  per := .of_forall fun _ _ => by intro; rfl
  jet _ x p _ _ := by
    let P : Hy (PS 4 → V 4) := fun h => p + brk p • h.2
    have P0 : Ev (P 0 = p) := .of_forall (by intro; simp [P])
    let g : Hy (Bool → PS 4 → ℝ) := fun i h =>
      (brk p ^ d i)⁻¹ * (valence i (P h) - valence i (P 0))
    have hg (i) : AllJetAt b 1 (g i) 0 := by
      have e := valence_symbol (b := b) i x p
      simp only [SymbolAt, one_mul] at e
      apply ((e.sub (.const e.val)).const_smul .rfl).mono
      refine .of_ev_eq (.of_forall ?_)
      exact inv_mul_cancel₀ (Real.rpow_pos_of_pos (brk_pos _) _).ne'
    have e := hf (t p) (z p)
    simp only [at_phase] at e
    have h := ((hg false).prodMk (hg true)).comp_left
      (e.congr_point (.of_forall (by intro; simp [g]; rfl)))
    have h' : AllJetAt b (A * brk p ^ m) (fun y => f (t (P y)) (z (P y))) 0 := by
      refine h.congr ?_
      filter_upwards [P0] with _ P0
      refine Eventually.of_forall fun y => ?_
      simp only [g, d, valence, coord, P0, Real.rpow_one, Real.rpow_two]
      rw [mul_inv_cancel_left₀ (brk_pos _).ne',
        mul_inv_cancel_left₀ (pow_ne_zero _ (brk_pos _).ne'), add_sub_cancel, add_sub_cancel]
    unfold SymbolAt
    exact h'.map ((ContinuousLinearMap.toSpanSingleton ℂ
      (1 : Matrix I I ℂ)).restrictScalars ℝ)

variable [BaseAPI] [RoughAPI] [SymbolAPI] [BealsAPI] [SymbolDivision]

theorem principal (hf : LapSymbol b A m f) :
    Principal b A m (lapOp (I := I) f)
      (fun _ p => f (-p 0) (space p ⬝ᵥ space p) • 1) := by
  change Principal b A m (op f) (expected (I := I) f)
  have h := (smooth (I := I) hf).principal_extract
  apply h.replace
  constructor
  · filter_upwards [h.symbol.per] with _ hp
    intro p h q
    simp only [Pi.sub_apply, expected, hp p h q]
  intro s x p hx hp
  let D : Hy (Func →ₗ[ℝ] PS 4 → Matrix I I ℂ) := {
    toFun := fun g y => extractSym (op g) (s.pt y.1) y.2 - expected g (s.pt y.1) y.2
    map_add' := fun g h => by
      funext y
      simp only [map_add, expected, Pi.add_apply, add_smul]
      abel
    map_smul' := fun c g => by
      funext y
      simp only [map_smul, expected, LinearMap.map_smul_of_tower,
        Pi.smul_apply, smul_assoc, RingHom.id_apply, smul_sub]
  }
  refine substitution x p D (LapSymbol b) d times (fun i y => valence i y.2)
    (L := lapSize (t p) (z p)) (.of_forall (lapSize_pos ..))
    (fun r => by simp only [at_phase]; exact ⟨.rfl, .rfl⟩) (fun i => valence_symbol ..)
    ?_ ?_ ?_ _ _ _ hf
  · intro A n g hg
    have h := (smooth (I := I) hg).principal_extract.symbol.jet s x p hx hp
    have h' := (expectedSymbol (I := I) hg).jet s x p hx hp
    unfold SymbolAt at *
    exact h.sub h'
  · intro A n g hg i
    have h := (smooth (I := I) hg).principal_extract.mul (principal_coord i)
    simp only [mul_one, ← op_times, mul_smul_comm] at h
    have h' := (h.smooth.principal_extract.unique h).jet s x p hx hp
    unfold SymbolAt at h' ⊢
    refine h'.congr (.of_forall (Eventually.of_forall fun y => ?_))
    simp only [D, LinearMap.coe_mk, AddHom.coe_mk, expected, times, Pi.sub_apply,
      valence, smul_assoc, smul_sub, sub_sub_sub_cancel_right]
  · intro A n g hg
    obtain ⟨j, k, hj, hk, e⟩ := divide hg (t p) (z p)
    refine ⟨fun _ _ => g (t p) (z p), j, k, ?_, hj, hk, e⟩
    have h := (Principal.one (I := I) (b := b)).smul (g (t p) (z p))
    simp only [mul_one, ← op_const] at h
    have h' := (h.smooth.principal_extract.unique h).jet s x p hx hp
    unfold SymbolAt at h' ⊢
    have hv := val hg (t p) (z p)
    simp only [at_phase] at hv
    refine h'.mono (.trans (.mul hv .rfl) (.of_ev_eq (.of_forall ?_)))
    intro
    rw [mul_assoc, ← Real.rpow_add (brk_pos _), ← add_sub_assoc, add_zero]

end Lap

end

/-!
## A spectral multiplier template

Compose the joint Laplacian calculus with profiles away from an axis
in either of two senses: smooth dependence on spatial length away from
temporal axis, or on full length away from zero. Normalize at the
working scale; a cutoff gives the extension to negative second argument.
-/

section

def Cone (b : Budget) (A : Hy ℝ) (m : ℝ) (g : Hy Lap.Func) : Prop :=
  ∀ (L : Hy ℝ), Ev (1 ≤ L) → ∀ (p : ℝ × ℝ), 0 < p.2 →
    ∀ q : Hy (ℝ × ℝ), Near (𝓝 p) q →
      AllJetAt b (A * L ^ m) (fun x => g (L*x.1) (L*x.2)) q

theorem compact_near {E : Type} [TopologicalSpace E] {K : Set E}
    (hk : IsCompact K) {x : Hy E} (hx : Ev (x ∈ K)) :
    ∃ p ∈ K, Near (𝓝 p) x :=
  hk.ultrafilter_le_nhds (ultra.map @x) (le_principal_iff.mpr hx)

theorem nearby {E : Type} [TopologicalSpace E] {p : E} {x : Hy E} (hx : Near (𝓝 p) x)
    {P : E → Prop} (h : ∀ᶠ y in 𝓝 p, P y) : Ev (∀ᶠ y in 𝓝 x, P y) :=
  hx.ev h.eventually_nhds

theorem near_id {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : Budget} {p : E} {x : Hy E} (hx : Near (𝓝 p) x) :
    AllJetAt b 1 (fun y => y) x :=
  .of_near contDiffAt_id hx

namespace Cone

abbrev Triple := ℝ × ℝ × ℝ

def normPoint (t z : ℝ) : Triple := ((lapSize t z)⁻¹, t/lapSize t z, z/lapSize t z ^ 2)

def belt : Set Triple := {x | x.1^2 + x.2.1^2 + |x.2.2| = 1}

theorem mem (t z) : normPoint t z ∈ belt := by
  have h := lapSize_pos t z
  simp only [normPoint, belt, Set.mem_ofPred_eq, div_pow, inv_pow, abs_div, abs_pow,
    abs_of_pos h]
  rw [← one_div, ← add_div, ← add_div, div_eq_one_iff_eq (by positivity), lapSize,
    Real.sq_sqrt (by positivity)]

theorem compact : IsCompact belt := by
  refine (isCompact_closedBall (0 : Triple) 1).of_isClosed_subset
    (isClosed_eq (by fun_prop) continuous_const) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def]
  change x.1^2 + x.2.1^2 + |x.2.2| = 1 at hx
  simp only [Real.norm_eq_abs, max_le_iff]
  refine ⟨(sq_le_one_iff_abs_le_one _).mp ?_, (sq_le_one_iff_abs_le_one _).mp ?_, ?_⟩ <;>
    linarith [sq_nonneg x.1, sq_nonneg x.2.1, abs_nonneg x.2.2]

def arg (e : ℝ) (x : Triple) := e * x.2.1^2 + x.2.2

def foot (x : Triple) := x.1^2 + x.2.1^2

def mask (e C : ℝ) (x : Triple) :=
  if 0 < arg e x then Real.smoothTransition (C + 1 - foot x / arg e x) else 0

def blow (e C L : ℝ) (g : Lap.Func) (x : Triple) :=
  mask e C x • g (L*x.2.1) (L*Real.sqrt (arg e x))

theorem off {p} (hp : p ∈ belt) (e : ℝ) {C : ℝ} (hC : 0 ≤ C) (ha : arg e p ≤ 0) :
    ∀ᶠ x in 𝓝 p, mask e C x = 0 := by
  have h : (C+1)*arg e p < foot p := by
    rcases ha.lt_or_eq with ha|ha
    · exact (mul_neg_of_pos_of_neg (by positivity) ha).trans_le (by unfold foot; positivity)
    rw [ha, mul_zero, foot]
    by_cases hp' : p.2.1 = 0
    · simp [arg, hp'] at ha
      simp [belt, hp', ha] at hp
      rcases hp with h|h <;> norm_num [h, hp']
    · positivity
  have he : ∀ᶠ x in 𝓝 p, (C+1)*arg e x < foot x :=
    (isOpen_lt (by unfold arg; fun_prop) (by unfold foot; fun_prop)).mem_nhds h
  filter_upwards [he] with x hx
  rw [mask]
  split
  · exact Real.smoothTransition.zero_of_nonpos
      (sub_nonpos.mpr ((le_div_iff₀ (by assumption)).mpr hx.le))
  · rfl

variable {b : Budget} {A : Hy ℝ} {m : ℝ} {g : Hy Lap.Func}

theorem blowJet (hg : Cone b A m g) (e : ℝ) {C : ℝ} (hC : 0 ≤ C)
    {L : Hy ℝ} (hL : Ev (1 ≤ L)) {p : Triple} (hp : p ∈ belt)
    {x : Hy Triple} (hx : Near (𝓝 p) x) : AllJetAt b (A * L^m) (blow e C L g) x := by
  rcases le_or_gt (arg e p) 0 with ha|ha
  · refine AllJetAt.zero.congr ?_
    filter_upwards [nearby hx (off hp e hC ha)] with _ h
    filter_upwards [h] with y hy
    exact by rw [blow, hy, zero_smul]
  let f := fun y => (y.2.1, Real.sqrt (arg e y))
  have a : ContDiffAt ℝ ∞ (arg e) p := by unfold arg; fun_prop
  have cf : ContDiffAt ℝ ∞ f p := contDiffAt_snd.fst.prodMk (a.sqrt ha.ne')
  have cm : ContDiffAt ℝ ∞ (mask e C) p := by
    have h : ContDiffAt ℝ ∞ foot p := by unfold foot; fun_prop
    refine (Real.smoothTransition.contDiff.contDiffAt.comp p
      ((contDiffAt_const (c := C+1)).sub (h.div a ha.ne'))).congr_of_eventuallyEq ?_
    filter_upwards [a.continuousAt.eventually (lt_mem_nhds ha)] with y hy using ite_eq_left hy
  have u := hg _ hL (f p) (Real.sqrt_pos.mpr ha) _ (hx.map cf.continuousAt)
  exact ((AllJetAt.of_near cm hx).smul ((AllJetAt.of_near cf hx).comp_left u)).mono
    (.of_ev_eq (.of_forall (one_mul _)))

def extend (e C : ℝ) (g : Lap.Func) (t z : ℝ) :=
  mask e C (1, t, z) • g t (Real.sqrt (e*t^2 + z))

theorem rescale (e C : ℝ) {L : ℝ} (hL : 0 < L) (g : Lap.Func) (t z : ℝ) :
    extend e C g (L*t) (L^2*z) = blow e C L g (L⁻¹, t, z) := by
  have ha : e*(L*t)^2 + L^2*z = L^2 * arg e (L⁻¹, t, z) := by dsimp [arg]; ring
  have hf : foot (1, L*t, L^2*z) = L^2 * foot (L⁻¹, t, z) := by
    dsimp [foot]
    field_simp
  rw [extend, blow, mask, mask, ha, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hL.le,
    show arg e (1, L*t, L^2*z) = _ from ha,
    hf, mul_div_mul_left _ _ (sq_pos_of_pos hL).ne']
  simp only [mul_pos_iff_of_pos_left (sq_pos_of_pos hL)]

theorem symbol (hg : Cone b A m g) (e) {C} (hC : 0 ≤ C) :
    LapSymbol b A m (extend e C g) := by
  intro t z
  obtain ⟨p, hp, hx⟩ := compact_near compact (x := normPoint t z) (.of_forall (mem ..))
  have hL : Ev (1 ≤ lapSize t z) := by
    refine .of_forall ?_
    intro
    rw [lapSize, Real.one_le_sqrt]
    linarith [sq_nonneg t, abs_nonneg z]
  have u := hg.blowJet e hC hL hp hx
  have v : AllJetAt b 1 (fun x : ℝ × ℝ => normPoint t z + (0, x)) 0 :=
    .add (.const (near_id hx).val) (.prodMk .zero (.id (.const _)))
  refine (v.comp_left (u.congr_point (.of_forall (add_zero _).symm))).congr ?_
  refine .of_forall (Eventually.of_forall fun y => ?_)
  change _ = blow _ _ _ g ((lapSize t z)⁻¹+0, t/_+y.1, z/_+y.2)
  rw [add_zero, ← rescale e C (lapSize_pos ..), mul_add, mul_add,
    mul_div_cancel₀ _ (lapSize_pos ..).ne', mul_div_cancel₀ _ (sq_pos_of_pos (lapSize_pos ..)).ne']

def eval (e : ℝ) (g : Lap.Func) (t z : ℝ) := g t (Real.sqrt (e*t^2+z))

def Valid (e C : ℝ) (g : Lap.Func) : Prop :=
  ∀ t z : ℝ, 0 ≤ z → 1 ≤ t^2 + z → eval e g t z ≠ 0 → 1 + t^2 ≤ C * (e*t^2+z)

theorem exact_high {e C} (hC : 0 < C) {g} (hv : Valid e C g) (t z : ℝ)
    (hz : 0 ≤ z) (hs : 1 ≤ t^2 + z) :
    extend e C g t z = eval e g t z := by
  change _ • eval e g t z = _
  by_cases h : eval e g t z = 0
  · rw [h, smul_zero]
  have ht := hv _ _ hz hs h
  have hp : 0 < arg e (1, t, z) :=
    pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) ht) hC.le
  rw [mask, ite_eq_left hp, Real.smoothTransition.one_of_one_le, one_smul]
  have u : foot (1, t, z) / arg e (1, t, z) ≤ C := (div_le_iff₀ hp).mpr (by simpa [foot, arg])
  linarith

theorem principal [BaseAPI] [RoughAPI] [BealsAPI] [SymbolAPI] [SymbolDivision]
    [HPeriod] {I : Type} [Fintype I] [DecidableEq I]
    (hg : Cone b A m g) (e) {C} (hC : 0 < C) (hv : Ev (Valid e C g)) :
    Principal b A m (lapOp (I := I) (eval e g)) (Lap.expected (eval e g)) := by
  apply (Lap.principal (hg.symbol e hC.le)).congr
  · filter_upwards [hv] with _ hv
    unfold lapOp
    congr 1
    funext p
    exact exact_high hC hv _ _ (sq_nonneg _) (by
      rw [← lam_sq]
      exact one_le_pow₀ (one_le_lam p.1))
  · filter_upwards [hv] with _ hv
    intro q p hp
    have hz : 0 ≤ Lap.z p := by
      unfold Lap.z dotProduct
      exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hs : 1 ≤ Lap.t p ^ 2 + Lap.z p := by
      rw [← Lap.dot_split]
      obtain ⟨i, hi⟩ : ∃ i, 1 < |p i| := by
        by_contra! hn
        exact (hp.not_ge ((pi_norm_le_iff_of_nonneg zero_le_one).mpr hn))
      calc
        _ ≤ |p i| ^ 2 := one_le_pow₀ hi.le
        _ ≤ _ := by
          rw [sq_abs, sq]
          exact Finset.single_le_sum (f := fun j => p j * p j) (fun _ _ => mul_self_nonneg _)
            (Finset.mem_univ i)
    exact congrArg (· • _) (exact_high hC hv _ _ hz hs)

end Cone

end

/-!
## Full radial profiles and `RadialAPI`

Use the Cone template with radius = full frequency length. A profile
may depend on frequency divided by a scale; after normalization, the
assumed high-frequency plateau lets us clip that variable without
affecting the germ, so we need only compose at finite arguments.
-/

section

namespace Radial

abbrev Profile := ℝ × ℝ × ℝ → ℂ

variable {f : Profile} {n a b : ℝ}

def Tail (f : Profile) : Prop :=
  ∃ R : ℝ, ∀ x y : ℝ, R < x → R < y → ∀ z, f (x, z) = f (y, z)

theorem clip (hc : Tail f) (ha : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ s r : ℝ, a < r → ∀ z, f (s*r, z) = f (min B s*r, z) := by
  obtain ⟨R, h⟩ := hc
  obtain ⟨B, hB⟩ := exists_gt (max (R/a) 0)
  rw [max_lt_iff, div_lt_iff₀ ha] at hB
  refine ⟨B, hB.2, fun s r hr => ?_⟩
  rcases le_total s B with hs|hs
  · rw [min_eq_right hs]
    simp
  · rw [min_eq_left hs]
    have hl := hB.1.trans ((mul_lt_mul_iff_right₀ hB.2).mpr hr)
    exact h _ _ (hl.trans_le (mul_le_mul_of_nonneg_right hs (ha.trans hr).le)) hl

def Cost (n : ℝ) (f : Profile) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ s : ℝ, 0 < s → s^n < c → ∀ z, f (s, z) = 0

theorem cost
    (hl : 0 < n → ∃ r : ℝ, 0 < r ∧ ∀ x : ℝ, 0 < x → x < r → ∀ z, f (x, z) = 0)
    (hh : n < 0 → ∃ R : ℝ, ∀ x : ℝ, R < x → ∀ z, f (x, z) = 0) :
    Cost n f := by
  rcases lt_trichotomy n 0 with h|rfl|h
  · obtain ⟨R, hR⟩ := hh h
    obtain ⟨r, hr⟩ := exists_gt (max R 0)
    rw [max_lt_iff] at hr
    refine ⟨r^n, Real.rpow_pos_of_pos hr.2 _, fun s hs hlt => hR _ (hr.1.trans ?_)⟩
    by_contra! hn
    exact hlt.not_ge (Real.rpow_le_rpow_of_nonpos hs hn h.le)
  · exact ⟨1, one_pos, by simp⟩
  · obtain ⟨r, hr, hR⟩ := hl h
    exact ⟨r^n, Real.rpow_pos_of_pos hr _, fun s hs hlt =>
      hR _ hs (lt_of_not_ge (fun hn => hlt.not_ge (Real.rpow_le_rpow hr.le hn h.le)))⟩

/-- The scaled profile without its constant length factor. -/
def scaled (m : ℝ) (f : Profile) (y : ℝ × ℝ × (ℝ × ℝ)) :=
  let x := y.2.2
  x.2 ^ m • f (y.1*x.2, x.1/x.2, y.2.1/x.2)

theorem scaled_jet (m : ℝ) (hf : ContDiff ℝ ∞ f) (hc : Tail f) (hn : Cost n f)
    {p : ℝ × ℝ} (hp : 0 < p.2) {x : Hy (ℝ × ℝ)} (hx : Near (𝓝 p) x)
    {s t : Hy ℝ} (hs : Ev (0 < s)) (ht : Ev (t ∈ Set.Icc 0 1)) :
    AllJetAt .base (s^n) (fun y => scaled m f (s, t, y)) x := by
  obtain ⟨c, hc₀, hc'⟩ := hn
  let C := c / (p.2^n + 1)
  have hC : 0 < C := by unfold C; positivity
  by_cases h : Ev (s^n < C)
  · have hnear : ∀ᶠ y in 𝓝 p, 0 < y.2 ∧ y.2^n < p.2^n + 1 :=
      (continuous_snd.continuousAt.eventually (lt_mem_nhds hp)).and
      ((continuous_snd.continuousAt.rpow_const (Or.inl hp.ne')).eventually
        (gt_mem_nhds (lt_add_one _)))
    refine AllJetAt.zero.congr ?_
    filter_upwards [h, hs, nearby hx hnear] with _ h hs hnear
    filter_upwards [hnear] with y hy
    dsimp only [scaled]
    have hlt : (s * y.2)^n < c := by
      rw [Real.mul_rpow hs.le hy.1.le]
      exact ((mul_lt_mul_iff_right₀ (Real.rpow_pos_of_pos hs n)).mpr hy.2).trans
        ((lt_div_iff₀ (by positivity)).mp h)
    rw [hc' _ (mul_pos hs hy.1) hlt, smul_zero]
  obtain ⟨B, hB, hclip⟩ := clip hc (half_pos hp)
  obtain ⟨t₀, _, ht₀⟩ := compact_near isCompact_Icc ht
  have hb : Ev (min B s ∈ Set.Icc 0 B) :=
    hs.mono fun hs => ⟨(lt_min hB hs).le, min_le_left ..⟩
  obtain ⟨s₀, _, hs₀⟩ := compact_near isCompact_Icc hb
  have hf' : ContDiffAt ℝ ∞ (scaled m f) (s₀, t₀, p) := by
    unfold scaled
    dsimp only
    apply ContDiffAt.fun_smul
    · exact contDiffAt_snd.snd.snd.rpow contDiffAt_const hp.ne'
    exact hf.contDiffAt.comp (s₀, t₀, p)
      (f := fun y => (y.1 * y.2.2.2, y.2.2.1 / y.2.2.2, y.2.1 / y.2.2.2))
      (by fun_prop (disch := exact hp.ne'))
  have hu : AllJetAt .base 1 (fun y => (min B s, t, y)) x :=
    .prodMk (.const (near_id hs₀).val) (.prodMk (.const (near_id ht₀).val) (near_id hx))
  have hh : Near (𝓝 (s₀, t₀, p)) (min B s, t, x) :=
    hs₀.tendsto.prodMk_nhds (ht₀.tendsto.prodMk_nhds hx.tendsto)
  have hcost : 1 ≲[Budget.base] s^n := by
    refine Budget.of_bound _ ⟨C⁻¹, inv_pos.mpr hC, (ev_not.mpr h).mono fun h => ?_⟩
    rw [abs_one, ← div_eq_inv_mul, one_le_div hC]
    exact (le_of_not_gt h).trans (le_abs_self _)
  refine ((hu.comp_left (.of_near hf' hh)).mono hcost).congr ?_
  filter_upwards [nearby hx (continuous_snd.continuousAt.eventually
    (lt_mem_nhds (half_lt_self hp)))] with _ he
  filter_upwards [he] with y hy
  dsimp [scaled]
  rw [hclip s _ hy]

theorem cone (m : ℝ) (hf : ContDiff ℝ ∞ f) (hc : Tail f) (hn : Cost n f)
    {d : Hy ℝ} (hd : Ev (0 < d)) :
    Cone .base (d ^ (-n)) (m+n) (lamProfile m f d) := by
  intro L hL p hp x hx
  have hs : Ev (0 < L/d) := (hL.and hd).mono fun h => div_pos (one_pos.trans_le h.1) h.2
  have ht : Ev (L⁻¹ ∈ Set.Icc 0 1) := hL.mono fun h =>
    ⟨inv_nonneg.mpr (one_pos.trans_le h).le, inv_le_one_of_one_le₀ h⟩
  have jet := scaled_jet m hf hc hn hp hx hs ht
  have he : Ev (L^m * (L/d)^n = d ^ (-n) * L ^ (m+n)) := by
    filter_upwards [hL, hd] with _ h hd
    have hL := one_pos.trans_le h
    rw [Real.div_rpow hL.le hd.le, Real.rpow_add hL, Real.rpow_neg hd.le]
    ring
  refine ((jet.const_smul (c := L^m) .rfl).mono (.of_ev_eq he)).congr ?_
  filter_upwards [hL, nearby hx (continuous_snd.continuousAt.eventually (lt_mem_nhds hp))]
    with _ h ht
  have hL := one_pos.trans_le h
  filter_upwards [ht] with y hy
  change 0 < y.2 at hy
  dsimp only [lamProfile, scaled]
  rw [Real.mul_rpow hL.le hy.le, mul_smul, mul_div_mul_left _ _ hL.ne', mul_div_right_comm,
    div_eq_mul_inv L⁻¹, mul_inv]

end Radial

theorem radial_api [BaseAPI] [RoughAPI] [BealsAPI] [SymbolAPI] [SymbolDivision] :
    RadialAPI where
  principal_lapOp := Lap.principal
  coherent_lapOp f hf := by
    refine ⟨fun t => MatOp.diag (fun q => f t (slam q.1 ^ 2)), ?_, ?_⟩
    · intro q p
      simp only [MatOp.diag_get]
      exact (hf _).mul continuous_const
    · intro
      rw [fiberOp_diag]
      rfl
  principal_lam_profile := by
    intro _ _ _ _ m n f hf hc hl hh d hd
    have hg := Radial.cone m hf hc (Radial.cost hl hh) hd
    apply (hg.principal 1 (C := 2) (by norm_num)
      (.of_forall (fun t z hz h _ => by linarith))).congr
    · refine .of_forall ?_
      intro
      simp only [lapOp, Cone.eval, one_mul]
      rfl
    · exact .of_forall fun q p _ => by rw [Lap.expected, Cone.eval, one_mul, ← Lap.dot_split]; rfl

end

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.RM.Spectral.radial_api

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Spectral
