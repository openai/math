module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide.Voyage
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section
noncomputable section
namespace BSD.P4.Divide
open _root_.CategoryTheory CategoryTheory Limits Filter P2 SharedCat BSD.Bound
open Real QSlot Time LegTwist
open scoped Cut

/-!
# Aligning and building patterns

n teeth in arithmetic progression, spacing chosen by simultaneous
recurrence for the small primes. Add one piece of width 0.6 (to test)
and one narrow late tail piece. Still for every prime the projections
of all intervals to the log-period circle miss a phase: for large primes
there is room, for small primes use the near-overlap of the teeth.
-/

/-- Teeth plus a test (`some none`) and a tail (`none`). -/
abbrev Rake (n : ℕ) := Option (Option (Fin n))

def Rake.set {n : ℕ} {A : Type*} (teeth : Fin n → A) (test tail : A) :
    Rake n → A
  | none => tail
  | some none => test
  | some (some i) => teeth i

variable {n : ℕ}

namespace Align

def width : Rake n → ℝ := Rake.set (fun _ => 0.01) 0.6 0.01
def place (d s test tail : ℝ) : Rake n → ℝ :=
  Rake.set (fun j => s + j.val * d) test tail
end Align
end BSD.P4.Divide
end
end

noncomputable section
namespace BSD.P4.Divide.Align
open Real Filter MeasureTheory Metric
open scoped Topology

abbrev period (q : Nat.Primes) : ℝ := log q.val

lemma pos (q) : Fact (0 < period q) :=
  ⟨lt_trans (by norm_num) (logp q)⟩
attribute [local instance] pos

def Tight (n : ℕ) (d : ℝ) : Prop :=
  ∀ (q : Nat.Primes), period q ≤ n →
    ∀ j : Fin n, ‖(↑(j.val * d) : AddCircle (period q))‖ < 0.01

lemma recurrent (n : ℕ) :
    ∃ d : ℝ, 3 ≤ d ∧ Tight n d := by
  let Q := {q : Nat.Primes // period q ≤ n}
  have small (q : Q) : q.val.val < ⌈exp n⌉₊ + 1 := by
    apply Nat.lt_succ_of_le
    have : (q.val.val : ℝ) ≤ (⌈exp n⌉₊ : ℝ) :=
      ((log_le_iff_le_exp (by exact_mod_cast q.val.prop.pos)).mp q.prop).trans
        (Nat.le_ceil _)
    exact_mod_cast this
  have : Finite Q :=
    Finite.of_injective (fun q => Fin.mk _ (small q))
      (fun _ _ h => Subtype.ext (Subtype.ext (congrArg Fin.val h)))
  let G := ∀ q : Q, AddCircle (period q.val)
  have k : ∀ᶠ x : G in 𝓝 0, ∀ q, ∀ j : Fin n, ‖j.val • x q‖ < 0.01 :=
    eventually_all.mpr (fun q => eventually_all.mpr (fun j =>
      (((continuous_apply q).nsmul j.val).norm.continuousAt).eventually_lt
        continuousAt_const (by norm_num [G])))
  let one : G := fun _ => ↑(1 : ℝ)
  obtain ⟨d,hd,l⟩ := (((mapClusterPt_zero_atTop_nsmul one).frequently k).and_eventually
    (eventually_ge_atTop 3)).exists
  refine ⟨d, by exact_mod_cast l, fun q h j => ?_⟩
  have : ‖j.val • d • (↑(1 : ℝ) : AddCircle (period q))‖ < 0.01 :=
    hd ⟨q,h⟩ j
  rw [← AddCircle.coe_nsmul,← AddCircle.coe_nsmul,nsmul_eq_mul,
    nsmul_eq_mul,mul_one] at this
  exact this

variable {n : ℕ} {L d : ℝ}

def arc (L a b : ℝ) : Set (AddCircle L) :=
  (↑) '' Set.Icc a (a+b)

lemma arc_ball (L a b : ℝ) :
    arc L a b ⊆ closedBall ↑(a + b/2) (b/2) := by
  rintro _ ⟨x,⟨h,k⟩,rfl⟩
  rw [mem_closedBall,dist_eq_norm,← AddCircle.coe_sub]
  refine QuotientAddGroup.norm_mk_le_norm.trans ?_
  rw [norm_eq_abs,abs_le]
  constructor <;> linarith

variable [posL : Fact (0 < L)]

lemma ball_vol (z : AddCircle L) (r : ℝ) (hr : 0 ≤ r) :
    volume.real (closedBall z r) ≤ 2*r := by
  rw [Measure.real, AddCircle.volume_closedBall,
    ENNReal.toReal_ofReal (le_min posL.out.le (by positivity))]
  exact min_le_right ..

lemma arc_vol (a b : ℝ) (h : 0 ≤ b) :
    volume.real (arc L a b) ≤ b :=
  (measureReal_mono (arc_ball ..)).trans ((ball_vol _ _ (by positivity)).trans (by linarith))

def teeth (L : ℝ) (n : ℕ) (s d : ℝ) : Set (AddCircle L) :=
  ⋃ j : Fin n, arc L (s + j.val * d) 0.01

lemma teeth_vol (h : Tight n d) (q : Nat.Primes) (s : ℝ) :
    volume.real (teeth (period q) n s d) + 0.61 < period q := by
  have p : 0.66 < period q := logp q
  rcases le_or_gt (period q) n with l|l
  · have : teeth (period q) n s d ⊆ closedBall ↑s 0.02 := by
      refine Set.iUnion_subset (fun j => ?_)
      rintro _ ⟨x,⟨lo,hi⟩,rfl⟩
      rw [mem_closedBall]
      refine (dist_triangle _ ↑(s + j.val*d) _).trans ?_
      rw [dist_eq_norm,dist_eq_norm,← AddCircle.coe_sub,← AddCircle.coe_sub,
        add_sub_cancel_left]
      refine (add_le_add QuotientAddGroup.norm_mk_le_norm (h q l j).le).trans ?_
      rw [norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr lo)]
      linarith
    linarith [(measureReal_mono this).trans (ball_vol _ _ (by norm_num))]
  · have : volume.real (teeth (period q) n s d) ≤ ∑ _j : Fin n, (0.01 : ℝ) :=
      (measureReal_iUnion_fintype_le _).trans
        (Finset.sum_le_sum (fun _ _ => arc_vol _ _ (by norm_num)))
    simp at this
    linarith

lemma avoids (h : Tight n d) (q : Nat.Primes) (s test tail : ℝ) :
    ∃ z : AddCircle (period q), ∀ j : Rake n,
      z ∉ arc (period q) (place d s test tail j) (width j) := by
  by_contra! k
  have : Set.univ ⊆ teeth (period q) n s d ∪
      (arc _ test 0.6 ∪ arc _ tail 0.01) := by
    intro z _
    rcases k z with ⟨_|(_|j),m⟩
    · exact Or.inr (Or.inr m)
    · exact Or.inr (Or.inl m)
    · exact Or.inl (Set.mem_iUnion.mpr ⟨j,m⟩)
  have le := (measureReal_mono (μ:=volume) this).trans ((measureReal_union_le ..).trans
    (add_le_add le_rfl ((measureReal_union_le ..).trans
      (add_le_add (arc_vol _ _ (by norm_num)) (arc_vol _ _ (by norm_num))))))
  rw [Measure.real, AddCircle.measure_univ, ENNReal.toReal_ofReal (pos q).out.le] at le
  linarith [teeth_vol h q s]

lemma move (a b c : ℝ) (h : a ≤ c+L) (k : (↑c : AddCircle L) ∉ arc L a b) :
    ∃ j : ℕ, c < a + j*L ∧ a+b+j*L ≤ c+L := by
  obtain ⟨i,lo,hi⟩ := (existsUnique_add_zsmul_mem_Ioc posL.out a c).exists
  have nn : 0 ≤ i := by
    by_contra! hi'
    have : i • L ≤ (-1:ℤ) • L := zsmul_le_zsmul_left posL.out.le (by omega)
    rw [neg_smul,one_smul] at this
    linarith
  have hi' : a+b+i • L ≤ c+L := by
    by_contra! h'
    refine k ⟨c+L-i • L,⟨by linarith, by linarith⟩,?_⟩
    rw [AddCircle.coe_sub,AddCircle.coe_add_period,AddCircle.coe_zsmul,
      AddCircle.coe_period,smul_zero,sub_zero]
  refine ⟨i.toNat,?_⟩
  rw [← Int.cast_natCast, Int.toNat_of_nonneg nn, ← zsmul_eq_mul]
  exact ⟨lo,hi'⟩

lemma moves {ι : Type} {a b : ι → ℝ} {lo hi}
    (l : ∀ j, lo ≤ a j) (n : ∀ j, 0 ≤ b j) (k : ∀ j, a j + b j ≤ hi)
    {z : AddCircle L} (h : ∀ j, z ∉ arc L (a j) (b j)) :
    ∃ J : ι → ℕ, (∀ j, J j * L ≤ 2*(hi-lo)) ∧
      ∀ i j, a i + b i + J i * L - (a j + J j * L) < L := by
  rcases lt_or_ge (hi-lo) L with t|t
  · refine ⟨fun _ => 0,fun j => ?_,fun i j => ?_⟩
    · push_cast; linarith [l j,n j,k j]
    · linarith [k i,l j]
  obtain ⟨⟨c,min,max⟩,rfl⟩ := (AddCircle.equivIoc L (hi-L)).symm.surjective z
  choose J p q using fun j => move (a j) (b j) c (by linarith [k j,n j]) (h j)
  refine ⟨J, fun j => ?_,fun i j => ?_⟩
  · linarith [q j,l j,n j]
  · linarith [q i,p j]

public def gap (n : ℕ) : ℝ := (recurrent n).choose

public lemma gap_big (n) : 3 ≤ gap n := (recurrent n).choose_spec.1

public lemma width_range (j : Rake n) :
    0 ≤ width j ∧ width j ≤ 0.6 := by
  rcases j with _|(_|j) <;> norm_num [width, Rake.set]

public lemma align (q : Nat.Primes) {s test tail lo hi : ℝ} {a : Rake n → ℝ}
    (form : a = place (gap n) s test tail)
    (l : ∀ j, lo ≤ a j) (k : ∀ j, a j + width j ≤ hi)
    {times : Rake n → Set ℝ} (t : ∀ j, times j ⊆ Set.Icc (a j) (a j + width j)) :
    ∃ J : Rake n → ℕ, (∀ j, J j * log q.val ≤ 2*(hi-lo)) ∧
      ∀ i j, ∀ x ∈ times i, ∀ y ∈ times j,
        |x + J i * log q.val - (y + J j * log q.val)| < log q.val := by
  obtain ⟨z,h⟩ := avoids (recurrent n).choose_spec.2 q s test tail
  obtain ⟨J,f,u⟩ := moves l (fun j => (width_range j).1) k (by rw [form]; exact h)
  refine ⟨J,f,fun i j x hx y hy => ?_⟩
  obtain ⟨_,_⟩ := t i hx
  obtain ⟨_,_⟩ := t j hy
  rw [abs_lt]
  constructor <;> linarith [u i j,u j i]

end BSD.P4.Divide.Align
end

@[expose] public section
noncomputable section
namespace BSD.P4.Divide
open _root_.CategoryTheory CategoryTheory Limits Filter P2 SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open Real QSlot Time LegTwist
open scoped Cut

variable {α : Type} {u : α → ℝ} {a b : Tide u}

namespace Tide
instance : Add (Tide u) := ⟨fun a b => ⟨_,a.lin.add b.lin⟩⟩
instance : Sub (Tide u) := ⟨fun a b => ⟨_,a.lin.sub b.lin⟩⟩
end Tide

structure Comb {α : Type} (u : α → ℝ) where
  height : Tide u
  n : ℕ
  start : Tide u

namespace Comb
open Align

variable (c : Comb u)

abbrev tooth (j : Fin c.n) := c.start + Tide.const _ (j.val * gap c.n)
abbrev top := c.start + Tide.const _ (c.n * gap c.n)

lemma top_ge : c.start ≤ c.top :=
  fun _ => le_add_of_nonneg_right (mul_nonneg (by positivity) (by linarith [gap_big c.n]))

lemma tooth_ge (j) : c.start ≤ c.tooth j :=
  fun _ => le_add_of_nonneg_right (mul_nonneg (by positivity) (by linarith [gap_big c.n]))

private lemma rise_gap (j : Fin c.n) (m : ℕ) (h : j.val < m) (i) :
    c.tooth j i + 3 ≤ c.start i + m * gap c.n := by
  have p : (j.val : ℝ) + 1 ≤ m := by exact_mod_cast h
  have k := gap_big c.n
  change c.start i + _ * _ + _ ≤ _
  nlinarith only [k,p]

lemma tooth_le (j) (i) : c.tooth j i + 3 ≤ c.top i :=
  c.rise_gap j _ j.isLt i

lemma tooth_gap {j k} (h : j ≠ k) (i) : 3 ≤ |c.tooth j i - c.tooth k i| := by
  rcases h.lt_or_gt with l|l
  · have p : c.tooth j i + 3 ≤ c.tooth k i := c.rise_gap j _ l i
    exact (neg_le_abs _).trans' (by linarith)
  · have p : c.tooth k i + 3 ≤ c.tooth j i := c.rise_gap k _ l i
    exact (le_abs_self _).trans' (by linarith)

variable (j : Fin c.n)

abbrev pad (t : ℝ) := Seam.plateau t (t + 0.002) (t + 0.008) (t + 0.01)

def edge : Edge u :=
  have l := (c.tooth j).lin
  have ctrl : Controlled u (fun i => pad (c.tooth j i)) :=
    Seam.controlled_plateau l (l.add (.const ..))
      ((ExpLin.const u (0.002)⁻¹).congr (fun _ => by ring_nf))
      ((ExpLin.const u (0.002)⁻¹).congr (fun _ => by ring_nf))
  ⟨⟨_,ctrl.seam_smul c.height.lin.exp⟩,fun _ => smul_nonneg (exp_nonneg _)
    (Seam.plateau_nonneg _ _ _ _)⟩

lemma times (i) : ((c.edge j).val i).times ⊆
    Set.Icc (c.tooth j i) (c.tooth j i + 0.01) := by
  rintro x ⟨a,h⟩
  obtain ⟨l,k⟩ := Seam.plateau_support
    (right_ne_zero_of_mul (show exp _ * pad (c.tooth j i) ⟨x,a⟩ ≠ 0 from h.ne'))
  exact ⟨l.le,k.le⟩

lemma large (i) :
    0.006 * exp (c.height i) ≤ mass ((c.edge j).val) i := by
  change _ ≤ (exp (c.height i) • (pad _).toProfile).mu
  rw [Profile.mu_smul,mul_comm 0.006]
  refine mul_le_mul_of_nonneg_left ?_ (exp_nonneg _)
  exact (Seam.le_plateau_mu (by linarith) (by linarith)).trans' (by linarith)

def Usable (a b : Tide u) : Prop := c.height ≤ b ∧ a-b ≤ c.start

variable {c}

lemma Usable.piece (h : c.Usable a b) (j) : Piece a b (c.edge j) :=
  ⟨fun i z e =>
    ⟨(mul_le_of_le_one_right (exp_nonneg _) (Seam.plateau_le_one ..)).trans
      (exp_le_exp.mpr (h.1 i)), sub_le_iff_le_add'.mp (((h.2 i).trans (c.tooth_ge j i)).trans
        (c.times j i (Seam.mem_times e)).1)⟩,
    _,(c.tooth j).lin, fun i _ e =>
      ⟨(c.times j i e).1,(c.times j i e).2.trans (by linarith)⟩⟩

variable (c)

/-- Total teeth. -/
abbrev teeth : Edge u := ∑ j, c.edge j

/-- Guaranteed teeth mass for paying the y deficit. -/
abbrev cash : Ctrl u ℝ := Ctrl.const _ ((c.n : ℝ) * 0.006) * c.height.exp

lemma cash_le : c.cash ≤ mass c.teeth.val := by
  rw [show c.teeth.val = ∑ j, (c.edge j).val from map_sum Nonneg.coeAddMonoidHom _ _,map_sum]
  intro i
  rw [Ctrl.sum_apply]
  apply (Finset.sum_le_sum (fun j _ => c.large j i)).trans'
  change c.n * 0.006 * exp (c.height i) ≤ _
  simp [mul_assoc]

end Comb

lemma times_buoy (k : Ctrl u ℝ) (i) :
    ((buoy k).val i).times ⊆ Set.Icc (port k i) (port k i + 0.01) := by
  rintro _ ⟨_,h⟩
  exact buoy_support h

lemma buoy_piece (a b : Tide u) :
    ∀ᶠ k : Ctrl u ℝ in atTop, Piece a b (buoy k) := by
  filter_upwards [low b.lin.neg.exp (fun _ => exp_pos _),
    late (a-b).lin] with k h g
  refine ⟨fun i z e => ⟨?_,sub_le_iff_le_add'.mp
    ((g i).trans (buoy_support e).1)⟩,_,lin_port k,
    fun i _ e => ⟨(times_buoy k i e).1,(times_buoy k i e).2.trans (by linarith)⟩⟩
  simpa [exp_neg] using h i z

lemma zero_times (t : Tide u) (i) :
    ((0 : Edge u).val i).times ⊆ Set.Icc (t i) (t i + 0.6) := by
  rintro _ ⟨_,e⟩
  exact (lt_irrefl _ e).elim

lemma zero_piece (a b : Tide u) : Piece a b (0 : Edge u) :=
  ⟨fun _ _ e => (lt_irrefl _ e).elim,_, a.lin,zero_times a⟩

/-- Controlled nonnegative real. -/
abbrev Amount (u : α → ℝ) := Cut (Ctrl u ℝ)

namespace Comb
open Align
open scoped NNReal

variable (c : Comb u)

/-- An optional test piece can ride (there is space for it in front). -/
structure Invites (a b : Tide u) (p : Edge u) : Prop where
  usable : c.Usable a b
  piece : Piece a b p
  room : ∃ t : Tide u, (∀ i, t i + 3 ≤ c.start i) ∧
    ∀ i, (p.val i).times ⊆ Set.Icc (t i) (t i + 0.6)

abbrev collection (p : Edge u) (k : Ctrl u ℝ) : Rake c.n → Edge u :=
  Rake.set c.edge p (buoy k)

lemma collection_sum (p k) :
    ∑ j, c.collection p k j = c.teeth + p + buoy k := by
  rw [Fintype.sum_option,Fintype.sum_option,add_comm _ (buoy k)]
  exact congrArg _ (add_comm p c.teeth)

variable {c} {p : Edge u} {k : Ctrl u ℝ}

lemma Usable.empty (h : c.Usable a b) : c.Invites a b 0 :=
  ⟨h,zero_piece ..,c.start - Tide.const _ 3, fun _ => (sub_add_cancel ..).le,zero_times _⟩

lemma eventually_invites {p : Edge u} (h : Piece a b p) :
    ∀ᶠ s : Tide u in atTop, ∀ c : Comb u, c.height ≤ b →
      s ≤ c.start → c.Invites a b p := by
  obtain ⟨t,l,m⟩ := h.little
  let d : Tide u := ⟨t,l⟩
  filter_upwards [eventually_ge_atTop (a-b),eventually_ge_atTop (d + Tide.const _ 3)]
    with s k e c cb sc
  exact ⟨⟨cb,k.trans sc⟩,h,d,e.trans sc,m⟩

structure Tail (c : Comb u) (a b : Tide u) (p : Edge u)
    (N : Amount u) (ε : ℝ≥0) (k : Ctrl u ℝ) : Prop extends Invites c a b p where
  last : Piece a b (buoy k)
  late (i) : c.top i + 3 ≤ port k i
  pos : 0 < ε
  thin (i z) : (buoy k).val i z ≤ ε / (100000 * (N.val i + 1))

lemma Invites.tail (h : c.Invites a b p) (N : Amount u) {ε : ℝ≥0} (e : 0 < ε) :
    ∀ᶠ k in atTop, c.Tail a b p N ε k := by
  have f := (ExpLin.const u (100000 : ℝ)).mul (N.val.expLin.add (.const _ 1))
  filter_upwards [buoy_piece a b, late (c.top.lin.add (.const _ 3)),
    low (f.mul (.const _ (ε:ℝ)⁻¹)) (fun i => by have : 0 ≤ N.val i := N.property i; positivity)]
    with k l r t
  refine ⟨h,l,r,e,fun i z => (t i z).trans ?_⟩
  rw [← div_eq_mul_inv,inv_div]

namespace Tail
variable {N : Amount u} {ε : ℝ≥0} (h : c.Tail a b p N ε k)

@[no_expose] def test : Tide u := h.room.choose

lemma early (i) : h.test i + 3 ≤ c.start i :=
  h.room.choose_spec.1 i

lemma early_top (i) : h.test i + 3 ≤ c.top i :=
  (h.early i).trans (c.top_ge i)

abbrev s : Rake c.n → Tide u :=
  Rake.set c.tooth h.test ⟨_, lin_port k⟩

lemma times (j i) : ((c.collection p k j).val i).times ⊆
    Set.Icc (h.s j i) (h.s j i + width j) := by
  rcases j with _|(_|j)
  · exact times_buoy _ _
  · exact h.room.choose_spec.2 i
  · exact c.times _ _

include h in
lemma good (j) : Piece a b (c.collection p k j) := by
  rcases j with _|(_|j)
  · exact h.last
  · exact h.piece
  · exact h.usable.piece _

lemma lower (j i) : h.test i ≤ h.s j i := by
  rcases j with _|(_|j)
  · exact (le_add_of_nonneg_right (by norm_num)).trans
      ((h.early_top i).trans ((le_add_of_nonneg_right (by norm_num)).trans (h.late i)))
  · exact le_rfl
  · exact (le_add_of_nonneg_right (by norm_num)).trans
      ((h.early i).trans (c.tooth_ge j i))

lemma upper (i) (j : Rake c.n) (m : j ≠ none) :
    h.s j i + 3 ≤ c.top i := by
  rcases j with _|(_|j)
  · exact (m rfl).elim
  · exact h.early_top i
  · exact c.tooth_le j i

lemma spacings (j l : Rake c.n) (i) (n : j ≠ l) :
    3 ≤ |h.s j i - h.s l i| := by
  have dist {x y : ℝ} (le : y+3 ≤ x) : 3 ≤ |x-y| :=
    (le_abs_self _).trans' (by linarith)
  have far (j : Rake c.n) (n : j ≠ none) : 3 ≤ |h.s none i - h.s j i| :=
    dist ((h.upper i j n).trans
      ((le_add_of_nonneg_right (by norm_num)).trans (h.late i)))
  rcases j with _|j
  · exact far _ n.symm
  rcases l with _|l
  · rw [abs_sub_comm]
    exact far _ n
  rcases j with _|j <;> rcases l with _|l
  · exact (n rfl).elim
  · rw [abs_sub_comm]
    exact dist ((h.early i).trans (c.tooth_ge l i))
  · exact dist ((h.early i).trans (c.tooth_ge j i))
  · exact c.tooth_gap (fun e => n (by rw [e])) i

def pattern : Pattern u (Rake c.n) where
  a := a
  b := b
  lo := h.test
  t := c.top
  N := N.val
  ε := ε
  p := c.collection p k
  s j := h.s j
  last := none
  ha := a.lin
  hb := b.lin
  hlo := h.test.lin
  ht := c.top.lin
  hs j := (h.s j).lin
  hN := N.val.expLin
  nn := N.property
  pos := h.pos
  forward j := (h.good j).forward
  times j i := Set.Subset.trans (h.times j i)
    (Set.Icc_subset_Icc le_rfl (add_le_add le_rfl (width_range j).2))
  bounds i := by linarith [h.early_top i]
  lower := h.lower
  upper j i l := by linarith [h.upper i j l]
  late := h.late
  gap := h.spacings
  thin := h.thin
  align i q := by
    have form : (fun j => h.s j i) = place (gap c.n) (c.start i) (h.test i) (port k i) := by
      funext j
      rcases j with _|(_|j) <;> rfl
    refine align q form (fun j => h.lower j i) (fun j => ?_) (fun j => h.times j i)
    have hi : h.s j i ≤ h.s none i := by
      by_cases l : j = none
      · rw [l]
      · change _ ≤ port k i
        linarith [h.upper i j l,h.late i]
    exact add_le_add hi ((width_range j).2.trans (by norm_num))

end Tail

/-! ### X price -/

def scale (n : ℕ) : ℝ := 100000 * (Fintype.card (Rake n) + 1)

def price (c : Comb u) (b : Tide u) (N : Amount u) : Amount u :=
  ⟨Ctrl.const _ (scale c.n) * (c.top.exp * b.exp) * (N.val + Ctrl.const _ 1),
   fun i => mul_nonneg (mul_nonneg (show 0 ≤ scale c.n by unfold scale; positivity)
     (mul_nonneg (exp_nonneg _) (exp_nonneg _))) (add_nonneg (N.2 i) zero_le_one)⟩

lemma Tail.price {N ε} (h : c.Tail a b p N ε k) (i) :
    h.pattern.price i = (c.price b N).val i := rfl

def kappa (n : ℕ) : ℝ := scale n * exp (n * gap n)

lemma one_le_kappa (n) : 1 ≤ kappa n :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num)
    (le_add_of_nonneg_left (by positivity))) (one_le_exp_iff.mpr
      (mul_nonneg (by positivity) (by linarith [gap_big n])))

/-- Full-height teeth, early as possible. -/
abbrev close (a b : Tide u) (n : ℕ) : Comb u := ⟨b,n,a-b⟩

lemma usable_close (a b : Tide u) (n : ℕ) : (close a b n).Usable a b :=
  ⟨le_rfl,le_rfl⟩

lemma close_price (a b : Tide u) (n : ℕ) (N : Amount u) (i) :
    ((close a b n).price b N).val i =
      kappa n * exp (a i) * (N.val i + 1) := by
  change scale n * (exp (a i - b i + n * gap n) * exp (b i)) * _ =
    scale n * exp _ * _ * _
  rw [mul_assoc (scale n) (exp _) (exp (a i)),← exp_add,← exp_add]
  rw [show a i - b i + n * gap n + b i = n * gap n + a i by ring]
  rfl

end Comb
end BSD.P4.Divide

end
end
end OAI.NumberTheory.BirchSwinnertonDyer
