module

public import OAI.Geometry.Langlands.EF.Shrink.Motion.Tokens
import Mathlib.Tactic.Ring

/-!
# EF Shrink: provisioning stage semantics

Deducing quantitative provisions from stage guarantees, modulo windows of
scale arithmetic. Important quantifier order: first choose the width factor
C from stage guarantees; this already lets us fix the complexity growth
factor K (also depending on shape, radius). Only after desired precision
and volume ratio do we pick accuracy in the stage guarantees, giving particular
rules and overhead. The scale may grow with all parameters chosen so far.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink

namespace Motion

set_option autoImplicit false

open Page
open scoped Classical

variable {s : Scale} {u k p d d' z : ℕ}
variable {H : Shape d k d' z} {S : Schema s d (u+k)}

namespace Provision

open Estimate Filter

/-- Needed scale comparisons, with fixed tile size D, digit factor cap,
precision factor E, overhead a. -/
structure Window (s : Scale) (D cap E a : ℕ) : Prop where
  pos : 1 ≤ s.b
  over : a ≤ s.b
  records : (D*s.b^42+2)^a ≤ 2^s.b
  tile : 2*D + 1 ≤ s.b
  digit : cap*s.b^42 ≤ s.b^45
  alphabet : s.b^45 + 1 ≤ 2^s.b
  stats : D * (a*(D*s.b^42+1) + D*(s.b^42)^2) ≤ s.b^100
  unit : a ≤ s.t
  padding : E ≤ s.e
  shift : 10 * s.e^3 < 2^(s.h^2-1)

def Windows : Prop :=
  ∀ D cap E a L, 100 ≤ L → ∀ᶠ n in atTop, Window ⟨L,n⟩ D cap E a

variable {r D cap E a C v K : ℕ}

/-- Cardinal bounds from fixed finite geometry. -/
structure Sized (H : Shape d k d' z) (D : ℕ) : Prop where
  keys : Fintype.card H.pat.events.Key ≤ D
  dem (i) : Fintype.card (H.pat.tile i).Dem ≤ D
  sup (i) : Fintype.card (H.pat.tile i).Sup ≤ D

theorem sized (H : Shape d k d' z) : ∃ D, Sized H D := by
  let n (i) := max (Fintype.card (H.pat.tile i).Dem) (Fintype.card (H.pat.tile i).Sup)
  exact ⟨max _ (Finset.univ.sup n), le_max_left ..,
    fun i => le_max_of_le_right (Finset.le_sup_of_le (Finset.mem_univ i) (le_max_left ..)),
    fun i => le_max_of_le_right (Finset.le_sup_of_le (Finset.mem_univ i) (le_max_right ..))⟩

/-- K huge enough, depending on C, D and geometry. -/
structure Ample (H : Shape d k d' z) (D C r K : ℕ) : Prop where
  width : C*D + 1 ≤ K
  pins : Nat.card H.PinSlot ≤ K
  states : 1 + (Nat.card (Patch d k r) +
    (1 + (2*D + 1)) * Nat.card (Probe d k r)) ≤ K

theorem ample (H : Shape d k d' z) (D C r) : ∃ K, Ample H D C r K :=
  ⟨max _ (max _ _), le_max_left ..,
    le_max_of_le_right (le_max_left ..), le_max_of_le_right (le_max_right ..)⟩

theorem Ample.pos (h : Ample H D C r K) : 1 ≤ K :=
  le_trans (Nat.succ_pos _) h.width

/-! ## Local size provisions -/

private theorem sum_bound {α : Type} [Fintype α] {f : α → ℕ} {m n : ℕ}
    (hm : Fintype.card α ≤ m) (hn : ∀ i, f i ≤ n) : ∑ i, f i ≤ m*n := by
  apply (Finset.sum_le_sum (fun i _ => hn i)).trans
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  exact Nat.mul_le_mul_right _ hm

theorem demand {G : Base d k} (size : Sized H D) {y : G.OldArc → ℕ} {n : ℕ}
    (yn : ∀ e, y e ≤ n) (t : H.pat.events.Obj G) :
    ∑ i, H.demand y t i ≤ D*n :=
  sum_bound (size.dem _) (fun _ => yn _)

theorem recipe (win : Window s D cap E a) (size : Sized H D) (fit : S.Fits (s.b^2))
    {R : H.Rules} (ok : H.RulesOK R C a) : ∃ J : Recipe H S, J.R = R := by
  refine ⟨⟨R, ?_, fun x i => (fit.width x i).trans (cap42 le_rfl)⟩, rfl⟩
  intro G y hy t
  exact ⟨(ok _).records_pos _, le_trans ((ok _).card _) <|
    le_trans (Nat.pow_le_pow_left (Nat.add_le_add_right (demand size hy t) _) _) <|
    win.records.trans (Nat.le_succ _)⟩

variable {J : Recipe H S}

/-- Local supply widths inherit the capacity budget. This uses the multiplicative
constant C from the rules (hence K depends on C), and absorbs their additive slack. -/
theorem width (win : Window s D cap E a) (size : Sized H D) (amp : Ample H D C r K)
    (fit : S.Fits v) (vb : s.b ≤ v) (ok : H.RulesOK J.R C a)
    (w : Play J p) (q : w.Q) (e) :
    H.y q e ≤ s.f * (K*v) := by
  have dem := demand (y := w.y) size (fun i => fit.width _ _) e.1
  have pos : 1 ≤ s.f := by rw [s.f_eq]; exact pow_pos (show 0 < s.b from win.pos) _
  have pad : a ≤ s.f*v :=
    win.over.trans (vb.trans (Nat.le_mul_of_pos_left _ pos))
  unfold Shape.y Shape.stamp
  apply le_trans (Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ e.2))
  apply le_trans ((ok _).width ..)
  calc
    _ ≤ C*(D*(s.f*v)) + s.f*v := Nat.add_le_add (Nat.mul_le_mul_left _ dem) pad
    _ = s.f * ((C*D+1)*v) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ amp.width)

theorem vote (size : Sized H D) (ok : H.RulesOK J.R C a)
    (w : Play J p) (q : w.Q) (bound : ∀ e, H.y q e ≤ s.b^42) (t i) :
    Play.vote (H.stamp q t) i ≤ a*(D*s.b^42+1) + D*(s.b^42)^2 := by
  have shift : (H.stamp q t).p + (H.stamp q t).n ≤ a*(D*s.b^42+1) :=
    ((ok _).shift ..).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (demand size w.old t) _))
  cases i with
  | plus => rw [Play.vote]; omega
  | minus => rw [Play.vote]; omega
  | digit => exact Nat.zero_le _
  | energy b =>
    refine le_trans ?_ (Nat.le_add_left _ _)
    exact sum_bound ((Fintype.card_subtype_le _).trans (size.sup _))
      (fun i => Nat.pow_le_pow_left (bound ⟨t, i.val⟩) _)

theorem stat (win : Window s D cap E a) (size : Sized H D) (ok : H.RulesOK J.R C a)
    (w : Play J p) (bound : ∀ (q : w.Q) e, H.y q e ≤ s.b^42) (c v i) :
    w.stat c v i ≤ s.b^100 := by
  unfold Play.stat
  split
  · apply le_trans _ (Nat.pow_le_pow_right win.pos (by decide : 45 ≤ 100))
    exact w.sites.pad_prop (· ≤ _) (Nat.zero_le _)
      (fun o => Nat.le_of_lt_succ ((w.decode c).2 o).isLt) v
  · apply le_trans _ win.stats
    apply sum_bound size.keys
    exact fun key => w.tiles.pad_prop (· ≤ _) (Nat.zero_le _)
      (fun t => vote size ok w _ (bound _) t _) (v, key)

theorem token (win : Window s D cap E a) (size : Sized H D) :
    Nat.card (Token s H) ≤ 2^((2*D+1)*s.b) := by
  have plus : 2^s.b+1 ≤ 2^(2*s.b) := by
    have h : 2 ≤ 2^s.b := Nat.pow_le_pow_right (by decide : 0 < 2) win.pos
    rw [two_mul, pow_add]
    exact le_trans (by omega) (Nat.mul_le_mul_left _ h)
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_fin,
    Nat.card_eq_fintype_card, show (2*D+1)*s.b = 2*s.b*D+s.b by ring, pow_add,
    pow_mul 2 _ D]
  apply Nat.mul_le_mul _ win.alphabet
  exact le_trans (Nat.pow_le_pow_left plus _) (Nat.pow_le_pow_right (by positivity) size.keys)

private theorem mul_bits {m n i j : ℕ} (h : m ≤ 2^i) (k : n ≤ 2^j) :
    m*n ≤ 2^(i+j) := by
  rw [pow_add]; exact Nat.mul_le_mul h k

private theorem vector_bits {m i : ℕ} (h : m ≤ 2^i) (n : ℕ) :
    m^n ≤ 2^(i*n) := by
  rw [pow_mul]; exact Nat.pow_le_pow_left h _

/-- All gathered metadata fits: a fixed number (probe slots) of old
labels and tokens, each costing O(v) bits. -/
theorem states (win : Window s D cap E a) (size : Sized H D) (amp : Ample H D C r K)
    (fit : S.Fits v) (vb : s.b ≤ v) :
    Nat.card (Bool × Memo d k r S.X (Token s H)) ≤ 2^(K*v) := by
  have pos := win.pos.trans vb
  have b : Nat.card Bool ≤ 2^v := by
    rw [Nat.card_eq_fintype_card]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) pos
  have p : Nat.card (Patch d k r) ≤ 2^(Nat.card (Patch d k r)*v) :=
    le_trans (Nat.le_mul_of_pos_right _ pos) Nat.lt_two_pow_self.le
  have x : Nat.card S.X ≤ 2^v := by rw [Nat.card_eq_fintype_card]; exact fit.states
  have t : Nat.card (Token s H) ≤ 2^((2*D+1)*v) :=
    (token win size).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ vb))
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fun (α := Probe d k r), Nat.card_prod S.X]
  apply le_trans (mul_bits b (mul_bits p (vector_bits (mul_bits x t) _)))
  exact Nat.pow_le_pow_right (by decide)
    (le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right _ amp.states))

theorem stock (win : Window s D cap E a) (size : Sized H D) (amp : Ample H D C r K)
    (fit : S.Fits v) (vb : s.b ≤ v) (kb : K*v ≤ s.b^2)
    {R : H.Rules} (ok : H.RulesOK R C a) :
    ∃ J : Recipe H S, J.R = R ∧ J.Stock r (K*v) cap := by
  have small := fits_larger fit ((Nat.le_mul_of_pos_left _ amp.pos).trans kb)
  obtain ⟨J, rfl⟩ := recipe win size small ok
  refine ⟨J, rfl, small, kb, fun w => width win size amp fit vb ok w, ?_,
    states win size amp fit vb, ?_, ?_, win.digit⟩
  · refine (token win size).trans (Nat.pow_le_pow_right (by decide) ?_)
    rw [pow_two]; exact Nat.mul_le_mul_right _ win.tile
  · rw [Nat.card_prod]
    apply Nat.mul_le_mul amp.pins
    rw [Nat.card_eq_fintype_card]
    exact fit.pins
  · intro p w
    exact stat win size ok w (fun q e =>
      (width win size amp fit vb ok w q e).trans (cap42 kb))

/-! ## Precision and transfer -/

/-- Choose E large enough both for precision (at the smallest allowed AU)
and for the stage bounds. We can then set the stage accuracy to 11 E C,
so the permitted cut in improvements covers all surviving terms. -/
def budget (E : ℕ) (A U : ℝ) := ⌊(E:ℝ) * (A * U)⌋₊

variable {src tgt : Box} {θ A U : ℝ} {c m : ℕ}

theorem lower (hE : (c+2)*2^(m+4) ≤ E) (lo : (s.e : ℝ) / 2^(m+4) ≤ A*U) :
    (c+2)*s.e ≤ budget E A U := by
  apply Nat.le_floor
  calc
    _ = ((c+2 : ℝ)*2^(m+4)) * ((s.e : ℝ) / 2^(m+4)) := by
      rw [mul_assoc, mul_div_cancel₀ _ (by positivity)]
      push_cast
      rfl
    _ ≤ _ := mul_le_mul (by exact_mod_cast hE) lo (by positivity) (by positivity)

theorem upper (hE : E ≤ s.e) (hi : A*U ≤ (s.e : ℝ)^2) :
    budget E A U ≤ s.e^3 := by
  refine Nat.floor_le_of_le ?_
  exact le_trans (mul_le_mul_of_nonneg_left hi (by positivity))
    (by rw [Nat.cast_pow, pow_succ' _ 2]; gcongr)

theorem cut_le (hC : 0 < C) (nn : 0 ≤ A*U) {p n : ℕ}
    (hp : p ≤ 3*budget E A U) (hn : n ≤ 8*budget E A U) :
    (p:ℝ) + n ≤ (((11*E*C : ℕ) : ℝ)/C)*A*U := by
  have : p + n ≤ 11 * budget E A U := by omega
  calc
    _ ≤ (11:ℝ) * budget E A U := by exact_mod_cast this
    _ ≤ 11 * (E*(A*U)) :=
      mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg (by positivity) nn)) (by positivity)
    _ = _ := by push_cast; rw [mul_div_cancel_right₀ _ (by positivity)]; ring

theorem safe (win : Window s D cap E a) (hC : 0 < C) (ce : C ≤ E) (pe : (c+2)*2^(m+4) ≤ E)
    (hA : 0 < A) (hU : s.t ≤ U) (lo : (s.e : ℝ) / 2^(m+4) ≤ A*U)
    (hi : A*U ≤ (s.e : ℝ)^2)
    (g : Guarantees src tgt H θ J.R C (11*E*C) a) :
    J.Safe src tgt A U (θ*U) c (budget E A U) := by
  have unit : a ≤ U := (Nat.cast_le.mpr win.unit).trans hU
  have nn : 0 ≤ A*U := le_trans (by positivity) lo
  have us := upper win.padding hi
  refine ⟨⟨_, _, g.ok⟩, lower pe lo, us, ?_,
    lt_of_le_of_lt (Nat.mul_le_mul_left _ us) win.shift, ?_, ?_⟩
  · rw [s.h_eq]
    exact pow_pos (pow_pos (show 0 < s.b from win.pos) _) _
  · intro G y hy
    obtain ⟨hc, hw⟩ := g.bounds A U hA unit G y hy
    have h : ⌊(C:ℝ)*A*U⌋₊ ≤ budget E A U := by
      rw [mul_assoc]
      exact Nat.floor_mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ce) nn)
    exact ⟨hc.trans (Nat.pow_le_pow_right (by decide) h), fun q => (hw q).trans h⟩
  · intro G y hy warm q hp hn
    exact g.improves A U hA unit G y hy warm q (cut_le hC nn hp hn)

/-- Provisioning from scale arithmetic. -/
theorem of_windows (h : Windows) : Provision := by
  intro d d' src tgt st r cap
  obtain ⟨D, size⟩ := sized st.shape
  obtain ⟨C, hC, guarantees⟩ := st.guarantees
  obtain ⟨K, amp⟩ := ample st.shape D C r
  refine ⟨K, amp.pos, ?_⟩
  intro L hL c m
  let E := max C ((c+2)*2^(m+4))
  have ce : C ≤ E := le_max_left ..
  have pos := hC.trans_le ce
  obtain ⟨a, _, R, g⟩ := guarantees (11*E*C) (by positivity)
  filter_upwards [h D cap E a L hL] with n win
  intro A U hA hU lo hi u v vb kb S fit
  obtain ⟨J, rfl, hs⟩ := stock win size amp fit vb kb g.ok
  exact ⟨J, _, _, hs, safe win hC ce (le_max_right ..) hA hU lo hi g⟩

end Provision

end Motion

end OAI.Geometry.Langlands.EF.Shrink
