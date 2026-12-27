module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Scene.Voucher
import Mathlib.Analysis.MeanInequalities

/-!
# The root gaps

Between successive roots in one page. The auxiliary
used for a difference of removals can be shrunk to a
mass with relative excess O(T⁻² + gap / T). Slots
keep root times within T⁻² of the representative.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P5.Long.Strip

lemma parent {m n : ℕ} (eq : n = m * 2) (s : Strip) (k : Fin n) :
    ∃ i : Fin m, (s.part k).set ⊆ (s.part i).set ∧
      (s.part i).lo ≤ (s.part k).lo ∧ (s.part k).hi ≤ (s.part i).hi := by
  subst n
  let i : Fin m := ⟨k.val/2, by omega⟩
  have mark (l) : s.mark m l = s.mark (m*2) (l*2) := by
    simp [Strip.mark,div_mul_eq_div_div]
    ring
  have a : (s.part i).lo ≤ (s.part k).lo :=
    (mark i.val).trans_le (s.mono _ (by dsimp only [i]; omega))
  have b : (s.part k).hi ≤ (s.part i).hi :=
    (s.mono _ (show k.val + 1 ≤ (i.val+1)*2 by dsimp only [i]; omega)).trans_eq
      (mark (i.val+1)).symm
  refine ⟨i,fun x hx => ?_,a,b⟩
  obtain ⟨u,v⟩ := (s.part k).bound hx
  unfold set
  split
  · exact ⟨a.trans u, v.trans b⟩
  · next op =>
    rw [set,_root_.ite_eq_right] at hx
    · exact ⟨a.trans u,hx.2.trans_le b⟩
    · simp only [part,Bool.and_eq_true,beq_iff_eq,i] at op ⊢
      rintro ⟨c,e⟩
      exact op ⟨c,by omega⟩

end BSD.P5.Long.Strip

namespace BSD.P5.Long

open CategoryTheory P3.Stars P4 Rack

section
variable (h : Horizon)

/-- Slot tolerance. -/
def slack := h.T⁻¹ ^ 2

lemma slack_pos : 0 < slack h := pow_pos h.inv_T_pos _

lemma slack_le : slack h ≤ h.T⁻¹ := by
  rw [slack,sq]; exact mul_le_of_le_one_right h.inv_T_pos.le h.inv_T_le

lemma slack_one : slack h ≤ 1 := (slack_le h).trans h.inv_T_le

def gate (a b : ℝ) : Gate :=
  { Gate.intervalCut (a-h.T⁻¹/2) (b+h.T⁻¹/2) (h.T⁻¹/2) (half_pos h.inv_T_pos) with
    interval := Set.Icc a b
    basic := .inr ⟨a,b,rfl⟩
    one := fun _ m => Window.plateau_one (half_pos h.inv_T_pos)
      ⟨by linarith [m.1,h.inv_T_pos],by linarith [m.2,h.inv_T_pos]⟩ }

variable {A B m U : Window} {a b : ℝ}

theorem FineGuard.gated (f : FineGuard h.T B A a b m U) :
    Guard ((gate h a b).wind A) B m := by
  intro x y hx hy
  have hp : 0 < Window.plateau (a-h.T⁻¹/2) (b+h.T⁻¹/2) (h.T⁻¹/2) x :=
    pos_of_mul_pos_right hx (A.nonneg _)
  have hl := (Window.plateau_pos (half_pos h.inv_T_pos)).mp hp
  have le := (gate h a b).wind_le A x
  exact (add_le_add (mul_le_mul_of_nonneg_left le (Real.exp_pos _).le) le_rfl).trans
    (f.guard ⟨by linarith [hl.1],by linarith [hl.2]⟩
      (hx.trans_le le) hy)

lemma FineGuard.excess (f : FineGuard h.T B A a b m U) :
    h.T * (m.mass / b₀ - 1) ≤ 1000000 * (h.T⁻¹ + (b-a)) := by
  rw [show (1:ℝ) = b₀/b₀ from (div_self b₀_pos.ne').symm,
    ← sub_div, ← mul_div_assoc, div_le_iff₀ b₀_pos]
  exact f.error.trans_eq (by unfold cap; ring)

end

namespace Scene

variable {s : Scene} {k : ℕ} {p : Page}

structure Belt (s : Scene) where
  lo : ℝ
  hi : ℝ
  lower : 2*s.g.T-3 ≤ lo
  le : lo ≤ hi
  upper : hi ≤ 4*s.g.T

namespace Belt
variable (u : s.Belt)

def width := u.hi - u.lo
def a := u.lo - slack s.g.toHorizon
def b := u.hi + slack s.g.toHorizon

def window := s.g.shape.headBin u.a u.b

lemma fine : FineGuard s.g.T (s.g.W .head) s.g.shape.V u.a u.b u.window s.g.shape.Y :=
  s.g.shape.probe_head (by unfold a; linarith [u.lower,slack_one s.g.toHorizon])
    (by unfold a b; linarith [u.le,slack_pos s.g.toHorizon])
    (by unfold b; linarith [u.upper,slack_one s.g.toHorizon])

def clip := gate s.g.toHorizon u.a u.b

def δ := u.window.mass / b₀ - 1

lemma δ_nonneg : 0 ≤ u.δ :=
  sub_nonneg.mpr ((one_le_div b₀_pos).mpr u.fine.mass)

def shade : s.roof.Shade := ⟨u.window,u.fine.le,u.fine.mass⟩

lemma guard : Guard (u.clip.wind s.g.shape.V) (s.g.W .head) u.window :=
  u.fine.gated _

lemma excess :
    s.g.T * (u.window.mass / b₀ - 1) ≤ 1000000 * (3*s.g.T⁻¹ + u.width) := by
  refine (u.fine.excess _).trans ?_
  unfold width a b
  linarith [slack_le s.g.toHorizon]

end Belt

namespace Path

/-- Timing the roots at a representative point. -/
structure Watch (w : s.Path k) (p : Page) where
  z : ℝ → ℝ
  at_trace : z ∈ w.trace p

namespace Watch
variable {w : s.Path k} (t : w.Watch p)

def tick (m) := s.time (w.r m) t.z

lemma bin (m) : t.tick m ∈ (s.bin p (w.a m)).set := on_trace t.at_trace m

lemma line (m) : t.tick m ∈ (s.line p).set :=
  run (on_trace t.at_trace m)

lemma range (m) : t.tick m ∈ Set.Icc (2*s.g.T-3) (4*s.g.T) :=
  s.range.bound (s.range.sub p (t.line m))

lemma close {z} (hz : z ∈ w.trace p) (m) :
    |s.time (w.r m) z - t.tick m| ≤ slack s.g.toHorizon := by
  let u := s.bin p (w.a m)
  have a := u.bound (t.bin m)
  have b := u.bound (time_mem (on_trace hz m))
  apply le_trans _ (s.slot_width p (w.a m))
  change _ ≤ u.hi-u.lo
  exact abs_sub_le_iff.mpr ⟨sub_le_sub b.2 a.1,sub_le_sub a.2 b.1⟩

lemma include_tick (m) (u : s.Belt) (h : t.tick m ∈ Set.Icc u.lo u.hi) :
    (w.trace p).set ⊆ u.clip.region s.roof.rack (s.axis (w.r m)) := by
  intro z hz
  obtain ⟨a,b⟩ := abs_le.mp (t.close hz m)
  change s.time (w.r m) z ∈ Set.Icc u.a u.b
  unfold Belt.a Belt.b
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

lemma mono : Monotone t.tick := by
  refine monotone_nat_of_le_succ fun m => ?_
  rcases lt_or_ge m k with lt|ge
  · exact first_le (adjacent t.at_trace lt)
  have e : w.r m = w.r (m+1) := by
    unfold r read
    simp [min_eq_right ge,min_eq_right (show k ≤ m+1 by omega)]
  unfold tick; exact le_of_eq (by rw [e])

def gap (m : ℕ) : s.Belt where
  lo := t.tick (m+1)
  hi := t.tick (m+2)
  lower := (t.range _).1
  le := t.mono (Nat.le_succ _)
  upper := (t.range _).2

lemma gaps (n : ℕ) : ∑ m : Fin n, (t.gap m.val).width ≤ 0.001*s.g.T := by
  let f (m : ℕ) := t.tick (m+1)
  change ∑ m : Fin n, (f (m.val+1) - f m.val) ≤ _
  rw [Fin.sum_univ_eq_sum_range (fun m => f (m+1)-f m),Finset.sum_range_sub]
  exact (sub_le_sub ((s.line p).bound (t.line _)).2 ((s.line p).bound (t.line _)).1).trans
    (s.width p).le

lemma saving (hk : (k:ℝ) ≤ s.g.T^2) :
    ∑ m : Fin (k-1), (t.gap m.val).δ ≤ 4000000 := by
  apply le_of_mul_le_mul_left _ s.g.pos
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun (m : Fin (k-1)) _ => (t.gap m.val).excess).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib, Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  have n : ((k-1:ℕ):ℝ) * s.g.T⁻¹ ≤ s.g.T := by
    rw [← div_eq_mul_inv,div_le_iff₀ s.g.pos,← sq]
    exact le_trans (Nat.cast_le.mpr (by omega)) hk
  linarith [t.gaps (k-1),s.g.pos]

end Watch
end Path

def discount (k : ℕ) : ℝ :=
  (4000000 / ((k-1:ℕ):ℝ))^(k-1)

lemma discount_nn (k) : 0 ≤ discount k := by unfold discount; positivity

lemma discount_bound {z : Fin (k-1) → ℝ} (pos : ∀ i, 0 ≤ z i)
    (hz : ∑ i, z i ≤ 4000000) : ∏ i, z i ≤ discount k := by
  by_cases h : k-1 = 0
  · have : IsEmpty (Fin (k-1)) := h ▸ inferInstanceAs (IsEmpty (Fin 0))
    simp [discount,h]
  have m := Real.geom_mean_le_arith_mean Finset.univ (fun _ => 1) z
    (by intros; positivity) (by simpa using Nat.pos_of_ne_zero h) (fun i _ => pos i)
  simp at m
  have nn := Finset.prod_nonneg (s := Finset.univ) (fun i _ => pos i)
  rw [← Real.rpow_inv_natCast_pow nn h]
  exact pow_le_pow_left₀ (Real.rpow_nonneg nn _) (m.trans
    (div_le_div_of_nonneg_right hz (by positivity))) _

namespace Path

variable {w v : s.Path k} {z : ℝ → ℝ}

/-- For a fixed set of roots and output times on those
roots, all their addresses are determined. -/
lemma decode (h : w.Simple) (sub : w.seen ⊆ v.seen)
    (hw : z ∈ w.trace p) (hv : z ∈ v.trace p) : w = v := by
  have ex (i : Fin (k+1)) : ∃ j : Fin (k+1), w.r i = v.r j := by
    obtain ⟨j,hj,e⟩ := (v.mem_seen _).mp (sub (w.mem i))
    exact ⟨⟨j,by omega⟩,e.symm⟩
  choose f e using ex
  have mono : StrictMono f := by
    intro i j lt
    by_contra! ge
    apply h.lt (show i.val < j.val from lt) (by omega)
    refine first_anti (before hw lt.le (by omega)) ?_
    rw [e,e]
    exact before hv ge (by omega)
  have fid : f = id := le_antisymm mono.le_id mono.id_le
  funext i
  have r : w.r i = v.r i := by rw [e,fid]; rfl
  rw [← w.read_fin, ← v.read_fin]
  exact Prod.ext (same (on_trace hw i) (by rw [r]; exact on_trace hv i)) r

end Path

end Scene
end BSD.P5.Long

end OAI.NumberTheory.BirchSwinnertonDyer
