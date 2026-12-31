module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.PreSolution.ClearCut
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Kind
import Mathlib.Algebra.Order.Group.Lattice

/-!
# The model on the localization
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.PreSolution.Valid

open Filter

variable {R C T σ : Type} [CommRing R] [AddCommGroup C] [Lattice C]
    {s : PreSolution R C T σ} {B : T → C} {E : Set (Word T)} (hs : s.Valid B E)

include hs

theorem shift {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {x p n} (hx : s.In n a b p x) (k : ℕ) :
    s.In (k+n) a b p (s.d^k * x) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    refine ⟨?_,?_,?_⟩
    · simpa only [zero_add] using hs.above_mul le_rfl ha (hs.above_zero s.d) ih.1
    · simpa only [zero_add] using hs.below_mul le_rfl hb hs.d_lo ih.2.1
    · rw [show k.succ+n = 1+(k+n) by omega, add_nsmul,one_nsmul,add_left_comm p]
      exact hs.box_mul hs.d_box ih.2.2

theorem power_in (n : ℕ) :
    s.In (2^n) 0 0 0 (s.d^(2^n)) := by
  have pos : 0 < (2:ℕ)^n := pow_pos (by decide) _
  obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [e,pow_succ]
  apply hs.shift (n := 1) le_rfl le_rfl
  exact ⟨hs.above_zero _,hs.d_lo,by simpa using hs.d_box⟩

theorem term_in {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {t p}
    (ht : s.In (Term.weight t) a b p (s.numer t)) :
    ∀ᶠ n in atTop, s.In (2^n) a b p (s.rep (s.ofTerm t) n) := by
  filter_upwards [s.rep_term t, large t.weight] with n e hn
  rw [e]
  simpa only [Nat.sub_add_cancel hn] using hs.shift ha hb ht (2^n-t.weight)

theorem nonpos {a : ℝ} (ha : a ≤ 0) (x) : hs.knife a x = 0 := by
  apply s.ext
  filter_upwards [hs.rep_knife a x,s.rep_zero] with n e z
  rw [e,z,hs.cut_nonpos ha]

theorem low {a : ℝ} (ha : 0 < a) (x) :
    ∀ᶠ n in atTop, s.rep (hs.knife a x) n ∈ s.below a := by
  filter_upwards [hs.rep_knife a x] with n e
  rw [e]; exact hs.cut_lo ha _

theorem high {a : ℝ} (ha : 0 < a) (x) :
    ∀ᶠ n in atTop, s.rep (x - hs.knife a x) n ∈ s.above a := by
  filter_upwards [s.rep_sub x (hs.knife a x),hs.rep_knife a x] with n e f
  rw [e,f]; exact hs.cut_hi ha _

def spectrum : Spectrum s.Loc where
  cut := hs.knife
  cut_nonpos := hs.nonpos
  cut_cut a b x := by
    rcases le_total a b with h|h
    · rw [min_eq_left h]
      rcases le_or_gt a 0 with ha|ha
      · rw [hs.nonpos ha, hs.nonpos ha]
      · rw [eq_comm, ← sub_eq_zero, ← map_sub, hs.above_iff ha.le]
        exact (hs.high (ha.trans_le h) x).mono fun _ h' => hs.above_anti ha.le h h'
    · rw [min_eq_right h]
      rcases le_or_gt b 0 with hb|hb
      · rw [hs.nonpos hb, map_zero]
      · rw [hs.below_iff (hb.trans_le h)]
        exact (hs.low hb x).mono fun _ h' => hs.below_mono hb.le h h'
  cut_one ha := by
    rw [hs.below_iff ha]
    filter_upwards [s.rep_one] with n e
    rw [e]
    exact hs.below_mono le_rfl ha.le (hs.power_in n).2.1
  mul_below_pos {a b x y} ha hb hx hy := by
    rw [hs.below_iff (add_pos ha hb)]
    apply (succ_iff _).mp
    filter_upwards [s.rep_mul x y,(hs.below_iff ha _).mp hx,(hs.below_iff hb _).mp hy]
      with n e h g
    rw [e]; exact hs.below_mul ha.le hb.le h g
  mul_above_nonneg {a b x y} ha hb hx hy := by
    rw [hs.above_iff (add_nonneg ha hb)]
    apply (succ_iff _).mp
    filter_upwards [s.rep_mul x y,(hs.above_iff ha _).mp hx,(hs.above_iff hb _).mp hy]
      with n e h g
    rw [e]; exact hs.above_mul ha hb h g

theorem static {x} (hx : ∀ᶠ n in atTop, s.rep x n ∈ s.below 0) : hs.spectrum.Static x := by
  intro b y
  change hs.knife b (x*y) = x * hs.knife b y
  rcases le_or_gt b 0 with hb|hb
  · rw [hs.nonpos hb,hs.nonpos hb,mul_zero]
  calc
    _ = hs.knife b (x * hs.knife b y) := hs.spectrum.cut_mul_cut b x y |>.symm
    _ = _ := by
      rw [hs.below_iff hb]
      apply (succ_iff _).mp
      filter_upwards [s.rep_mul x (hs.knife b y), hx, hs.low hb y] with n e h g
      rw [e]
      simpa only [zero_add] using hs.below_mul le_rfl hb.le h g

variable [IsOrderedAddMonoid C]

def model : Model C T s.Loc where
  actor := s.locAtom
  B := {
    toSpectrum := hs.spectrum
    box := fun p => s.lift fun n => s.box (p + (2^n : ℕ) • s.shift)
    box_inf := fun p q => by
      ext x
      rw [AddSubgroup.mem_inf, mem_lift, mem_lift, mem_lift, ← eventually_and]
      apply eventually_congr
      filter_upwards with n
      rw [inf_add]
      exact ⟨fun h => ⟨hs.box_mono inf_le_left h,hs.box_mono inf_le_right h⟩,
        fun h => hs.box_inter h.1 h.2⟩
    one_mem := by
      rw [mem_lift]
      filter_upwards [s.rep_one] with n e
      rw [e]; exact (hs.power_in n).2.2
    cut_mem := by
      intro p x a
      rw [mem_lift,mem_lift]
      intro h
      filter_upwards [hs.rep_knife a x, h] with n e g
      change s.rep (hs.knife a x) n ∈ _
      rw [e]; exact hs.cut_box a g
    mul_mem := fun {p q _ _} => s.lift_mul (by
      intro n x y hx hy
      rw [pow_succ,mul_two,add_nsmul,add_add_add_comm p q]
      exact hs.box_mul hx hy) }

theorem eval_model (t) : hs.model.eval s.locVar t = s.ofTerm t := hs.eval t

theorem cut_model (a) : hs.model.B.cut a = hs.knife a := by rfl

theorem box {p x} : x ∈ hs.model.B.box p ↔
    ∀ᶠ n in atTop, s.rep x n ∈ s.box (p + (2^n : ℕ) • s.shift) :=
  s.mem_lift

theorem wire (I : Band) {p x} : x ∈ hs.model.B.wire I p ↔
    ∀ᶠ n in atTop, s.In (2^n) I.lo I.hi p (s.rep x n) := by
  rw [Budget.mem_wire,Spectrum.mem_part_iff,Spectrum.Below,Spectrum.Above,
    hs.cut_model,hs.cut_model,hs.above_iff I.lo_nonneg, hs.below_iff I.hi_pos, hs.box]
  simp only [In, eventually_and]
  exact ⟨fun ⟨⟨h,g⟩,f⟩ => ⟨g,h,f⟩, fun ⟨g,h,f⟩ => ⟨⟨h,g⟩,f⟩⟩

theorem valid {ι : Type} [Module ℝ C] {F : Frame ι C} {bits : Prop}
    (kill : ∀ i p, F.width i p < 0 → ∀ x ∈ s.box p, x=0)
    (shift : ∀ i, F.width i s.shift = 0)
    (idem : bits → ∀ x, x*x=x → hs.model.quiet x) :
    hs.model.Valid F B E bits := by
  have ha (t) : ∀ᶠ n in atTop, s.In (2^n) 0 0 (B t) (s.rep (s.locAtom t) n) :=
    hs.term_in le_rfl le_rfl (t := .atom t)
      ⟨hs.above_zero _,hs.atom_lo t,by simpa [numer] using hs.atom_box t⟩
  exact {
    reduced := hs.sq_loc
    kill := by
      intro i p hp x hx
      apply s.ext
      filter_upwards [hs.box.mp hx,s.rep_zero] with n h z
      rw [z]
      exact kill i _ (by rwa [map_add,map_nsmul,shift,smul_zero,add_zero]) _ h
    actor_mem := fun t => hs.box.mpr ((ha t).mono fun _ h => h.2.2)
    static := fun t => hs.static ((ha t).mono fun _ h => h.2.1)
    solves := fun _ h => s.equation_loc (hs.equation _ h)
    idem := idem }

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.PreSolution.Valid
