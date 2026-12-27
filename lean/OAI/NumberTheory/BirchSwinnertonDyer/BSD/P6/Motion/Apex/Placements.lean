module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Apex.Actions
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Pixel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Compose
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Growth

/-!
Placement region with coordinates log length and normalized lefts;
pairs mask-motion using the pixels of the transport test.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Apex
open Filter Real _root_.CategoryTheory CategoryTheory P2 P3 Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound
open scoped ENNReal Topology

namespace Floor

variable {n : ℕ} {x y : Zone (n+1)}

def len (x : Zone (n+1)) : ℝ := exp (x 0)

def left (x : Zone (n+1)) (i : Fin n) : ℝ := x i.succ * len x

def region (n : ℕ) : Set (Zone (n+1)) :=
  {x | len x < 1 ∧ ∀ i, 0 < left x i ∧ left x i + len x < 1}

theorem isOpen : IsOpen (region n) := by
  simp only [region, _root_.Set.ofPred_and, _root_.Set.ofPred_forall]
  unfold left len
  refine (isOpen_lt ?_ ?_).inter (isOpen_iInter_of_finite fun i =>
    (isOpen_lt ?_ ?_).inter (isOpen_lt ?_ ?_)) <;> fun_prop

theorem nonempty : (region n).Nonempty := by
  refine ⟨Fin.cons (log (1/3)) (fun _ => 1), ?_⟩
  simp only [region, _root_.Set.mem_ofPred_eq, left, len, Fin.cons_zero, exp_log (by norm_num :
    (0:ℝ) < 1/3), Fin.cons_succ]
  norm_num

def motion (a : ℝ) (c : Fin n → ℝ) (x : Zone (n+1)) : Zone (n+1) :=
  Fin.cons (x 0 + log a) (fun i => x i.succ + (a⁻¹-1) * c i * exp (-x 0))

variable {a r b : ℝ} {c : Fin n → ℝ}

lemma motion_one : motion 1 c = id := by
  funext x i
  cases i using Fin.cases <;> simp [motion]

lemma triangular : Triangular (motion a c) := by
  intro x y i
  cases i using Fin.cases
  · simp [motion]
  intro h
  simp [motion, h _ (Fin.succ_pos _)]

lemma motion_len (ha : 0 < a) : len (motion a c x) = a * len x := by
  simp [motion, len, exp_add, exp_log ha, mul_comm]

lemma motion_left (ha : 0 < a) (i : Fin n) :
    left (motion a c x) i = a * left x i + (1-a) * c i := by
  rw [left, motion_len ha]
  simp only [left, len, motion, Fin.cons_succ, exp_neg]
  field_simp

lemma maps (ha : a ∈ Set.Ioc 0 1) (hc : c ∈ Set.Icc 0 1) (hx : x ∈ region n) :
    motion a c x ∈ region n := by
  refine ⟨?_, fun i => ?_⟩
  · rw [motion_len ha.1]
    simpa using (mul_lt_mul_of_pos_left hx.1 ha.1).trans_le (by simpa using ha.2)
  · rw [motion_left ha.1, motion_len ha.1]
    have hu : (1 - a) * c i ≤ 1 - a :=
      mul_le_of_le_one_right (sub_nonneg.mpr ha.2) (hc.2 i)
    exact ⟨add_pos_of_pos_of_nonneg (mul_pos ha.1 (hx.2 i).1)
      (mul_nonneg (sub_nonneg.mpr ha.2) (hc.1 i)),
      by linarith [mul_lt_mul_of_pos_left (hx.2 i).2 ha.1]⟩

lemma tours (hb : 0 < b) (S : Set (Zone (n+1))) (hS : S ⊆ region n) (hs : IsCompact S) :
    ∃ T ⊆ region n, IsCompact T ∧
      ∀ a ∈ Set.Icc b 1, ∀ c ∈ Set.Icc 0 1, Set.MapsTo (motion a c) S T := by
  refine ⟨(fun z => motion z.1 z.2.1 z.2.2) '' (Set.Icc b 1 ×ˢ Set.Icc 0 1 ×ˢ S),
    ?_, (isCompact_Icc.prod (isCompact_Icc.prod hs)).image_of_continuousOn ?_,
    fun a ha c hc x hx => ⟨(a,c,x),⟨ha,hc,hx⟩,rfl⟩⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact maps ⟨hb.trans_le hz.1.1,hz.1.2⟩ hz.2.1 (hS hz.2.2)
  · refine continuousOn_pi.mpr fun i => ?_
    cases i using Fin.cases <;> simp only [motion, Fin.cons_zero, Fin.cons_succ]
    all_goals fun_prop (disch := exact fun z hz => (hb.trans_le hz.1.1).ne')

private lemma exp_bound {s t D : ℝ} (h : s-t ≤ D) :
    exp s - exp t ≤ exp s * D := by
  have ht := add_one_le_exp (t-s)
  rw [exp_sub, le_div_iff₀ (exp_pos _)] at ht
  linarith [mul_le_mul_of_nonneg_left h (exp_pos s).le]

private lemma neg_exp_bound (hx : ‖x‖ ≤ r) :
    exp (-x 0) - exp (-y 0) ≤ exp r * dist x y := by
  have h₁ : -x 0 ≤ r := (neg_le_abs _).trans ((norm_le_pi_norm x 0).trans hx)
  have h₂ : -x 0 - -y 0 ≤ dist x y := by
    linarith [neg_le_abs (x 0 - y 0), show |x 0-y 0| ≤ _ from dist_le_pi_dist x y 0]
  exact (exp_bound h₂).trans (by gcongr)

lemma lip (hb : 0 < b) (ha : a ∈ Set.Icc b 1) (hc : c ∈ Set.Icc 0 1)
    (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    dist (motion a c x) (motion a c y) ≤ (1 + b⁻¹ * exp r) * dist x y := by
  have he : |exp (-x 0) - exp (-y 0)| ≤ exp r * dist x y := by
    refine abs_sub_le_iff.mpr ⟨neg_exp_bound hx, ?_⟩
    rw [dist_comm]; exact neg_exp_bound hy
  refine (dist_pi_le_iff (by positivity)).mpr fun i => ?_
  rw [add_mul, one_mul, mul_assoc]
  cases i using Fin.cases with
  | zero =>
    simp only [motion, Fin.cons_zero, dist_add_right]
    exact le_add_of_le_of_nonneg (dist_le_pi_dist _ _ _) (by positivity)
  | succ i =>
    have h₁ : 0 ≤ a⁻¹ - 1 := sub_nonneg.mpr (one_le_inv₀ (hb.trans_le ha.1) |>.mpr ha.2)
    have h₂ : |(a⁻¹ - 1) * c i| ≤ b⁻¹ := by
      rw [abs_of_nonneg (mul_nonneg h₁ (hc.1 i))]
      exact (mul_le_of_le_one_right h₁ (hc.2 i)).trans
        ((sub_le_self _ zero_le_one).trans (inv_anti₀ hb ha.1))
    simp only [motion, Fin.cons_succ]
    refine (dist_add_add_le ..).trans (add_le_add (dist_le_pi_dist _ _ _) ?_)
    rw [Real.dist_eq, ← mul_sub, abs_mul]
    exact mul_le_mul h₂ he (abs_nonneg _) (by positivity)

private lemma len_diff :
    len x - len y ≤ len x * dist x y :=
  exp_bound ((le_abs_self _).trans (dist_le_pi_dist x y 0))

private lemma left_diff (hx : x ∈ region n) (hy : y ∈ region n) (i : Fin n) :
    left x i - left y i ≤ dist x y := by
  have hp : 0 ≤ x i.succ := nonneg_of_mul_nonneg_left (hx.2 i).1.le (exp_pos _)
  calc
    _ = x i.succ * (len x - len y) + (x i.succ - y i.succ) * len y := by
      unfold left; ring
    _ ≤ (1 - len y) * dist x y + dist x y * len y := by
      refine add_le_add ?_ (mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans (dist_le_pi_dist x y i.succ)) (exp_pos _).le)
      rcases le_total (len x) (len y) with h|h
      · exact (mul_nonpos_of_nonneg_of_nonpos hp (sub_nonpos.mpr h)).trans
          (mul_nonneg (sub_nonneg.mpr hy.1.le) dist_nonneg)
      refine (mul_le_mul_of_nonneg_left len_diff hp).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (show left x i ≤ _ by linarith [(hx.2 i).2]) dist_nonneg
    _ = _ := by ring

lemma len_close (hx : x ∈ region n) (hy : y ∈ region n) :
    |len x - len y| ≤ dist x y :=
  abs_sub_le_iff.mpr ⟨len_diff.trans (mul_le_of_le_one_left dist_nonneg hx.1.le), by
    rw [dist_comm]; exact len_diff.trans (mul_le_of_le_one_left dist_nonneg hy.1.le)⟩

lemma left_close (hx : x ∈ region n) (hy : y ∈ region n) (i : Fin n) :
    |left x i - left y i| ≤ dist x y :=
  abs_sub_le_iff.mpr ⟨left_diff hx hy i, by rw [dist_comm]; exact left_diff hy hx i⟩

end Floor
open Floor

variable {A : Finset ℝ}

def order (A : Finset ℝ) : A ≃ Fin A.card := A.equivFin

abbrev Room (A : Finset ℝ) := Zone (A.card+1)

variable {x y : Room A}

def legal (hx : x ∈ region A.card) : Place where
  logLen := x 0
  left i := if h : i ∈ A then left x (order A ⟨i,h⟩) else (1 - len x)/2
  nonneg i := by split; exact (hx.2 _).1.le; linarith [hx.1]
  upper i := by
    change _ + len x ≤ 1
    split; exact (hx.2 _).2.le; linarith [hx.1]

open Classical in
def place (A : Finset ℝ) (x : Room A) : Place :=
  if hx : x ∈ region A.card then legal hx else Place.full

lemma place_eq (hx : x ∈ region A.card) :
    place A x = legal hx := _root_.dite_eq_left hx

lemma occupant {D : Set (Room A)} (hD : D ⊆ region A.card) (hc : IsCompact D) :
    ∃ k ≥ (0 : ℝ), ∀ x : D, (place A x).cost ≤ k := by
  obtain ⟨b,h⟩ := (hc.image (f := fun x => -x 0) (by fun_prop)).bddAbove
  refine ⟨max b 0, le_max_right .., fun x => ?_⟩
  rw [place_eq (hD x.property)]
  exact le_max_of_le_left (h ⟨x,x.property,rfl⟩)

open Mask
variable {R : Realization} {C : ℝ}

def hub (p : Pixel R A C) : Fin A.card → ℝ :=
  fun i => p.center ((order A).symm i)

def shift (p : Pixel R A C) : Room A → Room A := motion p.slope (hub p)

lemma hub_mem (p : Pixel R A C) : hub p ∈ Set.Icc 0 1 :=
  ⟨fun _ => Arc.nonneg _, fun _ => Arc.l_le_one _⟩

lemma near (p : Pixel R A C) (hx : x ∈ region A.card) (hy : y ∈ region A.card)
    (h : Edge p.J (shift p) x y) : p.Near (place A x) (place A y) := by
  have ha : 0 < p.slope := p.t.band.slope.pos
  have ht := maps ⟨ha,p.t.band.lo_le⟩ (hub_mem p) hx
  rw [place_eq hx, place_eq hy]
  constructor
  · have := (len_close hy ht).trans h
    rw [motion_len ha] at this
    exact this
  · intro i hi
    have := (left_close hy ht (order A ⟨i,hi⟩)).trans h
    rw [motion_left ha] at this
    simpa [legal,hi,hub] using this

inductive Beat (R : Realization) (A : Finset ℝ) (C b : ℝ) (J : ℕ) :
    ∀ {U}, RealOp R U → (Room A → Room A) → Prop where
  | play (p : Pixel R A C) (lo : b ≤ p.slope) (level : p.J = J) :
      Beat R A C b J p.f (shift p)

variable {b : ℝ}

lemma identity (hC : 0 ≤ C) (hb : b ≤ 1) (J : ℕ) (U : R.sat.C) :
    Beat R A C b J (U := U) (𝟙 _) id := by
  let t : Test R (realAxes A) U :=
    ⟨1, Band.narrow_one, 𝟙 _, good_one fun _ _ m => sends_id (R.labels_mono m.one_le)⟩
  have hn : t.nom = 𝟙 _ := by
    refine run_ext fun a x hx => ?_
    rw [t.run_nom a hx, run_id a hx]
    exact run_id a (Subobject.part_mono (le_area R t.matches_base.src) hx)
  let p : Pixel R A C :=
    ⟨U, J, 𝟙 _, t, Band.thin_one (by positivity),
      by rw [hn]; exact (Category.comp_id _).trans (Category.id_comp _).symm,
      fun h hh => by rw [ocost_id _ (by positivity)]; exact bot_le⟩
  rw [← show shift p = id from motion_one]
  exact Beat.play p hb rfl

def ballet (R : Realization) (A : Finset ℝ) (hC : 0 ≤ C) (hb : b ∈ Set.Ioc 0 1) :
    Ballet R.W.arch (A.card+1) where
  region := region A.card
  isOpen := Floor.isOpen
  step := Beat R A C b
  ident := identity hC hb.2
  triangular := by rintro _ _ _ _ ⟨⟩; exact triangular
  lipschitz r _ := by
    have := hb.1
    refine ⟨1 + b⁻¹ * exp r, by positivity, ?_⟩
    rintro _ _ _ _ ⟨p,lo,_⟩ _ _ hx hy
    exact lip hb.1 ⟨lo,p.t.band.lo_le⟩ (hub_mem p) hx hy
  tours S hS hs := by
    obtain ⟨T,hT,ht,H⟩ := tours hb.1 S hS hs
    refine ⟨T,hT,ht,?_⟩
    rintro _ _ _ _ ⟨p,lo,_⟩
    exact H _ ⟨lo,p.t.band.lo_le⟩ _ (hub_mem p)
  tame := by
    refine ⟨Growth.const C * (1 + Growth.id), ?_⟩
    rintro _ _ _ _ ⟨p,_,rfl⟩ s hs
    have : 0 ≤ s := zero_le_one.trans hs
    simpa [rate, abs_of_nonneg hC, add_assoc, max_eq_right (add_nonneg (Nat.cast_nonneg _) this)]
      using p.tame s this

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Apex
