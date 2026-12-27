module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Lattice
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape

namespace Rest

open SharedCat Set

variable {L : Type*} [CompleteLattice L]

def shade (D : ℝ) (P A : ℝ → L) (r : ℝ → ℝ) : L :=
  ⨆ d ∈ Icc 0 D, A (r d) ⊓ P d

def run (η t a d : ℝ) : ℝ :=
  min a (max (t - d / η) 0)

def cap (D : ℝ) (P A : ℝ → L) (η t a : ℝ) : L :=
  shade D P A (run η t a)

/-- Rectangle setup, with length being area times m. P is prefix. -/
structure Grid [MetricSpace L] [LengthLattice L] (D : ℝ) (P A : ℝ → L) (H m : ℝ) :
    Prop where
  d_nonneg : 0 ≤ D
  start : P 0 = ⊥
  full : P D = ⊤
  pm : MonotoneOn P (Icc 0 D)
  mono : MonotoneOn A (Icc 0 H)
  nonneg : 0 ≤ m
  rect : ∀ {x}, x ∈ Icc 0 H → ∀ {d}, d ∈ Icc 0 D → size (A x ⊓ P d) = m*x*d

open Filter MeasureTheory intervalIntegral in
private lemma integral_eq {D m : ℝ} (hD : 0 ≤ D) (hm : 0 ≤ m)
    {F r : ℝ → ℝ} (hr : Antitone r)
    (h : ∀ u v, 0 ≤ u → u ≤ v → v ≤ D →
      F v - F u ∈ Icc (m * r v * (v-u)) (m * r u * (v-u))) :
    F D - F 0 = m * ∫ x in (0:ℝ)..D, r x := by
  have aux (n : ℕ) (u v : ℝ) (hu : 0 ≤ u) (hle : u ≤ v) (hv : v ≤ D) :
      |F v - F u - m * ∫ x in u..v, r x| ≤ m * (r u - r v) * (v-u) / 2^n := by
    induction n generalizing u v with
    | zero =>
      have low := integral_mono_on (μ := volume) (f := fun _ => r v) hle
        intervalIntegrable_const hr.intervalIntegrable (fun _ hx => hr hx.2)
      have hi := integral_mono_on (μ := volume) (g := fun _ => r u) hle
        hr.intervalIntegrable intervalIntegrable_const (fun _ hx => hr hx.1)
      rw [intervalIntegral.integral_const, smul_eq_mul] at low hi
      obtain ⟨hlt,hgt⟩ := h u v hu hle hv
      rw [pow_zero, div_one, abs_le]
      constructor
      · linarith only [hlt,mul_le_mul_of_nonneg_left hi hm]
      · linarith only [hgt,mul_le_mul_of_nonneg_left low hm]
    | succ n ih =>
      let w := (u+v)/2
      have huw : u ≤ w := by dsimp [w]; linarith only [hle]
      have hwv : w ≤ v := by dsimp [w]; linarith only [hle]
      rw [← integral_add_adjacent_intervals (b := w) hr.intervalIntegrable hr.intervalIntegrable,
        add_comm (∫ x in u..w, r x), mul_add, ← sub_add_sub_cancel (F v) (F w) (F u),
        add_sub_add_comm]
      refine (abs_add_le ..).trans ((add_le_add
        (ih w v (hu.trans huw) hwv hv) (ih u w hu huw (hwv.trans hv))).trans_eq ?_)
      rw [pow_succ]
      dsimp [w]
      ring
  have := ge_of_tendsto' (tendsto_const_nhds.div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)))
    (fun n => aux n 0 D le_rfl hD le_rfl)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp this)

variable {D : ℝ} {P A : ℝ → L} {r : ℝ → ℝ}

lemma le_shade {d} (hd : d ∈ Icc 0 D) : A (r d) ⊓ P d ≤ shade D P A r :=
  le_iSup₂_of_le d hd le_rfl

lemma run_anti {η t a : ℝ} (hη : 0 < η) : Antitone (run η t a) :=
  fun _ _ h => min_le_min le_rfl (max_le_max
    (sub_le_sub_left (div_le_div_of_nonneg_right h hη.le) _) le_rfl)

lemma run_mem {η t a H : ℝ} (ha : a ∈ Icc 0 H) (d) : run η t a d ∈ Icc 0 H :=
  ⟨le_min ha.1 (le_max_right _ _), (min_le_left ..).trans ha.2⟩

namespace Grid
variable [MetricSpace L] [LengthLattice L]

private lemma inc {X Y U V : L} (h : U ≤ V) (hxy : X ⊓ V ≤ Y ⊔ U) :
    size (X ⊓ V) - size (X ⊓ U) ≤ size (Y ⊓ V) - size (Y ⊓ U) := by
  have le' : X ⊓ V ⊔ U ≤ Y ⊓ V ⊔ U := by
    apply sup_le _ le_sup_right
    rw [inf_comm Y, inf_sup_assoc_of_le _ h]
    exact le_inf inf_le_right hxy
  have f (Z : L) := size_inf_add_size_sup (Z ⊓ V) U
  simp only [inf_assoc, inf_eq_right.mpr h] at f
  linarith only [f X, f Y, size_mono le']

variable {H m : ℝ} (g : Grid D P A H m)
include g

lemma shade_le_sup (hr : Antitone r) (hb : ∀ d, r d ∈ Icc 0 H) (d) (hd : d ∈ Icc 0 D) :
    shade D P A r ≤ A (r d) ⊔ P d := by
  apply iSup₂_le
  intro e he
  rcases le_total d e with h|h
  · exact le_sup_of_le_left (inf_le_left.trans (g.mono (hb _) (hb _) (hr h)))
  · exact le_sup_of_le_right (inf_le_right.trans (g.pm he hd h))

private lemma area (hr : Antitone r) (hb : ∀ d, r d ∈ Icc 0 H) {X : L}
    (lo : shade D P A r ≤ X) (hi : ∀ d ∈ Icc 0 D, X ≤ A (r d) ⊔ P d) :
    size X = m * ∫ d in (0:ℝ)..D, r d := by
  convert integral_eq g.d_nonneg g.nonneg (F := fun d => size (X ⊓ P d)) hr ?_ using 1
  · simp [g.start,g.full]
  intro u v hu huv hv
  have i : u ∈ Icc 0 D := ⟨hu,huv.trans hv⟩
  have j : v ∈ Icc 0 D := ⟨hu.trans huv,hv⟩
  constructor
  · rw [mul_sub, ← g.rect (hb _) j, ← g.rect (hb _) i]
    exact inc (g.pm i j huv) (le_sup_of_le_left ((le_shade j).trans lo))
  · rw [mul_sub, ← g.rect (hb _) j, ← g.rect (hb _) i]
    exact inc (g.pm i j huv) (inf_le_left.trans (hi u i))

lemma size_shade (hr : Antitone r) (hb : ∀ d, r d ∈ Icc 0 H) :
    size (shade D P A r) = m * ∫ d in (0:ℝ)..D, r d :=
  g.area hr hb le_rfl (g.shade_le_sup hr hb)

lemma le_shade_of_sup (hr : Antitone r) (hb : ∀ d, r d ∈ Icc 0 H) {X : L}
    (hi : ∀ d ∈ Icc 0 D, X ≤ A (r d) ⊔ P d) : X ≤ shade D P A r := by
  apply sup_eq_left.mp
  refine (eq_of_le_of_size_eq le_sup_left ?_).symm
  rw [g.size_shade hr hb]
  exact (g.area hr hb le_sup_left
    (fun d hd => sup_le (g.shade_le_sup hr hb d hd) (hi d hd))).symm

lemma start_age (h : 0 ≤ H) : A 0 = ⊥ := by
  refine (eq_of_le_of_size_eq bot_le ?_).symm
  simpa [g.full] using (g.rect (x := 0) ⟨le_rfl,h⟩ (d := D) ⟨g.d_nonneg,le_rfl⟩).symm

variable {η t a b : ℝ}

lemma rect_le_cap (ha : a ∈ Icc 0 H)
    {x d : ℝ} (hx : 0 ≤ x) (hxa : x ≤ a) (hd : d ∈ Icc 0 D)
    (h : x ≤ t - d / η) :
    A x ⊓ P d ≤ cap D P A η t a :=
  (inf_le_inf
    (g.mono ⟨hx,hxa.trans ha.2⟩ (run_mem ha d) (le_min hxa (le_max_of_le_left h)))
    le_rfl).trans (le_shade hd)

lemma cap_le (ha : a ∈ Icc 0 H) {X : L}
    (h : ∀ x, 0 < x → x ≤ a → ∀ d ∈ Icc 0 D,
      x ≤ t - d / η → A x ⊓ P d ≤ X) :
    cap D P A η t a ≤ X := by
  apply iSup₂_le
  intro d hd
  rcases (run_mem (η := η) (t := t) ha d).1.eq_or_lt with hz | hz
  · rw [← hz, g.start_age (ha.1.trans ha.2), bot_inf_eq]
    exact bot_le
  · refine h _ hz (min_le_left ..) d hd ?_
    exact (le_max_iff.mp (min_le_right ..)).resolve_right (not_le.mpr hz)

lemma cap_le_age (ha : a ∈ Icc 0 H) : cap D P A η t a ≤ A a :=
  g.cap_le ha (fun _ hx hx' _ _ _ =>
    inf_le_left.trans (g.mono ⟨hx.le,hx'.trans ha.2⟩ ha hx'))

lemma cap_clip (hη : 0 < η) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ H) :
    cap D P A η t b ⊓ A a = cap D P A η t a := by
  have i : a ∈ Icc 0 H := ⟨ha,hab.trans hb⟩
  have j : b ∈ Icc 0 H := ⟨ha.trans hab,hb⟩
  apply le_antisymm
  · apply g.le_shade_of_sup (run_anti hη) (run_mem i)
    intro d hd
    rcases le_total a (max (t - d / η) 0) with h|h
    · unfold run
      rw [min_eq_left h]
      exact le_sup_of_le_left inf_le_right
    · rw [show run η t a d = run η t b d from
        (min_eq_right h).trans (min_eq_right (h.trans hab)).symm]
      exact inf_le_left.trans (g.shade_le_sup (run_anti hη) (run_mem j) d hd)
  · exact le_inf (g.cap_le i fun _ hx hx' _ hd =>
      g.rect_le_cap j hx.le (hx'.trans hab) hd) (g.cap_le_age i)

end Grid

/-- Comparison on every subinterval of short enough duration. -/
def Cross (D : ℝ) (P A B : ℝ → L) (H η : ℝ) : Prop :=
  ∀ d e, 0 ≤ d → d < e → e ≤ D →
    ∀ x y, 0 ≤ x → x ≤ y → y ≤ H → e - d ≤ η * (y-x) →
      A x ⊓ P e ≤ B y ⊔ P d

variable {H m m' η t a : ℝ}

lemma Grid.cap_cross [MetricSpace L] [LengthLattice L]
    (g : Grid D P A H m) {B : ℝ → L} (j : Grid D P B H m')
    (hη : 0 < η) (ht : t ≤ H) (ha : a ∈ Icc 0 H) (c : Cross D P A B H η) :
    cap D P A η t a ≤ cap D P B η t H := by
  apply g.cap_le ha
  intro x hx _ e he h
  have hi : H ∈ Icc 0 H := ⟨ha.1.trans ha.2,le_rfl⟩
  apply j.le_shade_of_sup (run_anti hη) (run_mem hi)
  intro d hd
  rcases le_or_gt e d with hed|hde
  · exact le_sup_of_le_right (inf_le_right.trans (g.pm he hd hed))
  have hr : t - d / η ≤ run η t H d :=
    le_min ((sub_le_self _ (div_nonneg hd.1 hη.le)).trans ht) (le_max_left ..)
  apply c d e hd.1 hde he.2 _ _ hx.le
    (h.trans ((sub_le_sub_left (div_le_div_of_nonneg_right hde.le hη.le) _).trans hr))
    (min_le_left ..)
  rw [← div_le_iff₀' hη, sub_div]
  linarith only [h,hr]

open intervalIntegral in
lemma integral_run (hη : 0 < η) (ha : 0 ≤ a) (ht : a ≤ t) (hD : η*t ≤ D) :
    ∫ d in (0:ℝ)..D, run η t a d = η * a * (t - a/2) := by
  have h₁ : EqOn (run η t a) (fun _ => a) (uIcc 0 (η*(t-a))) := by
    rw [uIcc_of_le (mul_nonneg hη.le (sub_nonneg.mpr ht))]
    intro d hd
    exact min_eq_left (le_max_of_le_left
      (le_sub_comm.mp ((div_le_iff₀' hη).mpr hd.2)))
  have h₂ : EqOn (run η t a) (fun d => t - d / η) (uIcc (η*(t-a)) (η*t)) := by
    rw [uIcc_of_le (mul_le_mul_of_nonneg_left (sub_le_self _ ha) hη.le)]
    intro d hd
    rw [run,max_eq_left (sub_nonneg.mpr ((div_le_iff₀' hη).mpr hd.2))]
    exact min_eq_right (sub_le_comm.mp ((le_div_iff₀' hη).mpr hd.1))
  have h₃ : EqOn (run η t a) (fun _ => 0) (uIcc (η*t) D) := by
    rw [uIcc_of_le hD]
    intro d hd
    rw [run,max_eq_right (sub_nonpos.mpr ((le_div_iff₀' hη).mpr hd.1))]
    exact min_eq_right ha
  have hi (x y) : IntervalIntegrable (run η t a) MeasureTheory.volume x y :=
    (run_anti hη).intervalIntegrable
  rw [← integral_add_adjacent_intervals (hi 0 (η*t)) (hi _ D),
    ← integral_add_adjacent_intervals (hi 0 (η*(t-a))) (hi _ (η*t)),
    integral_congr h₁, integral_congr h₂, integral_congr h₃,
    integral_sub intervalIntegrable_const
      ((continuous_id'.div_const η).intervalIntegrable _ _),
    integral_div, integral_id]
  simp only [integral_const, smul_eq_mul]
  field_simp
  ring

lemma Grid.size_cap [MetricSpace L] [LengthLattice L]
    (g : Grid D P A H m) (hη : 0 < η) (ha : a ∈ Icc 0 H)
    (ht : a ≤ t) (hD : η*t ≤ D) :
    size (cap D P A η t a) = m * (η * a * (t - a/2)) := by
  rw [cap,g.size_shade (run_anti hη) (run_mem ha), integral_run hη ha.1 ht hD]

end Rest


namespace Rest
open Set SharedCat

variable {ι : Type*}

private lemma width {s : Finset ι} {η a g : ι → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hη : ∀ i ∈ s, 0 < η i) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hg : ∀ i ∈ s, η i * g i =
      ∑ j ∈ s, if η i < η j then 0 else η j * a j) :
    let r j := run (η j) (g j) (a j) d
    ∑ j ∈ s, η j * (a j - r j) ≤ d := by
  intro r
  have hr (j) (hj : j ∈ s) : 0 ≤ r j := le_min (ha j hj) (le_max_right ..)
  let low := s.filter (fun j => r j < a j)
  by_cases h : low.Nonempty
  swap
  · refine le_trans (Finset.sum_nonpos (fun j hj => mul_nonpos_of_nonneg_of_nonpos
      (hη j hj).le (sub_nonpos.mpr ?_))) hd
    exact le_of_not_gt fun e => h ⟨j,Finset.mem_filter.mpr ⟨hj,e⟩⟩
  obtain ⟨k,hk,hm⟩ := Finset.exists_max_image low η h
  obtain ⟨hk,hk'⟩ := Finset.mem_filter.mp hk
  have hi : η k * r k ≤ η k * g k - ∑ j ∈ s, η j * (a j - r j) := by
    rw [hg k hk, ← Finset.sum_sub_distrib]
    apply le_trans _ (Finset.single_le_sum _ hk)
    · rw [_root_.ite_eq_right (lt_irrefl _)]
      exact le_of_eq (by ring)
    intro j hj
    split
    · rename_i hij
      have eq : a j ≤ r j := le_of_not_gt fun e =>
        (hm j (Finset.mem_filter.mpr ⟨hj,e⟩)).not_gt hij
      exact sub_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hη j hj).le (sub_nonpos.mpr eq))
    · rw [← mul_sub, sub_sub_cancel]
      exact mul_nonneg (hη j hj).le (hr j hj)
  have hclip : g k - d / η k ≤ r k :=
    (le_max_left ..).trans (le_min ((min_lt_iff.mp hk').resolve_left (lt_irrefl _)).le le_rfl)
  linarith only [hi,(le_div_iff₀' (hη k hk)).mp (sub_le_comm.mp hclip)]

variable {L : Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L]

private lemma deficit_mono {s : Finset ι} {f g : ι → L} (h : ∀ i ∈ s, f i ≤ g i) :
    ∑ i ∈ s, size (f i) - size (s.sup f) ≤
      ∑ i ∈ s, size (g i) - size (s.sup g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hi' := h i (Finset.mem_insert_self ..)
    have hs := fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi,Finset.sum_insert hi,Finset.sup_insert,Finset.sup_insert]
    linarith only [ih hs,size_inf_add_size_sup (f i) (s.sup f),size_inf_add_size_sup (g i) (s.sup g),
      size_mono (inf_le_inf hi' (Finset.sup_mono_fun hs))]

private lemma cap_le_shade {D H m : ℝ} {P B : ℝ → L} (j : Grid D P B H m)
    {η t : ℝ} {r : ℝ → ℝ} (hb : ∀ d, r d ∈ Icc 0 H)
    (h : ∀ d, 0 ≤ d → t - d / η ≤ r d) :
    cap D P B η t H ≤ shade D P B r := by
  apply j.cap_le ⟨(hb 0).1.trans (hb 0).2,le_rfl⟩
  intro x hx hx' d hd hr
  exact (inf_le_inf
    (j.mono ⟨hx.le,hx'⟩ (hb d) (hr.trans (h d hd.1))) le_rfl).trans (le_shade hd)

variable {s : Finset ι} {η a : ι → ℝ} {H D : ℝ}

private lemma polygon
    (hη : ∀ i ∈ s, 0 < η i) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hh : ∑ i ∈ s, a i ≤ H) (hd : ∑ i ∈ s, η i * a i ≤ D) :
    ∃ (r : ℝ → ℝ) (t : ι → ℝ),
      Antitone r ∧ (∀ d, r d ∈ Icc 0 H) ∧
      (∀ i ∈ s, a i ≤ t i ∧ t i ≤ H ∧ η i * t i ≤ D ∧
        ∀ d, 0 ≤ d → t i - d / η i ≤ r d) ∧
      (∑ i ∈ s, η i * a i * (t i - a i / 2)) - (∫ d in (0:ℝ)..D, r d) =
        ∑ i ∈ s, ∑ j ∈ s, if η i < η j then η i * a i * a j else 0 := by
  let g (i : ι) := (∑ j ∈ s, if η i < η j then 0 else η j * a j) / η i
  let t (i : ι) := g i + ∑ j ∈ s, if η i < η j then a j else 0
  have hg (i) (hi : i ∈ s) :
      η i * g i = ∑ j ∈ s, if η i < η j then 0 else η j * a j :=
    mul_div_cancel₀ _ (hη i hi).ne'
  have ht (i) (hi : i ∈ s) :
      η i * t i = ∑ j ∈ s, min (η i) (η j) * a j := by
    rw [show t i = _ from rfl, mul_add, hg i hi, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split
    · rename_i h; rw [min_eq_left h.le, zero_add]
    · rename_i h; rw [min_eq_right (le_of_not_gt h), mul_zero, add_zero]
  have hag (i) (hi : i ∈ s) : a i ≤ g i := by
    apply le_of_mul_le_mul_left _ (hη i hi)
    rw [hg i hi]
    refine le_trans ?_ (Finset.single_le_sum (fun j hj =>
      ite_nonneg (le_refl _) (mul_nonneg (hη j hj).le (ha j hj))) hi)
    rw [_root_.ite_eq_right (lt_irrefl _)]
  have hgt (i) : g i ≤ t i :=
    le_add_of_nonneg_right (Finset.sum_nonneg (fun j hj => ite_nonneg (ha j hj) le_rfl))
  have hd' (i) (hi : i ∈ s) : η i * t i ≤ D := by
    rw [ht i hi]
    exact le_trans (Finset.sum_le_sum (fun j hj =>
      mul_le_mul_of_nonneg_right (min_le_right ..) (ha j hj))) hd
  let f i := run (η i) (g i) (a i)
  have hf (i) (hi : i ∈ s) := run_mem (η := η i) (t := g i)
    (H := a i) (a := a i) ⟨ha i hi,le_rfl⟩
  refine ⟨fun d => ∑ i ∈ s, f i d, t,
    fun _ _ h => Finset.sum_le_sum (fun i hi => run_anti (hη i hi) h),
    fun d => ⟨Finset.sum_nonneg (fun i hi => (hf i hi d).1),
      le_trans (Finset.sum_le_sum (fun i hi => (hf i hi d).2)) hh⟩,
    fun i hi => ⟨(hag i hi).trans (hgt i),?_,hd' i hi,?_⟩,?_⟩
  · refine le_trans (le_of_mul_le_mul_left ?_ (hη i hi)) hh
    rw [ht i hi,Finset.mul_sum]
    exact Finset.sum_le_sum (fun j hj =>
      mul_le_mul_of_nonneg_right (min_le_left ..) (ha j hj))
  · intro d h0
    rw [sub_le_comm, le_div_iff₀' (hη i hi), mul_sub, ht i hi, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine le_trans ?_ (width h0 hη ha hg)
    apply Finset.sum_le_sum
    intro j hj
    exact (sub_le_sub le_rfl
      (mul_le_mul_of_nonneg_right (min_le_left (η i) (η j)) (hf j hj d).1)).trans
      (le_trans (le_of_eq (mul_sub ..).symm)
        (mul_le_mul_of_nonneg_right (min_le_right ..) (sub_nonneg.mpr (hf j hj d).2)))
  · rw [intervalIntegral.integral_finsetSum (fun i hi =>
      (run_anti (hη i hi)).intervalIntegrable), ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [integral_run (hη i hi) (ha i hi) (hag i hi)
        ((mul_le_mul_of_nonneg_left (hgt i) (hη i hi).le).trans (hd' i hi)),
      ← mul_sub, sub_sub_sub_cancel_right, show t i = _ from rfl,
      add_sub_cancel_left, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    split
    · rfl
    · rw [mul_zero]

/-- Many-packet area gain. Each packet crosses into a single common family
with its individual rate. Charge pairs with strictly different rates. -/
lemma deficit {m : ℝ} {P B : ℝ → L} {A : ι → ℝ → L}
    (hη : ∀ i ∈ s, 0 < η i) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hh : ∑ i ∈ s, a i ≤ H) (hd : ∑ i ∈ s, η i * a i ≤ D)
    (j : Grid D P B H m) (g : ∀ i ∈ s, Grid D P (A i) H m)
    (c : ∀ i ∈ s, Cross D P (A i) B H (η i)) :
    m * (∑ i ∈ s, ∑ k ∈ s, if η i < η k then η i * a i * a k else 0) ≤
      (∑ i ∈ s, size (A i (a i))) - size (s.sup fun i => A i (a i)) := by
  obtain ⟨r,t,hr,hb,ht,he⟩ := polygon hη ha hh hd
  have h (i) (hi : i ∈ s) : a i ∈ Icc 0 H :=
    ⟨ha i hi,(ht i hi).1.trans (ht i hi).2.1⟩
  rw [← he, mul_sub, ← j.size_shade hr hb]
  let f i := cap D P (A i) (η i) (t i) (a i)
  refine le_trans ?_ (deficit_mono (f := f)
    (fun i hi => (g i hi).cap_le_age (h i hi)))
  refine sub_le_sub ?_ (size_mono (Finset.sup_le (fun i hi =>
    ((g i hi).cap_cross j (hη i hi) (ht i hi).2.1 (h i hi) (c i hi)).trans
      (cap_le_shade j hb (ht i hi).2.2.2))))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i hi =>
    ((g i hi).size_cap (hη i hi) (h i hi) (ht i hi).1 (ht i hi).2.2.1).symm.le)

end Rest
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape
