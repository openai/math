module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Etch
public import OAI.NumberTheory.Langlands.Digit.Rescale
public import OAI.NumberTheory.Langlands.Digit.RowAPI

/-!
# Stones: canonical packet choice
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Measurements Digit Real Filter Set
open scoped Topology

namespace Stone

def face (t : ℝ) (d : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < x then d (-Real.log x - t) else 0

variable {t : ℝ} {d : ℝ → ℝ}

lemma face_eq (h : ∀ u, 0 ≤ u → d u = 0) (x : ℝ) :
    face t d x = d (-Real.log (max (exp (-t)) x) - t) := by
  rcases le_total (exp (-t)) x with hx | hx
  · rw [face, ite_eq_left ((exp_pos _).trans_le hx),max_eq_right hx]
  rw [max_eq_left hx, Real.log_exp,h _ (by linarith)]
  by_cases hp : 0 < x
  · have hle := Real.log_le_log hp hx
    rw [Real.log_exp] at hle
    exact (ite_eq_left hp).trans (h _ (by linarith))
  exact ite_eq_right hp

private lemma log_diff {a x y : ℝ} (ha : 0 < a) (hx : a ≤ x) (hy : a ≤ y) :
    Real.log x - Real.log y ≤ a⁻¹ * |x-y| := by
  have xp := ha.trans_le hx
  have yp := ha.trans_le hy
  calc
    _ = Real.log (x/y) := (Real.log_div xp.ne' yp.ne').symm
    _ ≤ x/y - 1 := Real.log_le_sub_one_of_pos (by positivity)
    _ ≤ |x-y| / y := by
      rw [div_sub_one yp.ne']
      gcongr
      exact le_abs_self _
    _ ≤ _ := by rw [← div_eq_inv_mul]; gcongr


open scoped NNReal

private lemma face_lip (h : ∀ u, 0 ≤ u → d u = 0)
    (hl : ∃ K, LipschitzWith K d) (t : ℝ) :
    ∃ K, LipschitzWith K (face t d) := by
  obtain ⟨K,hd⟩ := hl
  let a := exp (-t)
  have hp : 0 < a := exp_pos _
  let c : ℝ≥0 := ⟨a⁻¹, by positivity⟩
  have l : LipschitzWith c (fun x => -Real.log (max a x) - t) := by
    refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
    rw [dist_sub_right,dist_neg_neg,Real.dist_eq]
    calc
      _ ≤ a⁻¹ * |max a x - max a y| := by
        rw [abs_sub_le_iff]
        refine ⟨log_diff hp (le_max_left ..) (le_max_left ..),?_⟩
        rw [abs_sub_comm]; exact log_diff hp (le_max_left ..) (le_max_left ..)
      _ ≤ _ := by
        change _ ≤ a⁻¹ * _
        gcongr
        rw [Real.dist_eq]
        rw [max_comm a x,max_comm a y]
        exact abs_max_sub_max_le_abs _ _ _
  rw [show face t d = d ∘ _ from funext (face_eq h)]
  exact ⟨_,hd.comp l⟩

variable {p : ℕ} [Fact p.Prime] {D : Type} [AddCommGroup D]
variable (t)

def liftRow (r : Row p D) : Row p D :=
  { r with depth := fun u => r.depth (u-t) }

def cut (rs : List (Row p D)) : DigitPacket p D :=
  ⟨-logP p + t, 0, rs.map (liftRow t)⟩


lemma depth (rs : List (Row p D)) (r : Row p D) :
    (cut t rs).depth (liftRow t r) = fun q => face t r.depth q.re := by
  funext q
  simp [cut, liftRow, DigitPacket.depth, face]

lemma rows_lift (rs : List (Row p D)) :
    rows (rs.map (liftRow t)) = octSlide t (rows rs) := by
  funext u
  ext x
  rw [octSlide,mem_rows_iff,mem_rows_iff,List.forall_mem_map]
  rfl

lemma lattice [Finite D] [PPower p D] [Digit.API] (rs : List (Row p D)) :
    (cut t rs).lattice = rescale t (rows rs) := by
  unfold DigitPacket.lattice cut rescale
  simp only [rows_lift]
  exact (physical p D).delta_zero _

structure Bevel (p : ℕ) (B : ℝ) (d : ℝ → ℝ) : Prop where
  lip : ∃ K, LipschitzWith K d
  nonneg : ∀ u, 0 ≤ d u
  bound : ∀ u, d u ≤ B
  support : ∀ u ∉ Ioo (-logP p) 0, d u = 0

structure Clear (B : ℝ) (rs : List (Row p D)) : Prop where
  nonneg : 0 ≤ B
  bevel : ∀ r ∈ rs, Bevel p B r.depth

variable {B B' : ℝ} {rs : List (Row p D)}

omit [Fact p.Prime] in
lemma Bevel.of_profile {c : Set ℝ} (h : Digit.Profile (-logP p) 0 B c d) :
    Bevel p B d where
  lip := h.lip
  nonneg := h.nonneg
  bound := h.bound
  support u hu := by obtain ⟨_,_,h1,h2⟩ := h.support; exact not_not.mp fun h => hu (h1 (h2 h))


omit [Fact p.Prime] in
lemma Bevel.lip_face (h : Bevel p B d) :
    ∃ K, LipschitzWith K (face t d) :=
  face_lip (fun u hu => h.support u (fun hx => hu.not_gt hx.2)) h.lip t

namespace Clear

variable (h : Clear B rs)
include h

lemma mono (hB : B ≤ B') : Clear B' rs where
  nonneg := h.nonneg.trans hB
  bevel r hr := { h.bevel r hr with bound := fun u => ((h.bevel r hr).bound u).trans hB }

lemma valid : (cut t rs).Valid where
  base_nonneg := le_rfl
  nonneg r hr u := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
    exact (h.bevel v hv).nonneg (u - t)
  bounded r hr := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
    exact ⟨_,fun u => (h.bevel v hv).bound (u - t)⟩
  support r hr u hu := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
    refine (h.bevel v hv).support (u - t) (fun hz => hu ?_)
    change u ∈ Ioc (-logP p+t) (-logP p+t+logP p)
    rw [show -logP p+t+logP p = 0+t by ring, ← octSlide_mem]
    exact Ioo_subset_Ioc_self hz
  isDepth r hr := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
    obtain ⟨_,hl⟩ := (h.bevel v hv).lip_face t
    rw [depth]
    exact ((hl.continuous.comp Complex.continuous_re).max (continuous_const (y := 0))).lowerSemicontinuous

lemma eventually_braced :
    ∀ᶠ s in atTop, Braced (cut t rs) (reach s) := by
  have hver : ∀ᶠ s in atTop, ∀ r ∈ rs, ∀ x y,
      face t r.depth x ≤ face t r.depth y + reach s * |x-y| := by
    refine (eventually_all_finite rs.finite_toSet).mpr fun r hr => ?_
    obtain ⟨K,hl⟩ := (h.bevel r hr).lip_face t
    filter_upwards [reach_top.eventually (eventually_ge_atTop (K : ℝ))] with s hs x y
    rw [add_comm, ← sub_le_iff_le_add]
    have ha := hl.dist_le_mul x y
    rw [Real.dist_eq, Real.dist_eq] at ha
    exact (le_abs_self _).trans (ha.trans (mul_le_mul_of_nonneg_right hs (abs_nonneg _)))
  refine hver.mono fun s hs => ⟨(reach_pos s).le, fun r hr => ?_⟩
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
  rw [depth]
  exact fun q q' => hs v hv q.re q'.re

lemma between : BetweenOn 0 B (rows rs) (-logP p) 0 := by
  have hb : BDepth 0 B (rows rs) (-logP p) 0 :=
    fun u _ => rows_between h.nonneg (fun r hr => (h.bevel r hr).bound u)
  simpa using hb.betweenOn le_rfl h.nonneg

lemma shell [Digit.API] [Finite D] [PPower p D] : IsShell (rows rs) := by
  refine rows_shell fun r hr => ?_
  have g := h.bevel r hr
  obtain ⟨_,hl⟩ := g.lip
  exact r.shell hl.continuous.measurable.aemeasurable
    (fun u _ => (abs_of_nonneg (g.nonneg u)).trans_le (g.bound u))

end Clear
end Stone
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
