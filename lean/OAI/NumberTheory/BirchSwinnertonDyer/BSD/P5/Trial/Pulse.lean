module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Desk.Can
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Error

/-!
# Pulse reduction

Use a prefix extension to reduce the width to `a`. Subtract extensions
on both short and long readings. The long residual on section inputs
lands in tail sections modulo the pulse error, by tail exactness.

This is also used to accumulate pulses, working towards an extension
of a full prefix (duration = width).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial

open _root_.CategoryTheory CategoryTheory Real BSD.Bound BSD.SharedCat
open scoped ENNReal

open Preadditive Set

variable {C : Type*} [Category* C] [Preadditive C] {K : Kit C}

theorem Kit.Fits.mono {v v' a p t : ℝ} {b : K.Bg}
    (h : K.Fits v b a p t) (hv : v ≤ v') :
    K.Fits v' b a p t :=
  have e := exp_le_exp.mpr hv
  ⟨h.cutoff.trans e, h.inv.trans e, h.bg.trans e, h.left.trans e, h.right.trans e⟩

namespace Kit

variable (K) (x : K.Axis) {p q r t z : ℝ}

-- Some strings of crops.
@[reassoc]
theorem shorten_shorten (h : q ≤ t) :
    K.crop x p z p t ≫ K.crop x p t p q = K.crop x p z p q :=
  (K.band x).crop_comp (inter_subset_right.trans (Ico_subset_Ico_right h))

@[reassoc]
theorem tail_tail (h : q ≤ r) :
    K.crop x r z q z ≫ K.crop x q z p z = K.crop x r z p z :=
  (K.band x).crop_comp (inter_subset_left.trans (Ico_subset_Ico_left h))

@[reassoc]
theorem tail_shorten :
    K.crop x q z p z ≫ K.crop x p z p t =
      K.crop x q z q t ≫ K.crop x q t p t := by
  trans K.crop x q z p t
  · exact (K.band x).crop_comp (fun _ hx => ⟨hx.2.1, hx.1.2⟩)
  · exact ((K.band x).crop_comp (fun _ hx => ⟨hx.1.1, hx.2.2⟩)).symm

/-- Residual for a prefix pulse E: subtract the extension and keep the tail.
Defined on readings through any `t`, to be used with `q ≤ t ≤ z`. -/
def residual (E : K.L x p q ⟶ K.L x p z) (t : ℝ) :
    K.L x p t ⟶ K.L x q t :=
  K.crop x p t q t - K.crop x p t p q ≫ E ≫ K.crop x p z q t

theorem residual_natural (E : K.L x p q ⟶ K.L x p z)
    (hqt : q ≤ t) :
    K.crop x p z p t ≫ K.residual x E t =
      K.residual x E z ≫ K.crop x q z q t := by
  have e₁ : K.crop x p z p t ≫ K.crop x p t q t = K.crop x p z q t :=
    (K.band x).crop_comp (fun _ hx => ⟨hx.1.1, hx.2.2⟩)
  have e₂ : K.crop x p z q z ≫ K.crop x q z q t = K.crop x p z q t :=
    (K.band x).crop_comp (fun _ hx => ⟨hx.2.1, hx.1.2⟩)
  simp only [residual, comp_sub, sub_comp, Category.assoc, e₁, e₂,
    shorten_shorten_assoc K x hqt]

theorem residual_triangle {E : K.L x p q ⟶ K.L x p z}
    (hp : p ≤ q) (hqt : q ≤ t) (hE : E ≫ K.crop x p z p q = 𝟙 _) :
    K.crop x p t p q ≫ E ≫ K.crop x p z p t +
      K.residual x E t ≫ K.crop x q t p t = 𝟙 _ := by
  have cut : K.crop x p t p q ≫ K.crop x p q p t +
      K.crop x p t q t ≫ K.crop x q t p t = 𝟙 _ := (K.band x).cut hp hqt
  have row : K.crop x p z p t = K.crop x p z p q ≫ K.crop x p q p t +
      K.crop x p z q t ≫ K.crop x q t p t := by
    have e : K.crop x p z p t ≫ K.crop x p t q t = K.crop x p z q t :=
      (K.band x).crop_comp (fun _ hx => ⟨hx.1.1, hx.2.2⟩)
    rw [← e, ← K.shorten_shorten x hqt, Category.assoc, Category.assoc, ← comp_add, cut,
      Category.comp_id]
  rw [row, comp_add, ← Category.assoc E, hE, Category.id_comp]
  simp only [residual, comp_add, sub_comp, Category.assoc]
  rw [← cut]; abel

theorem residual_triangle' {E : K.L x p q ⟶ K.L x p z}
    (hp : p ≤ q) (hq : q ≤ z) (hE : E ≫ K.crop x p z p q = 𝟙 _) :
    K.crop x p z p q ≫ E + K.residual x E z ≫ K.crop x q z p z = 𝟙 _ := by
  have e : K.crop x p z p z = 𝟙 _ := (K.band x).crop_id ..
  simpa only [e, Category.comp_id] using K.residual_triangle x hp hq hE

end Kit

lemma both_bound {M p q z : ℝ} (hp : |p| ≤ M) (hz : |z| ≤ M)
    (hpq : p ≤ q) (hqz : q ≤ z) : |q| ≤ M :=
  abs_le.mpr ⟨(abs_le.mp hp).1.trans hpq, hqz.trans (abs_le.mp hz).2⟩

namespace Kit

/-- A band ready for pulse reduction. -/
structure Zone (K : Kit C) (v B : ℝ) (b : K.Bg) (a p z : ℝ) : Prop
    extends K.Fits v b a p z where
  pos : 0 < a
  lo : 2 * a ≤ K.mass b - p
  hi : K.mass b - p ≤ B * a
  long : K.mass b + a ≤ z

namespace Zone
variable {v B : ℝ} {b : K.Bg} {a p q z : ℝ}

theorem pq (h : K.Zone v B b a p z) : p ≤ K.mass b - a := by linarith [h.lo, h.pos]
theorem qm (h : K.Zone v B b a p z) : K.mass b - a ≤ K.mass b := by linarith [h.pos]
theorem mz (h : K.Zone v B b a p z) : K.mass b ≤ z := by linarith [h.pos, h.long]
theorem qz (h : K.Zone v B b a p z) : K.mass b - a ≤ z := h.qm.trans h.mz
theorem pm (h : K.Zone v B b a p z) : p ≤ K.mass b := h.pq.trans h.qm
theorem pz (h : K.Zone v B b a p z) : p ≤ z := h.pm.trans h.mz

theorem bound (h : K.Zone v B b a p z) (hpq : p ≤ q) (hqz : q ≤ z) :
    |q| ≤ exp v := both_bound h.left h.right hpq hqz

theorem center (h : K.Zone v B b a p z) : |K.mass b| ≤ exp v := h.bound h.pm h.mz
theorem split (h : K.Zone v B b a p z) : |K.mass b - a| ≤ exp v := h.bound h.pq h.qz

end Zone
end Kit

namespace Desk
variable [Price C] {D : Desk K} {B : ℝ} {b : K.Bg} {a p q z : ℝ}

/-- Pointwise availability of the basic operations, crop and pulse. -/
structure Basics (D : Desk K) (B : ℝ) : Prop where
  crop {p t q u : ℝ} (hp : |p| ≤ exp D.v) (ht : |t| ≤ exp D.v)
      (hq : |q| ≤ exp D.v) (hu : |u| ≤ exp D.v) :
    D.Ticket (K.crop D.x p t q u) 1
  pulse {b : K.Bg} {a p z : ℝ} : K.Zone D.v B b a p z →
    D.Extends (K.crop D.x p z p (K.mass b - a)) (K.V D.x b a p z) 1 (exp (-D.v))

namespace Basics
variable (h : D.Basics B)
include h

local notation "r₀" => K.mass b - a

private theorem residual_work {t : ℝ} (s : K.Zone D.v B b a p z)
    {E : K.L D.x p r₀ ⟶ K.L D.x p z} (hE : D.Ticket E 1) (ht : |t| ≤ exp D.v) :
    D.Ticket (K.residual D.x E t) 4 :=
  ((h.crop s.left ht s.split ht).sub
    ((h.crop s.left ht s.left s.split).comp
      (hE.comp (h.crop s.left s.right s.split ht)))).mono (by norm_num)

omit h [Price C] in
private theorem residual_error (s : K.Zone D.v B b a p z)
    {E : K.L D.x p r₀ ⟶ K.L D.x p z} {e : ℝ}
    (he : E ≫ K.crop D.x p z p r₀ = 𝟙 _)
    (herr : K.Error D.N E ⊤ (K.V D.x b a p z) e) :
    K.Error D.N (K.residual D.x E z)
      (K.V D.x b a p z) (K.V D.x b a r₀ z) e := by
  refine Obs.Error.of_post ?_ (D.laws.tail D.x s.pos s.pq s.qm s.qz)
  rw [eq_neg_add_iff_add_eq.mpr (K.residual_triangle' D.x s.pq s.qz he)]
  simpa only [add_zero] using
    ((herr.pre_top _).neg.add Obs.Sends.id.error)

/-- Solve a wide task by reducing to width `a`. -/
theorem reduce (s : K.Zone D.v B b a p z) {t : ℝ} (hqt : r₀ ≤ t) (ht : t ≤ z)
    {Y : C} {T : K.Subobjects Y} {g : K.L D.x p z ⟶ Y}
    {wg w ε : ℝ}
    (work : D.Ticket g wg) (send : K.Sends g (K.V D.x b a p z) T)
    (tail : D.Can (K.crop D.x r₀ z r₀ t) (K.V D.x b a r₀ z)
      (K.crop D.x r₀ z p z ≫ g) T w ε) :
    D.Can (K.crop D.x p z p t) (K.V D.x b a p z) g T
      (max wg w + 5) (ε + 2 * exp (-D.v)) := by
  obtain ⟨E, hE, he, herr⟩ := h.pulse s
  have bound := s.bound (s.pq.trans hqt) ht
  have right := tail.pre_error (h.residual_work s hE bound)
    (K.residual_natural D.x E hqt) (residual_error s he herr)
  have work' := (h.crop s.left bound s.left s.split).comp (hE.comp work)
  refine (((Can.direct work' ((herr.post send).pre_top _)).add right).congr_goal ?_).mono ?_ ?_
  · rw [K.shorten_shorten_assoc D.x hqt]
    simpa only [add_comp, Category.assoc, Category.id_comp] using
      congrArg (· ≫ g) (K.residual_triangle' D.x s.pq s.qz he)
  · rw [← le_sub_iff_add_le]
    exact max_le (by linarith only [le_max_left wg w]) (by linarith only [le_max_right wg w])
  · linarith

omit h in
/-- At terminal tail the reading subobject itself is small. -/
theorem terminal_tail (s : K.Zone D.v B b a p z)
    {Y : C} {T : K.Subobjects Y} {g : K.L D.x r₀ z ⟶ Y} {t : ℝ} :
    D.Can (K.crop D.x r₀ z r₀ t) (K.V D.x b a r₀ z) g T 1 (2 * K.r * a) := by
  apply Can.omission (by have := D.laws.r_nonneg; have := s.pos; positivity)
  rw [show 2 * K.r * a = K.r * (K.mass b - r₀ + a) by ring]
  exact D.laws.size_V D.x s.pos s.qm s.long

local notation "Full(" c "," P ")" =>
  D.Extends (K.crop D.x P z P (K.mass b)) (K.V D.x b c P z)

/-- Extension through the full prefix, reducing to an extension
task on the tail with possibly smaller cutoff. -/
theorem extend (s : K.Zone D.v B b a p z)
    {c : ℝ} (hc : 0 < c) (hca : c ≤ a)
    {w ε : ℝ} (tail : Full(c,r₀) w ε) :
    Full(a,p) (w + 6) (ε + exp (-D.v)) := by
  obtain ⟨E, hE, he, herr⟩ := h.pulse s
  obtain ⟨F, hF, hf, hferr⟩ := tail
  refine ⟨K.crop D.x p (K.mass b) p r₀ ≫ E +
    K.residual D.x E (K.mass b) ≫ F ≫ K.crop D.x r₀ z p z, ?_, ?_, ?_⟩
  · refine (((h.crop s.left s.center s.left s.split).comp hE).add
      ((h.residual_work s hE s.center).comp
        (hF.comp (h.crop s.split s.right s.left s.right)))).mono ?_
    rw [← le_sub_iff_add_le]
    exact max_le (by linarith only [hF.one_le]) (by linarith)
  · rw [add_comp, Category.assoc, Category.assoc, Category.assoc,
      K.tail_shorten, ← Category.assoc F, hf, Category.id_comp]
    exact K.residual_triangle D.x s.pq s.qm he
  · rw [add_comm ε]
    have back := (D.laws.tail_sends D.x hc s.pq s.qm s.qz).mono_right
      (D.laws.cutoff D.x hc hca s.pm s.pz)
    exact (herr.pre_top _).add ((hferr.post back).pre_top _)

/-- Terminal fill by naive extension. -/
theorem fill (s : K.Zone D.v B b a p z) :
    Full(a,r₀) 1 (K.r * a) := by
  refine ⟨_, h.crop s.split s.center s.split s.right, ?_, ?_⟩
  · exact (K.band D.x).crop_comp_id (Ico_subset_Ico_right s.mz)
  · apply Obs.Error.by_len (mul_nonneg D.laws.r_nonneg s.pos.le)
    rw [show K.r * a = K.r * (K.mass b - r₀) by ring]
    exact D.laws.len_band D.x s.qm

end Basics
end Desk
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial
