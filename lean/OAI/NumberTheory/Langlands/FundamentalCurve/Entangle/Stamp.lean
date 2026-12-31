module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Release
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Seed
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.GradedHull
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Average
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Trace

@[expose] public section

open Set Filter Matrix Topology
open scoped Matrix.Norms.Elementwise BigOperators
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle



variable {ι j I : Type} [Fintype ι] [Fintype j] [Fintype I]

/-- Calibration pattern against a covariance. -/
structure Stamp (κ : Fin 2 → ℝ) (f : Form (Test ι)) (s : State (Test ι)) : Prop where
  correct : Correct κ s
  sees : SeesSym f
  e_eq : s.e = f - cross κ f
  floor {X} : X ∈ tests _ → f X X ≤ s.w X

lemma SeesSym.expect {f : I → Form (Test ι)} (h : ∀ i, SeesSym (f i)) :
    SeesSym (𝔼 i, f i) := by intro x y; simp only [Form.expect_app,h _ _ _]

lemma cross_expect (κ) (f : I → Form (Test ι)) :
    cross κ (𝔼 i, f i) = 𝔼 i, cross κ (f i) :=
  map_expect_real (crossLin κ) f

variable {κ : Fin 2 → ℝ}

lemma Correct.expect {s : I → State (Test ι)} (h : ∀ i, Correct κ (s i)) :
    Correct κ (𝔼 i, s i) where
  h_eq := by simp only [State.h_expect,State.g_expect,cross_expect,(h _).h_eq]
  sees_e := by rw [State.e_expect]; exact SeesSym.expect fun i => (h i).sees_e
  sees_g := by rw [State.g_expect]; exact SeesSym.expect fun i => (h i).sees_g

lemma Stamp.expect {s : I → State (Test ι)} {f : I → Form (Test ι)}
    (h : ∀ i, Stamp κ (f i) (s i)) : Stamp κ (𝔼 i, f i) (𝔼 i, s i) where
  correct := Correct.expect fun i => (h i).correct
  sees := SeesSym.expect fun i => (h i).sees
  e_eq := by simp only [State.e_expect,cross_expect,(h _).e_eq,Finset.expect_sub_distrib]
  floor hx := by
    rw [Form.expect_app,State.w_expect]
    exact Finset.expect_le_expect fun i _ => (h i).floor hx

section
variable {s : State (Test ι)} {f : Form (Test ι)}

lemma Stamp.smul (h : Stamp κ f s) {a : ℝ} (ha : 0 ≤ a) :
    Stamp κ (a • f) (a • s) where
  correct := h.correct.smul _
  sees := h.sees.smul _
  e_eq := by rw [State.e_scale,cross_smul,h.e_eq,smul_sub]
  floor hx := mul_le_mul_of_nonneg_left (h.floor hx) ha

lemma Stamp.via (h : Stamp κ f s) (C : Fin 2 → Matrix ι j ℝ) :
    Stamp κ (f.pull (substitute C)) (via C s) where
  correct := h.correct.pull _
  sees := h.sees.pull _
  e_eq := by
    change s.e.pull _ = _
    rw [h.e_eq,cross_pull]; rfl
  floor hx := by
    rw [via_def,State.w_pull _ _ hx]
    exact h.floor (substitute_mem C hx)

def FormSmall (f : Form (Test ι)) (ε : ℝ) : Prop :=
  ∀ ⦃X Y⦄, X ∈ tests _ → Y ∈ tests _ → |f X Y| ≤ ε * mass X * mass Y

lemma FormSmall.mixed {ε} (h : FormSmall f ε) (a) (x y) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) :
    |f (mix a x y) (mix a x y)| ≤ ε := by
  let X := probe a (x+y)
  let Y := probe a (x-y)
  have t : mass X + mass Y = 4 := by
    simp [X,Y,dotProduct_add,add_dotProduct,dotProduct_sub,sub_dotProduct,hx,hy]
    ring
  have ax : X ∈ tests _ := probe_mem _ _
  have ay : Y ∈ tests _ := probe_mem _ _
  rw [show mix a x y = (1/4:ℝ) • (X-Y) by unfold X Y; rw [probe_add,probe_sub]; module]
  rw [Form.smul1,Form.smul2,Form.sub1,Form.sub2,Form.sub2]
  have bound : ε * (mass X + mass Y)^2 = 16*ε := by rw [t]; ring
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (h ax ax),abs_le.mp (h ax ay),
    abs_le.mp (h ay ax),abs_le.mp (h ay ay)]

lemma FormSmall.cross {ε} (h : FormSmall f ε) (he : 0 ≤ ε) (κ : Fin 2 → ℝ) :
    FormSmall (cross κ f) (‖κ‖ * ε) := by
  refine fun _ _ hx hy => (sees_cross _ _).abs_mass_of_unit ?_ hx hy
  intro a b x y hx hy
  rw [cross_probe]
  split
  · rw [abs_mul]
    exact mul_le_mul (norm_le_pi_norm κ a) (h.mixed _ _ _ hx hy) (abs_nonneg _) (norm_nonneg _)
  · rw [abs_zero]; positivity

end

structure Stamped (κ : Fin 2 → ℝ) (f : Form (Test ι)) (S : Set (State (Test ι))) : Prop where
  graded : Graded (tests _) S
  stamp {s} : s ∈ S → Stamp κ f s

namespace Stamped
variable {f : Form (Test ι)} {S : Set (State (Test ι))}

lemma via (h : Stamped κ f S) (C : Fin 2 → Matrix ι j ℝ) :
    Stamped κ (f.pull (substitute C)) ((via C) '' S) where
  graded := h.graded.pull (tests_cone _) (tests_cone _) (fun _ => substitute_mem C)
  stamp := by rintro _ ⟨_,hs,rfl⟩; exact (h.stamp hs).via _

lemma smul (h : Stamped κ f S) {a : ℝ} (ha : 0 < a) :
    Stamped κ (a • f) ((a • ·) '' S) where
  stamp := by rintro _ ⟨_,hs,rfl⟩; exact (h.stamp hs).smul ha.le
  graded := by
    constructor
    · rintro _ ⟨_,hs,rfl⟩; exact (h.graded.legal hs).smul ha.le
    · rintro _ x ε ⟨s,hs,rfl⟩ hx he
      obtain ⟨t,ht,r,w,d⟩ := h.graded.refine hs hx (div_pos he ha)
      refine ⟨_,⟨_,ht,rfl⟩,r.smul ha.le,?_,?_⟩
      · rw [State.w_scale,State.w_scale]
        simpa [mul_add,mul_div_cancel₀ _ ha.ne'] using mul_le_mul_of_nonneg_left w ha.le
      · rw [State.r_scale,mul_comm]; exact (le_div_iff₀ ha).mp d

lemma expect [Nonempty I] {S : I → Set (State (Test ι))} {f : I → Form (Test ι)}
    (h : ∀ i, Stamped κ (f i) (S i)) :
    Stamped κ (𝔼 i, f i) {s | ∃ t : I → State (Test ι), (∀ i, t i ∈ S i) ∧ s = 𝔼 i, t i} where
  graded := Graded.expect fun i => (h i).graded
  stamp := by rintro _ ⟨_,ht,rfl⟩; exact Stamp.expect fun i => (h i).stamp (ht i)

lemma ready {n : ℕ} {f : Form (ST (Fin n))} {S : Set (SS (Fin n))}
    (h : Stamped κ f S) {ε η δ L : ℝ} (hnn : 0 ≤ η) (hle : (1+‖κ‖) * η ≤ ε)
    (hf : FormSmall (f - template _) η)
    (small : ∃ s ∈ S, s.w ((n:ℝ)⁻¹ • 1) ≤ ε)
    (gap : ∀ s ∈ S, ∀ x, x ⬝ᵥ x = 1 →
      δ ≤ anomaly L s (probe 1 (atSign 0 x)) (probe 1 (atSign 1 x))) :
    Ready κ δ L ε S where
  graded := h.graded
  seed {s} hs := by
    have p := h.stamp hs
    have hc : η + ‖κ‖ * η ≤ ε := by linarith
    refine ⟨p.correct,?_,?_,gap s hs⟩
    · intro X Y hx hy
      rw [p.e_eq,templateE,Form.sub_app,Form.sub_app,sub_sub_sub_comm,←Form.sub_app,
        ←Form.sub_app,←cross_sub]
      refine (abs_sub _ _).trans ((add_le_add (hf hx hy) (hf.cross hnn κ hx hy)).trans ?_)
      rw [←add_mul,←add_mul]
      gcongr
      · exact mass_nonneg hy
      · exact mass_nonneg hx
    · intro X hx
      refine le_trans ?_ (p.floor hx)
      have u := (abs_le.mp (hf hx hx)).1
      rw [Form.sub_app] at u
      have e : η ≤ ε := (le_add_of_nonneg_right (by positivity)).trans hc
      linarith [mul_le_mul_of_nonneg_right e (sq_nonneg (mass X))]
  small := small

lemma cov_trace {n : ℕ} (hn : 0 < n) {f : Form (ST (Fin n))} {η : ℝ}
    (hf : FormSmall (f - template _) η) :
    f ((n:ℝ)⁻¹ • 1) ((n:ℝ)⁻¹ • 1) ≤ 16*η := by
  let X : ST (Fin n) := (n:ℝ)⁻¹ • 1
  have hx : X ∈ tests _ := (tests_cone _).smul (by positivity) (interior_subset one_interior)
  have m : mass X = 4 := by
    simp [X,Signed]
    field_simp
    ring
  have t : template _ X X = 0 := by unfold X; rw [Form.smul1,template_one,mul_zero]
  have u := (abs_le.mp (hf hx hx)).2
  rw [Form.sub_app,m,t] at u
  linarith

end Stamped
end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
