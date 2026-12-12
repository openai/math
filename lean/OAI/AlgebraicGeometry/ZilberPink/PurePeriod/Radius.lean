module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.DomainData
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.PolynomialGrowth
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VDisc

/-!
# Radius

Fix a choice of transport from o to any point; the norms of this
gauge, and the associated polynomial growth condition.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open Spec

section

variable {n : Type} [DecidableEq n] [Fintype n]

def matrixSize (A : Mat n) : ℝ := 2 + ‖A‖ + ‖A⁻¹‖

lemma matrixSize_mul (A B : Mat n) : matrixSize (A * B) ≤ matrixSize A * matrixSize B := by
  unfold matrixSize
  rw [Matrix.mul_inv_rev]
  grw [norm_mul_le, norm_mul_le]
  nlinarith [norm_nonneg A, norm_nonneg B, norm_nonneg A⁻¹, norm_nonneg B⁻¹]

lemma matrixSize_nonneg (A : Mat n) : 0 ≤ matrixSize A := by unfold matrixSize; positivity

variable {B : Pairing n} {F G H : Filtration n} {g h : Mat n}

lemma gauge_mul (hg : B.Gauge F G g) (hh : B.Gauge G H h) :
    B.Gauge F H (h * g) := ⟨hh.isom.mul hg.isom, by rw [push_mul, hg.push, hh.push]⟩

lemma gauge_inv (hg : B.Gauge F G g) :
    B.Gauge G F g⁻¹ :=
  ⟨hg.isom.inv, by rw [← hg.push, ← push_mul, mat_inv_mul hg.unit, push_one]⟩

lemma gauge_bound (hf : B.Positive F) :
    ∃ C, ∀ g, B.Gauge F F g → matrixSize g ≤ C := by
  obtain ⟨C,hC⟩ := hf.length_bounded
  have hi g (hg : B.Gauge F F g) : ‖g‖ ≤ C := by
    apply hC
    intro x
    rw [hg.length hf, two_mul]
    exact le_add_of_nonneg_right (norm_nonneg _)
  exact ⟨_, fun g hg => add_le_add (add_le_add le_rfl (hi _ hg)) (hi _ (gauge_inv hg))⟩

lemma matrixSize_near_one : ∃ C : ℝ, ∀ᶠ g : Mat n in 𝓝 1, matrixSize g ≤ C := by
  have h : ContinuousAt (@matrixSize n _ _) 1 :=
    (continuousAt_const.add continuousAt_id.norm).add
      (mat_inv_analytic isUnit_one).continuousAt.norm
  exact ⟨_, h.eventually_le_const (lt_add_one _)⟩

end

namespace PureDomain

variable (s : PureDomain)

lemma positive (d) : s.B.Positive (s.F d) := (s.pure_F d).positive

lemma runit (g) : IsUnit (s.r g) := (s.isom g).isUnit

lemma r_inv (g) : s.r g⁻¹ = (s.r g)⁻¹ := by
  rw [← one_mul ((s.r g)⁻¹), ← s.r.map_one]
  nth_rw 1 [← inv_mul_cancel g]
  rw [map_mul, mul_assoc, mat_mul_inv (s.runit _), mul_one]

lemma gauge_smul (g : s.G) (d : s.D) :
    s.B.Gauge (s.F d) (s.F (g • d)) (s.r g) :=
  ⟨s.isom _, (s.eqvt _ _).symm⟩

def move (d : s.D) : s.G := (s.trans s.o d).choose

lemma move_o (d) : s.move d • s.o = d := (s.trans s.o d).choose_spec.2

def radius (d : s.D) : ℝ := s.size (s.move d)

lemma size_eq (g) : s.size g = matrixSize (s.r g) := by rw [size, matrixSize, s.r_inv]

lemma norm_le_size (g) : ‖s.r g‖ ≤ s.size g := by
  rw [size]
  linarith [norm_nonneg (s.r g⁻¹)]

lemma size_inv (g) : s.size g⁻¹ = s.size g := by unfold size; rw [inv_inv]; ring

lemma two_le_size (g) : 2 ≤ s.size g := by
  rw [size, add_assoc]; exact le_add_of_nonneg_right (by positivity)

lemma size_nonneg (g) : 0 ≤ s.size g := zero_le_two.trans (s.two_le_size g)
lemma two_le_radius (d) : 2 ≤ s.radius d := s.two_le_size _
lemma radius_nonneg (d) : 0 ≤ s.radius d := s.size_nonneg _

lemma gauge (d) : s.B.Gauge (s.F s.o) (s.F d) (s.r (s.move d)) := by
  simpa only [s.move_o] using s.gauge_smul (s.move d) s.o

lemma compare :
    ∃ C, 0 ≤ C ∧ ∀ d A, s.B.Gauge (s.F s.o) (s.F d) A → s.radius d ≤ C * matrixSize A := by
  obtain ⟨C,hC⟩ := gauge_bound (s.positive s.o)
  refine ⟨C, (matrixSize_nonneg _).trans (hC _ (s.gauge _)), fun d A h => ?_⟩
  rw [radius, s.size_eq, mul_comm]
  have q := hC _ (gauge_mul (s.gauge d) (gauge_inv h))
  have t := (matrixSize_mul A _).trans (mul_le_mul_of_nonneg_left q (matrixSize_nonneg _))
  rwa [← mul_assoc, mat_mul_inv h.unit, one_mul] at t

lemma bound_radius_o :
    ∃ C, ∀ g : s.G, s.radius (g • s.o) ≤ C * s.size g := by
  obtain ⟨C,_,h⟩ := s.compare
  exact ⟨C, fun g => by rw [s.size_eq]; exact h _ _ (s.gauge_smul _ _)⟩

lemma bound_radius_smul :
    ∃ C, ∀ (g : s.G) d, s.radius (g • d) ≤ C * (s.size g * s.radius d) := by
  obtain ⟨C,hC,h⟩ := s.compare
  refine ⟨C, fun g d => (h _ _ (gauge_mul (s.gauge d) (s.gauge_smul g d))).trans
    (mul_le_mul_of_nonneg_left ?_ hC)⟩
  rw [radius, s.size_eq, s.size_eq]
  exact matrixSize_mul _ _

lemma size_mul (g h) : s.size (g*h) ≤ s.size g * s.size h := by
  rw [s.size_eq, s.size_eq, s.size_eq, map_mul]
  exact matrixSize_mul _ _

lemma bound_size_smul :
    ∃ C, ∀ (g : s.G) d, s.size g ≤ s.radius (g • d) * (C * s.radius d) := by
  obtain ⟨C,h⟩ := gauge_bound (s.positive s.o)
  refine ⟨C, fun g d => ?_⟩
  let b := s.move (g • d)
  let a := s.move d
  let k := b⁻¹ * g * a
  have ko : k • s.o = s.o := by
    simp only [k, a, mul_smul, s.move_o]
    exact inv_smul_eq_iff.mpr (s.move_o _).symm
  have kg := s.gauge_smul k s.o
  rw [ko] at kg
  change _ ≤ s.size b * (C * s.size a)
  conv_lhs => rw [show g = b * (k * a⁻¹) by simp [k]]
  refine (s.size_mul _ _).trans
    (mul_le_mul_of_nonneg_left ((s.size_mul _ _).trans ?_) (s.size_nonneg _))
  rw [s.size_inv, s.size_eq]
  exact mul_le_mul_of_nonneg_right (h _ kg) (s.size_nonneg _)

lemma compact_radius (C : ℝ) :
    ∃ K : Set s.D, IsCompact K ∧ ∀ d, s.radius d ≤ C → d ∈ K := by
  refine ⟨_, (s.compact C).image (s.cont s.o), fun d h =>
    ⟨s.move d, ⟨(s.norm_le_size _).trans h, (s.norm_le_size _).trans ?_⟩, s.move_o _⟩⟩
  rwa [s.size_inv]

variable {α : Type*} {l : Filter α}

lemma radius_of_limit {d : α → s.D} {F : Filtration s.n} {A : α → Mat s.n} [NeBot l]
    (hF : s.B.Positive F) (hA : Tendsto A l (𝓝 1))
    (h : ∀ᶠ t in l, s.F (d t) = push (A t) F) :
    ∃ C, ∀ᶠ t in l, s.radius (d t) ≤ C := by
  obtain ⟨C,hC⟩ := matrixSize_near_one (n := s.n)
  have hg : ∀ᶠ t in l, ∃ m, matrixSize m ≤ C ∧ s.B.Gauge F (s.F (d t)) m := by
    filter_upwards [h, hA.eventually (hF.near_isom hC)] with t e hh
    obtain ⟨m,hm,hi,hp⟩ := hh
    exact ⟨m,hm,hi,hp.trans e.symm⟩
  have he : ∃ g, s.B.Gauge (s.F s.o) F g := by
    obtain ⟨t,m,-,hm⟩ := hg.exists
    exact ⟨_, gauge_mul (s.gauge _) (gauge_inv hm)⟩
  obtain ⟨g,hg'⟩ := he
  obtain ⟨D,hD,hd⟩ := s.compare
  refine ⟨D * (C * matrixSize g), ?_⟩
  filter_upwards [hg] with t ht
  obtain ⟨m,hm,ht⟩ := ht
  exact (hd _ _ (gauge_mul hg' ht)).trans (mul_le_mul_of_nonneg_left
    ((matrixSize_mul _ _).trans (mul_le_mul_of_nonneg_right hm (matrixSize_nonneg _))) hD)

lemma framedAt {I : Type} [Fintype I] {f : (I → ℂ) → s.D} {z}
    (hf : HolAt f z) : FramedAt (fun w => s.F (f w)) z :=
  .of_horizontal (s.horiz _ _ hf) (.of_forall fun _ => s.positive _)

lemma radius_plot {I : Type} [Fintype I] {f : (I → ℂ) → s.D} {z}
    (hf : HolAt f z) : ∃ C, ∀ᶠ w in 𝓝 z, s.radius (f w) ≤ C := by
  obtain ⟨A,hA,h1,h⟩ := s.framedAt hf
  exact s.radius_of_limit (s.positive _) (h1 ▸ hA.continuousAt.tendsto) h

lemma mod_iff {E : Type} [Norm E] {f : s.D → E} :
    s.Mod f ↔ Soft ⊤ s.radius f := by
  constructor
  · rintro ⟨C,N,h⟩
    refine ((Soft.const C).mul (Soft.self.pow N)).of_le (.of_forall fun d => ?_)
    simpa only [radius, s.move_o] using h (s.move d)
  · intro hf
    have hr : Soft ⊤ s.size (fun g : s.G => s.radius (g • s.o)) := by
      obtain ⟨C,h⟩ := s.bound_radius_o
      refine ((Soft.const C).mul Soft.self).of_le (.of_forall fun g => ?_)
      rw [Real.norm_of_nonneg (s.radius_nonneg _)]
      exact h g
    obtain ⟨N,h⟩ := (Soft.top_iff s.two_le_size).mp
      (hf.pull (p := fun g : s.G => g • s.o) tendsto_top hr)
    exact ⟨1,N, fun g => by rw [one_mul]; exact h g⟩

end PureDomain

namespace Soft

variable {s : PureDomain} {α : Type*} {l : Filter α} {b : α → ℝ} {g : α → s.G} {d : α → s.D}

lemma r (hg : Soft l b (fun t => s.size (g t))) :
    Soft l b (fun t => s.r (g t)) :=
  hg.of_le (.of_forall fun _ => s.norm_le_size _)

lemma size_inv (hg : Soft l b (fun t => s.size (g t))) :
    Soft l b (fun t => s.size (g t)⁻¹) :=
  hg.congr (.of_forall fun _ => (s.size_inv _).symm)

lemma radius_smul (hg : Soft l b (fun t => s.size (g t)))
    (hd : Soft l b (fun t => s.radius (d t))) :
    Soft l b (fun t => s.radius (g t • d t)) := by
  obtain ⟨C,h⟩ := s.bound_radius_smul
  refine ((Soft.const C).mul (hg.mul hd)).of_le (.of_forall fun _ => ?_)
  rw [Real.norm_of_nonneg (s.radius_nonneg _)]
  exact h _ _

lemma size_of_smul (hd : Soft l b (fun t => s.radius (d t)))
    (hg : Soft l b (fun t => s.radius (g t • d t))) :
    Soft l b (fun t => s.size (g t)) := by
  obtain ⟨C,h⟩ := s.bound_size_smul
  refine (hg.mul ((Soft.const C).mul hd)).of_le (.of_forall fun _ => ?_)
  rw [Real.norm_of_nonneg (s.size_nonneg _)]
  exact h _ _

end Soft
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
