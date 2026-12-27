module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Baton
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Gap

/-!
# Normalized ultralimits of length lattices

Application to sector germs: the Stage lattice and projection map.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open SharedCat Filter Topology Set

set_option autoImplicit false
namespace Tape.K10.Far

lemma tendsto_lim {ι : Type*} (u : Ultrafilter ι) (f : ι → ℝ) (a b : ℝ)
    (h : ∀ i, f i ∈ Icc a b) :
    Tendsto f u.toFilter (𝓝 (u.toFilter.limUnder f)) := by
  obtain ⟨x, _, hx⟩ := (@isCompact_Icc ℝ _ _ _ a b).ultrafilter_le_nhds
    (u.map f) (le_principal_iff.mpr
      (show ∀ᶠ i in u.toFilter, f i ∈ Icc a b from Eventually.of_forall h))
  change Tendsto f u.toFilter (𝓝 x) at hx
  rwa [hx.limUnder_eq]

variable {ι : Type*} {L : ι → Type*}
  [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)] [∀ i, MetricSpace (L i)]
  [∀ i, LengthLattice (L i)]

structure Normalization (L : ι → Type*)
    [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)] [∀ i, MetricSpace (L i)]
    [∀ i, LengthLattice (L i)] where
  u : Ultrafilter ι
  scale : ι → ℝ
  pos i : 0 < scale i
  bound : ∃ b, ∀ i, size (⊤ : L i) / scale i ≤ b

namespace Normalization

variable (N : Normalization L) (x y z : ∀ i, L i)

abbrev Near (x y : ∀ i, L i) :=
  Tendsto (fun i => dist (x i) (y i) / N.scale i) N.u.toFilter (𝓝 0)

lemma combine {a b c d x y} (h : N.Near a b) (k : N.Near c d)
    (l : ∀ i, dist (x i) (y i) ≤ dist (a i) (b i) + dist (c i) (d i)) :
    N.Near x y := by
  have t := h.add k
  rw [add_zero] at t
  exact squeeze_zero (fun i => div_nonneg dist_nonneg (N.pos _).le)
    (fun i => (div_le_div_of_nonneg_right (l i) (N.pos _).le).trans_eq (add_div ..)) t

def nearSetoid : Setoid (∀ i, L i) where
  r := N.Near
  iseqv.refl x := by simp [Near]
  iseqv.symm h := by simpa only [Near, dist_comm] using h
  iseqv.trans h k := N.combine h k (fun _ => dist_triangle ..)

/-- The normalized ultralimit. -/
def Limit := Quotient N.nearSetoid

def ofFam : N.Limit := Quotient.mk _ x

lemma onto : Function.Surjective N.ofFam := Quotient.mk_surjective

section
local instance : Min N.Limit :=
  ⟨Quotient.map₂ (· ⊓ ·) fun _ _ h _ _ k =>
    N.combine h k (fun _ => dist_inf_le_add ..)⟩
local instance : Max N.Limit :=
  ⟨Quotient.map₂ (· ⊔ ·) fun _ _ h _ _ k =>
    N.combine h k (fun _ => dist_sup_le_add ..)⟩

lemma of_inf' : N.ofFam (x ⊓ y) = N.ofFam x ⊓ N.ofFam y := rfl
lemma of_sup' : N.ofFam (x ⊔ y) = N.ofFam x ⊔ N.ofFam y := rfl

instance : Lattice N.Limit := by
  apply Lattice.mk'
  all_goals simp only [N.onto.forall, ← of_inf', ← of_sup']
  · exact fun _ _ => congrArg _ (sup_comm ..)
  · exact fun _ _ _ => congrArg _ (sup_assoc ..)
  · exact fun _ _ => congrArg _ (inf_comm ..)
  · exact fun _ _ _ => congrArg _ (inf_assoc ..)
  · simp
  · simp
end

lemma of_inf : N.ofFam (x ⊓ y) = N.ofFam x ⊓ N.ofFam y := rfl
lemma of_sup : N.ofFam (x ⊔ y) = N.ofFam x ⊔ N.ofFam y := rfl

lemma mono : Monotone N.ofFam := by
  intro x y h
  rw [← inf_eq_left, ← of_inf, inf_eq_left.mpr h]

instance : BoundedOrder N.Limit where
  top := N.ofFam ⊤
  le_top a := by obtain ⟨_,rfl⟩ := N.onto a; exact N.mono le_top
  bot := N.ofFam ⊥
  bot_le a := by obtain ⟨_,rfl⟩ := N.onto a; exact N.mono bot_le

def raw := N.u.toFilter.limUnder fun i => size (x i) / N.scale i

lemma lim_raw :
    Tendsto (fun i => size (x i) / N.scale i) N.u.toFilter (𝓝 (N.raw x)) := by
  obtain ⟨b,h⟩ := N.bound
  exact tendsto_lim _ _ 0 b fun i => ⟨div_nonneg (size_nonneg _) (N.pos _).le,
    (div_le_div_of_nonneg_right (size_mono le_top) (N.pos _).le).trans (h i)⟩

lemma raw_le {x y} (h : N.Near x y) : N.raw x ≤ N.raw y :=
  sub_nonpos.mp (le_of_tendsto_of_tendsto' ((N.lim_raw x).sub (N.lim_raw y)) h (fun _ =>
    (sub_div ..).symm.trans_le (div_le_div_of_nonneg_right (size_sub_le_dist ..) (N.pos _).le)))

def length : N.Limit → ℝ :=
  Quotient.lift N.raw (fun _ _ h => le_antisymm (N.raw_le h) (N.raw_le (N.nearSetoid.symm h)))

lemma lim_dist :
    Tendsto (fun i => dist (x i) (y i) / N.scale i) N.u.toFilter
      (𝓝 (N.length (N.ofFam x ⊔ N.ofFam y) - N.length (N.ofFam x ⊓ N.ofFam y))) :=
  ((N.lim_raw (x ⊔ y)).sub (N.lim_raw (x ⊓ y))).congr' (Eventually.of_forall fun _ => by
    simp only [Pi.sup_apply, Pi.inf_apply, LengthLattice.dist_eq, sub_div])

lemma isSize : IsSize N.length where
  bot := tendsto_nhds_unique (N.lim_raw ⊥) (by simp)
  strictMono := by
    intro a b h
    obtain ⟨x,rfl⟩ := N.onto a
    obtain ⟨y,rfl⟩ := N.onto b
    have t := N.lim_dist x y
    rw [inf_eq_left.mpr h.le, sup_eq_right.mpr h.le] at t
    refine sub_pos.mp (lt_of_le_of_ne (ge_of_tendsto' t
      (fun _ => div_nonneg dist_nonneg (N.pos _).le)) (fun e => h.ne (Quotient.sound ?_)))
    rwa [← e] at t
  modular := by
    intro a b
    obtain ⟨x,rfl⟩ := N.onto a
    obtain ⟨y,rfl⟩ := N.onto b
    exact tendsto_nhds_unique ((N.lim_raw (x ⊓ y)).add (N.lim_raw (x ⊔ y)))
      (((N.lim_raw x).add (N.lim_raw y)).congr' (Eventually.of_forall fun _ => by
        simp only [← add_div, Pi.inf_apply, Pi.sup_apply, size_inf_add_size_sup]))

instance : MetricSpace N.Limit := N.isSize.metricSpace
instance : LengthLattice N.Limit := N.isSize.lengthLattice

lemma size_ofFam :
    Tendsto (fun i => size (x i) / N.scale i) N.u.toFilter (𝓝 (size (N.ofFam x))) :=
  N.lim_raw x

lemma dist_ofFam :
    Tendsto (fun i => dist (x i) (y i) / N.scale i) N.u.toFilter
      (𝓝 (dist (N.ofFam x) (N.ofFam y))) :=
  N.lim_dist x y

lemma dir_ofFam :
    Tendsto (fun i => dirDist (x i) (y i) / N.scale i) N.u.toFilter
      (𝓝 (dirDist (N.ofFam x) (N.ofFam y))) :=
  ((N.size_ofFam x).sub (N.size_ofFam (x ⊓ y))).congr' (Eventually.of_forall fun _ =>
    (sub_div ..).symm)

end Normalization

namespace Germ

open _root_.CategoryTheory CategoryTheory H

variable (G : Germ) {A : Arith} [Shifts A]

/-- Lattice before forming a stage. -/
abbrev fiber (b : ℝ) (X : A.C) (i : ℝ × Chair) :=
  Subobject ((i.2.slice A b).red X)

variable (b : ℝ) (X : A.C) [Bundle X]


lemma chamber_bound :
    ∃ r, ∀ i : ℝ × Chair, size (⊤ : fiber b X i) / i.2.σ ≤ r := by
  refine ⟨size (⊤ : Cut X) * max b 0, fun i => ?_⟩
  have top := (i.2.slice A b).size_spec (rational_top X)
  rw [Depth.spec_top] at top
  rw [div_le_iff₀ i.2.σ_pos, top, mul_assoc,
    ← i.2.slice_cost A (le_max_right b 0)]
  exact mul_le_mul_of_nonneg_left (Depth.cost_mono (i.2.slice_mono A (le_max_left b 0)))
    (size_nonneg _)

def chamber : Normalization (fiber b X) :=
  ⟨G.ultra, fun i => i.2.σ, fun _ => Chair.σ_pos _, chamber_bound b X⟩

/-- The horizontal bar lattice at scaled duration b. -/
abbrev Stage := (G.chamber b X).Limit

variable {b X}

/-- Class of a family. -/
def lift (f : ∀ i, fiber b X i) : G.Stage b X := (G.chamber b X).ofFam f

variable (f g : ∀ i, fiber b X i)

lemma onto : Function.Surjective (G.lift (b := b) (X := X)) :=
  (G.chamber b X).onto

lemma len_lift :
    Tendsto (fun i => size (f i) / i.2.σ) G.ultra.toFilter (𝓝 (size (G.lift f))) :=
  (G.chamber b X).size_ofFam f

lemma dir_lift :
    Tendsto (fun i => dirDist (f i) (g i) / i.2.σ) G.ultra.toFilter
      (𝓝 (dirDist (G.lift f) (G.lift g))) :=
  (G.chamber b X).dir_ofFam f g

lemma dist_lift :
    Tendsto (fun i => dist (f i) (g i) / i.2.σ) G.ultra.toFilter
      (𝓝 (dist (G.lift f) (G.lift g))) :=
  (G.chamber b X).dist_ofFam f g

lemma lift_inf : G.lift (fun i => f i ⊓ g i) = G.lift f ⊓ G.lift g := rfl
lemma lift_sup : G.lift (fun i => f i ⊔ g i) = G.lift f ⊔ G.lift g := rfl

variable {f g}

lemma lift_le (h : ∀ᶠ i in G.ultra.toFilter, f i ≤ g i) : G.lift f ≤ G.lift g := by
  rw [← dirDist_eq_zero]
  apply tendsto_nhds_unique (G.dir_lift _ _)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h] with i hi
  rw [dirDist_eq_zero.mpr hi, zero_div]

lemma lift_eq (h : Tendsto (fun i => dist (f i) (g i) / i.2.σ)
    G.ultra.toFilter (𝓝 0)) : G.lift f = G.lift g :=
  Quotient.sound h

variable {d : ℝ}

omit [Bundle X] in
def project (h : d ≤ b) (f : ∀ i, fiber b X i) : ∀ i, fiber d X i :=
  fun i => (f i).push (Depth.proj (i.2.slice_mono A h) X)

lemma project_near (h : d ≤ b) :
    (G.chamber b X).Near f g → (G.chamber d X).Near (project h f) (project h g) :=
  squeeze_zero (fun i => div_nonneg dist_nonneg ((G.chamber d X).pos i).le)
    (fun i => div_le_div_of_nonneg_right (Torsion.dist_push_le ..) ((G.chamber d X).pos i).le)

/-- Projection to a shorter duration. -/
def π (h : d ≤ b) : G.Stage b X → G.Stage d X :=
  Quotient.map (project h) (fun _ _ => G.project_near h)

lemma π_lift (h : d ≤ b) (f : ∀ i, fiber b X i) :
    G.π h (G.lift f) = G.lift (project h f) := rfl

lemma dir_π (h : d ≤ b) (x y : G.Stage b X) :
    dirDist (G.π h x) (G.π h y) ≤ dirDist x y := by
  obtain ⟨f,rfl⟩ := G.onto x
  obtain ⟨g,rfl⟩ := G.onto y
  rw [π_lift, π_lift]
  exact le_of_tendsto_of_tendsto' (G.dir_lift ..) (G.dir_lift ..) fun i =>
    div_le_div_of_nonneg_right (Torsion.dirDist_push_le ..) i.2.σ_pos.le

lemma π_mono (h : d ≤ b) : Monotone (G.π (X := X) h) := by
  intro x y e
  rw [← dirDist_eq_zero]
  exact le_antisymm ((G.dir_π h x y).trans_eq (dirDist_eq_zero.mpr e)) (dirDist_nonneg ..)

end Germ
end Tape.K10.Far
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
