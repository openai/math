module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Casting
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Admissible slot widths

Wall interpolation uses sectors nearly filling spare width. For
slots with markers on the active axes, this is accomplished along
a ray taking active widths sufficiently large while spare width
stays fixed. We establish the numerical requirements `Slot.Lengths`
asks.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Filter Slot
open scoped Topology

/-- Numeric hypotheses for a slot wall test. τ threshold, b pin
depth, w spare width, s wall depth. -/
structure Permit (r : Slot.Rim) (N τ b w s : ℝ) : Prop where
  depth : 0 < s
  spare : r.z = w
  enough : s ≤ w
  branches : 1 < N
  norm : N * r.hz = 1
  single : (r.after b).Admits τ s
  all : s < w → (r.after b).Admits τ (N*s)

section

variable {α : Type} {l : Filter α} {τ : ℝ}
variable {x : α → ℝ} {h : ℝ}

/-- The residual width becomes large, or the marker is zero and
the width is already good. -/
def Opens (l : Filter α) (τ : ℝ) (x : α → ℝ) (h : ℝ) : Prop :=
  Tendsto x l atTop ∨ (h = 0 ∧ ∀ᶠ t in l, τ < x t)

theorem Opens.high (hx : Opens l τ x h) : ∀ᶠ t in l, τ < x t :=
  hx.elim (fun g => g.eventually (eventually_gt_atTop τ)) And.right

theorem Opens.small (hx : Opens l τ x h) : Tendsto (fun t => h / (x t - τ)) l (𝓝 0) := by
  rcases hx with h | ⟨rfl,_⟩
  · exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right l (-τ) h)
  · simpa only [zero_div] using tendsto_const_nhds

end

section
open Pad

variable {α P V : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable {l : Filter α} {A : Chart P} {w : Widths} {h : V → ℝ} {g : Turn V}
  {N τ b W s : ℝ} {c : α → Cost P}

theorem permits (hs : 0 < s) (le : s ≤ W)
    (branches : 1 < N) (norm : N * h g.w = 1)
    (x : Opens l τ (fun t => A.wide w (.inl g.x) (c t) - b) (h g.u))
    (y : Opens l τ (fun t => A.wide w (.inl g.y) (c t)) (h g.v))
    (z : ∀ᶠ t in l, A.wide w (.inl g.z) (c t) = W) :
    ∀ᶠ t in l, ∀ f, Permit (g.rim A w h f (c t)) N τ b W s := by
  have Wpos := hs.trans_le le
  have npos : 0 < N := one_pos.trans branches
  have wide : ∀ᶠ t in l, ∀ f, ((g.rim A w h f (c t)).after b).Wide τ := by
    filter_upwards [x.high,y.high,z] with t hx hy hz f using ⟨hx,hy,Wpos.trans_eq hz.symm⟩

  have admits {u : ℝ} (hu : u < N*W) :
      ∀ᶠ t in l, ∀ f, ((g.rim A w h f (c t)).after b).Admits τ u := by
    have zsmall : Tendsto (fun t => h g.w / A.wide w (.inl g.z) (c t)) l
        (𝓝 (h g.w / W)) :=
      tendsto_const_nhds.congr' (z.mono fun _ e => congrArg _ e.symm)
    have rate := ((x.small.add y.small).add zsmall).const_mul u
    have lt : u * (0 + 0 + h g.w / W) < 1 := by
      rw [add_zero,zero_add,← mul_div_assoc]
      apply (div_lt_one Wpos).mpr
      apply lt_of_mul_lt_mul_left _ npos.le
      calc
        N * (u * h g.w) = u := by rw [mul_left_comm,norm,mul_one]
        _ < N*W := hu
    filter_upwards [wide, rate.eventually (gt_mem_nhds lt)] with t ht ht' f
    exact ⟨ht f, ht'⟩
  have all : ∀ᶠ t in l, ∀ f, s < W → ((g.rim A w h f (c t)).after b).Admits τ (N*s) := by
    by_cases lt : s < W
    · filter_upwards [admits (mul_lt_mul_of_pos_left lt npos)] with _ hh f _ using hh f
    · simp [lt]
  have lt : s < N*W := le.trans_lt (lt_mul_of_one_lt_left Wpos branches)
  filter_upwards [z,admits lt,all] with _ ht h1 h2 f
  exact ⟨hs,ht,le,branches,norm,h1 f,h2 f⟩

end

namespace Permit

variable {X : Type} [AddCommGroup X] {E : Point} [Module E.R X]
variable {ι P D Δ : Type} [Fintype ι] [Nonempty ι] [AddCommGroup P] [Lattice P]
variable {width : P → ℝ} {ready : D → Rate → Prop} {W : AddSubgroup X}
  {pin : P → AddSubgroup X} {Z : D → AddSubgroup X} {wall : Δ → ℝ → AddSubgroup X}
  {η : ι → Δ} {r : Slot.Rim} {V w s : ℝ}

theorem blank (h : Permit r (Fintype.card ι) 0 0 w s)
    (len : Lengths width ready E.dime W pin Z wall r) (inj : Function.Injective η)
    (hx : r.hx = 0) (hy : r.hy = 0) (cost : r.f * (r.x*r.y) = V) :
    Casting E W ⊥ (fun i => wall (η i) s) V w s := by
  have npos : 0 < (Fintype.card ι : ℝ) := one_pos.trans h.branches
  have wide : r.Wide 0 := by simpa [Slot.Rim.after] using h.single.1
  refine Casting.wall (len.blank hx hy wide) inj h.spare h.norm cost h.depth.le ?_ (fun _ => ?_)
  · rw [h.spare]
    calc
      s * r.hz ≤ s * 1 := mul_le_mul_of_nonneg_left
        (le_of_mul_le_mul_left (by rw [h.norm,mul_one]; exact h.branches.le) npos) h.depth.le
      _ ≤ w := by rw [mul_one]; exact h.enough
  · rw [h.spare, mul_comm _ s,mul_assoc,h.norm,mul_one]
    exact h.enough

theorem unary {p : P} (h : Permit r (Fintype.card ι) 0 (width p) w s)
    (len : Lengths width ready E.dime W pin Z wall r) (inj : Function.Injective η)
    (hy : r.hy = 0) (hp : 0 ≤ p) (cost : r.f * (width p * r.y) = V) :
    Casting E W (pin p) (fun i => wall (η i) s) V w s :=
  Casting.wall (len.unary hy hp h.single.1) inj h.spare h.norm cost h.depth.le h.single h.all

theorem joint {p : P} {ρ : Rate} {e : D}
    (h : Permit r (Fintype.card ι) ρ.τ (width p) w s)
    (len : Lengths width ready E.dime W pin Z wall r) (inj : Function.Injective η)
    (he : ready e ρ) (hp : 0 ≤ p) (cost : r.f * (width p * ρ.ν) = V) :
    Casting E W (pin p ⊔ Z e) (fun i => wall (η i) s) V w s :=
  Casting.wall (len.joint he hp h.single.1) inj h.spare h.norm cost h.depth.le h.single h.all

end Permit

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
