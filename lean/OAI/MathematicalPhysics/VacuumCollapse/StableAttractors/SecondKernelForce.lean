module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.SecondKernelUnstable
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds

/-!
# Force classes and unstable seam state

For `ret` we use inputs of class `Retarded`; for `retU`, `Transient`.
We work with sufficiently regular global lab accelerations; in particular
for retarded responses we needn't prescribe a notion of vanishing data on
a characteristic boundary. Everything relevant depends only on the input
on the domain (`Dynamics`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

section

namespace Kernel

open ER Source

/-- Supported in a range of times. -/
def During (I : Set ℝ) (f : TenF) : Prop :=
  ∀ x : X 4, x 0 ∉ I → f x = 0

/-- A lab acceleration input, extended to all space. -/
structure Retarded (c : Config) (f : TenF) : Prop where
  bounded : ∃ M, CBd (c.r + 1000) f M
  start : ∃ a, During (Set.Ici a) f

/-- An input supported in a bounded time interval. -/
structure Transient (c : Config) (f : TenF) : Prop extends Retarded c f where
  stop : ∃ b, During (Set.Iic b) f

end Kernel

namespace Aug.Play

variable {c : Source.Config} (p : Play c)

/-- Unstable seam state at the given seam, in the stationary coordinates. -/
def seamU (x : Run c ℝ) (n : ℤ) : p.Unstable :=
  p.part (p.linState 0 x (n * p.L))

/-- Additive input in the single-block unstable recurrence. -/
def kick (f : Tensor ℝ) : p.Unstable :=
  p.part (p.step (Feed.ofForce f).ofReal 0)

end Aug.Play
end

namespace Kernel

open ER Set

variable {c : Source.Config} {f g : TenF}
variable {ι : Type*} {s : Finset ι} {F : ι → TenF}

namespace During

variable {I J : Set ℝ}

theorem mono (hf : During I f) (h : I ⊆ J) : During J f := fun x hx =>
  hf x (fun hi => hx (h hi))

theorem inter (hi : During I f) (hj : During J f) : During (I ∩ J) f := by
  intro x hx
  by_cases xi : x 0 ∈ I
  · exact hj x (fun xj => hx ⟨xi, xj⟩)
  · exact hi x xi

theorem zero : During I 0 := fun _ _ => rfl

theorem add (hf : During I f) (hg : During I g) : During I (f + g) := by
  intro x hx
  rw [Pi.add_apply, hf x hx, hg x hx, zero_add]

theorem smul (hf : During I f) (r : ℝ) : During I (r • f) := by
  intro x hx
  rw [Pi.smul_apply, hf x hx, smul_zero]

theorem sum (h : ∀ i ∈ s, During I (F i)) : During I (∑ i ∈ s, F i) := by
  intro x hx
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero (fun i hi => h i hi x hx)

theorem shift (hf : During I f) (a) : During ((· + a) ⁻¹' I) (ER.shift a f) := by
  intro x hx
  apply hf
  exact hx

end During

namespace Retarded

theorem zero : Retarded c 0 :=
  ⟨⟨_, CBd.zero⟩, 0, During.zero⟩

theorem add (hf : Retarded c f) (hg : Retarded c g) : Retarded c (f + g) := by
  obtain ⟨⟨_, bf⟩, a, ha⟩ := hf
  obtain ⟨⟨_, bg⟩, b, hb⟩ := hg
  refine ⟨⟨_, bf.add bg⟩, min a b, ha.mono ?_ |>.add (hb.mono ?_)⟩
  · exact Ici_subset_Ici.mpr (min_le_left ..)
  · exact Ici_subset_Ici.mpr (min_le_right ..)

theorem smul (hf : Retarded c f) (r : ℝ) : Retarded c (r • f) := by
  obtain ⟨⟨_, bf⟩, a, ha⟩ := hf
  exact ⟨⟨_, bf.const_smul r⟩, a, ha.smul r⟩

theorem sum (h : ∀ i ∈ s, Retarded c (F i)) : Retarded c (∑ i ∈ s, F i) :=
  Finset.sum_induction F (Retarded c) (fun _ _ => add) zero h

theorem shift (hf : Retarded c f) (a : ℝ) : Retarded c (ER.shift a f) := by
  obtain ⟨⟨_, bf⟩, b, hb⟩ := hf
  exact ⟨⟨_, bf.translate _⟩, b - a, (hb.shift a).mono
    (fun t => show b ≤ t+a → b-a ≤ t from sub_le_iff_le_add.mpr)⟩

theorem neg (hf : Retarded c f) : Retarded c (-f) := by simpa using hf.smul (-1)

theorem sub (hf : Retarded c f) (hg : Retarded c g) : Retarded c (f-g) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

end Retarded

namespace Transient

theorem during (hf : Transient c f) : ∃ a b, During (Icc a b) f := by
  obtain ⟨a, ha⟩ := hf.start
  obtain ⟨b, hb⟩ := hf.stop
  exact ⟨a, b, ha.inter hb⟩

theorem of_during {M a b} (h : CBd (c.r + 1000) f M) (d : During (Icc a b) f) :
    Transient c f :=
  ⟨⟨⟨M, h⟩, a, d.mono (fun _ hx => hx.1)⟩, b, d.mono (fun _ hx => hx.2)⟩

theorem zero : Transient c 0 := ⟨.zero, 0, .zero⟩

theorem add (hf : Transient c f) (hg : Transient c g) : Transient c (f + g) := by
  obtain ⟨hr, a, ha⟩ := hf
  obtain ⟨hs, b, hb⟩ := hg
  exact ⟨hr.add hs, max a b,
    (ha.mono (Iic_subset_Iic.mpr (le_max_left ..))).add
      (hb.mono (Iic_subset_Iic.mpr (le_max_right ..)))⟩

theorem smul (hf : Transient c f) (r : ℝ) : Transient c (r • f) := by
  obtain ⟨hr, a, ha⟩ := hf
  exact ⟨hr.smul r, a, ha.smul r⟩

theorem shift (hf : Transient c f) (a : ℝ) : Transient c (ER.shift a f) := by
  obtain ⟨hr, b, hb⟩ := hf
  exact ⟨hr.shift a, b - a, (hb.shift a).mono
    (fun t => show t+a ≤ b → t ≤ b-a from le_sub_iff_add_le.mpr)⟩

theorem sum (h : ∀ i ∈ s, Transient c (F i)) : Transient c (∑ i ∈ s, F i) :=
  Finset.sum_induction F (Transient c) (fun _ _ => add) zero h

theorem neg (hf : Transient c f) : Transient c (-f) := by simpa using hf.smul (-1)

theorem sub (hf : Transient c f) (hg : Transient c g) : Transient c (f-g) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

end Transient

/-! ## Echo powers acting on unstable states

These general identities are useful when tracking a coefficient from the
reference seam to the i-th seam and back.
-/

namespace ZEcho

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E ≃L[ℝ] E) (i j : ℤ) (x : E)

theorem zero : (A ^ (0 : ℤ)) x = x := by rw [zpow_zero]; rfl

theorem add : (A ^ (i+j)) x = (A ^ i) ((A ^ j) x) := by rw [zpow_add]; rfl

theorem succ : (A ^ (i+1)) x = A ((A ^ i) x) := by rw [add_comm, add, zpow_one]

theorem cancel : (A ^ i) ((A ^ (-i)) x) = x := by rw [← add, add_neg_cancel, zero]

end ZEcho
end Kernel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
