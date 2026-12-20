module
public import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Map
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Rectangle

/-!
# Stability across an external pair of fans

We assume that each cylinder is lattice-preserving on the interval
of interest. (This is convenient but shouldn't be necessary in some
ambient categories, since the packet equalities are split.)
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Cut

variable {C : Sheet} [C.Tensor] [C.Rectangle]
  {Λ Λ' : Type*} {A B D U : C.Cut} {a b : ℝ}
  {P P' : Λ → ℝ → C.Cut} {Q Q' : Λ' → ℝ → C.Cut}

theorem IsFan.stable_mul_right (h : IsFan ⊥ A a P)
    (f : LatMapOn ⊥ A ⊥ D (· * B))
    (e : ∀ i t, P i t * B = P' i t)
    {X : C.Cut} (hX : FanStable ⊥ A a P X) (hU : U ≤ B) :
    FanStable ⊥ D a P' (X * U) := by
  have m : X * U ∈ Set.Icc ⊥ D :=
    ⟨bot_le,(mul_le_mul' hX.mem.2 hU).trans f.hi.le⟩
  refine ⟨m,fun hp => ((h.map f e).compl hp).splits m ?_⟩
  obtain ⟨x,y,p,rfl,rfl⟩ := (h.map_pair_iff f e).mp hp
  calc
    X * U = (X ⊓ x) * U ⊔ (X ⊓ y) * U := by rw [← sup_mul_cut, (hX.splits p).sup]
    _ ≤ _ := sup_le_sup
      (le_inf (mul_le_mul' inf_le_left le_rfl) (mul_le_mul' inf_le_right hU))
      (le_inf (mul_le_mul' inf_le_left le_rfl) (mul_le_mul' inf_le_right hU))

theorem IsFan.stable_mul_left (h : IsFan ⊥ B b Q)
    (f : LatMapOn ⊥ B ⊥ D (A * ·))
    (e : ∀ i t, A * Q i t = Q' i t)
    {X : C.Cut} (hU : U ≤ A) (hX : FanStable ⊥ B b Q X) :
    FanStable ⊥ D b Q' (U * X) := by
  have m : U * X ∈ Set.Icc ⊥ D :=
    ⟨bot_le,(mul_le_mul' hU hX.mem.2).trans f.hi.le⟩
  refine ⟨m,fun hp => ((h.map f e).compl hp).splits m ?_⟩
  obtain ⟨x,y,p,rfl,rfl⟩ := (h.map_pair_iff f e).mp hp
  calc
    U * X = U * (X ⊓ x) ⊔ U * (X ⊓ y) := by rw [← mul_sup_cut, (hX.splits p).sup]
    _ ≤ _ := sup_le_sup
      (le_inf (mul_le_mul' le_rfl inf_le_left) (mul_le_mul' hU inf_le_right))
      (le_inf (mul_le_mul' le_rfl inf_le_left) (mul_le_mul' hU inf_le_right))

theorem IsFan.stable_cylinder_right (h : IsFan ⊥ A a P)
    (f : LatMapOn ⊥ A ⊥ D (· * B))
    (e : ∀ i t, P i t * B = P' i t) (hU : U ≤ B) :
    FanStable ⊥ D a P' (A * U) :=
  h.stable_mul_right f e h.stable_hi hU

theorem IsFan.stable_cylinder_left (h : IsFan ⊥ B b Q)
    (f : LatMapOn ⊥ B ⊥ D (A * ·))
    (e : ∀ i t, A * Q i t = Q' i t) (hU : U ≤ A) :
    FanStable ⊥ D b Q' (U * B) :=
  h.stable_mul_left f e hU h.stable_hi

theorem CompatibleFans.of_cylinder (hp : IsFan ⊥ A a P) (hq : IsFan ⊥ B b Q)
    (f : LatMapOn ⊥ A ⊥ D (· * B)) (g : LatMapOn ⊥ B ⊥ D (A * ·))
    (ep : ∀ i t, P i t * B = P' i t) (eq : ∀ i t, A * Q i t = Q' i t) :
    CompatibleFans ⊥ D a b P' Q' where
  left := hp.map f ep
  right := hq.map g eq
  stable_left i t := ep i t ▸ hq.stable_cylinder_left g eq (hp.mem i t).2
  stable_right i t := eq i t ▸ hp.stable_cylinder_right f ep (hq.mem i t).2

end OAI.NumberTheory.BSD.RADCOM
