module
public import OAI.NumberTheory.Beal.Cone.Costs
public import OAI.NumberTheory.Beal.Degree.Power
public import OAI.NumberTheory.Beal.Bose.Slice

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.BoseSlice
open Cone Finset Real

variable {L : PriceModel} {X D : Type} {M : Leg L X}
variable {s : ℝ}

private theorem rescue_of_spikes [Costs] [Finite X] (c : Plane)
    (h : ∀ w : X, ∃ g ∈ M.space, L.av (g w) = exp (-s) ∧ ∀ v ≠ w, g v = 0) :
    (Body.tap L c id).FrameLE (M.atSite c) s := by
  choose g hg hnorm hzero using h
  have hne (w : X) : g w w ≠ 0 := L.av.pos_iff.mp (by rw [hnorm]; positivity)
  rw [← Leg.tap_atSite]
  suffices hp : ∀ f ∈ (Leg.tap L (id : X → X)).space, L.scl s • f ∈ M.space by
    simpa using Costs.leg_discount c _ (L.scl_ne_zero s) hp
  intro f hf
  let a (w : X) := (L.scl s / g w w) * f w
  have ha (w : X) : L.av (a w) ≤ 1 := by
    simpa [a, hnorm, map_div₀] using (L.mem_int.mp ((Leg.mem_tap.mp hf).1 w))
  let := Fintype.ofFinite X
  have eq : L.scl s • f = ∑ w, a w • g w := by
    funext v
    rw [Finset.sum_apply, sum_eq_single v]
    · simp only [Pi.smul_apply, smul_eq_mul, a]
      rw [mul_right_comm _ (f v) (g v v), div_mul_cancel₀ _ (hne v)]
    · intro w _ hw
      rw [Pi.smul_apply, hzero w v hw.symm, smul_zero]
    · simp
  rw [eq]
  exact M.space.sum_mem (fun w _ => L.smul_mem (ha w) (hg w))

variable {u : L.K}

/-- A spike built from as many factors as the degree. -/
private theorem spike (hM : M.Closed) (w : X) [Fintype D]
    (hu : L.av u = exp (-s))
    (t : D → X → L.K)
    (ht : ∀ d, u • t d ∈ M.space)
    (hnorm : ∀ d, L.av (t d w) = 1)
    (hk : ∀ v ≠ w, ∃ d, t d v = 0) :
    ∃ g ∈ M.space, L.av (g w) = exp (-(Fintype.card D * s)) ∧ ∀ v ≠ w, g v = 0 := by
  refine ⟨∏ d, u • t d, hM.subring.prod_mem (fun d _ => ht d), ?_, ?_⟩
  · rw [prod_apply, map_prod]
    simp [hnorm, hu, ← exp_nat_mul]
  · intro v hv
    obtain ⟨d, hd⟩ := hk v hv
    rw [prod_apply]
    exact prod_eq_zero (mem_univ d) (by simp [hd])

private theorem factor_mem {y : X → L.K} (hy : u • y ∈ M.space)
    {z : L.K} (hz : L.av (u*z) ≤ 1) :
    u • (fun v => y v - z) ∈ M.space := by
  change u • (y - fun _ => z) ∈ _
  rw [smul_sub]
  exact M.space.sub_mem hy (M.const_mem _ hz)

private theorem int_mul (hs : 0 ≤ s) (hu : L.av u = exp (-s))
    {z : L.K} (hz : L.av z ≤ 1) : L.av (u*z) ≤ 1 := by
  rw [map_mul, hu]
  exact (mul_le_of_le_one_left (L.av.nonneg _) (by simpa using hs)).trans hz

variable [Costs]

private theorem rescue_label_id [Finite X] (c : Plane)
    (hs : 0 ≤ s) (hu : L.av u = exp (-s)) {x : X → L.K}
    (hx : ∀ i, L.av (x i) ≤ 1) (hsep : Pairwise fun i j => L.av (x i - x j) = 1) :
    (Body.tap L c id).FrameLE ((Leg.power L (u • x)).atSite c)
      (((Nat.card X : ℝ) - 1) * s) := by
  apply rescue_of_spikes
  intro w
  classical
  let := Fintype.ofFinite X
  have : Nonempty X := ⟨w⟩
  have eq : (Nat.card X : ℝ) - 1 = Fintype.card {v // v ≠ w} := by
    simp [Fintype.card_subtype_compl, Nat.card_eq_fintype_card,
      Nat.cast_sub (show 1 ≤ Fintype.card X from Fintype.card_pos)]
  rw [eq]
  have mem := Leg.mem_power (f := u • x) (fun i => int_mul hs hu (hx i))
  exact spike (Leg.closed_power ..) w hu (fun (i : {v // v ≠ w}) v => x v - x i.val)
    (fun i => factor_mem mem (int_mul hs hu (hx i.val)))
    (fun i => hsep i.property.symm)
    (fun v hv => ⟨⟨v,hv⟩, sub_self _⟩)

/-- Single-coordinate rescue. -/
theorem rescue_label [Finite X] {Y : Type} [Finite Y] (c : Plane) (f : X → Y)
    (hs : 0 ≤ s) (hu : L.av u = exp (-s)) {x : Y → L.K}
    (hx : ∀ i, L.av (x i) ≤ 1) (hsep : Pairwise fun i j => L.av (x i - x j) = 1) :
    (Body.tap L c f).FrameLE ((Leg.power L (fun z => u * x (f z))).atSite c)
      (((Nat.card Y : ℝ) - 1) * s) := by
  have h := (rescue_label_id c hs hu hx hsep).comap f
  rw [Leg.comap_atSite, Leg.comap_power (f := u • x) (fun i => int_mul hs hu (hx i)), Body.comap_tap] at h
  exact h

omit [Costs] in
theorem atSite_sum {α : Type*} (t : Finset α) (f : α → Leg L X) (c : Plane) :
    (∑ i ∈ t, f i).atSite c = ∑ i ∈ t, (f i).atSite c := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => simp [hi, ih]

variable {m n : ℕ}

/-- Multivariate rescue at the slice's total degree. -/
theorem rescue_slice (c : Plane)
    (hs : 0 ≤ s) (hu : L.av u = exp (-s)) {x : Fin m → L.K}
    (hx : ∀ i, L.av (x i) ≤ 1) (hsep : Pairwise fun i j => L.av (x i - x j) = 1)
    (k : Fin (n*m+1)) :
    (Body.tap L c id).FrameLE
      (∑ i, (Leg.power L (fun v : Slice m n k => u * x (v.val i))).atSite c)
      (k.val * s) := by
  let y (i) (v : Slice m n k) := x (v.val i)
  let M := ∑ i, Leg.power L (u • y i)
  rw [← atSite_sum]
  apply rescue_of_spikes (M := M)
  intro w
  have mem (i) : u • y i ∈ M.space := by
    have h : Leg.power L (u • y i) ≤ M :=
      single_le_sum (f := fun j => Leg.power L (u • y j)) (by simp) (mem_univ i)
    exact h (Leg.mem_power (fun v => int_mul hs hu (hx (v.val i))))
  have hclosed : M.Closed := Leg.Closed.sum (fun _ _ => Leg.closed_power ..)
  let J := Σ i, Fin (w.val i).val
  have eq : Fintype.card J = k.val := by simp [J, sum_val]
  let lab (j : J) : Fin m := ⟨j.2.val, j.2.isLt.trans (w.val j.1).isLt⟩
  rw [← eq]
  refine spike hclosed w hu (fun j v => y j.1 v - x (lab j))
    (fun j => factor_mem (mem j.1) (int_mul hs hu (hx (lab j)))) ?_ ?_
  · intro j
    exact hsep (Fin.ne_of_gt j.2.isLt)
  · intro v hv
    obtain ⟨i, hi⟩ := descent hv
    exact ⟨⟨i, ⟨_, hi⟩⟩, sub_self _⟩

end OAI.NumberTheory.Beal.BoseSlice
