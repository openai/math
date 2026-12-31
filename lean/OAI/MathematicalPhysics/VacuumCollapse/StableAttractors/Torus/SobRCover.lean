module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobRCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI

-- internal

/-!
# Cover cost and geometry theorems
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false

open Set Filter

variable {d : ℕ}

theorem cell_outside (s : Set (X d)) :
    cell (outside s) = (closure (cell s))ᶜ := /-impl-/ by
  let u := interior (outside s)
  have hp : Per (· ∈ outside s) := fun x k => congrArg Not (per_cell s x k)
  have hc : cell u = u := hp.interior.cell_eq isOpen_interior
  unfold u at hc
  rw [cell_interior] at hc
  rw [hc, outside, interior_compl]

namespace ConeCover

variable (c : ConeCover d)

/-- Cost characterization. -/
theorem cost_le_iff (k : ℕ) (C : ℝ) :
    c.cost k ≤ C ↔
      1 ≤ C ∧ (c.N : ℝ) ≤ C ∧ (∀ i, (c.stub i).r⁻¹ ≤ C) ∧
      ∀ i (w : List (Fin d)), w.length ≤ k →
        ∀ x, ‖pds w (c.weight i) x‖ ≤ C ^ (w.length + 1) := /-impl-/ by
  let S := {C : ℝ | 1 ≤ C ∧ (c.N : ℝ) ≤ C ∧ (∀ i, (c.stub i).r⁻¹ ≤ C) ∧
    ∀ i (w : List (Fin d)), w.length ≤ k →
      ∀ x, ‖pds w (c.weight i) x‖ ≤ C ^ (w.length + 1)}
  change sInf S ≤ C ↔ C ∈ S
  have hb : BddBelow S := ⟨1, fun _ h => h.1⟩

  have hne : S.Nonempty := by
    have hi (i) : ∃ r, CBd k (c.weight i) r :=
      (c.per i).cBd ((c.smooth i).of_le (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)))
    choose r hr using hi
    have hev : ∀ᶠ B in atTop, ∀ i, r i ≤ B ∧ (c.stub i).r⁻¹ ≤ B :=
      eventually_all.mpr fun _ => (eventually_ge_atTop _).and (eventually_ge_atTop _)
    obtain ⟨B, hB, h1, hN⟩ := (hev.and ((eventually_ge_atTop 1).and
      (eventually_ge_atTop (c.N : ℝ)))).exists
    exact ⟨B, h1, hN, fun i => (hB i).2, fun i w hw x =>
      ((hr i).bound w hw x).trans ((hB i).1.trans (le_self_pow₀ h1 (by omega)))⟩
  have hc : IsClosed S := by
    unfold S
    simp only [ofPred_and, ofPred_forall]
    exact (isClosed_le continuous_const continuous_id').inter
      ((isClosed_le continuous_const continuous_id').inter
        ((isClosed_iInter fun _ => isClosed_le continuous_const continuous_id').inter
          (isClosed_iInter fun _ => isClosed_iInter fun _ =>
            isClosed_iInter fun _ => isClosed_iInter fun _ =>
              isClosed_le continuous_const (continuous_id'.pow _))))
  refine ⟨fun h => ?_, csInf_le hb⟩
  obtain ⟨h1, hN, hr, hw⟩ := hc.csInf_mem hne hb
  exact ⟨h1.trans h, hN.trans h, fun i => (hr i).trans h, fun i w hl x =>
    (hw i w hl x).trans (pow_le_pow_left₀ (zero_le_one.trans h1) h _)⟩

theorem one_le_cost (k : ℕ) : 1 ≤ c.cost k :=
  ((c.cost_le_iff k _).mp le_rfl).1

theorem N_le_cost (k : ℕ) : (c.N : ℝ) ≤ c.cost k :=
  ((c.cost_le_iff k _).mp le_rfl).2.1

theorem inv_r_le_cost (k : ℕ) (i : Fin c.N) : (c.stub i).r⁻¹ ≤ c.cost k :=
  ((c.cost_le_iff k _).mp le_rfl).2.2.1 i

theorem weight_bound (k : ℕ) (i : Fin c.N) (w : List (Fin d)) (hw : w.length ≤ k)
    (x : X d) : ‖pds w (c.weight i) x‖ ≤ c.cost k ^ (w.length + 1) :=
  ((c.cost_le_iff k _).mp le_rfl).2.2.2 i w hw x

theorem cost_mono : Monotone c.cost :=
  fun _ k h => (c.cost_le_iff ..).mpr
    ⟨c.one_le_cost k, c.N_le_cost k, c.inv_r_le_cost k,
      fun i w hw => c.weight_bound k i w (hw.trans h)⟩

theorem one_le_loss (k : ℕ) : 1 ≤ c.loss k :=
  one_le_pow₀ (c.one_le_cost _)

theorem exists_patch (x : X d) : ∃ i, x ∈ tsupport (c.weight i) := by
  by_contra! hn
  have hz (i) : c.weight i x = 0 := image_eq_zero_of_notMem_tsupport (hn i)
  have := c.partition x
  simp [hz] at this

variable {c} {s : Set (X d)}

theorem Valid.neg (h : c.Valid s) : (-c).Valid (outside s) := /-impl-/ by
  intro i z hz x y hx hy hx' hs
  rw [cell_outside] at hx' ⊢
  have hx'' : x ∈ (cell s)ᶜ :=
    closure_minimal (compl_subset_compl.mpr subset_closure)
      (isOpen_cell s).isClosed_compl hx'
  intro ht
  change dist x z ≤ 8 * (-(c.stub i)).size at hx
  change dist y z ≤ 8 * (-(c.stub i)).size at hy
  rw [Stub.neg_size] at hx hy
  exact hx'' (h i z hz y x hy hx ht
    (by rw [← neg_sub]; exact (c.stub i).neg_shift hs))

theorem Valid.inwardAt (h : c.Valid s) (i : Fin c.N)
    {z} (hz : z ∈ tsupport (c.weight i)) :
    InwardAt (cell s) z (c.stub i).v (c.stub i).r := /-impl-/ by
  intro x hx hxz w hw t ht
  let a := c.stub i
  have hs : t • w ∈ a.shifts :=
    ⟨t, ⟨ht.1, ht.2.trans (a.r_le_size.trans a.small)⟩, w, hw, rfl⟩
  have hd := hxz.trans a.r_le_size
  rw [(isOpen_cell s).interior_eq]
  apply h i z hz x (x+t • w) _ _ hx (by simpa using hs)
  · exact hd.trans (le_mul_of_one_le_left a.size_pos.le (by norm_num))
  · refine (dist_triangle _ x _).trans ?_
    rw [dist_eq_norm, add_sub_cancel_left]
    exact (add_le_add (a.bound_shift hs) hd).trans (by
      change _ ≤ 8 * a.size
      linarith only [a.size_pos])

theorem commonCones {S : Set (Set (X d))} (h : ∀ s ∈ S, c.Valid s) :
    CommonCones (cell '' S) (c.cost 0)⁻¹ := /-impl-/ by
  intro x
  obtain ⟨i, hi⟩ := c.exists_patch x
  refine ⟨(c.stub i).v, (c.stub i).norm_le_size.trans (c.stub i).small, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  apply ((h s hs).inwardAt i hi).mono
  simpa using inv_anti₀ (inv_pos.mpr (c.stub i).pos) (c.inv_r_le_cost 0 i)

theorem Valid.lip (h : c.Valid s) : LipDomain (cell s) := /-impl-/ by
  intro x _
  obtain ⟨i, hi⟩ := c.exists_patch x
  exact ⟨_, (h.inwardAt i hi).inward (c.stub i).pos⟩

theorem Valid.cell_outside_outside (h : c.Valid s) :
    cell (outside (outside s)) = cell s := /-impl-/ by
  rw [cell_outside, cell_outside, closure_compl, compl_compl,
    h.lip.interior_closure, (isOpen_cell s).interior_eq]

end ConeCover

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
