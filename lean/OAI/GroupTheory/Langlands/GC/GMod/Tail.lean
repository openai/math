module

public import OAI.GroupTheory.Langlands.GC.GMod.Cochains

/-!
# A homogeneous cochain is specified on rows starting with 1
-/

public section

noncomputable section

namespace OAI.GroupTheory.Langlands.GC.GMod

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A : GMod G} {i : ℕ}

omit [IsTopologicalGroup G] in
theorem val_from_tail (x : A.C i) (a t) :
    x.1 (a,t) = A.ρ a (x.1 (1,Row.map (fun b ↦ a⁻¹*b) t)) := by
  rw [← c_act, Row.map_cons, mul_one, Row.map_map,
    Row.map_congr (fun b ↦ mul_inv_cancel_left a b), Row.map_id]

omit [IsTopologicalGroup G] in
theorem ext_tail {x y : A.C i} (h : ∀ t, x.1 (1,t) = y.1 (1,t)) : x = y := by
  apply Subtype.ext
  funext t
  obtain ⟨a,t⟩ := t
  rw [val_from_tail x, val_from_tail y, h]

omit [IsTopologicalGroup G] in
theorem cont_tail (x : A.C i) : Continuous (fun t ↦ x.1 (1,t)) :=
  (c_cont x).comp (continuous_const.prodMk continuous_id)

/-- Define a homogeneous cochain by its values on rows starting with 1. -/
def ofTail (A : GMod G) (f : Row G i → A) (hf : Continuous f) : A.C i :=
  ⟨fun z ↦ A.ρ z.1 (f (Row.map (fun b ↦ z.1⁻¹*b) z.2)), by
    constructor
    · have hc : Continuous (fun z : Row G (i+1) ↦ Row.map (fun b ↦ z.1⁻¹*b) z.2) :=
        Row.continuous_family_map (u := fun a b : G ↦ a⁻¹*b)

          (continuous_fst.inv.mul continuous_snd)
      exact A.continuous_act_comp continuous_fst (hf.comp hc)
    · rintro g ⟨a,t⟩
      change A.ρ (g*a) (f (Row.map (fun b ↦ (g*a)⁻¹*b) (Row.map (fun b ↦ g*b) t))) =
        A.ρ g (A.ρ a (f (Row.map (fun b ↦ a⁻¹*b) t)))
      rw [act_mul, Row.map_map]
      rw [Row.map_congr (show ∀ b, (g*a)⁻¹*(g*b) = a⁻¹*b by
        intro; rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left])]⟩

theorem ofTail_val (f : Row G i → A) (hf) (t) :
    (A.ofTail f hf).1 (1,t) = f t := by
  change A.ρ 1 (f (Row.map (fun b ↦ (1 : G)⁻¹*b) t)) = _
  rw [act_one, inv_one, Row.map_congr one_mul, Row.map_id]

end OAI.GroupTheory.Langlands.GC.GMod
