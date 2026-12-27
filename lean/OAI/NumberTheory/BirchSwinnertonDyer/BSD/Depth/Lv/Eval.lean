module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Damping.Seam

/-! # Evaluating disk-local series -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.P3.Vol Filter Topology

namespace BSD.Depth.Lv

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
  {A B D : C} {r : ℝ} {f g : Series A B}

private def tail (f : Series A B) : Series A B :=
  fun n => f (n+1)

private theorem tail_local (h : IsLocal r f) : IsLocal r (tail f) := by
  obtain ⟨b,hb,h⟩ := LWeight.coeffs h
  refine LWeight.of_coeffs hb ?_
  refine (h.reindex fun p : Unit × ℕ => (p.1,p.2+1)).of_le_add (.const _ (-b)) ?_
  intro p; push_cast; apply le_of_eq; ring

variable {𝕜 : Type*} [RCLike 𝕜] [Linear 𝕜 C] [CostLinear 𝕜 C]

theorem LWeight.eval {I : Type*} {u w : I → ℝ} {X Y : I → C}
    {F : ∀ i, Series (X i) (Y i)} (h : LWeight r u w F)
    {z : I → 𝕜} (hz : ∀ i, ‖z i‖ ≤ r) :
    Weight u w (fun i => Formal.eval (F i) (z i)) := by
  obtain ⟨b,hb,h⟩ := h
  obtain ⟨c,hc,hb⟩ := shrink hb
  exact h.eval (Damping.room_linear hb) (fun i => (hz i).trans hc.le)

namespace IsLocal

variable {z : 𝕜}

theorem hasSum_eval (h : IsLocal r f) (hz : ‖z‖ ≤ r) :
    HasSum (fun n => z^n • f n) (Formal.eval f z) := by
  obtain ⟨b,hb,h⟩ := h
  obtain ⟨c,hc,hb⟩ := shrink hb
  exact Damping.Single.hasSum_eval h (Damping.room_linear hb) (hz.trans hc.le)

theorem eval_comp {g : Series B D} (h : IsLocal r f) (k : IsLocal r g) (hz : ‖z‖ ≤ r) :
    Formal.eval (f ≫ g) z = Formal.eval f z ≫ Formal.eval g z := by
  obtain ⟨b,hb,h⟩ := h
  obtain ⟨c,hc,k⟩ := k
  have hr : r < Real.exp (min b c) := by rcases le_total b c with e | e <;> simp [e,hb,hc]
  obtain ⟨d,hd,hr⟩ := shrink hr
  exact Damping.Single.eval_comp (h.lower (min_le_left b c)) (k.lower (min_le_right b c))
    (Damping.room_linear hr) (hz.trans hd.le)

theorem eval_add (h : IsLocal r f) (k : IsLocal r g) (hz : ‖z‖ ≤ r) :
    Formal.eval (f+g) z = Formal.eval f z + Formal.eval g z := by
  apply ((h.add k).hasSum_eval hz).unique
  simpa [smul_add] using (h.hasSum_eval hz).add (k.hasSum_eval hz)

theorem continuousAt (h : IsLocal r f) (hz : ‖z‖ ≤ r) :
    ContinuousAt (fun z => Formal.eval f z) z := by
  obtain ⟨b,hb,h⟩ := h
  obtain ⟨c,hc,hb⟩ := shrink hb
  let s := {x : 𝕜 | ‖x‖ ≤ Real.exp c}
  have hs : s ∈ 𝓝 z := continuous_norm.continuousAt (ge_mem_nhds (hz.trans_lt hc))
  refine ContinuousWithinAt.continuousAt ?_ hs
  rw [_root_.continuousWithinAt_iff_continuousAt_domRestrict _ (mem_of_mem_nhds hs)]
  exact (h.pull fun _ => ()).tendsto_eval (Damping.room_linear hb) (fun x => x.property)
    continuous_subtype_val.continuousAt tendsto_const_nhds

private theorem step (h : IsLocal r f) (hz : ‖z‖ ≤ r) :
    z • Formal.eval (tail f) z = Formal.eval f z - f 0 := by
  apply (((tail_local h).hasSum_eval hz).const_smul z).unique
  simpa [tail,smul_smul,pow_succ'] using (hasSum_nat_add_iff' 1).mpr (h.hasSum_eval hz)

theorem ext {s : ℝ} (h : IsLocal r f) (k : IsLocal s g)
    (he : ∀ᶠ z : 𝕜 in 𝓝 0, Formal.eval f z = Formal.eval g z) : f = g := by
  replace ⟨r,hr,h⟩ := h.thicken
  replace ⟨s,hs,k⟩ := k.thicken
  have hr' := (max_lt_iff.mp hr).2
  have hs' := (max_lt_iff.mp hs).2
  replace he := he.filter_mono (nhdsWithin_le_nhds (s := {(0:𝕜)}ᶜ))
  ext n
  induction n generalizing f g
  all_goals
    have e : f 0 = g 0 := by
      simpa using tendsto_nhds_unique_of_eventuallyEq
        ((h.continuousAt (by simpa using hr'.le)).mono_left nhdsWithin_le_nhds)
        ((k.continuousAt (by simpa using hs'.le)).mono_left nhdsWithin_le_nhds) he
  case zero => exact e
  case succ n ih =>
    refine ih (tail_local h) (tail_local k) ?_
    filter_upwards [he, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds
        (continuous_norm.continuousAt (ge_mem_nhds (show ‖(0:𝕜)‖ < min r s by simp [hr',hs'])))]
      with z ez hz hzs
    obtain ⟨hzr,hzs⟩ := le_min_iff.mp (show ‖z‖ ≤ min r s from hzs)
    apply smul_right_injective _ (show z ≠ 0 from hz)
    dsimp only
    rw [h.step hzr,k.step hzs,ez,e]

omit [Linear 𝕜 C] [CostLinear 𝕜 C] in
theorem eventually (h : IsLocal r f) (hz : ‖z‖ ≤ r) :
    ∀ᶠ y in 𝓝 z, IsLocal ‖y‖ f := by
  obtain ⟨s,hs,h⟩ := h.thicken
  filter_upwards [continuous_norm.continuousAt (ge_mem_nhds (hz.trans_lt (max_lt_iff.mp hs).1))]
    with y hy
  exact h.restrict hy

end IsLocal
end BSD.Depth.Lv

end OAI.NumberTheory.BirchSwinnertonDyer
