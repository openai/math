module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Green.API

/-! Real Schur complement argument for bordering a period map:
at a splitting below one, invert the mismatch map on the stable component.
For the past part and a border, a finite square system remains.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Green

set_option autoImplicit false

public section

noncomputable section

section

variable {E : Type} [AddCommGroup E] [Module ℝ E] {p : Gauge E}
  {A : Module.End ℝ E} {s M : ℝ} {x f : E}

theorem fixed_mem_past (hp : p.Valid) (hs : s ≤ 0) (hx : p.mem x) (e : A x = x) :
    x ∈ Past p A s := by
  obtain ⟨C, h⟩ := hx
  refine (mem_past hp).mpr ⟨fun _ => x, ⟨C, hp.nonneg h, fun n hn => hp.mono h ?_⟩,
    homogeneous_iff.mpr (fun _ => e.symm), rfl⟩
  exact le_mul_of_one_le_right (hp.nonneg h) (Real.one_le_exp
    (mul_nonneg_of_nonpos_of_nonpos (Int.cast_nonpos.mpr hn) hs))

theorem Gap.fixed_zero (h : Gap p A s) (hp : p.Valid) (hs : s ≤ 0)
    (hx : x ∈ Stable p A s) (e : A x = x) : x = 0 := by
  obtain ⟨C, hx'⟩ := (mem_stable hp).mp hx
  have hb : p.mem x := ⟨C, by simpa using hx' 0⟩
  exact Submodule.disjoint_def.mp h x (fixed_mem_past hp hs hb e) hx

/-- Solve at the frequency one, on the stable component. -/
def backsolve (p : Gauge E) (A : Module.End ℝ E) (s : ℝ) : Module.End ℝ E :=
  factorOn (· ∈ Stable p A s) (LinearMap.id - A) LinearMap.id ∘ₗ
    (LinearMap.id - proj p A s)

theorem Gap.backsolve_eq (h : Gap p A s) (hp : p.Valid) (hs : s ≤ 0)
    (hx : x ∈ Stable p A s) (e : x - A x = f - proj p A s f) :
    backsolve p A s f = x := by
  unfold backsolve
  rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, ← e]
  exact factorOn_apply (Stable p A s) (LinearMap.id - A) LinearMap.id
    (fun _ hy he => h.fixed_zero hp hs hy (sub_eq_zero.mp he).symm) hx

theorem Split.backsolve_spec (h : Split p p A s M) (hp : p.Valid) (hs : s ≤ 0)
    {C : ℝ} (hf : p f C) :
    backsolve p A s f ∈ Stable p A s ∧
    backsolve p A s f - A (backsolve p A s f) = f - proj p A s f ∧
    p (backsolve p A s f) (M * C) := by
  obtain ⟨y, hy, e, b⟩ := h.tilt (z := 1) (by simpa using Real.exp_le_one_iff.mpr hs)
    (hp.cx_single.mpr hf)
  rw [one_smul] at e
  have e' : y.re - A y.re = (Cx.single f).re - proj p A s (Cx.single f).re :=
    congrArg Cx.re e
  rw [Cx.single_re] at e'
  rw [h.gap.backsolve_eq hp hs (hy 1) e']
  exact ⟨hy 1, e', hp.cx_re b⟩

theorem Split.solve_neg (h : Split p p A s M) (hp : p.Valid) (hs : s ≤ 0)
    {C : ℝ} (hf : p f C) :
    ∃ x ∈ Stable p A s, x - A x = f - proj p A s f ∧ p x (M * C) :=
  ⟨_, h.backsolve_spec hp hs hf⟩

end

variable {E : Type} [AddCommGroup E] [Module ℝ E]
  {F : Type} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
  {p : Gauge E} {A : Module.End ℝ E} {s M : ℝ}

/-- At a splitting below one, border the fixed point equation by as many knobs
as readings. A trivial kernel implies surjectivity. -/
theorem Split.border (h : Split p p A s M) (hp : p.Valid) (hs : s ≤ 0)
    {K : F →ₗ[ℝ] E} (hk : ∀ b, p.mem (K b)) (R : (E × F) →ₗ[ℝ] F)
    (hi : ∀ x b, p.mem x → x - A x = K b → R (x,b) = 0 → x = 0 ∧ b = 0)
    {f : E} (hf : p.mem f) (y : F) :
    ∃ x b, p.mem x ∧ x - A x = f + K b ∧ R (x,b) = y := by
  -- On the stable part, solve in terms of the past part and knobs.
  let S := backsolve p A s
  let π := proj p A s
  let H := Past p A s
  let a : H × F →ₗ[ℝ] E := H.subtype ∘ₗ LinearMap.fst ..
  let b : H × F →ₗ[ℝ] F := LinearMap.snd ..
  let x := a + S ∘ₗ K ∘ₗ b
  -- Now keep the residual within H:
  let r := a - A ∘ₗ a - π ∘ₗ K ∘ₗ b
  have sm {v} (hv : p.mem v) : p.mem (S v) ∧ S v - A (S v) = v - π v := by
    obtain ⟨_, hv⟩ := hv
    obtain ⟨_, e, hh⟩ := h.backsolve_spec hp hs hv
    exact ⟨⟨_,hh⟩,e⟩
  have hr (z) : r z ∈ H :=
    H.sub_mem (H.sub_mem z.1.2 (h.bij.1 z.1.2)) (h.projects.mem _)
  have hx (z) : p.mem (x z) := hp.add_mem (h.higher z.1.2) (sm (hk _)).1
  have eqn (z) : x z - A (x z) = r z + K (b z) := by
    change a z + S (K (b z)) - A (a z + S (K (b z))) = a z - A (a z) - π (K (b z)) + K (b z)
    rw [map_add, add_sub_add_comm, (sm (hk _)).2, sub_add_eq_add_sub _ (π _), add_sub_assoc _ _ (π _)]
  -- This gives a square system.
  let L : Module.End ℝ (H × F) :=
    (r.codRestrict H hr).prod (R ∘ₗ x.prod b)
  have : FiniteDimensional ℝ H := h.fd
  have onto : Function.Surjective L := by
    refine LinearMap.injective_iff_surjective.mp ?_
    apply (injective_iff_map_eq_zero L).mpr
    intro z hz
    have e : r z = 0 := congrArg (fun q : H × F => (q.1 : E)) hz
    obtain ⟨hx, hb⟩ := hi _ _ (hx z) (by rw [eqn, e, zero_add]) (congrArg Prod.snd hz)
    change a z + S (K (b z)) = 0 at hx
    rw [hb, map_zero, map_zero, add_zero] at hx
    exact Prod.ext (Subtype.ext hx) hb
  -- For nonzero data, first add the stable response. Both remaining requirements,
  -- the past defect and the mismatch in the reading, are now finite.
  obtain ⟨z,hz⟩ := onto (⟨π f, h.projects.mem _⟩, y - R (S f,0))
  have e : r z = π f := congrArg (fun q : H × F => (q.1 : E)) hz
  have t : R (x z, b z) = y - R (S f,0) := congrArg Prod.snd hz
  refine ⟨S f + x z, b z, hp.add_mem (sm hf).1 (hx z), ?_, ?_⟩
  · rw [map_add, add_sub_add_comm, (sm hf).2, eqn, e, ← add_assoc, sub_add_cancel]
  · rw [← zero_add (b z), ← Prod.mk_add_mk, map_add, t, add_sub_cancel]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Green
