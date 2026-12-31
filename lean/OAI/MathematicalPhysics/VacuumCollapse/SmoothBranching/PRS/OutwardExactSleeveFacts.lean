module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.OutwardExactSleeve
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardPlaceFacts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.Base
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Masks
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Jets

/-!
# Algebra and supports of cylinder-chamber transfers
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false

public section
noncomputable section

open Set Cyl Micro Ha Storm

variable {E : Type} [AddCommGroup E] [Module ℝ E]

theorem sleeveCut_one {x} (hx : rad x ≤ 0.14) : sleeveCut x = 1 :=
  Real.smoothTransition.one_of_one_le <| by linarith only [hx]

theorem sleeveCut_zero {x} (hx : 0.15 ≤ rad x) : sleeveCut x = 0 :=
  Real.smoothTransition.zero_of_nonpos <| by linarith only [hx]

theorem sector_wrap_free (b : Bool) (f : V 4 → E) (t : ℝ) {x : V 3} (hx : ‖x‖ < 3/4) :
    sector b f t x = sleeveCut x • f (putAt b (tx t x)) := by
  let g (z : V 3) := sleeveCut z • f (putAt b (tx t z))
  have hs : Short g := by
    intro z hz
    refine (norm_le_rad _).trans <| le_of_not_gt fun h => hz ?_
    unfold g
    rw [sleeveCut_zero (le_trans (by norm_num) h.le), zero_smul]
  rw [sector_def]
  exact hs.wrap_eq hx

theorem sector_apply (b : Bool) (f : V 4 → E) {x} (t : ℝ) (hx : rad x ≤ 0.14) :
    sector b f t x = f (putAt b (tx t x)) := by
  rw [sector_def, wrap_eq ((norm_le_rad _).trans_lt (hx.trans_lt (by norm_num))),
    sleeveCut_one hx, one_smul]

theorem sector_per (b : Bool) (f : V 4 → E) : Ground.Per (sector b f) univ :=
  fun t _ x k => by rw [sector_def, sector_def, wrap_grid]

private theorem rad_wrap (x : V 3) : rad (wrap x) = torRad x := by
  rw [← torRad_eq (mem_cube.mpr (norm_wrap x))]
  exact tPer_wrap torRad_per x

variable {b : Bool} {r : ℝ} {f : V 4 → E} {u : Ground E}

theorem sector_inBall (hf : Function.support f ⊆ zone b r) :
    InBall r (sector b f) := by
  intro t x hx
  rw [sector_def, show f _ = 0 from of_not_not ?_, smul_zero]
  exact fun h => (mem_outer.mp hx).not_ge <| by
    simpa only [sp_tx, rad_wrap] using putAt_mem_zone.mp (hf h)

theorem sector_inBall_mask (b : Bool) (f : V 4 → E) :
    InBall 0.15 (sector b f) := by
  intro t x hx
  rw [sector_def, sleeveCut_zero (by rw [rad_wrap]; exact (mem_outer.mp hx).le), zero_smul]

theorem sleeve_putAt (b : Bool) (u : Ground E) (y) :
    sleeve b u (putAt b y) = sleeveCut (sp y) • u.uncurry y := by
  rw [sleeve_def, indicator_of_mem (putAt_mem ..), getAt_putAt]

theorem sleeve_apply (b : Bool) (u : Ground E) {y} (hy : rad (sp y) ≤ 0.14) :
    sleeve b u (putAt b y) = u.uncurry y := by
  rw [sleeve_putAt, sleeveCut_one hy, one_smul]

theorem sleeve_support_mask (b : Bool) (u : Ground E) :
    Function.support (sleeve b u) ⊆ zone b 0.15 := by
  intro x hx
  by_cases hp : x ∈ port b
  · refine mem_zone.mpr ⟨hp, le_of_not_gt fun h => hx ?_⟩
    rw [sleeve_def, indicator_of_mem hp, sleeveCut_zero h.le, zero_smul]
  · exact (hx (by rw [sleeve_def, indicator_of_notMem hp])).elim

theorem sleeve_zero (b : Bool) (u : Ground E) : sleeve b u 0 = 0 := by
  by_contra h
  obtain ⟨y, _, hy⟩ := sleeve_support_mask b u (show 0 ∈ Function.support (sleeve b u) from h)
  exact putAt_ne _ _ hy

theorem sleeve_support (b : Bool) (hu : InBall r u) :
    Function.support (sleeve b u) ⊆ zone b r := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := sleeve_support_mask b u hx
  change rad (sp y) ≤ 0.15 at hy
  refine putAt_mem_zone.mpr <| le_of_not_gt fun h => hx ?_
  rw [sleeve_putAt, Ground.uncurry_apply, hu _ _ (mem_outer.mpr ?_), smul_zero]
  rw [torRad_eq (mem_cube_of_rad (hy.trans (by norm_num)))]
  exact h

theorem sleeve_sector (hr : r ≤ 0.14) (hf : Function.support f ⊆ zone b r) :
    sleeve b (sector b f) = f := by
  funext x
  by_cases hx : x ∈ zone b r
  · obtain ⟨y, hy, rfl⟩ := hx
    have h : rad (sp y) ≤ 0.14 := le_trans hy hr
    rw [sleeve_apply _ _ h, Ground.uncurry_apply, sector_apply _ _ _ h, tx_sp]
  · have hl : sleeve b (sector b f) x = 0 :=
      of_not_not fun h => hx (sleeve_support b (sector_inBall hf) h)
    have hr : f x = 0 := of_not_not fun h => hx (hf h)
    exact hl.trans hr.symm

theorem sector_sleeve (b : Bool) (hr : r ≤ 0.14) (hp : u.Per univ) (hu : InBall r u) :
    sector b (sleeve b u) = u := by
  funext t x
  rcases lt_or_ge r (torRad x) with h|h
  · rw [sector_inBall (sleeve_support b hu) _ _ (mem_outer.mpr h), hu _ _ (mem_outer.mpr h)]
  have hw : rad (wrap x) ≤ 0.14 := by rw [rad_wrap]; exact h.trans hr
  rw [sector_def, sleeveCut_one hw, one_smul, sleeve_apply _ _ (by rwa [sp_tx]),
    Ground.uncurry_tx]
  exact tPer_wrap (hp _ (mem_univ _)) x

/-! ## Echoes and twists -/

theorem sector_recenter (b : Bool) (p : ℤ) (f : V 4 → E) :
    sector b (recenter p f) = fun t => sector b f (t + shift p) := by
  funext t x
  rw [sector_def, sector_def, recenter_apply, ← putAt_dy, ← tx_add, add_zero]

theorem sleeve_recenter (b : Bool) (p : ℤ) (u : Ground E) :
    sleeve b (fun t => u (t + shift p)) = recenter p (sleeve b u) := by
  funext x
  rw [recenter_apply]
  by_cases hx : x ∈ zone b 0.15
  · obtain ⟨y, _, rfl⟩ := hx
    rw [← putAt_dy, sleeve_putAt, sleeve_putAt, Ground.uncurry_apply, Ground.uncurry_apply,
      Pi.add_apply, tx_zero, sp_add, sp_tx, add_zero]
  · exact (of_not_not fun h => hx (sleeve_support_mask _ _ h) :
        sleeve b (fun t => u (t + shift p)) x = 0).trans
      (of_not_not fun h => hx (dy_mem_zone.mp (sleeve_support_mask _ _ h))).symm

theorem sector_periodic (b : Bool) {p : ℕ} (hf : Echo p f) :
    Function.Periodic (sector b f) (shift p) :=
  fun t => congrFun ((sector_recenter b p f).symm.trans
    (congrArg _ (show recenter p f = f from funext hf))) t

theorem sleeve_echo (b : Bool) {p : ℕ} (hu : Function.Periodic u (shift p)) :
    Echo p (sleeve b u) := by
  have h : recenter p (sleeve b u) = sleeve b u := by rw [← sleeve_recenter, funext hu]
  exact congrFun h

theorem sector_twisted (b : Bool) {p : ℕ} {z : Circle} {f : Fin 2 → V 4 → E}
    (hf : Twists p z f) :
    Twisted (fun (u : Ground E) t => u (t + shift p)) z (fun i => sector b (f i)) :=
  Twisted.map hf _ fun _ => (sector_recenter ..).symm

theorem sleeve_twists_of_twisted (b : Bool) {p : ℕ} {z : Circle} {u : Fin 2 → Ground E}
    (hu : Twisted (fun (u : Ground E) t => u (t + shift p)) z u) :
    Twists p z (fun i => sleeve b (u i)) :=
  Twisted.map hu _ fun _ => (sleeve_recenter ..).symm

/-! ## Complex packing -/
section
variable {ι : Type}

theorem spin_cscale (z : ℂ) (u : Fin 2 → Ground (ι → ℝ)) :
    spin (cscale z u) = z • spin u := by
  funext t x i
  rw [spin_apply, cscale_fst, cscale_snd]
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, spin_apply, smul_eq_mul]
  apply Complex.ext <;> simp [add_comm]

theorem spin_symm_smul (z : ℂ) (v : Ground (ι → ℂ)) :
    spin.symm (z • v) = cscale z (spin.symm v) :=
  spin.injective (by rw [spin.apply_symm_apply, spin_cscale, spin.apply_symm_apply])

theorem spin_per_iff {u : Fin 2 → Ground (ι → ℝ)} {T} :
    Ground.Per (spin u) T ↔ ∀ i, Ground.Per (u i) T := by
  constructor
  · intro h i t ht x k
    funext j
    have e := congrFun (h t ht x k) j
    fin_cases i
    · exact congrArg Complex.re e
    · exact congrArg Complex.im e
  · intro h t ht x k
    funext j
    rw [spin_apply, spin_apply, h _ _ ht, h _ _ ht]

theorem spin_inBall_iff {u : Fin 2 → Ground (ι → ℝ)} :
    InBall r (spin u) ↔ ∀ i, InBall r (u i) := by
  constructor
  · intro h i t x hx
    funext j
    have e := congrFun (h t x hx) j
    fin_cases i
    · exact congrArg Complex.re e
    · exact congrArg Complex.im e
  · intro h t x hx
    funext j
    rw [spin_apply, h _ _ _ hx, h _ _ _ hx]
    rfl

theorem spin_twist_iff_c {u : Fin 2 → Ground (ι → ℝ)} {P} {z : ℂ} :
    Twist P z (spin u) ↔ ∀ i, (fun t => u i (t + P)) = cscale z u i := by
  rw [← funext_iff, ← spin.injective.eq_iff, spin_cscale]
  exact funext_iff.symm

theorem spin_twist_iff {u : Fin 2 → Ground (ι → ℝ)} {P} {z : Circle} :
    Twist P z (spin u) ↔
      Twisted (fun (u : Ground (ι → ℝ)) t => u (t + P)) z u :=
  spin_twist_iff_c

theorem spin_symm_per {v : Ground (ι → ℂ)} {T} (hv : v.Per T) :
    ∀ i, Ground.Per (spin.symm v i) T :=
  spin_per_iff.mp <| by rwa [spin.apply_symm_apply]

theorem spin_symm_inBall {v : Ground (ι → ℂ)} (hv : InBall r v) :
    ∀ i, InBall r (spin.symm v i) :=
  spin_inBall_iff.mp <| by rwa [spin.apply_symm_apply]

theorem sector_twist (b : Bool) {p : ℕ} {z : Circle} {f : Fin 2 → V 4 → ι → ℝ}
    (hf : Twists p z f) :
    Twist (shift p) z (spin (fun i => sector b (f i))) :=
  spin_twist_iff.mpr (sector_twisted _ hf)

theorem sleeve_twists (b : Bool) {p : ℕ} {z : Circle} {u : Ground (ι → ℂ)}
    (hu : Twist (shift p) z u) :
    Twists p z (fun i => sleeve b (spin.symm u i)) :=
  sleeve_twists_of_twisted _ (spin_twist_iff.mp <| by rwa [spin.apply_symm_apply])

theorem sector_twist_c (b : Bool) {p : ℕ} {z : ℂ} {f : Fin 2 → V 4 → ι → ℝ}
    (hf : ∀ i, recenter p (f i) = cscale z f i) :
    Twist (shift p) z (spin (fun i => sector b (f i))) := by
  refine spin_twist_iff_c.mpr fun i => ?_
  rw [← sector_recenter, hf, map_cscale]

theorem sleeve_twists_c (b : Bool) {p : ℕ} {z : ℂ} {u : Ground (ι → ℂ)}
    (hu : Twist (shift p) z u) (i) :
    recenter p (sleeve b (spin.symm u i)) =
      cscale z (fun j => sleeve b (spin.symm u j)) i := by
  rw [← spin.apply_symm_apply u, spin_twist_iff_c] at hu
  rw [← sleeve_recenter, hu, map_cscale]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
