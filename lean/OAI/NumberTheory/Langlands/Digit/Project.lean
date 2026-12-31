module

public import OAI.NumberTheory.Langlands.Digit.ShellAPI
public import OAI.NumberTheory.Langlands.Digit.DABasic

/-!
# Transport, projection and restriction
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Digit

open ArithmeticGeometry.Langlands

/-! ## Unary operations on shells -/

section

open Filter MeasureTheory Real Set
open scoped Topology

variable {p : ℕ} [Fact p.Prime]
variable {M : Type} [AddCommGroup M] [Module (AinfC p) M]
variable {N : Type} [AddCommGroup N] [Module (AinfC p) N]
variable {P : Type} [AddCommGroup P] [Module (AinfC p) P]

variable {a b c d h k h' k' u : ℝ} {U V : Shell p M}

/-- A stepwise operation on lattices, preserving bounds and contracting gaps, preserves
the condition of being a shell. -/
lemma IsShellOn.transform [FiberFacts p N] (hU : IsShellOn U a b)
    (f : ℝ → Raw p M → Raw p N) (hs : StepOn f (Ioc a b))
    (hb : ∀ u ∈ Ioc a b, ∀ {X s t}, Between s t X → Between s t (f u X))
    (hg : ∀ u ∈ Ioc a b, ∀ {X Y}, IsLat X → IsLat Y →
      boxGap p (f u X) (f u Y) ≤ boxGap p X Y) :
    IsShellOn (fun u => f u (U u)) a b := by
  have hv (u) (hu : u ∈ Ioc a b) {X} : IsLat X → IsLat (f u X) := by
    rintro ⟨_, _, h⟩
    exact (hb u hu h).isLat
  obtain ⟨_, _, H⟩ := hU.bounded
  obtain ⟨W, hstep, hw, hae⟩ := hU.approx
  refine ⟨⟨_, _, fun u hu => hb u hu (H hu)⟩, fun n u => f u (W n u),
    fun n => hs.map₂ (hstep n) (fun φ x => φ x),
    fun n u hu => hv u hu (hw n u hu), ?_⟩
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioc] with u ht hu
  refine squeeze_zero (fun n => (fiber p N).rank_nonneg (hv u hu (hw n u hu))
    (hv u hu (hU.isLat hu))) (fun n => ?_) ht
  exact add_le_add (hg u hu (hw n u hu) (hU.isLat hu))
    (hg u hu (hU.isLat hu) (hw n u hu))

section

variable [FiberFacts p M] [FiberFacts p N]

lemma IsShellOn.map_var (hU : IsShellOn U a b)
    {f : ℝ → Loc p M →ₗ[AinfC p] Loc p N} (hs : StepOn f (Ioc a b))
    (hf : ∀ u ∈ Ioc a b, (std p M).map (f u) = std p N) :
    IsShellOn (fun u => (U u).map (f u)) a b :=
  hU.transform (fun u X => X.map (f u)) (hs.map Submodule.map)
    (fun u hu _ _ _ h => h.map (hf u hu))
    (fun _ _ _ _ h h' => FiberFacts.gap_map h h' _)

lemma IsShellOn.map (hU : IsShellOn U a b)
    {f : Loc p M →ₗ[AinfC p] Loc p N} (hf : (std p M).map f = std p N) :
    IsShellOn (fun u => (U u).map f) a b :=
  hU.map_var (StepOn.const _) (fun _ _ => hf)

end

section

variable [FiberFacts p M] [FiberFacts p N]

lemma IsShellOn.comap_var (hU : IsShellOn U a b)
    {f : ℝ → Loc p N →ₗ[AinfC p] Loc p M} (hs : StepOn f (Ioc a b))
    (hf : ∀ u ∈ Ioc a b, (std p M).comap (f u) = std p N) :
    IsShellOn (fun u => (U u).comap (f u)) a b :=
  hU.transform (fun u X => X.comap (f u)) (hs.map Submodule.comap)
    (fun u hu _ _ _ h => h.comap (hf u hu))
    (fun _ _ _ _ h h' => FiberFacts.gap_comap h h' _)

lemma IsShellOn.comap (hU : IsShellOn U a b)
    {f : Loc p N →ₗ[AinfC p] Loc p M} (hf : (std p M).comap f = std p N) :
    IsShellOn (fun u => (U u).comap f) a b :=
  hU.comap_var (StepOn.const _) (fun _ _ => hf)

end

lemma gapOn_le [ShellFacts p M a b] [ShellFacts p N a b]
    {U' V' : Shell p N} (hU : IsShellOn U a b) (hV : IsShellOn V a b)
    (hU' : IsShellOn U' a b) (hV' : IsShellOn V' a b)
    (h : ∀ u ∈ Ioc a b, boxGap p (U u) (V u) ≤ boxGap p (U' u) (V' u)) :
    gapOn U V a b ≤ gapOn U' V' a b := by
  refine integral_mono_ae (ShellFacts.integrable_gap hU hV)
    (ShellFacts.integrable_gap hU' hV') ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact mul_le_mul_of_nonneg_left (h u hu) (exp_pos _).le

end

/-! ## Projection, restriction and grading -/

section

open Filter MeasureTheory Set Function

variable {p : ℕ} [Fact p.Prime]
variable {D E F : Type} [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]

variable {a b h k : ℝ}


section

variable {f : D →+ E} {U V : DShell p D}

lemma project_mono (h : U ≤ V) : project f U ≤ project f V :=
  fun u => Submodule.map_mono (h u)

lemma project_delta (f : D →+ E) (t : ℝ) (U : DShell p D) :
    project f (delta t U) = delta t (project f U) :=
  funext fun _ => map_shift ..


lemma BetweenOn.project (hb : BetweenOn h k U a b) (hf : Surjective f) :
    BetweenOn h k (project f U) a b :=
  fun _ hu => (hb hu).map (DA.map_std p hf)

variable [Finite D] [PPower p D] [Finite E] [PPower p E]
variable [ShellAPI]

lemma IsShellOn.project (hU : IsShellOn U a b) (hf : Surjective f) :
    IsShellOn (project f U) a b :=
  hU.map (DA.map_std p hf)

lemma gapOn_project (hU : IsShellOn U a b) (hV : IsShellOn V a b) (hf : Surjective f) :
    gapOn (project f U) (project f V) a b ≤ gapOn U V a b :=
  gapOn_le (hU.project hf) (hV.project hf) hU hV fun _ hu =>
    FiberFacts.gap_map (hU.isLat hu) (hV.isLat hu) _

end

section

variable {f : E →+ D} {U V : DShell p D}

lemma restrict_mono (h : U ≤ V) : restrict f U ≤ restrict f V :=
  fun u => Submodule.comap_mono (h u)

lemma restrict_delta (f : E →+ D) (t : ℝ) (U : DShell p D) :
    restrict f (delta t U) = delta t (restrict f U) :=
  funext fun _ => comap_shift ..

variable [Finite D] [PPower p D]

lemma BetweenOn.restrict (hb : BetweenOn h k U a b) (hf : Injective f) :
    BetweenOn h k (restrict f U) a b :=
  fun _ hu => (hb hu).comap (DA.comap_std p hf)

variable [Finite E] [PPower p E]
variable [ShellAPI]

lemma IsShellOn.restrict (hU : IsShellOn U a b) (hf : Injective f) :
    IsShellOn (restrict f U) a b :=
  hU.comap (DA.comap_std p hf)

lemma gapOn_restrict (hU : IsShellOn U a b) (hV : IsShellOn V a b) (hf : Injective f) :
    gapOn (restrict f U) (restrict f V) a b ≤ gapOn U V a b :=
  gapOn_le (hU.restrict hf) (hV.restrict hf) hU hV fun _ hu =>
    FiberFacts.gap_comap (hU.isLat hu) (hV.isLat hu) _

end

section

variable [Finite D] [PPower p D] [Finite E] [PPower p E] [Finite F] [PPower p F]
variable [ShellAPI]
variable {f : E →+ D} {g : D →+ F} {U V : DShell p D}

lemma gapOn_exact (hf : Injective f) (hex : Exact f g) (hg : Surjective g)
    (hU : IsShellOn U a b) (hV : IsShellOn V a b) :
    gapOn U V a b =
      gapOn (restrict f (U ⊔ V)) (restrict f V) a b + gapOn (project g U) (project g V) a b := by
  unfold gapOn
  rw [← integral_add
    (ShellFacts.integrable_gap ((hU.sup hV).restrict hf) (hV.restrict hf))
    (ShellFacts.integrable_gap (hU.project hg) (hV.project hg))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [← mul_add, FiberFacts.gap_exact (DA.loc_exact p hex) (hU.isLat hu) (hV.isLat hu)]
  rfl

lemma grade_gapOn_le (hf : Injective f) (hex : Exact f g) (hg : Surjective g)
    (hU : IsShellOn U a b) (hV : IsShellOn V a b) :
    gapOn (restrict f U) (restrict f V) a b + gapOn (project g U) (project g V) a b ≤
      gapOn U V a b := by
  let G := shellOn p (DA p E) a b
  have h₁ := hU.restrict hf
  have h₂ := (hU.sup hV).restrict hf
  rw [gapOn_exact hf hex hg hU hV]
  exact add_le_add (G.gap_le_left h₁ h₂ (hV.restrict hf)
    (G.gap_of_le h₁ h₂ (restrict_mono le_sup_left))) le_rfl

lemma cost_exact (hf : Injective f) (hex : Exact f g) (hg : Surjective g)
    (hU : IsShellOn U a b) :
    (shellOn p _ a b).cost U =
      (shellOn p _ a b).cost (restrict f U) + (shellOn p _ a b).cost (project g U) := by
  let S := (shellOn p (DA p D) a b).std
  let G := shellOn p (DA p E) a b
  have hs : IsShellOn S a b := isShellOn_std
  have hz := (hs.sup hU).restrict hf
  have aux {V : DShell p D} (hV : IsShellOn V a b) (h : V ≤ S ⊔ U) :
      gapOn (restrict f (S ⊔ U)) (restrict f V) a b =
        G.cost (restrict f V) - G.cost (restrict f (S ⊔ U)) :=
    G.gap_eq_cost_sub (hV.restrict hf) hz (G.gap_of_le (hV.restrict hf) hz (restrict_mono h))
  let H := shellOn p (DA p F) a b
  have ef : restrict f S = G.std := funext fun _ => DA.comap_std p hf
  have eg : project g S = H.std := funext fun _ => DA.map_std p hg
  change gapOn S U a b - gapOn U S a b = G.cost (restrict f U) +
    (gapOn H.std (project g U) a b - gapOn (project g U) H.std a b)
  rw [gapOn_exact hf hex hg hs hU, gapOn_exact hf hex hg hU hs, sup_comm U S,
    aux hU le_sup_right, aux hs le_sup_left, ef, G.cost_std, eg]
  abel

end

end

/-! ## Integral isomorphisms -/

section

open Function Set

variable {p : ℕ} [Fact p.Prime]
variable {M : Type} [AddCommGroup M] [Module (AinfC p) M]
variable {N : Type} [AddCommGroup N] [Module (AinfC p) N]
variable {P : Type} [AddCommGroup P] [Module (AinfC p) P]

variable {a b h k : ℝ} {U V : Shell p N}

lemma locMap_equiv_left (e : M ≃ₗ[AinfC p] N) :
    LeftInverse (locMap e.symm.toLinearMap) (locMap e.toLinearMap) := by
  intro x
  rw [← LinearMap.comp_apply, ← locMap_comp, LinearEquiv.symm_comp, locMap_id]
  rfl

lemma comap_locMap_equiv (e : M ≃ₗ[AinfC p] N) (X : Raw p N) :
    X.comap (locMap e.toLinearMap) = X.map (locMap e.symm.toLinearMap) := by
  ext x
  constructor
  · exact fun h => ⟨_, h, locMap_equiv_left e x⟩
  · rintro ⟨y, hy, rfl⟩
    have : locMap e.toLinearMap (locMap e.symm.toLinearMap y) = y :=
      locMap_equiv_left e.symm y
    rwa [Submodule.mem_comap, this]

lemma comap_std_equiv (e : M ≃ₗ[AinfC p] N) :
    (std p N).comap (locMap e.toLinearMap) = std p M := by
  rw [comap_locMap_equiv]
  exact map_std e.symm.surjective

variable (e : ℝ → M ≃ₗ[AinfC p] N)

lemma twist_delta (U : Shell p N) (t : ℝ) : twist e (delta t U) = delta t (twist e U) :=
  funext fun _ => comap_shift ..

lemma twist_std : twist e (fun _ => std p N) = (fun _ => std p M) :=
  funext fun _ => comap_std_equiv _

lemma BetweenOn.twist (hb : BetweenOn h k U a b) : BetweenOn h k (twist e U) a b :=
  fun _ hu => (hb hu).comap (comap_std_equiv _)

variable [FiberFacts p M] [FiberFacts p N]

variable {e} in
lemma IsShellOn.twist (hU : IsShellOn U a b) (he : StepOn e (Ioc a b)) :
    IsShellOn (twist e U) a b :=
  hU.comap_var (he.map (fun f => locMap f.toLinearMap)) (fun _ _ => comap_std_equiv _)

lemma gapOn_twist (hU : IsShellOn U a b) (hV : IsShellOn V a b) :
    gapOn (twist e U) (twist e V) a b = gapOn U V a b := by
  apply MeasureTheory.integral_congr_ae
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
  congr 1
  obtain ⟨_, _, hb⟩ := hU.bounded
  obtain ⟨_, _, hb'⟩ := hV.bounded
  apply le_antisymm (FiberFacts.gap_comap (hU.isLat hu) (hV.isLat hu) _)
  let f := locMap (e u).toLinearMap
  have aux (X : Shell p N) : (twist e X u).map f = X u :=
    Submodule.map_comap_eq_of_surjective (locMap_surjective (e u).surjective) _
  simpa only [aux] using! FiberFacts.gap_map
    ((hb.twist e) hu).isLat ((hb'.twist e) hu).isLat f

variable [ShellFacts p N a b]

lemma cost_twist (hU : IsShellOn U a b) :
    (shellOn p M a b).cost (twist e U) = (shellOn p N a b).cost U := by
  change gapOn (fun _ => std p M) (twist e U) a b -
    gapOn (twist e U) (fun _ => std p M) a b = _
  rw [← twist_std e, gapOn_twist e isShellOn_std hU, gapOn_twist e hU isShellOn_std]
  rfl

variable {D E : Type} [AddCommGroup D] [AddCommGroup E]

lemma project_equiv (f : D ≃+ E) (U : DShell p D) :
    project (f : D →+ E) U = twist (fun _ => DA.equiv p f.symm) U :=
  funext fun u => (comap_locMap_equiv (DA.equiv p f.symm) (U u)).symm

variable [Finite D] [PPower p D] [Finite E] [PPower p E]
variable [ShellAPI]

lemma gapOn_equiv (f : D ≃+ E) {U V : DShell p D}
    (hU : IsShellOn U a b) (hV : IsShellOn V a b) :
    gapOn (project (f : D →+ E) U) (project (f : D →+ E) V) a b = gapOn U V a b := by
  rw [project_equiv, project_equiv]
  exact gapOn_twist _ hU hV

end

end OAI.NumberTheory.Langlands.Digit
