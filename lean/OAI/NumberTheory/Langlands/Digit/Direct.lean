module

public import OAI.NumberTheory.Langlands.Digit.Project

/-!
# Direct sums
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Digit

open ArithmeticGeometry.Langlands

/-! ## Direct sum coordinates -/

section

open Function
open AddMonoidHom (inl inr fst snd)

variable {p : ℕ} [Fact p.Prime]
variable {D E F : Type} [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]


variable (p D) in
abbrev DLoc := Loc p (DA p D)

variable (p D) in
abbrev DRaw := Raw p (DA p D)

lemma inl_injective : Injective (inl D E) :=
  fun _ _ h => congrArg Prod.fst h

lemma snd_surjective : Surjective (snd D E) :=
  fun y => ⟨(0, y), rfl⟩

lemma exact_inl_snd : Exact (inl D E) (snd D E) := by
  rintro ⟨x, y⟩
  constructor
  · change y = 0 → _
    rintro rfl
    exact ⟨x, rfl⟩
  · rintro ⟨z, h⟩
    rw [← h]
    rfl

namespace DA

variable (p)

lemma map_zero' : map p (0 : D →+ E) = 0 :=
  DA.ext fun _ => by rw [map_ι, AddMonoidHom.zero_apply, map_zero]; rfl

lemma map_add' (f g : D →+ E) : map p (f + g) = map p f + map p g :=
  DA.ext fun _ => by rw [LinearMap.add_apply, map_ι, map_ι, map_ι,
    AddMonoidHom.add_apply, map_add]

lemma loc_zero : loc p (0 : D →+ E) = 0 := by
  rw [loc, map_zero', map_zero]

lemma loc_add (f g : D →+ E) : loc p (f + g) = loc p f + loc p g := by
  rw [loc, map_add', map_add]
  rfl

variable {p}

variable (E) in
lemma loc_fst_inl (x : DLoc p D) :
    loc p (fst D E) (loc p (inl D E) x) = x := by
  rw [← LinearMap.comp_apply, ← loc_comp,
    show (fst D E).comp (inl D E) = AddMonoidHom.id D from rfl, loc_id]
  rfl

variable (D) in
lemma loc_fst_inr (x : DLoc p E) :
    loc p (fst D E) (loc p (inr D E) x) = 0 := by
  rw [← LinearMap.comp_apply, ← loc_comp,
    show (fst D E).comp (inr D E) = 0 from rfl, loc_zero]
  rfl

variable (E) in
lemma loc_snd_inl (x : DLoc p D) :
    loc p (snd D E) (loc p (inl D E) x) = 0 := by
  rw [← LinearMap.comp_apply, ← loc_comp,
    show (snd D E).comp (inl D E) = 0 from rfl, loc_zero]
  rfl

variable (D) in
lemma loc_snd_inr (x : DLoc p E) :
    loc p (snd D E) (loc p (inr D E) x) = x := by
  rw [← LinearMap.comp_apply, ← loc_comp,
    show (snd D E).comp (inr D E) = AddMonoidHom.id E from rfl, loc_id]
  rfl

lemma loc_prod (x : DLoc p (D × E)) :
    loc p (inl D E) (loc p (fst D E) x) + loc p (inr D E) (loc p (snd D E) x) = x := by
  have h : (inl D E).comp (fst D E) + (inr D E).comp (snd D E) =
      AddMonoidHom.id (D × E) :=
    AddMonoidHom.ext fun _ => Prod.ext (add_zero _) (zero_add _)
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply (loc p (inr D E)),
    ← LinearMap.add_apply, ← loc_comp, ← loc_comp, ← loc_add, h, loc_id]
  rfl

end DA

def dprod (U : DRaw p D) (V : DRaw p E) : DRaw p (D × E) :=
  U.map (DA.loc p (inl D E)) ⊔ V.map (DA.loc p (inr D E))

variable {U U' : DRaw p D} {V V' : DRaw p E}

lemma mem_dprod {x : DLoc p (D × E)} :
    x ∈ dprod U V ↔ DA.loc p (fst D E) x ∈ U ∧ DA.loc p (snd D E) x ∈ V := by
  rw [dprod, Submodule.mem_sup]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, _, ⟨z, hz, rfl⟩, rfl⟩
    rw [map_add, map_add, DA.loc_fst_inl, DA.loc_fst_inr, DA.loc_snd_inl, DA.loc_snd_inr,
      add_zero, zero_add]
    exact ⟨hy, hz⟩
  · rintro ⟨hy, hz⟩
    exact ⟨_, ⟨_, hy, rfl⟩, _, ⟨_, hz, rfl⟩, DA.loc_prod x⟩

lemma dprod_mono (hU : U ≤ U') (hV : V ≤ V') : dprod U V ≤ dprod U' V' :=
  sup_le_sup (Submodule.map_mono hU) (Submodule.map_mono hV)

section
variable (U U' V V')

lemma dprod_left : (dprod U V).comap (DA.loc p (inl D E)) = U := by
  ext
  rw [Submodule.mem_comap, mem_dprod, DA.loc_fst_inl, DA.loc_snd_inl,
    and_iff_left (Submodule.zero_mem _)]

lemma dprod_right : (dprod U V).map (DA.loc p (snd D E)) = V := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (mem_dprod.mp hy).2
  · intro hx
    refine ⟨_, ?_, DA.loc_snd_inr D x⟩
    change _ ∈ dprod U V
    rw [mem_dprod, DA.loc_fst_inr, DA.loc_snd_inr]
    exact ⟨Submodule.zero_mem _, hx⟩

lemma dprod_sup : dprod (U ⊔ U') (V ⊔ V') = dprod U V ⊔ dprod U' V' := by
  rw [dprod, Submodule.map_sup, Submodule.map_sup, sup_sup_sup_comm]
  rfl

lemma dprod_shift (t : ℝ) : dprod (shift t U) (shift t V) = shift t (dprod U V) := by
  rw [dprod, dprod, map_shift, map_shift, shift_sup]

end

lemma dprod_std : dprod (std p (DA p D)) (std p (DA p E)) = std p _ := by
  apply le_antisymm
  · exact sup_le (map_std_le _) (map_std_le _)
  · rintro _ ⟨x, rfl⟩
    rw [mem_dprod, DA.loc_inc, DA.loc_inc]
    exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

lemma Between.dprod {a b : ℝ} (hU : Between a b U) (hV : Between a b V) :
    Between a b (dprod U V) := by
  rw [Between, ← dprod_std, ← dprod_shift, ← dprod_shift]
  exact ⟨dprod_mono hU.1 hV.1, dprod_mono hU.2 hV.2⟩

lemma IsLat.dprod (hU : IsLat U) (hV : IsLat V) : IsLat (dprod U V) := by
  obtain ⟨_, _, hu⟩ := hU
  obtain ⟨_, _, hv⟩ := hV
  exact ((hu.mono (min_le_left ..) (le_max_left ..)).dprod
    (hv.mono (min_le_right ..) (le_max_right ..))).isLat

variable [Finite D] [PPower p D] [Finite E] [PPower p E]
variable [FiberAPI]

lemma gap_dprod (hU : IsLat U) (hV : IsLat V) (hU' : IsLat U') (hV' : IsLat V') :
    boxGap p (dprod U V) (dprod U' V') = boxGap p U U' + boxGap p V V' := by
  have hex := DA.loc_exact p (exact_inl_snd (D := D) (E := E))
  rw [FiberFacts.gap_exact hex (hU.dprod hV) (hU'.dprod hV'), ← dprod_sup, dprod_left,
    dprod_left, dprod_right, dprod_right]
  exact congrArg (· + boxGap p V V') ((fiber p _).gap_sup hU hU')

lemma rank_dprod (hU : IsLat U) (hV : IsLat V) (hU' : IsLat U') (hV' : IsLat V') :
    (fiber p _).rank (dprod U V) (dprod U' V') =
      (fiber p _).rank U U' + (fiber p _).rank V V' := by
  change boxGap p _ _ + boxGap p _ _ = _
  rw [gap_dprod hU hV hU' hV', gap_dprod hU' hV' hU hV, add_add_add_comm]
  rfl

end

/-! ## Direct sums -/

section

open Filter MeasureTheory Set
open scoped Topology

open Function
open AddMonoidHom (inl inr fst snd)

variable {p : ℕ} [Fact p.Prime]
variable {D E F : Type} [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]


variable {a b h k : ℝ}
variable {U U' : DShell p D} {V V' : DShell p E} {W : DShell p (D × E)}

section
variable (U U' V V')

lemma direct_apply (u : ℝ) : direct U V u = dprod (U u) (V u) := rfl

lemma direct_sup : direct (U ⊔ U') (V ⊔ V') = direct U V ⊔ direct U' V' :=
  funext fun _ => dprod_sup ..

lemma direct_delta (t : ℝ) : direct (delta t U) (delta t V) = delta t (direct U V) :=
  funext fun _ => dprod_shift ..

lemma direct_left : left (direct U V) = U :=
  funext fun _ => dprod_left ..

lemma direct_right : right (direct U V) = V :=
  funext fun _ => dprod_right ..

end

lemma direct_mono (hU : U ≤ U') (hV : V ≤ V') : direct U V ≤ direct U' V' :=
  fun u => dprod_mono (hU u) (hV u)

lemma direct_std : direct (fun _ => std p (DA p D)) (fun _ => std p (DA p E)) =
    (fun _ => std p _) :=
  funext fun _ => dprod_std

lemma BetweenOn.direct (hU : BetweenOn h k U a b) (hV : BetweenOn h k V a b) :
    BetweenOn h k (direct U V) a b :=
  fun _ hu => (hU hu).dprod (hV hu)

lemma BetweenOn.right (hW : BetweenOn h k W a b) : BetweenOn h k (right W) a b :=
  hW.project snd_surjective

variable [Finite D] [PPower p D] [Finite E] [PPower p E]

lemma BetweenOn.left (hW : BetweenOn h k W a b) : BetweenOn h k (left W) a b :=
  hW.restrict inl_injective

variable [ShellAPI]

lemma IsShellOn.direct (hU : IsShellOn U a b) (hV : IsShellOn V a b) :
    IsShellOn (direct U V) a b := by
  constructor
  · obtain ⟨_, _, hu⟩ := hU.bounded
    obtain ⟨_, _, hv⟩ := hV.bounded
    exact ⟨_, _, (hu.mono (min_le_left ..) (le_max_left ..)).direct
      (hv.mono (min_le_right ..) (le_max_right ..))⟩
  · obtain ⟨X, sx, lx, tx⟩ := hU.approx
    obtain ⟨Y, sy, ly, ty⟩ := hV.approx
    refine ⟨fun n => Digit.direct (X n) (Y n), fun n => (sx n).map₂ (sy n) dprod,
      fun n u hu => (lx n u hu).dprod (ly n u hu), ?_⟩
    filter_upwards [tx, ty, ae_restrict_mem measurableSet_Ioc] with u hx hy hu
    have ht := hx.add hy
    rw [add_zero] at ht
    exact ht.congr fun n => (rank_dprod (lx n u hu) (ly n u hu)
      (hU.isLat hu) (hV.isLat hu)).symm

lemma IsShellOn.left (hW : IsShellOn W a b) : IsShellOn (left W) a b :=
  hW.restrict inl_injective

lemma IsShellOn.right (hW : IsShellOn W a b) : IsShellOn (right W) a b :=
  hW.project snd_surjective

lemma cost_grade (hW : IsShellOn W a b) :
    (shellOn p _ a b).cost W =
      (shellOn p _ a b).cost (left W) + (shellOn p _ a b).cost (right W) :=
  cost_exact inl_injective exact_inl_snd snd_surjective hW

lemma cost_direct (hU : IsShellOn U a b) (hV : IsShellOn V a b) :
    (shellOn p _ a b).cost (direct U V) =
      (shellOn p _ a b).cost U + (shellOn p _ a b).cost V := by
  rw [cost_grade (hU.direct hV), direct_left, direct_right]

lemma gapOn_direct (hU : IsShellOn U a b) (hV : IsShellOn V a b)
    (hU' : IsShellOn U' a b) (hV' : IsShellOn V' a b) :
    gapOn (direct U V) (direct U' V') a b = gapOn U U' a b + gapOn V V' a b := by
  unfold gapOn
  rw [← integral_add (ShellFacts.integrable_gap hU hU') (ShellFacts.integrable_gap hV hV')]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [← mul_add, direct_apply, direct_apply,
    gap_dprod (hU.isLat hu) (hV.isLat hu) (hU'.isLat hu) (hV'.isLat hu)]

omit [ShellAPI] in
lemma dSq_shell {M : Type} [AddCommGroup M] [Module (AinfC p) M]
    (X Y : Shell p M) :
    (shellOn p M a b).dSq X Y = 2 * ∫ t in Ioi (0:ℝ),
      gapOn (delta t X) Y a b + gapOn (delta t Y) X a b := rfl

lemma pair_integrable (hU : IsShellOn U a b) (hU' : IsShellOn U' a b) :
    IntegrableOn (fun t => gapOn (delta t U) U' a b + gapOn (delta t U') U a b) (Ioi (0:ℝ)) :=
  ((shellOn p _ a b).integrableOn_gap_delta hU hU' _).add
    ((shellOn p _ a b).integrableOn_gap_delta hU' hU _)

lemma dSq_direct (hU : IsShellOn U a b) (hV : IsShellOn V a b)
    (hU' : IsShellOn U' a b) (hV' : IsShellOn V' a b) :
    (shellOn p _ a b).dSq (direct U V) (direct U' V') =
      (shellOn p _ a b).dSq U U' + (shellOn p _ a b).dSq V V' := by
  rw [dSq_shell, dSq_shell, dSq_shell, ← mul_add,
    ← integral_add (pair_integrable hU hU') (pair_integrable hV hV')]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  rw [← direct_delta, ← direct_delta, gapOn_direct (hU.delta _) (hV.delta _) hU' hV',
    gapOn_direct (hU'.delta _) (hV'.delta _) hU hV, add_add_add_comm]

end

/-! ## Heat distance on split tails -/

section

open Set Filter MeasureTheory

open Function
open AddMonoidHom (inl inr fst snd)

variable {p : ℕ} [Fact p.Prime]
variable {D E F : Type} [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]


variable {a b t : ℝ}
variable {W : DShell p (D × E)}

/-- Split partner at time t: grade and translate on the right. -/
def heated (t : ℝ) (W : DShell p (D × E)) : DShell p (D × E) :=
  direct (left W) (delta t (right W))

lemma left_heated (W : DShell p (D × E)) (t : ℝ) : left (heated t W) = left W :=
  direct_left ..

lemma right_heated (W : DShell p (D × E)) (t : ℝ) : right (heated t W) = delta t (right W) :=
  direct_right ..

lemma heated_le {h k : ℝ} (hb : BetweenOn h k W a b) (ht : k-h ≤ t) :
    ∀ u ∈ Ioc a b, heated t W u ≤ W u := by
  intro u hu
  let r := Real.exp (-u)
  have hh : shift (t*r) (right W u) ≤ shift (k*r) (std p _) :=
    (shift_mono (hb.right hu).2).trans ((shift_shift_le ..).trans
      (shift_anti (by
        change k*r ≤ t*r + h*r
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)))
  apply sup_le
  · exact Submodule.map_le_iff_le_comap.mpr le_rfl
  · refine (Submodule.map_mono hh).trans (le_trans ?_ (hb hu).1)
    rw [map_shift]
    exact shift_mono (map_std_le _)

variable [Finite D] [PPower p D] [Finite E] [PPower p E]
variable [ShellAPI]

lemma IsShellOn.heated (hW : IsShellOn W a b) (t : ℝ) :
    IsShellOn (heated t W) a b :=
  hW.left.direct (hW.right.delta t)

lemma gap_heated (hW : IsShellOn W a b) (hle : ∀ u ∈ Ioc a b, heated t W u ≤ W u)
    {s : ℝ} (hs : 0 ≤ s) :
    gapOn (delta s W) (heated t W) a b =
      gapOn (delta s (right W)) (delta t (right W)) a b := by
  have hv := hW.heated t
  have hz : gapOn (left (delta s W ⊔ heated t W)) (left (heated t W)) a b = 0 := by
    apply gapOn_of_le ((hW.delta s).sup hv).left hv.left
    intro u hu
    rw [left_heated]
    exact Submodule.comap_mono (sup_le (shift_le (mul_nonneg hs (Real.exp_pos _).le)) (hle u hu))
  calc
    _ = gapOn (left (delta s W ⊔ heated t W)) (left (heated t W)) a b +
        gapOn (right (delta s W)) (right (heated t W)) a b :=
      gapOn_exact inl_injective exact_inl_snd snd_surjective (hW.delta s) hv
    _ = _ := by
      rw [hz, zero_add, right_heated]
      exact congrArg (fun R => gapOn R _ a b) (project_delta ..)

lemma dSq_heated_of_le (hW : IsShellOn W a b) (hle : ∀ u ∈ Ioc a b, heated t W u ≤ W u) :
    (shellOn p _ a b).dSq W (heated t W) =
      t^2 * (shellOn p (DA p E) a b).mass := by
  let G := shellOn p (DA p E) a b
  have ht : G.dSq (right W) (G.delta t (right W)) = t^2 * G.mass := by
    rw [G.dSq_comm, G.dSq_delta hW.right hW.right, G.dSq_self hW.right]
    ring
  refine Eq.trans ?_ ht
  change _ = (shellOn p _ a b).dSq (right W) (delta t (right W))
  rw [dSq_shell, dSq_shell]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  replace hs : 0 ≤ s := le_of_lt hs
  have htr (u) (hu : u ∈ Ioc a b) : delta t (right W) u ≤ right W u := by
    rw [← right_heated]
    exact Submodule.map_mono (hle u hu)
  rw [gap_heated hW hle hs,
    gapOn_of_le ((hW.heated t).delta s) hW (fun u hu =>
      le_trans (shift_le (mul_nonneg hs (Real.exp_pos _).le)) (hle u hu)),
    gapOn_of_le ((hW.right.delta t).delta s) hW.right (fun u hu =>
      le_trans (shift_le (mul_nonneg hs (Real.exp_pos _).le)) (htr u hu))]

/-- Physical heat distance. See P1 §H1.4
"Heating one component". -/
lemma dSq_heated (hW : IsShellOn W a b) {h k : ℝ}
    (hb : BetweenOn h k W a b) (ht : k-h ≤ t) :
    (shellOn p _ a b).dSq W (heated t W) =
      t^2 * (shellOn p (DA p E) a b).mass :=
  dSq_heated_of_le hW (heated_le hb ht)

end

/-! ## The shear test -/

section

private lemma sup_aux {R M N : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (U : Submodule R M) (V : Submodule R N) (f g : M →ₗ[R] N) :
    (U.map (f+g) ⊔ V) ⊔ (U.map f ⊔ V) = U.map f ⊔ (U.map g ⊔ V) := by
  suffices U.map (f+g) ⊔ U.map f = U.map f ⊔ U.map g by
    rw [sup_sup_sup_comm, sup_idem, this, sup_assoc]
  refine le_antisymm (sup_le ?_ le_sup_left) (sup_le le_sup_right ?_)
  · rintro _ ⟨x, hx, rfl⟩
    exact Submodule.mem_sup.mpr ⟨_, ⟨x, hx, rfl⟩, _, ⟨x, hx, rfl⟩, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact Submodule.mem_sup.mpr ⟨_, ⟨x, hx, rfl⟩, -(f x), Submodule.neg_mem _ ⟨x, hx, rfl⟩,
      by rw [LinearMap.add_apply]; abel⟩


open Function
open AddMonoidHom (inl inr fst snd)

variable {p : ℕ} [Fact p.Prime]
variable {D E F : Type} [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]


/-- Adding the graph shear to the original lattice picks up pure vectors in the
target factor. -/
lemma sup_project_shear {f : D →+ E} {σ : D × E →+ D × E}
    (hσ : ∀ x y, σ (x,y) = (x,y + f x)) (U : DShell p D) (V : DShell p E) :
    project σ (direct U V) ⊔ direct U V =
      direct U (project f U ⊔ V) := by
  funext u
  have hl : σ.comp (inl D E) = inl D E + (inr D E).comp f :=
    AddMonoidHom.ext fun x => by
      change σ (x, 0) = _
      rw [hσ]
      exact Prod.ext (add_zero _).symm rfl
  have hr : σ.comp (inr D E) = inr D E :=
    AddMonoidHom.ext fun y => by
      change σ (0, y) = (0,y)
      rw [hσ, map_zero, add_zero]
  change ((dprod (U u) (V u)).map (DA.loc p σ)) ⊔ dprod (U u) (V u) =
    dprod (U u) ((U u).map (DA.loc p f) ⊔ V u)
  rw [dprod, dprod, Submodule.map_sup, Submodule.map_sup, ← Submodule.map_comp,
    ← Submodule.map_comp, ← Submodule.map_comp, ← DA.loc_comp, ← DA.loc_comp, hl, hr,
    DA.loc_add, DA.loc_comp]
  exact sup_aux ..

variable {a b : ℝ} [ShellAPI] [Finite D] [PPower p D] {U V : DShell p D}

/-- The length sheared mod unsheared is the gap U mod V.
See P1 §H1.4 "Addition tests". -/
lemma gapOn_project_shear (hU : IsShellOn U a b) (hV : IsShellOn V a b)
    {σ : D × D →+ D × D} (hσ : ∀ x y, σ (x,y) = (x,y+x)) :
    gapOn (project σ (direct U V)) (direct U V) a b = gapOn U V a b := by
  let G := shellOn p (DA p D) a b
  let H := shellOn p (DA p (D × D)) a b
  have h := hU.direct hV
  have hs : Surjective σ := by
    rintro ⟨x,y⟩
    exact ⟨(x,y-x), by rw [hσ, sub_add_cancel]⟩
  have ei : project (AddMonoidHom.id D) U = U := by
    funext u
    rw [project, DA.loc_id, Submodule.map_id]
  change H.gap _ _ = _
  rw [← H.gap_sup (h.project hs) h,
    sup_project_shear (f := AddMonoidHom.id D) hσ, ei]
  refine (gapOn_direct hU (hU.sup hV) hU hV).trans ?_
  change G.gap _ _ + G.gap _ _ = G.gap U V
  rw [G.gap_self hU, zero_add, G.gap_sup hU hV]

end

end OAI.NumberTheory.Langlands.Digit
