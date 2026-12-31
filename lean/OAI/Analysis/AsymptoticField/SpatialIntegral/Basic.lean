module

public import OAI.Analysis.AsymptoticField.SpatialIntegral.Definition
public import OAI.Analysis.AsymptoticField.Integral
public import OAI.Analysis.AsymptoticField.KSet
import OAI.Analysis.AsymptoticField.CIWidth
import Mathlib.Topology.MetricSpace.Ultra.Pi
import OAI.Analysis.AsymptoticField.NI

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public section
namespace SpatialIntegral

open Set Filter

variable [Scale] {d : ℕ}

/-! ## Cubes and coordinates -/

def ccube (d : ℕ) (r : 𝓡) : Set (AsymptoticVector d) :=
  {x | ∀ j, x j ∈ uIcc (-r) r}

theorem cons_mem_ccube {r t : 𝓡} {x : AsymptoticVector d} :
    Fin.cons t x ∈ ccube (d+1) r ↔ t ∈ uIcc (-r) r ∧ x ∈ ccube d r := by
  simp [ccube, Fin.forall_fin_succ]

theorem norm_le_of_mem_ccube {r : 𝓡} {x : AsymptoticVector d} (hx : x ∈ ccube d r) :
    ‖x‖ ≤ ‖r‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ ?_
  apply norm_le_norm_of_abs_le_abs
  exact abs_le.mpr
    ⟨(le_min (neg_le_neg (le_abs_self _)) (neg_abs_le _)).trans (hx j).1,
     (hx j).2.trans (max_le (neg_le_abs _) (le_abs_self _))⟩

omit [Scale] in
theorem norm_fin_cons {E : Type*} [SeminormedAddCommGroup E] (t : E) (x : Fin d → E) :
    ‖(Fin.cons t x : Fin (d+1) → E)‖ = max ‖t‖ ‖x‖ := by
  have h (r : ℝ) (hr : 0 ≤ r) :
      ‖(Fin.cons t x : Fin (d+1) → E)‖ ≤ r ↔ max ‖t‖ ‖x‖ ≤ r := by
    rw [max_le_iff, pi_norm_le_iff_of_nonneg hr, pi_norm_le_iff_of_nonneg hr]
    simp [Fin.forall_fin_succ]
  exact le_antisymm ((h _ (by positivity)).mpr le_rfl) ((h _ (by positivity)).mp le_rfl)

theorem norm_ccons (t : 𝓡) (x : AsymptoticVector d) :
    ‖(Fin.cons t x : AsymptoticVector (d+1))‖ = max ‖t‖ ‖x‖ :=
  norm_fin_cons ..

variable {X Y Z : Type} {E F G : ℕ → Type}
variable [Model X E] [Model Y F] [Model Z G]

@[fun_prop]
theorem NearlyInternalOn.fin_cons {t : X → 𝓡} {x : X → AsymptoticVector d} {S : Set X}
    (ht : NearlyInternalOn t S) (hx : NearlyInternalOn x S) :
    NearlyInternalOn (fun p ↦ (Fin.cons (t p) (x p) : AsymptoticVector (d+1))) S := by
  apply NearlyInternalOn.pi
  simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
  exact ⟨ht, hx.apply⟩

/-! ## The `Spaceable` class -/

variable {f g : AsymptoticVector d → Y}

namespace Spaceable

section

variable [Zero Y] [Zero Z]

theorem zero : Spaceable (fun _ : AsymptoticVector d ↦ (0 : Y)) :=
  ⟨NearlyInternalOn.const _, .zero⟩

theorem of_support (hf : Spaceable f) {g : AsymptoticVector d → Z}
    (hg : NearlyInternal g) (h : ∀ x, f x = 0 → g x = 0) : Spaceable g :=
  ⟨hg, hf.supp.of_support h⟩

theorem prod (hf : Spaceable f) {g : AsymptoticVector d → Z} (hg : Spaceable g) :
    Spaceable (fun x ↦ (f x, g x)) :=
  ⟨hf.ni.prod hg.ni, hf.supp.prod hg.supp⟩

end

variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]

theorem map (hf : Spaceable f) {L : Y →L[𝓡] Z} (hL : NearlyInternal L) :
    Spaceable (fun x ↦ L (f x)) :=
  ⟨hL.after hf.ni, hf.supp.comp (map_zero L)⟩

variable [ModelVectorSpace Y F]

theorem add (hf : Spaceable f) (hg : Spaceable g) :
    Spaceable (fun x ↦ f x + g x) :=
  ⟨hf.ni.add hg.ni, hf.supp.add hg.supp⟩

theorem neg (hf : Spaceable f) : Spaceable (fun x ↦ -f x) :=
  ⟨hf.ni.neg, hf.supp.neg⟩

theorem sub (hf : Spaceable f) (hg : Spaceable g) :
    Spaceable (fun x ↦ f x - g x) :=
  ⟨hf.ni.sub hg.ni, hf.supp.sub hg.supp⟩

theorem smul_left (hf : Spaceable f) {g : AsymptoticVector d → 𝓡} (hg : NearlyInternal g) :
    Spaceable (fun x ↦ g x • f x) :=
  ⟨hg.smul hf.ni, hf.supp.smul_left _⟩

theorem smul_right {g : AsymptoticVector d → 𝓡} (hg : Spaceable g) (hf : NearlyInternal f) :
    Spaceable (fun x ↦ g x • f x) :=
  ⟨hg.ni.smul hf, hg.supp.smul_right _⟩

theorem sum {ι : Type*} {s : Finset ι} {f : ι → AsymptoticVector d → Y}
    (hf : ∀ j ∈ s, Spaceable (f j)) :
    Spaceable (fun x ↦ ∑ j ∈ s, f j x) := by
  simpa only [← Finset.sum_apply] using Finset.sum_induction f _ (fun _ _ ↦ add) zero hf

end Spaceable

variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y F]
variable [NormedAddCommGroup Z] [NormedSpace 𝓡 Z] [ModelVectorSpace Z G]
variable {S : Set X} {r : 𝓡}

theorem BoundedSupport.spatial_bound [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X E]
    {f : X → Y} (hf : NearlyInternal f) (hc : BoundedSupport f) :
    ∃ B, 0 ≤ B ∧ ∀ x, ‖f x‖ ≤ B := by
  obtain ⟨_, nn, b⟩ := hf.exists_bound hc.isBounded
  refine ⟨_, nn, fun x ↦ ?_⟩
  rcases eq_or_ne (f x) 0 with hx | hx
  · rwa [hx, norm_zero]
  · exact b x hx

/-! ## NI integration -/

omit [ModelVectorSpace Y F] in
theorem cubeIntegral_congr (h : EqOn f g (ccube d r)) :
    cubeIntegral r f = cubeIntegral r g := by
  induction d with
  | zero => exact h (fun i ↦ i.elim0)
  | succ d ih => exact intervalIntegral_congr (fun _ ht ↦ ih (fun _ hx ↦ h (cons_mem_ccube.mpr ⟨ht, hx⟩)))

theorem cubeIntegral_const (y : Y) :
    cubeIntegral r (fun _ : AsymptoticVector d ↦ y) = (2 * r)^d • y := by
  induction d with
  | zero => simp [cubeIntegral]
  | succ d ih => rw [cubeIntegral, ih, intervalIntegral_const,
    pow_succ', mul_smul, sub_neg_eq_add, ← two_mul]

@[simp]
theorem cubeIntegral_zero : cubeIntegral r (fun _ : AsymptoticVector d ↦ (0 : Y)) = 0 := by
  rw [cubeIntegral_const, smul_zero]

omit [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y F] in
theorem NearlyInternalOn.cube_split {f : X → AsymptoticVector (d+1) → Y}
    (hf : NearlyInternalOn (fun p : X × AsymptoticVector (d+1) ↦ f p.1 p.2) (S ×ˢ ccube (d+1) r)) :
    NearlyInternalOn (fun p : (X × 𝓡) × AsymptoticVector d ↦ f p.1.1 (Fin.cons p.1.2 p.2))
      ((S ×ˢ uIcc (-r) r) ×ˢ ccube d r) :=
  hf.comp (f := fun p : (X × 𝓡) × AsymptoticVector d ↦ (p.1.1, Fin.cons p.1.2 p.2))
    (by fun_prop) (fun _ hp ↦ ⟨hp.1.1, cons_mem_ccube.mpr ⟨hp.1.2, hp.2⟩⟩)

theorem NearlyInternalOn.cubeIntegral {f : X → AsymptoticVector d → Y}
    (hf : NearlyInternalOn (fun p : X × AsymptoticVector d ↦ f p.1 p.2) (S ×ˢ ccube d r)) :
    NearlyInternalOn (fun x ↦ cubeIntegral r (f x)) S := by
  induction d generalizing X E with
  | zero => exact hf.holdRight (y := 0) (fun i ↦ i.elim0)
  | succ d ih =>
    simp only [SpatialIntegral.cubeIntegral]
    apply NearlyInternalOn.intervalIntegral_const
    exact ih (NearlyInternalOn.cube_split hf)

omit [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y F] in
theorem NearlyInternalOn.cube_slice {f : AsymptoticVector (d+1) → Y}
    (hf : NearlyInternalOn f (ccube (d+1) r))
    {t : 𝓡} (ht : t ∈ uIcc (-r) r) :
    NearlyInternalOn (fun x ↦ f (Fin.cons t x)) (ccube d r) :=
  hf.comp (by fun_prop) fun _ hx ↦ cons_mem_ccube.mpr ⟨ht, hx⟩

theorem NearlyInternalOn.cubeIntegral_slice {f : AsymptoticVector (d+1) → Y}
    (hf : NearlyInternalOn f (ccube (d+1) r)) :
    NearlyInternalOn (fun t ↦ SpatialIntegral.cubeIntegral r (fun x ↦ f (Fin.cons t x)))
      (uIcc (-r) r) :=
  NearlyInternalOn.cubeIntegral (hf.comp (by fun_prop) fun _ hp ↦ cons_mem_ccube.mpr hp)

/-! ## Stabilization -/

theorem intervalIntegral_stable {f : 𝓡 → Y} (hf : NearlyInternal f)
    (hr : 0 ≤ r) (hs : ∀ x, ‖r‖ ≤ ‖x‖ → f x = 0)
    {a b : 𝓡} (ha : a ≤ -r) (hb : r ≤ b) :
    intervalIntegral a b f = intervalIntegral (-r) r f :=
  intervalIntegral_on_support ha hb hf fun x hx ↦
    hs x (norm_le_norm_of_abs_le_abs
      ((abs_of_nonneg hr).trans_le (le_of_not_ge (fun h ↦ hx (abs_le.mp h)))))

theorem cubeIntegral_stable (hf : NearlyInternal f)
    (hr : 0 ≤ r) (hs : ∀ x, ‖r‖ ≤ ‖x‖ → f x = 0)
    {s : 𝓡} (hle : r ≤ s) : cubeIntegral s f = cubeIntegral r f := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hn : NearlyInternal (fun t ↦ cubeIntegral s (fun x ↦ f (Fin.cons t x))) :=
      NearlyInternalOn.cubeIntegral (hf.after (by fun_prop))
    rw [cubeIntegral, cubeIntegral, intervalIntegral_stable hn hr _ (neg_le_neg hle) hle]
    · refine intervalIntegral_congr (fun t _ ↦ ih (hf.after (by fun_prop)) (fun x hx ↦ hs _ ?_))
      rw [norm_ccons]
      exact hx.trans (le_max_right ..)
    · intro t ht
      have h : (fun x ↦ f (Fin.cons t x)) = fun _ ↦ 0 := by
        refine funext fun _ ↦ hs _ ?_
        rw [norm_ccons]
        exact ht.trans (le_max_left ..)
      rw [h, cubeIntegral_zero]

theorem spaceIntegral_eq (hf : NearlyInternal f)
    (hr : 0 ≤ r) (hs : ∀ x, ‖r‖ ≤ ‖x‖ → f x = 0) :
    spaceIntegral f = cubeIntegral r f :=
  (tendsto_const_nhds.congr' ((eventually_ge_atTop r).mono fun _ hle ↦
    (cubeIntegral_stable hf hr hs hle).symm)).limUnder_eq

theorem eventually_lt_norm (R : ℝ) : ∀ᶠ r : 𝓡 in atTop, R < ‖r‖ := by
  filter_upwards [eventually_ge_atTop (cpowN R)] with r hr
  refine lt_of_lt_of_le ?_ (norm_mono (cpowN_pos _).le hr)
  rw [norm_cpowN]
  exact (lt_add_one R).trans_le (Real.add_one_le_exp _)

theorem Spaceable.eventually_eq (hf : Spaceable f) :
    ∀ᶠ r in atTop, spaceIntegral f = cubeIntegral r f := by
  obtain ⟨R, hR⟩ := hf.supp
  filter_upwards [eventually_ge_atTop 0, eventually_lt_norm R] with r hr hr'
  exact spaceIntegral_eq hf.ni hr fun x hx ↦ hR x (hr'.trans_le hx)

theorem UniformSupportOn.eventually_eq {f : X → AsymptoticVector d → Y}
    (hs : UniformSupportOn (fun p : X × AsymptoticVector d ↦ f p.1 p.2) S)
    (hf : ∀ x ∈ S, NearlyInternal (f x)) :
    ∀ᶠ r in atTop, ∀ x ∈ S, spaceIntegral (f x) = cubeIntegral r (f x) := by
  obtain ⟨R, hR⟩ := hs
  filter_upwards [eventually_ge_atTop 0, eventually_lt_norm R] with r hr hr' x hx
  exact spaceIntegral_eq (hf x hx) hr fun y hy ↦ hR x hx y (hr'.trans_le hy)

theorem NearlyInternalOn.eventually_space_eq {f : X → AsymptoticVector d → Y}
    (hf : NearlyInternalOn (fun p ↦ f p.1 p.2) (S ×ˢ univ))
      (hs : UniformSupportOn (fun p ↦ f p.1 p.2) S) :
    ∀ᶠ r in atTop, EqOn (fun x ↦ spaceIntegral (f x))
      (fun x ↦ SpatialIntegral.cubeIntegral r (f x)) S :=
  (hs.eventually_eq fun _ ↦ hf.holdLeft).mono fun _ h _ ↦ h _

theorem NearlyInternalOn.spaceIntegral {f : X → AsymptoticVector d → Y}
    (hf : NearlyInternalOn (fun p : X × AsymptoticVector d ↦ f p.1 p.2) (S ×ˢ univ))
    (hs : UniformSupportOn (fun p : X × AsymptoticVector d ↦ f p.1 p.2) S) :
    NearlyInternalOn (fun x ↦ spaceIntegral (f x)) S := by
  obtain ⟨r, hr⟩ := (NearlyInternalOn.eventually_space_eq hf hs).exists
  exact (NearlyInternalOn.cubeIntegral (hf.mono (prod_mono_right (subset_univ _)))).congr hr

/-! ## Linear properties -/

theorem cubeIntegral_map (hf : NearlyInternalOn f (ccube d r))
    {L : Y →L[𝓡] Z} (hL : NearlyInternal L) :
    cubeIntegral r (fun x ↦ L (f x)) = L (cubeIntegral r f) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [cubeIntegral, cubeIntegral, ← intervalIntegral_map
      (NearlyInternalOn.cubeIntegral_slice hf) hL]
    exact intervalIntegral_congr fun _ ht ↦ ih (NearlyInternalOn.cube_slice hf ht)

theorem cubeIntegral_add (hf : NearlyInternalOn f (ccube d r)) (hg : NearlyInternalOn g (ccube d r)) :
    cubeIntegral r (fun x ↦ f x + g x) = cubeIntegral r f + cubeIntegral r g := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [cubeIntegral]
    rw [← intervalIntegral_add (NearlyInternalOn.cubeIntegral_slice hf)
      (NearlyInternalOn.cubeIntegral_slice hg)]
    exact intervalIntegral_congr fun _ ht ↦ ih (NearlyInternalOn.cube_slice hf ht)
      (NearlyInternalOn.cube_slice hg ht)

@[simp]
theorem spaceIntegral_zero : spaceIntegral (fun _ : AsymptoticVector d ↦ (0 : Y)) = 0 := by
  rw [spaceIntegral_eq (NearlyInternalOn.const _) (le_refl _) (fun _ _ ↦ rfl), cubeIntegral_zero]

theorem spaceIntegral_map (hf : Spaceable f) {L : Y →L[𝓡] Z} (hL : NearlyInternal L) :
    spaceIntegral (fun x ↦ L (f x)) = L (spaceIntegral f) := by
  obtain ⟨r, h₁, h₂⟩ := (hf.eventually_eq.and (hf.map hL).eventually_eq).exists
  rw [h₁, h₂, cubeIntegral_map (hf.ni.mono (subset_univ _)) hL]

theorem spaceIntegral_clm [FiniteDimensional 𝓡 Y] (hf : Spaceable f) (L : Y →L[𝓡] Z) :
    spaceIntegral (fun x ↦ L (f x)) = L (spaceIntegral f) :=
  spaceIntegral_map hf (NearlyInternalOn.id.clm L)

theorem spaceIntegral_add (hf : Spaceable f) (hg : Spaceable g) :
    spaceIntegral (fun x ↦ f x + g x) = spaceIntegral f + spaceIntegral g := by
  obtain ⟨r, h₁, h₂, h₃⟩ :=
    ((hf.add hg).eventually_eq.and (hf.eventually_eq.and hg.eventually_eq)).exists
  rw [h₁, h₂, h₃]
  exact cubeIntegral_add (hf.ni.mono (subset_univ _)) (hg.ni.mono (subset_univ _))

theorem spaceIntegral_neg (hf : Spaceable f) :
    spaceIntegral (fun x ↦ -f x) = -spaceIntegral f :=
  spaceIntegral_map hf (L := -ContinuousLinearMap.id _ _) NearlyInternalOn.id.neg

theorem spaceIntegral_sub (hf : Spaceable f) (hg : Spaceable g) :
    spaceIntegral (fun x ↦ f x - g x) = spaceIntegral f - spaceIntegral g := by
  simp only [sub_eq_add_neg, spaceIntegral_add hf hg.neg, spaceIntegral_neg hg]

theorem spaceIntegral_smul (hf : Spaceable f) (c : 𝓡) :
    spaceIntegral (fun x ↦ c • f x) = c • spaceIntegral f :=
  spaceIntegral_map hf (L := c • ContinuousLinearMap.id 𝓡 Y)
    ((NearlyInternalOn.const c).smul NearlyInternalOn.id)

theorem spaceIntegral_sum {ι : Type*} {s : Finset ι} {f : ι → AsymptoticVector d → Y}
    (hf : ∀ j ∈ s, Spaceable (f j)) :
    spaceIntegral (fun x ↦ ∑ j ∈ s, f j x) = ∑ j ∈ s, spaceIntegral (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have hrest (k) (hk : k ∈ s) := hf k (Finset.mem_insert_of_mem hk)
    simp only [Finset.sum_insert hj, spaceIntegral_add (hf _ (Finset.mem_insert_self ..))
      (.sum hrest), ih hrest]

/-! ## Order properties -/

theorem cubeIntegral_nonneg {f : AsymptoticVector d → 𝓡} (hr : 0 ≤ r)
    (hf : NearlyInternalOn f (ccube d r)) (h : ∀ x ∈ ccube d r, 0 ≤ f x) :
    0 ≤ cubeIntegral r f := by
  induction d with
  | zero => exact h 0 (fun i ↦ i.elim0)
  | succ d ih =>
    have hr' := (neg_nonpos.mpr hr).trans hr
    apply intervalIntegral_nonneg hr' ((NearlyInternalOn.cubeIntegral_slice hf).mono Icc_subset_uIcc)
    intro t ht
    have hu := Icc_subset_uIcc ht
    exact ih (NearlyInternalOn.cube_slice hf hu) fun _ hx ↦ h _ (cons_mem_ccube.mpr ⟨hu, hx⟩)

theorem cubeIntegral_pos {f : AsymptoticVector d → 𝓡} (hr : 0 < r)
    (hf : NearlyInternalOn f (ccube d r)) (h : ∀ x ∈ ccube d r, 0 ≤ f x)
    (hp : ∃ x ∈ ccube d r, 0 < f x) :
    0 < cubeIntegral r f := by
  induction d with
  | zero =>
    obtain ⟨x, _, hx⟩ := hp
    rwa [cubeIntegral, Subsingleton.elim (0 : AsymptoticVector 0) x]
  | succ d ih =>
    have hr' := (neg_neg_of_pos hr).trans hr
    have hb (t) (ht : t ∈ uIcc (-r) r) (x : AsymptoticVector d) (hx : x ∈ ccube d r) :=
      h (Fin.cons t x) (cons_mem_ccube.mpr ⟨ht, hx⟩)
    apply intervalIntegral_pos hr' ((NearlyInternalOn.cubeIntegral_slice hf).mono Icc_subset_uIcc)
    · intro t ht
      have hu := Icc_subset_uIcc ht
      exact cubeIntegral_nonneg hr.le (NearlyInternalOn.cube_slice hf hu) (hb t hu)
    obtain ⟨x, hx, hp⟩ := hp
    rw [← Fin.cons_self_tail x] at hx hp
    obtain ⟨ht, hx⟩ := cons_mem_ccube.mp hx
    rw [← uIcc_of_le hr'.le]
    exact ⟨_, ht, ih (NearlyInternalOn.cube_slice hf ht) (hb _ ht) ⟨_, hx, hp⟩⟩

theorem eventually_mem_ccube (x : AsymptoticVector d) : ∀ᶠ r in atTop, x ∈ ccube d r := by
  apply eventually_all.mpr
  intro j
  filter_upwards [eventually_ge_atTop |x j|] with r hr
  exact Icc_subset_uIcc (abs_le.mp hr)

theorem spaceIntegral_nonneg {f : AsymptoticVector d → 𝓡} (hf : Spaceable f) (h : ∀ x, 0 ≤ f x) :
    0 ≤ spaceIntegral f := by
  obtain ⟨r, hr, he⟩ := ((eventually_ge_atTop 0).and hf.eventually_eq).exists
  rw [he]
  exact cubeIntegral_nonneg hr (hf.ni.mono (subset_univ _)) fun _ _ ↦ h _

theorem spaceIntegral_pos {f : AsymptoticVector d → 𝓡} (hf : Spaceable f) (h : ∀ x, 0 ≤ f x)
    (hp : ∃ x, 0 < f x) :
    0 < spaceIntegral f := by
  obtain ⟨x, hx⟩ := hp
  obtain ⟨r, hr, he, hm⟩ :=
    ((eventually_gt_atTop 0).and (hf.eventually_eq.and (eventually_mem_ccube x))).exists
  rw [he]
  exact cubeIntegral_pos hr (hf.ni.mono (subset_univ _)) (fun _ _ ↦ h _) ⟨x, hm, hx⟩

theorem spaceIntegral_mono {f g : AsymptoticVector d → 𝓡} (hf : Spaceable f) (hg : Spaceable g)
    (h : ∀ x, f x ≤ g x) :
    spaceIntegral f ≤ spaceIntegral g := by
  rw [← sub_nonneg, ← spaceIntegral_sub hg hf]
  exact spaceIntegral_nonneg (hg.sub hf) fun x ↦ sub_nonneg.mpr (h x)

theorem norm_cubeIntegral_le_norm_cubeIntegral {g : AsymptoticVector d → 𝓡}
    (hr : 0 ≤ r) (hf : NearlyInternalOn f (ccube d r)) (hg : NearlyInternalOn g (ccube d r))
    (hn : ∀ x ∈ ccube d r, 0 ≤ g x) {A : ℝ} (ha : 0 ≤ A)
    (h : ∀ x ∈ ccube d r, ‖f x‖ ≤ A * ‖g x‖) :
    ‖cubeIntegral r f‖ ≤ A * ‖cubeIntegral r g‖ := by
  induction d with
  | zero => exact h 0 (fun i ↦ i.elim0)
  | succ d ih =>
    have hn' (t) (ht : t ∈ uIcc (-r) r) (x) (hx : x ∈ ccube d r) :=
      hn _ (cons_mem_ccube.mpr ⟨ht, hx⟩)
    exact norm_intervalIntegral_le_norm_intervalIntegral
      (NearlyInternalOn.cubeIntegral_slice hf) (NearlyInternalOn.cubeIntegral_slice hg)
      (fun t ht ↦ cubeIntegral_nonneg hr (NearlyInternalOn.cube_slice hg ht) (hn' t ht)) ha
      fun t ht ↦ ih (NearlyInternalOn.cube_slice hf ht) (NearlyInternalOn.cube_slice hg ht) (hn' t ht)
        fun _ hx ↦ h _ (cons_mem_ccube.mpr ⟨ht, hx⟩)

theorem norm_spaceIntegral_le_norm_spaceIntegral {g : AsymptoticVector d → 𝓡}
    (hf : Spaceable f) (hg : Spaceable g) (hn : ∀ x, 0 ≤ g x)
    {A : ℝ} (ha : 0 ≤ A) (h : ∀ x, ‖f x‖ ≤ A * ‖g x‖) :
    ‖spaceIntegral f‖ ≤ A * ‖spaceIntegral g‖ := by
  obtain ⟨r, hr, h₁, h₂⟩ :=
    ((eventually_ge_atTop 0).and (hf.eventually_eq.and hg.eventually_eq)).exists
  rw [h₁, h₂]
  exact norm_cubeIntegral_le_norm_cubeIntegral hr (hf.ni.mono (subset_univ _))
    (hg.ni.mono (subset_univ _)) (fun x _ ↦ hn x) ha fun x _ ↦ h x

/-! ## Integrals with singular upper bounds -/

section

variable {A : ℝ}

/-- To bound a cube integral, it suffices to bound the integrand times the
volume factor measured from a center, point by point. The integrable losses
here even include the log-divergent exponents: `norm_intervalIntegral_le_of_center`. -/
theorem norm_cubeIntegral_le_product (hf : NearlyInternalOn f (ccube d r)) (p : AsymptoticVector d)
    (h : ∀ x ∈ ccube d r, ‖f x‖ * ∏ i, ‖x i - p i‖ ≤ A) :
    ‖cubeIntegral r f‖ ≤ A := by
  induction d generalizing A with
  | zero => simpa [cubeIntegral] using h 0 (fun i ↦ i.elim0)
  | succ d ih =>
    have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
    refine norm_intervalIntegral_le_of_center
      (NearlyInternalOn.cubeIntegral_slice hf) (p 0) fun t ht ↦ ?_
    rcases (norm_nonneg (t - p 0)).eq_or_lt with he | hp
    · rw [← he, zero_mul]
      exact le_trans (by positivity) (h (fun _ ↦ r) (fun _ ↦ right_mem_uIcc))
    rw [← le_div_iff₀' hp]
    refine ih (NearlyInternalOn.cube_slice hf ht) (Fin.tail p) fun x hx ↦ (le_div_iff₀' hp).mpr ?_
    have hh := h (Fin.cons t x) (cons_mem_ccube.mpr ⟨ht, hx⟩)
    rw [mul_left_comm]
    simpa [Fin.prod_univ_succ, Fin.tail] using hh

theorem norm_cubeIntegral_le_of_center (hf : NearlyInternalOn f (ccube d r)) (p : AsymptoticVector d)
    (h : ∀ x ∈ ccube d r, ‖x - p‖ ^ d * ‖f x‖ ≤ A) :
    ‖cubeIntegral r f‖ ≤ A := by
  apply norm_cubeIntegral_le_product hf p
  intro x hx
  rw [mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (h x hx)
  simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ ↦ norm_nonneg _)
    (fun i _ ↦ norm_le_pi_norm (x - p) i)

theorem norm_spaceIntegral_le_of_center (hf : Spaceable f) (p : AsymptoticVector d)
    (h : ∀ x, ‖x - p‖ ^ d * ‖f x‖ ≤ A) :
    ‖spaceIntegral f‖ ≤ A := by
  obtain ⟨r, hr⟩ := hf.eventually_eq.exists
  rw [hr]
  exact norm_cubeIntegral_le_of_center (hf.ni.mono (subset_univ _)) p (fun x _ ↦ h x)

end

theorem norm_cubeIntegral_le (hf : NearlyInternalOn f (ccube d r)) {A : ℝ}
    (h : ∀ x ∈ ccube d r, ‖f x‖ ≤ A) :
    ‖cubeIntegral r f‖ ≤ ‖r‖ ^ d * A := by
  apply norm_cubeIntegral_le_of_center hf 0
  intro x hx
  rw [sub_zero]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_le_of_mem_ccube hx) _)
    (h x hx) (norm_nonneg _) (by positivity)

/-! ## Rectangles and balls -/

section

variable {x : AsymptoticVector d} {r A : ℝ}

def SRect (c : AsymptoticVector d) (R : Fin d → ℝ) (x : AsymptoticVector d) :=
  ∀ i, ‖x i - c i‖ ≤ R i

variable {c : AsymptoticVector d} {R : Fin d → ℝ}

theorem SRect.move {y : AsymptoticVector d} (hx : SRect c R x) (hr : ∀ i, r ≤ R i)
    (hy : ‖y - x‖ ≤ r) : SRect c R y :=
  fun i ↦ um_trans ((norm_le_pi_norm (y - x) i).trans (hy.trans (hr i))) (hx i)

omit [NormedSpace 𝓡 Y] [ModelVectorSpace Y F] in
theorem rectSpace (hf : NearlyInternal f) (hs : ∀ x, f x ≠ 0 → SRect c R x) : Spaceable f := by
  obtain ⟨L, hL⟩ := (finite_range R).bddAbove
  refine ⟨hf, max L ‖c‖, fun x hx ↦ by_contradiction fun h ↦ hx.not_ge
    (um_pass ?_ (le_max_right ..))⟩
  exact (pi_norm_le_iff_of_nonneg (le_max_of_le_right (norm_nonneg _))).mpr fun i ↦
    le_max_of_le_left ((hs x h i).trans (hL ⟨i, rfl⟩))

/-- Support in rectangle of widths `R i`. -/
theorem norm_spaceIntegral_le_rect (hf : NearlyInternal f) (c : AsymptoticVector d) (R : Fin d → ℝ)
    (hR : ∀ i, 0 ≤ R i) (hs : ∀ x, f x ≠ 0 → ∀ i, ‖x i - c i‖ ≤ R i)
    (h : ∀ x, ‖f x‖ ≤ A) : ‖spaceIntegral f‖ ≤ A * ∏ i, R i := by
  obtain ⟨a, e⟩ := (rectSpace hf hs).eventually_eq.exists
  rw [e]
  apply norm_cubeIntegral_le_product (hf.mono (subset_univ _)) c
  intro x _
  have ha := (norm_nonneg _).trans (h x)
  by_cases hx : f x = 0
  · rw [hx, norm_zero, zero_mul]
    exact mul_nonneg ha (Finset.prod_nonneg fun i _ ↦ hR i)
  exact mul_le_mul (h x) (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
    (fun i _ ↦ hs x hx i)) (by positivity) ha

theorem rectBall {y : AsymptoticVector d} (h : ‖y - x‖ ≤ r) :
    SRect x (fun _ ↦ r) y :=
  fun i ↦ (norm_le_pi_norm _ i).trans h

theorem norm_spaceIntegral_le_ball (hf : NearlyInternal f) (x : AsymptoticVector d) (hr : 0 ≤ r)
    (hs : ∀ y, f y ≠ 0 → ‖y - x‖ ≤ r)
    (h : ∀ y, ‖f y‖ ≤ A) : ‖spaceIntegral f‖ ≤ A * r ^ d := by
  simpa using norm_spaceIntegral_le_rect hf x (fun _ ↦ r) (fun _ ↦ hr)
    (fun y hy ↦ rectBall (hs y hy)) h

end

theorem norm_spaceIntegral_le (hf : NearlyInternal f) {R A : ℝ} (hR : 0 ≤ R)
    (hs : ∀ x, R < ‖x‖ → f x = 0) (h : ∀ x, ‖f x‖ ≤ A) :
    ‖spaceIntegral f‖ ≤ R ^ d * A := by
  rw [mul_comm]
  apply norm_spaceIntegral_le_ball hf 0 hR _ h
  intro y hy
  rw [sub_zero]
  exact le_of_not_gt (fun hn ↦ hy (hs y hn))

end SpatialIntegral

end

end OAI.Analysis.AsymptoticField
