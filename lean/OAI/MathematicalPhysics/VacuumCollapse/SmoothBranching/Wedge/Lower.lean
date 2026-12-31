module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.LocalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.ParaPhysical
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierSobolev
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeRegularity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Smooth extension from below the lower barrier

We apply the spatial extension operator with inward cones. The domain
is convex; the condition `α ≤ 1/2` in both axes makes the test for
`ρ < d` jointly convex in position and `d > 0`. Near a reference sector we
have a common interior ball, so we can take a fixed standard stencil.
For canonicity we use the first applicable stencil from a fixed sequence.

To handle the time variable we prove the general fact that a spatial
linear operator preserving smoothness (with bounds through each finite
order by data through some finite order) can be applied to functions
depending on time, preserving joint smoothness with quantitative bounds.
This follows straightforwardly by switching to mixed difference norms.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.Lower

set_option autoImplicit false

noncomputable section
section
open Ultra Filter Set
open scoped Topology ContDiff FastInstances FastInstances.Normed
open Micro

open scoped RealArith

/-! ## Convexity -/

lemma quad_le {X Y Z : ℝ} (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z)
    (x y : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a * X ^ 2 + b * Y ^ 2 ≤ Z ^ 2) :
    ((a * x + b * y) / Z) ^ 2 ≤ a * (x / X) ^ 2 + b * (y / Y) ^ 2 := by
  -- Quadratic-over-linear as a supremum.
  let t := (a * x + b * y) / Z ^ 2
  have q {d : ℝ} (hd : 0 < d) (u : ℝ) :
      2*t*u - t^2*d^2 ≤ (u / d) ^ 2 := by
    rarith [sq_nonneg (t*d - u/d), (div_mul_cancel₀ u hd.ne') * t]
  have eq : ((a * x + b * y) / Z) ^ 2 =
      2*t*(a*x+b*y) - t^2*Z^2 := by
    unfold t
    field_simp
    ring
  rw [eq]
  rarith [ha * (q hX x), hb * (q hY y), (sq_nonneg t) * h]

lemma mix {r : Frame.Rates} (hr : r.Weights)
    (hα : ∀ i, r.α i ∈ Ioo 0 0.5)
    {x y : V 2} {d e : ℝ} (hx : r.rho x < d) (hy : r.rho y < e)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    r.rho (a • x + b • y) < a*d + b*e := by
  have hd := (hr.rho_nonneg x).trans_lt hx
  have he := (hr.rho_nonneg y).trans_lt hy
  have hz : 0 < a*d + b*e := convex_Ioi _ (mem_Ioi.mpr hd) (mem_Ioi.mpr he) ha hb hab
  rw [hr.rho_lt_iff hd] at hx
  rw [hr.rho_lt_iff he] at hy
  rw [hr.rho_lt_iff hz]
  suffices r.ell (a • x + b • y) (a*d + b*e) ≤ a*r.ell x d + b*r.ell y e from
    this.trans_lt (convex_Iio _ (mem_Iio.mpr hx) (mem_Iio.mpr hy) ha hb hab)
  unfold Frame.Rates.ell
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  apply quad_le (Real.rpow_pos_of_pos hd _) (Real.rpow_pos_of_pos he _)
    (Real.rpow_pos_of_pos hz _) _ _ ha hb
  rw [← Real.rpow_mul_natCast hd.le, ← Real.rpow_mul_natCast he.le,
    ← Real.rpow_mul_natCast hz.le]
  norm_num
  have hi := hα i
  exact (Real.concaveOn_rpow (p := r.α i * 2)
    (by rarith [hi.1]) (by linarith only [hi.2])).2 hd.le he.le ha hb hab

lemma convex {S : Sector} (hs : S.Valid) : Convex ℝ S.lowerSpace := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_, ?_⟩
  · have h := mix hs.weights hs.α (x := sp x) (y := sp y) hx.1 hy.1 ha hb hab
    rw [← add_mul, hab, one_mul] at h
    exact h
  · exact convex_Ioi _ (mem_Ioi.mpr hx.2.1) (mem_Ioi.mpr hy.2.1) ha hb hab
  · have h := mix hs.weights hs.α (x := sp x) (y := sp y)
      ((lt_div_iff_of_neg hs.lo_neg).mpr hx.2.2)
      ((lt_div_iff_of_neg hs.lo_neg).mpr hy.2.2) ha hb hab
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, lt_div_iff_of_neg hs.lo_neg] at h
    exact h

lemma interior_set {S : Hy Sector} (hs : WValid S) :
    ∃ x, ∃ u ∈ 𝓝 x, Ev (u ⊆ S.lowerSpace) := by
  obtain ⟨S₀, h⟩ := hs.exists_ref
  obtain ⟨v, hv, hv'⟩ := exists_between h.valid.bot_neg
  let x : V 3 := tx v 0
  have hx : x ∈ S₀.lowerSpace := by
    have he : S₀.ρ x = 0 := by rw [Sector.ρ_tx, Frame.Rates.rho_zero]
    exact ⟨he ▸ h.valid.R_pos, hv, by rw [he, zero_mul]; exact hv'⟩
  let l := uf ×ˢ 𝓝 x
  have hy : Tendsto Prod.snd l (𝓝 x) := tendsto_snd
  have hsp : Continuous (sp : V 3 → V 2) :=
    continuous_pi fun i => continuous_apply _
  have hpair : Tendsto (fun p => ((@S p.1).r, sp p.2)) l (𝓝 (S₀.r, sp x)) :=
    (h.r.tendsto.comp tendsto_fst).prodMk_nhds ((hsp.tendsto x).comp hy)
  have hr : Tendsto (fun p => (@S p.1).ρ p.2) l (𝓝 (S₀.ρ x)) := by
    unfold Sector.ρ
    have hh := (h.valid.weights.continuousAt_rho (sp x)).tendsto.comp hpair
    rw [Function.comp_def] at hh
    exact hh
  have hz : Tendsto (fun p => p.2 0) l (𝓝 (x 0)) :=
    ((continuous_apply _).tendsto x).comp hy
  have hl : ∀ᶠ p in l, p.2 ∈ (@S p.1).lowerSpace :=
    (hr.eventually_lt (h.R.tendsto.comp tendsto_fst) hx.1).and
      (((h.bot.tendsto.comp tendsto_fst).eventually_lt hz hx.2.1).and
        (hz.eventually_lt (hr.mul (h.lo.tendsto.comp tendsto_fst)) hx.2.2))
  obtain ⟨_, ht, u, hu, H⟩ := mem_prod_iff.mp hl
  refine ⟨x, u, hu, ?_⟩
  filter_upwards [ht] with i hi
  exact fun y hy => @H (i, y) ⟨hi, hy⟩

/-! ## Stencils -/

open PDE (reduce reduce_add_latt)

def tor (D : Set (V 3)) := reduce ⁻¹' D

structure Good (D : Set (V 3)) : Prop where
  op : IsOpen D
  cv : Convex ℝ D
  small : ∀ x ∈ D, ‖x‖ < 0.25

lemma good {S : Sector} (hs : S.Valid) : Good S.lowerSpace :=
  ⟨hs.isOpen_lowerSpace, convex hs, fun _ hx => hs.norm_lt (hs.lowerSpace_subset hx)⟩

variable {D : Set (V 3)} {x : V 3}

lemma Good.half (h : Good D) (hx : x ∈ D) : ‖x‖ < 1/2 :=
  (h.small x hx).trans (by norm_num)

lemma reduce_cont (hs : ‖reduce x‖ < 1/2) : ContinuousAt reduce x := by
  obtain ⟨n, hn⟩ := PDE.exists_reduce x
  rw [hn] at hs
  exact (continuousAt_id.add continuousAt_const).congr (PDE.reduce_eventuallyEq hs).symm

lemma Good.torOpen (h : Good D) : TorOpen (tor D) := by
  constructor
  · exact isOpen_iff_mem_nhds.mpr fun _ hx =>
      (reduce_cont (h.half hx)) (h.op.mem_nhds hx)
  · intro x n
    change reduce (x + PDE.latt n) ∈ D ↔ reduce x ∈ D
    rw [reduce_add_latt]

lemma Good.tor_mem (h : Good D) {n : PDE.Freq} (hx : x + PDE.latt n ∈ D) : x ∈ tor D := by
  change reduce x ∈ D
  rw [← reduce_add_latt x n, PDE.reduce_eq (h.half hx)]
  exact hx

lemma Good.tor_small (h : Good D) (hx : x ∈ closure (tor D)) :
    ‖reduce x‖ ≤ 0.25 :=
  closure_minimal (s := tor D) (t := {x | ‖reduce x‖ ≤ 0.25})
    (fun _ h' => (h.small _ h').le)
    (isClosed_le PDE.continuous_norm_reduce continuous_const) hx

lemma Good.tor_closure (h : Good D) (hx : x ∈ closure (tor D)) :
    reduce x ∈ closure D := by
  apply closure_mono (s := reduce '' tor D) (image_preimage_subset ..)
  exact mem_closure_image (reduce_cont ((h.tor_small hx).trans_lt (by norm_num))) hx

lemma exists_stencil [ParaAPI] {u : Set (V 3)} (ho : IsOpen u) (hne : u.Nonempty) :
    ∃ st : Stencil 3, ∀ D, Good D → u ⊆ D → st.Inward (tor D) := by
  refine (exists_stencil_inward
    {O | ∃ D, Good D ∧ u ⊆ D ∧ O = tor D} ?_ ?_ one_pos).imp
    (fun _ h D hd hu => h.2 _ ⟨D, hd, hu, rfl⟩)
  · rintro _ ⟨_, hd, _, rfl⟩
    exact hd.torOpen
  intro x
  by_cases hs : ‖reduce x‖ ≤ 0.25
  swap
  · refine ⟨_, PDE.continuous_norm_reduce.continuousAt (lt_mem_nhds (lt_of_not_ge hs)),
      0, 1, one_pos, ?_⟩
    rintro _ ⟨_, hd, _, rfl⟩ z hz
    exact (not_lt_of_ge (hd.tor_small hz.2) hz.1).elim
  obtain ⟨p, hp⟩ := hne
  let c := p - reduce x
  have hc : ContinuousAt (fun q => reduce q.1 + q.2) (x, c) :=
    ((reduce_cont (hs.trans_lt (by norm_num))).comp (g := reduce) (x := (x,c))
      continuousAt_fst).add continuousAt_snd
  obtain ⟨v, hv, w, hw, hvw⟩ := mem_nhds_prod_iff.mp <| hc <| ho.mem_nhds <|
    show reduce x + c ∈ u from by simpa [c] using hp
  obtain ⟨r, hr, hrw⟩ := Metric.mem_nhds_iff.mp hw
  refine ⟨v, hv, c, r, hr, ?_⟩
  rintro _ ⟨D, hd, hu, rfl⟩ z hz y hy t ht
  have h : reduce z + y ∈ D := hu (@hvw (z, y) ⟨hz.1, hrw hy⟩)
  rw [← hd.op.interior_eq] at h
  have hh := interior_subset (hd.cv.combo_closure_interior_mem_interior
    (hd.tor_closure hz.2) h (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel ..))
  rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul] at hh
  obtain ⟨n, hn⟩ := PDE.exists_reduce z
  rw [hn, add_right_comm] at hh
  exact hd.tor_mem hh

open TopologicalSpace in
lemma stencil_choice [ParaAPI] :
    ∃ σ : Set (V 3) → Stencil 3, ∀ S : Hy Sector, WValid S →
      ∃ st : Stencil 3, Ev (σ S.lowerSpace = st ∧ st.Inward (tor S.lowerSpace)) := by
  classical
  have b := isBasis_countableBasis (V 3)
  have : Nonempty (countableBasis (V 3)) := by
    obtain ⟨u, hu, _⟩ := (b.mem_nhds_iff (a := 0)).mp univ_mem
    exact ⟨⟨u, hu⟩⟩
  obtain ⟨u, hu⟩ := exists_surjective_nat (countableBasis (V 3))
  choose st hst using fun n => exists_stencil (b.isOpen (u n).2)
    (nonempty_of_mem_countableBasis (u n).2)
  let P D n := (st n).Inward (tor D)
  let idx D := if h : ∃ n, P D n then Nat.find h else 0
  refine ⟨fun D => st (idx D), fun S hs => ?_⟩
  have h : ∃ n, Ev (P S.lowerSpace n) := by
    obtain ⟨x, v, hv, he⟩ := interior_set hs
    obtain ⟨w, hw, _, hwv⟩ := b.mem_nhds_iff.mp hv
    obtain ⟨n, hn⟩ := hu ⟨w, hw⟩
    refine ⟨n, ?_⟩
    filter_upwards [he, hs.valid] with _ hsub hv
    apply hst n _ (good hv)
    rw [hn]
    exact hwv.trans hsub
  let n := Nat.find h
  have hn : Ev (∀ i ∈ Iio n, ¬P S.lowerSpace i) :=
    (eventually_all_finite (finite_Iio n)).mpr fun i hi =>
      ev_not.mpr (Nat.find_min h hi)
  refine ⟨st n, ?_⟩
  filter_upwards [hn, Nat.find_spec h] with _ hmin hp
  refine ⟨congrArg st ?_, hp⟩
  exact (dite_eq_left (show ∃ i, P S.lowerSpace i from ⟨n, hp⟩)).trans
    ((Nat.find_eq_iff _).mpr ⟨hp, hmin⟩)

/-! ## Spatial operator -/

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def input (D : Set (V 3)) : (V 3 → E) →ₗ[ℝ] (V 3 → E) where
  toFun f := (tor D).indicator (f ∘ reduce)
  map_add' f g := indicator_add _ (f ∘ reduce) (g ∘ reduce)
  map_smul' c f := indicator_smul _ (fun _ => c) (f ∘ reduce)

section
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

open Classical in
def spatial (st : Stencil 3) (D : Set (V 3)) : (V 3 → E) →ₗ[ℝ] (V 3 → E) :=
  LinearMap.pi fun x => if x ∈ D then LinearMap.proj x else
    LinearMap.proj x ∘ₗ st.extendPhys (tor D) ∘ₗ input D

lemma spatial_eq (st : Stencil 3) (D : Set (V 3)) (f : V 3 → E) :
    EqOn (spatial st D f) f D := by
  intro x hx
  rw [spatial, LinearMap.pi_apply, ite_eq_left hx]
  rfl

lemma spatial_else (st : Stencil 3) (hx : x ∉ D) (f : V 3 → E) :
    spatial st D f x = st.extendPhys (tor D) (input D f) x := by
  rw [spatial, LinearMap.pi_apply, ite_eq_right hx]
  rfl

lemma natural [ParaAPI] (st : Stencil 3)
    (f : V 3 → E) (g : V 3 → F) (L : E →L[ℝ] F) (h : EqOn (L ∘ f) g D) :
    L ∘ spatial st D f = spatial st D g := by
  have hi : input D g = L.toLinearMap ∘ input D f := by
    funext y
    change (tor D).indicator (g ∘ reduce) y = L ((tor D).indicator (f ∘ reduce) y)
    by_cases hy : y ∈ tor D
    · rw [indicator_of_mem hy, indicator_of_mem hy]
      exact (h hy).symm
    · rw [indicator_of_notMem hy, indicator_of_notMem hy, map_zero]
  funext x
  rw [Function.comp_apply]
  by_cases hx : x ∈ D
  · rw [spatial_eq _ _ _ hx, spatial_eq _ _ _ hx]
    exact h hx
  rw [spatial_else st hx, spatial_else st hx, hi]
  simp only [Stencil.extendPhys, Physical.lift_eq]
  rw [← Physical.act_natural]
  · rfl
  intro a
  simp only [LinearMap.comp_apply, ← synth_flipConj, st.flip_sextend, flipConj_analyze]
end

/-! ## Smoothness with parameters -/

section

omit [NormedSpace ℝ E]

variable {X T : Type} [NormedAddCommGroup X] [NormedAddCommGroup T]

/-- Control through order n in the finite difference sense. -/
abbrev Test (n : ℕ) (D : Set X) (a : ℝ) (f : X → E) :=
  AxBound n D 1 1 (fun _ => a) f

variable {n m : ℕ} {S : Set X} {A B : ℝ} {f g : X → E}

lemma test_intro (h : ∀ x ∈ S, ‖f x‖ ≤ A)
    (hd : ∀ k < n, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ a : X, ‖a‖ ≤ r →
      Test k {x | x ∈ S ∧ x+a ∈ S} (A*r) (fun x => f (x+a) - f x)) :
    Test n S A f := by
  intro b hdim _ x hx hs
  rcases b.axes.eq_empty_or_nonempty with e | ⟨i, hi⟩
  · rw [e, cdif_empty, b.step_empty, mul_one]
    exact h _ (hs.vertex (Finset.empty_subset _))
  obtain ⟨a, ha, he⟩ := hx.edge hi
  rw [one_mul] at ha
  rw [← Finset.insert_erase hi, b.step_insert (Finset.notMem_erase _ _), ← mul_assoc,
    cdif_insert (Finset.notMem_erase _ _), ← cdif_sub]
  obtain ⟨h₁, h₂⟩ := (onCube_erase hi).mp hs
  have h' : (b.erase i).At (x ∈ S ∧ x+a ∈ S) := by
    intro _ hc
    exact ⟨h₁ hc, by rw [← he hc]; exact h₂ hc⟩
  refine le_trans ?_ (hd _ ((b.dim_erase_lt hi).trans_le hdim)
    _ (b.pos i) (b.le_one i) a ha (b.erase i) le_rfl
    (b.erase i).mesh_le_one x (hx.erase i) h')
  apply le_of_eq
  apply congrArg norm
  apply cdif_congr
  intro _ hc
  change f (cshift {i} x) - f x = f (x+a) - f x
  rw [he hc]

lemma test_add (hf : Test n S A f) (hg : Test n S B g) :
    Test n S (A+B) (fun x => f x + g x) := by
  intro b hd hm x hx hs
  rw [add_mul, cdif_add]
  exact (norm_add_le _ _).trans (add_le_add (hf b hd hm x hx hs) (hg b hd hm x hx hs))

lemma test_trans {S' : Set X} (hf : Test n S A f) (a : X) (h : ∀ x ∈ S', x+a ∈ S) :
    Test n S' A (fun x => f (x+a)) :=
  fun b hd hm x hx hs =>
    hf b hd hm (x+a) (hx.add_const a) (fun _ hc => h _ (hs hc))

def Maps (S : Set X) (m n : ℕ) (C : ℝ) (L : (X → E) →+ X → E) :=
  ∀ ⦃B : ℝ⦄, 0 ≤ B → ∀ ⦃g : X → E⦄, Test m S B g → Test n univ (C*B) (L g)

def shiftDiff (L : (X → E) →+ X → E) (v : X) : (X → E) →+ X → E where
  toFun h x := L h (x+v) - L h x
  map_zero' := funext fun x => by rw [map_zero, Pi.zero_apply, Pi.zero_apply, sub_zero]
  map_add' f g := funext fun x => by
    simp only [map_add, Pi.add_apply]
    exact add_sub_add_comm ..

def param (L : (X → E) →+ X → E) (f : T × X → E) (z : T × X) : E :=
  L (fun x => f (z.1,x)) z.2

lemma test_param {I : Set T} {F : T × X → E} {L : (X → E) →+ X → E} {C : ℝ}
    (hC : 0 ≤ C) (hL : Maps S m n C L)
    (hA : 0 ≤ A) (hF : Test (m+n) (I ×ˢ S) A F) :
    Test n (I ×ˢ univ) (2^n*C*A) (param L F) := by
  induction n using Nat.strong_induction_on generalizing I F L C A with
  | h n ih =>
  apply test_intro
  · rintro ⟨t, x⟩ hz
    have ht : Test m S A (fun y => F (t,y)) :=
      fun b hd hm y hy hs =>
        hF b (hd.trans (Nat.le_add_right ..)) hm (t,y)
          ((b.aff_const zero_le_one t).prod hy) (fun _ hc => ⟨hz.1, hs hc⟩)
    exact ((hL hA ht).norm_le zero_le_one (mem_univ x)).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hC
        (one_le_pow₀ (by norm_num))) hA)
  rintro k hk r hr hr' ⟨u, v⟩ huv
  have hr'' : r ≤ min 1 1 := le_min hr' hr'
  have ⟨hu, hv⟩ : ‖u‖ ≤ r ∧ ‖v‖ ≤ r := max_le_iff.mp huv
  let I' := {t | t ∈ I ∧ t+u ∈ I}
  let F' := fun z : T × X => F (z+(u,0)) - F z
  -- Split a joint increment: time difference evaluated at shifted space,
  -- plus a spatial difference.
  have hf' : Test (m+k) (I' ×ˢ S) (A*r) F' := by
    have hn : (m+k)+1 ≤ m+n := by omega
    have he : ‖(u,(0:X))‖ ≤ 1*r := by
      rw [one_mul]
      exact max_le hu (by simp [hr.le])
    refine ((hF.of_le hn).delta hr hr'' he).mono ?_
    rintro ⟨t, y⟩ hz
    refine ⟨⟨hz.1.1, hz.2⟩, hz.1.2, ?_⟩
    change y+0 ∈ S
    rw [add_zero]
    exact hz.2
  have hL' : Maps S m k (C*r) (shiftDiff L v) := by
    intro B hB g hg
    rw [mul_right_comm]
    exact (((hL hB hg).of_le (show k+1 ≤ n from hk)).delta hr hr''
      (a := v) (by rwa [one_mul])).mono fun _ _ => ⟨trivial,trivial⟩
  let Z := {z | z ∈ I ×ˢ (univ : Set X) ∧ z+(u,v) ∈ I ×ˢ (univ : Set X)}
  have hLk : Maps S m k C L := fun _ hb _ hg => (hL hb hg).of_le hk.le
  have h₁ := test_trans (S' := Z)
    (ih k hk hC hLk (mul_nonneg hA hr.le) hf') (0,v) (by
      rintro ⟨t, y⟩ hz
      rw [Prod.mk_add_mk, add_zero]
      exact ⟨⟨hz.1.1,hz.2.1⟩, trivial⟩)
  have h₂ := (ih k hk (mul_nonneg hC hr.le) hL' hA
    (hF.of_le (by omega))).mono (t := Z) (fun _ hz => hz.1)
  refine ((test_add h₁ h₂).mono_M ?_).congr ?_
  · intro _ _
    have hp : (2 : ℝ)^k * 2 ≤ 2^n := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ (by norm_num) hk
    rarith [hp * hC * hA * hr.le]
  · rintro ⟨t,y⟩ -
    let g s := fun x => F (s,x)
    have he : (fun x => F' (t,x)) = g (t+u) - g t := by
      funext x
      simp [F', g]
    beta_reduce
    rw [Prod.mk_add_mk, add_zero]
    change L (fun x => F' (t,x)) (y+v) + (L (g t) (y+v) - L (g t) y) =
      L (g (t+u)) (y+v) - L (g t) y
    rw [he, map_sub, Pi.sub_apply, sub_add_sub_cancel]

end

section

variable {n : ℕ} {S : Set F} {A : ℝ} {f : F → E}

lemma within (ho : IsOpen S) {x : F} (hx : x ∈ S) :
    iteratedFDerivWithin ℝ n f S x = iteratedFDeriv ℝ n f x := by
  rw [← univ_inter S, iteratedFDerivWithin_inter_open ho hx, iteratedFDerivWithin_univ]

lemma test_of_jets (ho : IsOpen S) (hc : Convex ℝ S)
    (h : ∀ x ∈ S, ContDiffAt ℝ n f x ∧ jnorm n f x ≤ A) :
    Test n S A f := by
  have cd : ContDiffOn ℝ n f S :=
    fun _ hx => (h _ hx).1.contDiffWithinAt
  have hb : ∀ k ≤ n, ∀ x ∈ S, ‖iteratedFDerivWithin ℝ k f S x‖ ≤ A := by
    intro k hk x hx
    rw [within ho hx]
    exact jnorm_le_iff.mp (h _ hx).2 k hk
  simpa only [one_pow, mul_one] using axBound_of_contDiffOn
    hc ho.uniqueDiffOn cd (M := fun _ => A) hb 1 1

lemma jets_of_test [FiniteDimensional ℝ E] (ho : IsOpen S) (h : Test (n+1) S A f)
    {x : F} (hx : x ∈ S) : ContDiffAt ℝ n f x ∧ jnorm n f x ≤ A := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine ⟨(h.contDiffOn one_pos one_pos (.inl ho) (Nat.lt_succ_self n)).contDiffAt
    (ho.mem_nhds hx), jnorm_le_iff.mpr ?_⟩
  intro k hk
  rw [← within ho hx]
  simpa only [one_pow, div_one] using
    h.deriv_le one_pos one_pos (.inl ho) (Nat.lt_succ_of_le hk) hx

omit [NormedSpace ℝ E] in
lemma test_pre {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h : Test n S A f) (L : X ≃L[ℝ] F) (hl : ∀ x, ‖L x‖ ≤ ‖x‖)
    {T : Set X} (ht : MapsTo L T S) :
    Test n T A (f ∘ L) := by
  intro b hd hm x hx hs
  have hy := hx.map L zero_le_one (fun _ => by rw [one_mul]; exact hl _)
  rw [one_mul] at hy
  exact h b hd hm _ hy fun _ hc => ht (hs hc)

end

/-! ## Spatial estimates -/

variable [FiniteDimensional ℝ E]

lemma maps [ParaPhysAPI] (st : Stencil 3) (n : ℕ) :
    ∃ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ D, Good D → st.Inward (tor D) →
      Maps D m n C (spatial (E := E) st D).toAddMonoidHom := by
  let k := n + 6
  have hk : 6 ≤ k := by unfold k; omega
  have hn : n + (3 : ℕ) / (2 : ℝ) < k - (1 : ℝ) := by unfold k; push_cast; rarith
  let C := jetEmbedC 3 n (k - 1)
  have hC : 0 < C := jetEmbedC_pos ..
  obtain ⟨C', hC', hf⟩ := st.extendPhys_intrinsic (E := E) hk
  refine ⟨k+1, C*C', mul_pos hC hC', ?_⟩
  intro D hd hi A hA g hg
  let f := g ∘ reduce
  have hp : TPer ((tor D).indicator f) := by
    intro x i
    change (tor D).indicator f (x + PDE.latt i) = _
    change D.indicator g (reduce (x + PDE.latt i)) = D.indicator g (reduce x)
    rw [reduce_add_latt]
  have hb (x) (hx : x ∈ tor D) :
      ContDiffAt ℝ k f x ∧ ‖iteratedFDeriv ℝ k f x‖ ≤ A := by
    obtain ⟨l, hl⟩ := PDE.exists_reduce x
    change reduce x ∈ D at hx
    rw [hl] at hx
    have heq : f =ᶠ[𝓝 x] (fun y => g (y + PDE.latt l)) :=
      (PDE.reduce_eventuallyEq (hd.half hx)).mono fun _ eq => congrArg g eq
    obtain ⟨cd, hj⟩ := jets_of_test hd.op hg hx
    refine ⟨(cd.comp x (contDiffAt_id.add contDiffAt_const)).congr_of_eventuallyEq heq, ?_⟩
    rw [(heq.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_comp_add_right]
    exact jnorm_le_iff.mp hj k le_rfl
  obtain ⟨ht, heq⟩ := hf hi hp (fun x hx => (hb x hx).1.contDiffWithinAt)
    hA (fun _ hx => hg.norm_le zero_le_one hx) (fun x hx => (hb x hx).2)
  have eq : spatial st D g = st.extendPhys (tor D) ((tor D).indicator f) := by
    funext x
    by_cases hx : x ∈ D
    · have hr := PDE.reduce_eq (hd.half hx)
      have ht' : x ∈ tor D := show reduce x ∈ D by rwa [hr]
      rw [spatial_eq _ _ _ hx, heq ht']
      exact (congrArg g hr).symm
    exact spatial_else st hx _
  change Test _ _ _ (spatial st D g)
  rw [eq, mul_assoc]
  exact test_of_jets isOpen_univ convex_univ
    (fun x _ => ⟨(ht.contDiff hn).contDiffAt, ht.jnorm_le hn x⟩)

/-! ## The full operator -/

def op (σ : Set (V 3) → Stencil 3) : LowerOp :=
  ⟨fun D => spatial (σ D) D⟩

lemma estimates [ParaPhysAPI] (σ : Set (V 3) → Stencil 3)
    (st : Stencil 3) (k : ℕ) :
    ∃ n : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ (S : Sector), S.Valid → σ S.lowerSpace = st →
    st.Inward (tor S.lowerSpace) →
    ∀ (a : ℝ → ℝ), (∀ t, 0 ≤ a t) → ContinuousOn a S.time →
    ∀ (f : V 4 → E),
    (∀ x ∈ S.lower, ContDiffAt ℝ n f x ∧ jnorm n f x ≤ a (x 0)) →
    let g := (op σ).act S.lowerSpace f
    ∀ x, x 0 ∈ S.time →
    ContDiffAt ℝ k g x ∧ jnorm k g x ≤ C * a (x 0) := by
  obtain ⟨m, C, hc, hm⟩ := maps (E := E) st (k+1)
  refine ⟨m+(k+1), 2^(k+1)*C, by positivity, ?_⟩
  intro S hs eq hi a ha hac f hf g x hx
  let D := S.lowerSpace
  have hD := good hs
  let L := (spatial (E := E) (σ D) D).toAddMonoidHom
  have hL : Maps D m (k+1) C L := by
    dsimp only [L, D]
    rw [eq]
    exact hm _ hD hi
  let u := txCLE 3
  have hB (B : ℝ) (hb : a (x 0) < B) :
      ContDiffAt ℝ k g x ∧ jnorm k g x ≤ 2^(k+1)*C*B := by
    obtain ⟨r, hr, hs'⟩ := Metric.mem_nhds_iff.mp <| inter_mem (hs.time.mem_nhds hx) <|
      hac.continuousAt (hs.time.mem_nhds hx) <| gt_mem_nhds hb
    let I := Metric.ball (x 0) r
    have hI : IsOpen I := Metric.isOpen_ball
    have tj : Test (m+(k+1)) (u.symm ⁻¹' (I ×ˢ D)) B f := by
      refine test_of_jets ((hI.prod hD.op).preimage u.symm.continuous)
        (((convex_ball ..).prod hD.cv).linear_preimage u.symm.toLinearEquiv.toLinearMap) ?_
      intro y hy
      have h := hs' hy.1
      have ⟨hc, hj⟩ := hf y ⟨h.1, hy.2⟩
      exact ⟨hc, hj.trans (le_of_lt h.2)⟩
    have tj' : Test (m+(k+1)) (I ×ˢ D) B (f ∘ u) :=
      test_pre tj u (fun p => (norm_tx p.1 p.2).le) (fun p hp => by
        rw [mem_preimage, u.symm_apply_apply]; exact hp)
    have tp := test_param hc.le hL ((ha _).trans hb.le) tj'
    have tg : Test (k+1) (u.symm ⁻¹' (I ×ˢ univ)) (2^(k+1)*C*B) g :=
      test_pre tp u.symm (fun y => max_le (norm_le_pi_norm y 0) (norm_sp_le y)) (fun _ h => h)
    exact jets_of_test ((hI.prod isOpen_univ).preimage u.symm.continuous) tg
      ⟨Metric.mem_ball_self hr,trivial⟩
  obtain ⟨b,hb⟩ := exists_gt (a (x 0))
  refine ⟨(hB b hb).1, ?_⟩
  have ht : Tendsto (fun z => z) (𝓝[>] (a (x 0))) (𝓝 (a (x 0))) := nhdsWithin_le_nhds
  exact ge_of_tendsto (ht.const_mul _) (eventually_mem_nhdsWithin.mono (fun z hz => (hB z hz).2))

public theorem provider [ParaAPI] [ParaPhysAPI] : LowerAPI := by
  obtain ⟨σ, hσ⟩ := stencil_choice
  refine ⟨op σ, ?_, ?_, ?_⟩
  · intro E _ _ _ D f
    exact spatial_eq _ _ _
  · intro E F _ _ _ _ _ _ D f g L
    exact natural _ _ _ _
  · intro E _ _ _ B S A f hs ha hf
    obtain ⟨st, hst⟩ := hσ S hs
    intro x hx k
    obtain ⟨n,C,hC,h⟩ := estimates (E := E) σ st k
    obtain ⟨c,hb,hp,hj⟩ := hf.uniform n
    have hb' : C * (c * |A (x 0)|) ≲[B] A (x 0) :=
      .mul_left (.const _) (hb.mul_left (.abs .rfl))
    apply JetAt.of_bound hb'
    filter_upwards [hs.valid, ha, hst, hp, hj, hx] with _ hv hac ht hc hf' hx'
    exact h S hv ht.1 ht.2 (fun t => c * |A t|)
      (fun _ => mul_nonneg hc.le (abs_nonneg _)) (continuousOn_const.mul hac.abs)
      f hf' x hx'

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Wedge.Lower.provider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.Lower
