module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt

/-!
# Tilted jets

`TiltAt b A R f x`: at `x`, the field `f` has size `A` with derivative
cost `R i` in the direction `i`, through all standard orders.
Here each estimate has losses per budget `b`, as in
`Ultra.AllJetAt`. We require rates nonzero (any signs).

Includes equivalence to ordinary jets after diagonal dilation, chain
rule and vector space operations, and specializations at isotropic rates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Topology
open scoped FastInstances FastInstances.Normed

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {E F G : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]

structure TiltAt (b : Budget) (A : Hy ℝ) (R : Hy (ι → ℝ))
    (f : Hy ((ι → ℝ) → E)) (x : Hy (ι → ℝ)) : Prop where
  nz : Ev (∀ i, R i ≠ 0)
  cd (k : ℕ) : Ev (ContDiffAt ℝ k f x)
  bound (l : List ι) : ‖pds l f x‖ ≲[b] A * (l.map R).prod

omit [DecidableEq ι] in
private theorem std_list (k : ℕ) (l : Hy (List ι)) (hl : Ev (l.length ≤ k)) :
    ∃ L : List ι, Ev (l = L) := by
  have hf : Set.Finite {p : List ι | p.length ≤ k} := by
    apply (Set.finite_iUnion (fun i : Fin (k + 1) =>
      Set.finite_range (fun g : Fin i → ι => List.ofFn g))).subset
    intro p hp
    exact Set.mem_iUnion.mpr ⟨⟨p.length, Nat.lt_succ_of_le hp⟩, p.get, List.ofFn_get p⟩
  by_contra! he
  have hh : Ev (∀ L : List ι, L.length ≤ k → l ≠ L) :=
    hf.eventually_all.mpr fun L _ => ev_not.mpr (he L)
  obtain ⟨_, hh, hl⟩ := (hh.and hl).exists_point
  exact hh _ hl rfl

variable {b : Budget} {A B : Hy ℝ}
variable {f g : Hy ((ι → ℝ) → E)} {x R S : Hy (ι → ℝ)}

/-- Ordinary jets also follow from estimates for *standard* lists of partials. -/
theorem JetAt.of_std_pds {k : ℕ} (hcd : Ev (ContDiffAt ℝ k f x))
    (h : ∀ l : List ι, l.length ≤ k → ‖pds l f x‖ ≲[b] A) :
    JetAt b k A f x :=
  .of_pds hcd (fun l hl => by
    obtain ⟨L, e⟩ := std_list k l hl
    have hL : L.length ≤ k := ev_const.mp (by
      filter_upwards [e, hl] with i e hl
      rwa [← e])
    exact .trans (.of_abs_le (e.mono fun e => by rw [e])) (h L hL)) (.const _)

namespace TiltAt
open SmoothBranching.Extensions

theorem val (h : TiltAt b A R f x) : ‖f x‖ ≲[b] A := by
  simpa only [pds_nil, List.map_nil, List.prod_nil, mul_one] using h.bound []

theorem mono (h : TiltAt b A R f x) (hA : A ≲[b] B) : TiltAt b B R f x :=
  ⟨h.nz, h.cd, fun l => (h.bound l).trans (hA.mul (.refl _))⟩

theorem mono_rate (h : TiltAt b A R f x) (hR : ∀ i, R i ≲[b] S i) :
    TiltAt b A S f x := by
  refine ⟨eventually_all.mpr (fun i => (hR i).nz (h.nz.mono fun e => e i)), h.cd, fun l =>
    (h.bound l).trans (.mul (.refl _) ?_)⟩
  induction l with
  | nil => exact .refl _
  | cons i l ih => exact (hR i).mul ih

theorem mono_budget {c : Budget} (h : TiltAt b A R f x) (hb : b ≤ c) :
    TiltAt c A R f x :=
  ⟨h.nz, h.cd, fun l => (h.bound l).mono hb⟩

theorem congr (h : TiltAt b A R f x) (he : Ev (g =ᶠ[𝓝 x] f)) : TiltAt b A R g x := by
  refine ⟨h.nz, fun k => ?_, fun l =>
    .trans (.of_abs_le (he.mono fun e => by rw [(e.pds l).eq_of_nhds])) (h.bound l)⟩
  filter_upwards [h.cd k, he] with i h he using h.congr_of_eventuallyEq he

theorem congr_point {y : Hy (ι → ℝ)} (h : TiltAt b A R f x) (he : Ev (x = y)) :
    TiltAt b A R f y := by
  refine ⟨h.nz, fun k => ?_, fun l =>
    .trans (.of_abs_le (he.mono fun e => by rw [e])) (h.bound l)⟩
  filter_upwards [h.cd k, he] with i h he
  rwa [← he]

protected theorem pd (i : ι) (h : TiltAt b A R f x) :
    TiltAt b (A * R i) R (pd i f) x := by
  refine ⟨h.nz, fun k => ?_, fun l => ?_⟩
  · filter_upwards [h.cd (k + 1)] with _ he using he.pd i (Nat.cast_succ _).ge
  · simpa only [pds_append, pds_cons, pds_nil, List.map_append, List.map_cons, List.map_nil,
      List.prod_append, List.prod_cons, List.prod_nil, mul_one, ← mul_assoc,
      mul_right_comm] using h.bound (l ++ [i])

protected theorem pds (l : List ι) (h : TiltAt b A R f x) :
    TiltAt b (A * (l.map R).prod) R (pds l f) x := by
  induction l with
  | nil => simpa only [pds_nil, List.map_nil, List.prod_nil, mul_one]
  | cons i l ih =>
    simpa only [pds_cons, List.map_cons, List.prod_cons, ← mul_assoc, mul_right_comm] using
      ih.pd i

theorem unit_iff : TiltAt b A 1 f x ↔ AllJetAt b A f x := by
  have he (l : List ι) : (l.map (1 : ι → ℝ)).prod = 1 := by
    induction l <;> simp only [List.map_nil, List.map_cons, List.prod_nil,
      List.prod_cons, Pi.one_apply, one_mul, *]
  constructor
  · intro h k
    exact .of_std_pds (h.cd k) fun l _ => by simpa only [he, mul_one] using h.bound l
  · intro h
    exact ⟨.of_forall (fun _ => one_ne_zero), fun k => (h k).cd,
      fun l => by simpa only [he, mul_one] using (h.pds l).val⟩

theorem of_all (h : AllJetAt b A f x) (hR : ∀ i, 1 ≲[b] R i) : TiltAt b A R f x :=
  (unit_iff.mpr h).mono_rate hR

theorem to_all (h : TiltAt b A R f x) (hR : ∀ i, R i ≲[b] 1) : AllJetAt b A f x :=
  unit_iff.mp (h.mono_rate hR)

/-! ## Diagonal dilations -/

omit [DecidableEq ι] in
private theorem smooth_affine (a d : ι → ℝ) {k : WithTop ℕ∞} {x : ι → ℝ} :
    ContDiffAt ℝ k (fun y => a + d * y) x :=
  contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)

private theorem pd_affine (i : ι) {a d x : ι → ℝ} {f : (ι → ℝ) → E}
    (hf : DifferentiableAt ℝ f (a + d * x)) :
    pd i (f ∘ (fun y => a + d * y)) x = d i • pd i f (a + d * x) := by
  let L := ContinuousLinearMap.mul ℝ (ι → ℝ) d
  have hd : HasFDerivAt (fun y => a + d * y) L x :=
    L.hasFDerivAt.const_add _
  have he : pd i (fun y => a + d * y) x = d i • Pi.single i 1 := by
    rw [pd, hd.fderiv]
    change d * Pi.single i 1 = _
    funext j
    by_cases hj : j = i <;>
      simp only [hj, Pi.mul_apply, Pi.single_apply, ite_true, ite_false,
        Pi.smul_apply, smul_eq_mul, mul_zero]
  rw [pd_comp (f := fun y => a + d * y) hf hd.differentiableAt, he, map_smul]
  rfl

theorem pds_affine {l : List ι} {a d x : ι → ℝ} {f : (ι → ℝ) → E}
    (hf : ContDiffAt ℝ l.length f (a + d * x)) :
    pds l (f ∘ (fun y => a + d * y)) x = (l.map d).prod • pds l f (a + d * x) := by
  induction l using List.reverseRecOn generalizing f with
  | nil => simp only [pds_nil, List.map_nil, List.prod_nil, one_smul, Function.comp_apply]
  | append_singleton l i ih =>
    simp only [List.length_append, List.length_singleton] at hf
    have he : pd i (f ∘ (fun y => a + d * y)) =ᶠ[𝓝 x]
        d i • (pd i f ∘ (fun y => a + d * y)) := by
      filter_upwards [
        (smooth_affine (k := 0) a d).continuousAt.tendsto.eventually (hf.eventually (by simp))]
        with y hy
      exact pd_affine i (hy.differentiableAt (by simp))
    simp only [pds_append, pds_cons, pds_nil, List.map_append, List.map_cons,
      List.map_nil, List.prod_append, List.prod_cons, List.prod_nil, mul_one]
    rw [(he.pds l).eq_of_nhds, pds_const_smul, ih (hf.pd i (Nat.cast_succ _).ge),
      ← mul_smul, mul_comm]

theorem affine {a d : Hy (ι → ℝ)} (hf : TiltAt b A R f (a + d * x))
    (hd : Ev (∀ i, d i ≠ 0)) :
    TiltAt b A (d * R) (fun y => f (a + d * y)) x := by
  refine ⟨?_, fun k => ?_, fun l => ?_⟩
  · filter_upwards [hd, hf.nz] with _ h e using fun i => mul_ne_zero (h i) (e i)
  · exact (hf.cd k).mono fun h => h.comp (f := fun y => a + d * y) x (smooth_affine _ _)
  · refine .trans (.of_abs_le ?_) (.trans
      (.mul (.refl ‖(l.map d).prod‖) (hf.bound l)) (.of_abs_le ?_))
    · filter_upwards [hf.cd l.length] with _ h
      change |‖pds l (f ∘ (fun y => a + d * y)) x‖| ≤ _
      rw [pds_affine h, norm_smul]
    · refine .of_forall ?_
      intro _
      have split : (l.map (d * R)).prod = (l.map d).prod * (l.map R).prod := by
        induction l with
        | nil => exact one_mul (1 : ℝ) |>.symm
        | cons i l ih =>
          simp only [List.map_cons, List.prod_cons, Pi.mul_apply, ih]
          exact mul_mul_mul_comm ..
      simp only [split, Real.norm_eq_abs, abs_mul, abs_abs]
      exact (mul_left_comm ..).le

theorem translate (a : Hy (ι → ℝ)) (hf : TiltAt b A R f (a + x)) :
    TiltAt b A R (fun y => f (a + y)) x := by
  simpa only [one_mul] using affine (a := a) (x := x) (d := 1)
    (hf.congr_point (.of_forall (by intro; rw [one_mul])))
    (.of_forall (fun _ => one_ne_zero))

theorem zoom (hf : TiltAt b A R f x) :
    AllJetAt b A (fun y => f (x + R⁻¹ * y)) 0 := by
  apply unit_iff.mp
  exact (affine (a := x) (x := 0) (d := R⁻¹)
      (hf.congr_point (.of_forall (by intro; rw [mul_zero, add_zero])))
      (hf.nz.mono fun h i => inv_ne_zero (h i))).mono_rate fun i =>
    .of_abs_le (hf.nz.mono fun h => by
      rw [Pi.mul_apply, Pi.inv_apply, inv_mul_cancel₀ (h i), Pi.one_apply])

theorem of_zoom (hR : Ev (∀ i, R i ≠ 0))
    (hz : AllJetAt b A (fun y => f (x + R⁻¹ * y)) 0) :
    TiltAt b A R f x := by
  have H := affine (a := - (R * x)) (x := x) (d := R)
    ((unit_iff.mpr hz).congr_point (.of_forall (neg_add_cancel _).symm)) hR
  simp only [mul_one] at H
  refine H.congr (hR.mono fun h => Eventually.of_forall fun y => ?_)
  beta_reduce
  rw [← mul_neg, ← mul_add, ← mul_assoc,
    show R⁻¹ * R = 1 from funext fun i => inv_mul_cancel₀ (h i), one_mul, add_neg_cancel_left]

/-! ## Operations -/

theorem const {c : Hy E} (hR : Ev (∀ i, R i ≠ 0)) (hc : ‖c‖ ≲[b] A) :
    TiltAt b A R (fun _ => c) x :=
  of_zoom hR (.const hc)

theorem zero (hR : Ev (∀ i, R i ≠ 0)) : TiltAt b A R (fun _ => (0 : E)) x :=
  of_zoom hR .zero

theorem add (hf : TiltAt b A R f x) (hg : TiltAt b A R g x) :
    TiltAt b A R (fun y => f y + g y) x :=
  of_zoom hf.nz (hf.zoom.add hg.zoom)

theorem neg (hf : TiltAt b A R f x) : TiltAt b A R (fun y => -f y) x :=
  of_zoom hf.nz hf.zoom.neg

theorem sub (hf : TiltAt b A R f x) (hg : TiltAt b A R g x) :
    TiltAt b A R (fun y => f y - g y) x :=
  of_zoom hf.nz (hf.zoom.sub hg.zoom)

theorem sum {α : Type*} {s : Finset α} {f : Hy (α → (ι → ℝ) → E)}
    (hR : Ev (∀ i, R i ≠ 0)) (h : ∀ i ∈ s, TiltAt b A R (f i) x) :
    TiltAt b A R (fun y => ∑ i ∈ s, f i y) x :=
  of_zoom hR (AllJetAt.sum (f := fun i y => f i (x + R⁻¹ * y)) fun i hi => (h i hi).zoom)

theorem prodMk {g : Hy ((ι → ℝ) → F)}
    (hf : TiltAt b A R f x) (hg : TiltAt b A R g x) :
    TiltAt b A R (fun y => (f y, g y)) x :=
  of_zoom hf.nz (hf.zoom.prodMk hg.zoom)

theorem fst {f : Hy ((ι → ℝ) → E × F)} (hf : TiltAt b A R f x) :
    TiltAt b A R (fun y => (f y).1) x :=
  of_zoom hf.nz hf.zoom.fst

theorem snd {f : Hy ((ι → ℝ) → E × F)} (hf : TiltAt b A R f x) :
    TiltAt b A R (fun y => (f y).2) x :=
  of_zoom hf.nz hf.zoom.snd

theorem map (L : E →L[ℝ] F) (hf : TiltAt b A R f x) :
    TiltAt b A R (fun y => L (f y)) x :=
  of_zoom hf.nz (hf.zoom.map L)

theorem clm_comp {L : Hy (E →L[ℝ] F)} (hf : TiltAt b A R f x) (hL : ‖L‖ ≲[b] B) :
    TiltAt b (B * A) R (fun y => L (f y)) x :=
  of_zoom hf.nz (hf.zoom.clm_comp hL)

theorem clm_apply {L : Hy ((ι → ℝ) → E →L[ℝ] F)}
    (hL : TiltAt b A R L x) (hf : TiltAt b B R f x) :
    TiltAt b (A * B) R (fun y => L y (f y)) x :=
  of_zoom hf.nz (hL.zoom.clm_apply hf.zoom)

theorem bilinear (L : E →L[ℝ] F →L[ℝ] G) {g : Hy ((ι → ℝ) → F)}
    (hf : TiltAt b A R f x) (hg : TiltAt b B R g x) :
    TiltAt b (A * B) R (fun y => L (f y) (g y)) x :=
  (hf.map L).clm_apply hg

theorem smul {f : Hy ((ι → ℝ) → ℝ)}
    (hf : TiltAt b A R f x) (hg : TiltAt b B R g x) :
    TiltAt b (A * B) R (fun y => f y • g y) x :=
  of_zoom hf.nz (hf.zoom.smul hg.zoom)

theorem const_smul {c : Hy ℝ} (hf : TiltAt b A R f x) (hc : c ≲[b] B) :
    TiltAt b (B * A) R (fun y => c • f y) x :=
  of_zoom hf.nz (hf.zoom.const_smul hc)

theorem mul {𝕜 : Type*} [NormedRing 𝕜] [NormedAlgebra ℝ 𝕜] {f g : Hy ((ι → ℝ) → 𝕜)}
    (hf : TiltAt b A R f x) (hg : TiltAt b B R g x) :
    TiltAt b (A * B) R (fun y => f y * g y) x :=
  of_zoom hf.nz (hf.zoom.mul hg.zoom)

section
variable {α : Type*} [Fintype α] {W : α → Type*}
  [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]
  {f : Hy ((ι → ℝ) → ∀ i, W i)}

theorem apply (hf : TiltAt b A R f x) (i : α) :
    TiltAt b A R (fun y => f y i) x :=
  of_zoom hf.nz (hf.zoom.apply i)

theorem pi (hR : Ev (∀ i, R i ≠ 0)) (hf : ∀ i, TiltAt b A R (fun y => f y i) x) :
    TiltAt b A R f x :=
  of_zoom hR (.pi fun i => (hf i).zoom)

end

theorem centered (hf : TiltAt b A R f x) :
    TiltAt b A R (fun y => f y - f x) x :=
  hf.sub (.const hf.nz hf.val)

theorem of_centered (hf : TiltAt b A R (fun y => f y - f x) x)
    (hx : ‖f x‖ ≲[b] A) :
    TiltAt b A R f x := by
  simpa only [sub_add_cancel] using hf.add (const hf.nz hx)

/-- Postcompose with an ordinary controlled jet. -/
theorem post_centered {g : Hy (E → F)}
    (hf : TiltAt b 1 R (fun y => f y - f x) x)
    (hg : AllJetAt b A g (f x)) :
    TiltAt b A R (fun y => g (f y)) x := by
  refine of_zoom hf.nz (AllJetAt.comp_centered
    (f := fun y => f (x + R⁻¹ * y)) (g := g) ?_ ?_)
  · simpa only [mul_zero, add_zero]
  · simpa only [mul_zero, add_zero] using hf.zoom

theorem post {g : Hy (E → F)} (hf : TiltAt b 1 R f x) (hg : AllJetAt b A g (f x)) :
    TiltAt b A R (fun y => g (f y)) x :=
  hf.centered.post_centered hg

open scoped _root_.ContDiff in
theorem post_smooth {g : E → F} {z : E} (hf : TiltAt b 1 R f x)
    (hg : ContDiffAt ℝ ∞ g z) (hx : Near (𝓝 z) (f x)) :
    TiltAt b 1 R (fun y => g (f y)) x :=
  hf.post (.of_near hg hx)

section
variable {S : Hy (κ → ℝ)} {f : Hy ((ι → ℝ) → κ → ℝ)} {g : Hy ((κ → ℝ) → E)}

/-- Compose two tilted jets. The point displacement of the inner function is unrestricted;
its centered jets should be bounded after normalizing by the rates on the target space. -/
theorem comp (hg : TiltAt b A S g (f x))
    (hf : TiltAt b 1 R (fun y => S * (f y - f x)) x) :
    TiltAt b A R (fun y => g (f y)) x := by
  apply congr (hf.post (hg.zoom.congr_point (.of_forall (by intro; rw [sub_self, mul_zero]))))
  refine hg.nz.mono fun h => Eventually.of_forall fun y => ?_
  beta_reduce
  rw [← mul_assoc, show S⁻¹ * S = 1 from funext fun i => inv_mul_cancel₀ (h i),
    one_mul, add_sub_cancel]

/-- As `comp`, giving the bound per component. -/
theorem comp_coord (hg : TiltAt b A S g (f x)) (hR : Ev (∀ i, R i ≠ 0))
    (hf : ∀ i, TiltAt b (S i)⁻¹ R (fun y => f y i - f x i) x) :
    TiltAt b A R (fun y => g (f y)) x := by
  apply hg.comp
  refine pi hR fun i => ?_
  have h := (hf i).const_smul (.refl (S i))
  exact h.mono (.of_abs_le (hg.nz.mono fun e => by rw [mul_inv_cancel₀ (e i)]))

end

theorem of_pd (hR : Ev (∀ i, R i ≠ 0))
    (hcd : ∀ k : ℕ, Ev (ContDiffAt ℝ k f x))
    (hv : ‖f x‖ ≲[b] A) (h : ∀ i, TiltAt b (A * R i) R (pd i f) x) :
    TiltAt b A R f x := by
  refine ⟨hR, hcd, fun l => ?_⟩
  induction l using List.reverseRecOn with
  | nil => simpa only [pds_nil, List.map_nil, List.prod_nil, mul_one]
  | append_singleton l i _ =>
    simpa only [pds_append, pds_cons, pds_nil, List.map_append, List.map_cons, List.map_nil,
      List.prod_append, List.prod_cons, List.prod_nil, mul_one, ← mul_assoc,
      mul_right_comm] using (h i).bound l

theorem centered_of_pd (hR : Ev (∀ i, R i ≠ 0))
    (hcd : ∀ k : ℕ, Ev (ContDiffAt ℝ k f x))
    (h : ∀ i, TiltAt b (A * R i) R (pd i f) x) :
    TiltAt b A R (fun y => f y - f x) x := by
  apply of_pd hR (fun k => (hcd k).mono fun hf => hf.sub contDiffAt_const)
  · simp only [sub_self, norm_zero]
    exact .zero
  · intro i
    exact (h i).congr (.of_forall (Eventually.of_forall fun _ => pd_sub_const _))

theorem coord (hR : Ev (∀ i, R i ≠ 0)) (i : ι) :
    TiltAt b (R i)⁻¹ R (fun y => y i - x i) x := by
  apply of_zoom hR
  simp only [Pi.add_apply, Pi.mul_apply, Pi.inv_apply, add_sub_cancel_left]
  have hi : AllJetAt b 1 (fun y : ι → ℝ => y i) 0 :=
    (AllJetAt.id (x := (fun _ : ι => (0 : ℝ))) (.const _)).apply i
  simpa only [mul_one, smul_eq_mul] using hi.const_smul (.refl (R i)⁻¹)

/-! ## Isotropic rates -/

section
variable {q : Hy ℝ}

omit [Fintype ι] [DecidableEq ι] in
theorem prod_map_const (l : List ι) (r : ℝ) : (l.map fun _ => r).prod = r ^ l.length := by
  induction l <;> simp only [List.map_nil, List.map_cons, List.prod_nil, List.prod_cons,
    List.length_nil, List.length_cons, pow_zero, pow_succ', *]

/-- Isotropic bound with rates all dominated by `q`. -/
theorem jet (h : TiltAt b A R f x) (hR : ∀ i, R i ≲[b] q)
    (hq : 1 ≲[b] q) (k : ℕ) : JetAt b k (A * q ^ k) f x := by
  have hh := h.mono_rate (S := fun _ => q) hR
  apply JetAt.of_std_pds (h.cd k)
  intro l hl
  refine (hh.bound l).trans (.mul (.refl _) ?_)
  simp only [prod_map_const]
  induction k, hl using Nat.le_induction with
  | base => exact .refl _
  | succ k _ ih =>
    simpa only [mul_one, pow_succ] using ih.mul hq

theorem of_jet (hR : Ev (q ≠ 0))
    (h : ∀ k : ℕ, JetAt b k (A * q ^ k) f x) :
    TiltAt b A (fun _ => q) f x := by
  refine ⟨hR.mono (fun e _ => e), fun k => (h k).cd, fun l => ?_⟩
  simpa only [prod_map_const, zero_add] using
    (JetAt.pds (k := 0) l (h (0 + l.length))).val

theorem iso_zoom_iff (hq : Ev (q ≠ 0)) :
    TiltAt b A (fun _ => q) f x ↔
      AllJetAt b A (fun y => f (x + q⁻¹ • y)) 0 :=
  ⟨fun h => h.zoom, of_zoom (hq.mono fun h _ => h)⟩

end
end TiltAt

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra
