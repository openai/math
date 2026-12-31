module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Cap.DZ.DZGlobal

/-!
# Killing rigidity at infinity

A distributional limit of would-be counterexamples to the rigidity property
is an actual solution of the Killing equation (with a lower-order
connection term), by elliptic regularity. We organize this uniformly in
dilation frames; temperedness implies uniform regularity in these frames.
And we pass to the limit strongly in local L² by compactness under
a weak momentum bound (`Driven.strong`).

Hence rigidity follows if the classical kernel in this class is trivial.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Cap.DZ

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Energy Energy.Size EAlg EAlg.Weak Ultra Cyl Matrix MeasureTheory Set Metric Filter
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Normed
open scoped FastInstances.Elementwise Topology ENNReal

sb_fix_matrix

local notation "T" => V 4
local notation "vol" s:max => volume.restrict s

variable {ι : Type}

/-! ## Weak limits -/

theorem cost_near {x : Hy ℝ} (a : ℝ) :
    Cost tiny (x-a) ↔ Near (𝓝 a) x := by
  rw [Near, Metric.tendsto_nhds]
  constructor
  · intro h ε he
    simpa [Real.dist_eq] using! h.strict.lt_mul he
  · intro h
    apply Little.strict _ (.of_forall one_ne_zero)
    intro ε he
    simpa [Real.dist_eq] using! (h ε he).mono fun _ hx => hx.le

theorem st_exists :
    ∃ L : (UIdx → ℝ) →ₗ[ℝ] ℝ, ∀ x : Hy ℝ, Cost big x → Near (𝓝 (L @x)) x := by
  let S : Submodule ℝ (UIdx → ℝ) :=
    { carrier := {x | Cost big (fun [i : UIdx] => x i)}
      zero_mem' := Cost.zero (a := big)
      add_mem' := fun {x y} hx hy => Cost.add (x := @x) (y := @y) (a := big) hx hy
      smul_mem' := fun c x hx => (Cost.const c).mul (y := @x) (b := big) hx }
  have h (x : S) : ∃ z, Tendsto x.val uf (𝓝 z) := by
    obtain ⟨c, _, hx⟩ := x.property
    obtain ⟨z, _, hz⟩ := (isCompact_closedBall (0 : ℝ) c).ultrafilter_le_nhds'
      (ultra.map x.val) (hx.mono fun e => by simpa [Metric.mem_closedBall] using e)
    exact ⟨z, hz⟩
  choose z hz using h
  let T₀ : S →ₗ[ℝ] ℝ :=
    { toFun := z
      map_add' := fun x y => tendsto_nhds_unique (hz (x+y)) ((hz x).add (hz y))
      map_smul' := fun c x => tendsto_nhds_unique (hz (c • x)) ((hz x).const_smul c) }
  obtain ⟨L, e⟩ := T₀.exists_extend
  refine ⟨L, fun x hx => ?_⟩
  rw [show L @x = T₀ ⟨_, hx⟩ from LinearMap.congr_fun e ⟨_, hx⟩]
  exact hz _

local notation "Func" => VField →ₗ[ℝ] ℝ

theorem order_st {m : ℕ} (F : Hy (ι → Func))
    (h : ∀ {σ : Type} (p : σ → ι) (u : σ → VField), Packet m X u →
      ∀ i : Hy σ, Cost big (F (p i) (u i)))
    (st : (UIdx → ℝ) →ₗ[ℝ] ℝ) (hs : ∀ x : Hy ℝ, Cost big x → Near (𝓝 (st @x)) x) :
    Order m X (fun i => st ∘ₗ LinearMap.pi fun j => @F j i) := by
  intro σ p u hu
  obtain ⟨C, hC⟩ := uniformize (fun n i => |F (p i) (u i)| ≤ (n : ℝ))
    (.of_forall (by intro i j a b hab h; exact h.trans (by exact_mod_cast hab))) (by
      intro i
      obtain ⟨C, _, e⟩ := h p u hu i
      obtain ⟨n, hn⟩ := exists_nat_gt C
      exact ⟨n, e.mono fun e => (by simpa using e : _ ≤ C).trans hn.le⟩)
  refine ⟨C, fun i => le_of_tendsto (hs _ (h p u hu i)).tendsto.abs (hC.mono fun h => h i)⟩

/-- A family of weak limits, bounded on packets. -/
theorem limits {m : ℕ} (F : Hy (ι → Func))
    (h : ∀ {σ : Type} (p : σ → ι) (u : σ → VField), Packet m X u →
      ∀ i : Hy σ, Cost big (F (p i) (u i))) :
    ∃ L, Order m X L ∧ ∀ i u, Test m X u → Cost tiny (F i u - L i u) := by
  obtain ⟨st, hs⟩ := st_exists
  let L (i : ι) : Func := st ∘ₗ LinearMap.pi fun j => @F j i
  refine ⟨L, ?_, fun i u hu => (cost_near _).mpr
    (hs _ (h (fun _ : Unit => i) _ hu.packet ()))⟩
  exact order_st F h st hs

theorem LL.packet {I σ : Type} [Fintype I] {a : Size} {n : ℕ}
    {y : Hy (T → I → ℝ)} (hy : LL a 2 y)
    {u : σ → T → I → ℝ} (hu : Packet n X u) (i : Hy σ) :
    Cost a (pairing y (u i)) := by
  obtain ⟨K, hK, hs, su⟩ := hu.supp
  have hfin : IsFiniteMeasure (vol K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  obtain ⟨C, _, hC⟩ := hu.bound
  have hl : LP big (vol K) 2 (u i) :=
    (LP.sup (Cost.const C) (.of_forall (by intro; exact
      (hu.test i).cd.continuous.aestronglyMeasurable))
      (.of_forall (by intro; exact .of_forall fun _ =>
        (norm_le_jnorm ..).trans (hC i _)))).lower le_top
  exact hl.pairing (hy _ hK hs) hK.measurableSet
    (.of_forall (by intro; exact ⟨(hu.test i).inside.1, su i⟩))

theorem cost_unique {x : Hy ℝ} {a b : ℝ} (ha : Cost tiny (x-a)) (hb : Cost tiny (x-b)) :
    a = b :=
  tendsto_nhds_unique ((cost_near a).mp ha).tendsto ((cost_near b).mp hb).tendsto

/-! ## Killing compactness -/

section

variable {g : Connection} {y : Hy VField}

theorem strong_vanish [Tube.API] (cg : Weak.Reg 0 X g) (hy : LL big 2 y)
    (cy : Ev (Weak.Reg 1 X y)) (hk : LL big 2 (kOp g y))
    (ht : ∀ t, Test 0 X t → Cost tiny (pairing y t)) :
    LL tiny 2 y := by
  intro K hK hs
  refine LP.of_local hK.measurableSet hK.closure fun x hx => ?_
  rw [hK.isClosed.closure_eq] at hx
  obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_X.mem_nhds (hs hx))
  let B := ball x r
  have hb : closure B ⊆ closedBall x r := closure_ball_subset_closedBall
  have hbx : B ⊆ X := subset_closure.trans (hb.trans h)
  have k := (isCompact_closedBall ..).of_isClosed_subset isClosed_closure hb
  have cy' := cy.mono (q := Weak.Reg 1 B y) fun h x hx => h x (hbx hx)
  have d : Driven B g y := {
    op := isOpen_ball
    compact := k
    reg := cy'
    con := (LL.reg ⊤ cg _ k (hb.trans h)).subset subset_closure
    lp := (hy _ k (hb.trans h)).subset subset_closure

    test := fun _ ht ht2 _ =>
      (ht2.pairing ((hk _ k (hb.trans h)).subset subset_closure)
        measurableSet_ball (ht.mono fun h => h.inside)).congr
        ((ht.and cy').mono fun hw => pair_d _ hw.1 hw.2)
  }
  refine ⟨B, isOpen_ball, mem_ball_self hr,
    (d.strong Subset.rfl (fun _ t => ht _ (t.mono hbx))
      isOpen_ball (convex_ball ..)).subset inter_subset_right⟩

end

theorem kill_limit [Tube.API] {g : ι → Connection} {y : Hy (ι → VField)}
    (cg : LocalBounded 15 X g)
    (hy : ∀ i : Hy ι, LL big 2 (y i))
    (cy : ∀ i : ι, Ev (Weak.Reg 1 X (y i)))
    (hk : ∀ i : ι, LL tiny 2 (killOp (g i) (y i))) :
    ∃ z : ι → VField, LocalBounded 2 X z ∧
      (∀ i, EqOn (killOp (g i) (z i)) 0 X) ∧ ∀ i, LL tiny 2 (y i - z i) := by
  have cr i : Weak.Reg 0 X (g i) := (cg.1 i).of_le (by decide)
  have hk' (i) : LL tiny 2 (kOp (g i) (y i)) :=
    (hk i).congr ((cy i).mono fun h x hx => kOp_eq ((h x hx).differentiableAt one_ne_zero))
  obtain ⟨L, hl, he⟩ := limits (m := 0) (fun i => pairing (y i))
    (fun p _ hu i => (hy (p i)).packet hu i)
  have hs (i) s (ht : Test (↑(⊤ : ℕ∞)) X s) : L i (dOp (g i) s) = pairing 0 s := by
    refine cost_unique (he i _ ((ht.finite 1).d (n := 0) (cr i))) ?_
    simp_rw [pairing_zero, sub_zero]
    exact ((hk' i).packet (ht.finite 1).packet ()).congr
      ((cy i).mono fun h => pair_d _ (ht.finite 1) h)
  obtain ⟨z, hz, he', eq⟩ := weak_kill isOpen_X (n := 2) (by decide) hl cg
    (Reg.constant (g := 0) fun _ _ => contDiffAt_const) hs

  refine ⟨z, hz, eq, fun i => strong_vanish (cr i)
    ((hy i).sub (LL.reg _ (hz.1 i))) ?_ ?_ ?_⟩
  · exact (cy i).mono fun h x hx => (h x hx).sub ((hz.1 i x hx).of_le (by decide))
  · simp_rw [map_sub]
    exact (hk' i).bound.sub (LL.reg _ (((hz.1 i).lower_nat (show 1 ≤ _ by decide)).k
      (n := 0) (cr i)))
  · intro t ht
    simp_rw [pairing_sub, ← he' i t ht]
    exact he i t ht

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem pull_zero (l) (f : T → E) : pull l 0 f = f := by simp [pull]

theorem pull_sub (l n) (f g : T → E) :
    pull l n (f - g) = pull l n f - pull l n g := by
  ext x
  simp [pull, scroll_apply, smul_sub]

theorem pull_reg {k} {f : T → E} (hf : Weak.Reg k X f) (l n) :
    Weak.Reg k X (pull l n f) := fun x hx =>
  contDiffAt_const.smul ((hf _ ((dy_eq_zero n).not.mpr hx)).comp x (by unfold dy; fun_prop))

theorem LL.pull_bound {f : Hy (T → E)} {a : Size} {r} (hf : LL a r f) (l n) :
    LL a r (pull l n f) := by
  intro K hK hs
  have k := hK.image (show Continuous (dy n) from by unfold dy; fun_prop)
  have h := lp_scroll k.measurableSet
    (hf _ k (image_subset_iff.mpr fun _ hx => (dy_eq_zero n).not.mpr (hs hx))) n
  exact (h.subset (subset_preimage_image _ _)).scale (.const _)

end

theorem kill_pull (n) (g : Connection) (y : VField) :
    killOp (pull 1 n g) (pull 1 n y) = pull 2 n (killOp g y) := by
  funext x
  rw [killOp]
  simp only [pd_pull]
  simp only [pull, Pi.smul_apply, scroll_apply, killOp, mulVec_smul, transpose_smul,
    smul_mulVec, Finset.smul_sum, smul_sub, pow_one, pow_add, pow_two, mul_smul]

/-- Classical rigidity in the tempered class suffices for
`Rigid`. Use the signed dilation pull `y ↦ a y(a·)`. -/
theorem rigid [Tube.API] (p : ℕ) (hp : 0 < p) (g : Connection)
    (cg : LocalBounded 15 X (fun i : ℤ => pull 1 (i*p) g))
    (h : ∀ z : VField, Weak.Reg 2 X z → EqOn (killOp g z) 0 X →
      (∃ C, ∀ x ∈ X, rad x * rad (z x) ≤ C) → EqOn z 0 X) :
    Rigid p g := by
  intro y cy hy hk
  obtain ⟨z, hz, eq, near⟩ := kill_limit (y := fun i => pull 1 (i*p) y) cg hy.2
    (fun i => cy.mono fun h => pull_reg h 1 _)
    (fun i => by simp_rw [kill_pull]; exact hk.pull_bound _ _)
  have near₀ : LL tiny 2 (y - z 0) := by simpa [pull_zero] using near 0
  have cz := hz.1 0
  have agree (i : ℤ) : EqOn (z i) (pull 1 (i*p) (z 0)) X := by
    refine eq_of_pairing isOpen_X (hz.1 i) (pull_reg cz _ _) (fun t ht => ?_)
    refine cost_unique (x := pairing (pull 1 (i*p) y) t) ?_ ?_
    · simp_rw [← pairing_sub]
      exact (near i).packet (ht.finite 0).packet ()
    · simp_rw [← pairing_sub, ← pull_sub]
      exact (near₀.pull_bound _ _).packet (ht.finite 0).packet ()

  obtain ⟨C, hC⟩ := hz.2 (window p) window_compact window_sub
  obtain ⟨R, hR⟩ := (window_compact (p := p)).exists_bound_of_continuousOn continuous_rad.continuousOn
  have b (x) (hx : x ∈ X) : rad x * rad (z 0 x) ≤ R * (√(4 : ℕ) * C) := by
    obtain ⟨i, hi⟩ := into hp hx
    let q := dy (i*p) x
    have hq : q ∈ window p := interior_subset hi
    have r : rad q ≤ R := (le_abs_self _).trans (hR q hq)
    have m : ‖z (-i) q‖ ≤ C := (norm_le_jnorm ..).trans (hC _ _ hq)
    have b := mul_le_mul r ((rad_le _).trans
      (mul_le_mul_of_nonneg_left m (Real.sqrt_nonneg _)))
      (rad_nonneg _) ((rad_nonneg _).trans r)
    rw [agree _ (window_sub hq), pull, Pi.smul_apply, scroll_apply] at b
    unfold q at b
    rw [rad_dy, neg_mul, dy_neg_dy, pow_one, rad_smul,
      abs_of_pos (by positivity), _root_.zpow_neg, mul_mul_mul_comm, mul_inv_cancel₀ (by positivity),
      one_mul] at b
    exact b
  have e := h (z 0) cz (by simpa [pull_zero] using eq 0) ⟨_, b⟩
  exact near₀.congr (.of_forall fun x hx => by rw [Pi.sub_apply, e hx, Pi.zero_apply, sub_zero])

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Cap.DZ
