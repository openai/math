module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Engine.ReducedSpace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated

/-!
# Elementary properties of stationary fields, operators, and bounds
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Engine

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open scoped Real Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise ContDiff Topology
sb_fix_matrix

open Filter Ax Chart Reduced

variable {k : Rank} {R : ℝ} {m n : ℕ∞ω} {x : V 4}

/-! ## Domains -/

open Set

lemma unique_superlevel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x v : E} {a : ℝ}
    (hf : DifferentiableAt ℝ f x) (hv : 0 < fderiv ℝ f x v) (hx : a ≤ f x) :
    UniqueDiffWithinAt ℝ {y | a < f y} x := by
  have go (w : E) (hw : 0 < fderiv ℝ f x w) :
      ∀ᶠ t : ℝ in 𝓝[>] 0, a < f (x + t • w) := by
    have d : HasDerivAt (fun t : ℝ => f (x + t • w)) (fderiv ℝ f x w) 0 := by
      have dw : HasDerivAt (fun t : ℝ => x + t • w) w 0 := by
        simpa using (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add x)
      exact HasFDerivAt.comp_hasDerivAt _ (by simpa using hf.hasFDerivAt) dw
    filter_upwards [self_mem_nhdsWithin, d.tendsto_slope_zero_right.eventually (lt_mem_nhds hw)]
      with t (ht : 0 < t) hh
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at hh
    exact hx.trans_lt (sub_pos.mp ((mul_pos_iff_of_pos_left (inv_pos.mpr ht)).mp hh))
  rw [uniqueDiffWithinAt_iff]
  constructor
  · have h : Submodule.span ℝ (tangentConeAt ℝ {y | a < f y} x) = ⊤ := by
      apply Submodule.eq_top_of_nonempty_interior'
      refine ⟨v, mem_interior_iff_mem_nhds.mpr ?_⟩
      filter_upwards [(fderiv ℝ f x).continuous.continuousAt.eventually (lt_mem_nhds hv)]
        with w hw
      exact Submodule.subset_span (mem_tangentConeAt_of_add_smul_mem
        (tendsto_id'.mpr (nhdsGT_le_nhdsNE _)) (go w hw))
    simp [h]
  · have t : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x)).add
        ((tendsto_id'.mpr (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0))).smul
          (tendsto_const_nhds (x := v)))
    exact mem_closure_of_tendsto t (go v hv)

lemma srad_smul (t : ℝ) (x : V 4) : srad (t • x) = |t| * srad x := by
  rw [srad, sp_smul, rad_smul]

lemma fderiv_srad_self (hx : 0 < srad x) : fderiv ℝ srad x x = srad x := by
  have d : HasDerivAt (fun t => srad (t • x)) (fderiv ℝ srad x x) (1:ℝ) := by
    have dx : HasDerivAt (fun t => t • x) x (1:ℝ) := by
      simpa using (hasDerivAt_id' (1:ℝ)).smul_const x
    exact HasFDerivAt.comp_hasDerivAt _
      (by simpa using ((contDiffAt_srad (k := 1) hx).differentiableAt one_ne_zero).hasFDerivAt) dx
  apply d.unique
  simpa using ((hasDerivAt_id' (1:ℝ)).mul_const (srad x)).congr_of_eventuallyEq
    (f₁ := fun t => srad (t • x)) ((lt_mem_nhds zero_lt_one).mono
      fun t ht => by simp only [srad_smul, abs_of_pos ht])

def annulus (a R : ℝ) : Set (V 4) :=
  {x | a < srad x ∧ (R = 0 ∨ srad x < R)}

lemma isOpen_annulus (a R : ℝ) : IsOpen (annulus a R) :=
  (isOpen_lt continuous_const continuous_srad).inter
    ((show IsOpen {_x : V 4 | R = 0 } by by_cases h : R = 0 <;> simp [h]).union
      (isOpen_lt continuous_srad continuous_const))

lemma unique_annulus {a : ℝ} (ha : 0 < a) (hab : R = 0 ∨ a < R) (hx : a ≤ srad x)
    (hx' : R = 0 ∨ srad x ≤ R) : UniqueDiffWithinAt ℝ (annulus a R) x := by
  have hr := ha.trans_le hx
  have d := (contDiffAt_srad (k := 1) hr).differentiableAt one_ne_zero
  have pos : 0 < fderiv ℝ srad x x := by rwa [fderiv_srad_self hr]
  by_cases i : R = 0 ∨ srad x < R
  · apply (unique_superlevel d pos hx).inter
    rcases i with h | h
    · exact Eventually.of_forall fun _ => Or.inl h
    exact (d.continuousAt.eventually (gt_mem_nhds h)).mono fun _ => Or.inr
  push Not at i
  have ax := (hab.resolve_left i.1).trans_le i.2
  have px : 0 < fderiv ℝ (-srad) x (-x) := by simpa [fderiv_neg] using pos
  exact ((unique_superlevel d.neg px (neg_le_neg (hx'.resolve_left i.1))).inter
    (d.continuousAt.eventually (lt_mem_nhds ax))).mono
      (fun y hy => ⟨hy.2, Or.inr (neg_lt_neg_iff.mp hy.1)⟩)

lemma annulus_screenDom : annulus 3 R ⊆ screenDom R :=
  fun _ h => ⟨h.1.le, h.2.imp_right le_of_lt⟩

lemma unique_screenDom (hr : GoodR R) (hx : x ∈ screenDom R) :
    UniqueDiffWithinAt ℝ (annulus 3 R) x :=
  unique_annulus (by norm_num) (hr.imp_right (lt_of_lt_of_le (by norm_num))) hx.1 hx.2

lemma uniqueDiffOn_screenDom (hr : GoodR R) : UniqueDiffOn ℝ (screenDom R) :=
  fun _ hx => (unique_screenDom hr hx).mono annulus_screenDom

lemma annulus_boltDom : annulus 2 R ⊆ boltDom R :=
  fun _ h => ⟨h.1, h.2.imp_right le_of_lt⟩

lemma unique_boltDom (hr : GoodR R) (hx : x ∈ boltDom R) :
    UniqueDiffWithinAt ℝ (annulus 2 R) x :=
  unique_annulus (by norm_num) (hr.imp_right (lt_of_lt_of_le (by norm_num))) hx.1.le hx.2

lemma uniqueDiffOn_boltDom (hr : GoodR R) : UniqueDiffOn ℝ (boltDom R) :=
  fun _ hx => (unique_boltDom hr hx).mono annulus_boltDom

lemma annulus_boltTrim : annulus 2.1 R ⊆ boltTrim R :=
  fun _ h => ⟨h.1.le, h.2.imp_right le_of_lt⟩

lemma unique_boltTrim (hr : GoodR R) (hx : x ∈ boltTrim R) :
    UniqueDiffWithinAt ℝ (annulus 2.1 R) x :=
  unique_annulus (by norm_num) (hr.imp_right (lt_of_lt_of_le (by norm_num))) hx.1 hx.2

lemma uniqueDiffOn_boltTrim (hr : GoodR R) : UniqueDiffOn ℝ (boltTrim R) :=
  fun _ hx => (unique_boltTrim hr hx).mono annulus_boltTrim

lemma boltTrim_sub : boltTrim R ⊆ boltDom R :=
  fun _ hx => ⟨lt_of_lt_of_le (by norm_num) hx.1, hx.2⟩

lemma wickTrim_sub : wickTrim ⊆ wickDom :=
  fun _ hx => lt_of_le_of_lt hx (show (0.15:ℝ) < 0.2 by norm_num)

lemma boltDom_sub : boltDom R ⊆ extDom := fun _ hx => hx.1
lemma screenDom_sub : screenDom R ⊆ extDom := fun _ hx => lt_of_lt_of_le (by norm_num) hx.1

lemma overlap_bolt (hr : GoodR R) : overlap ⊆ boltDom R :=
  fun _ hx => ⟨hx.1, hr.imp_right ((hx.2.le.trans (by norm_num)).trans)⟩

lemma boltDom_zero : boltDom 0 = extDom := by
  ext; simp [boltDom, extDom]

/-! ## Regularity -/

namespace SRegular

variable {u v : V 4 → k.R}

lemma cd (hu : SRegular k n R u) : ∀ x ∈ screenDom R, ContDiffAt ℝ n u x :=
  fun _ hx => (hu.near_cd _ hx).self_of_nhds

lemma of_le (hu : SRegular k n R u) (hm : m ≤ n) : SRegular k m R u :=
  { hu with
    near_cd := fun _ hx => (hu.near_cd _ hx).mono fun _ h => h.of_le hm
  }

lemma zero : SRegular k n R 0 where
  symm _ _ := Eventually.of_forall fun _ => k.symm_zero
  near_cd _ _ := Eventually.of_forall fun _ => contDiffAt_const
  time _ _ _ := rfl
  parity _ _ := k.pull_zero _

lemma add (hu : SRegular k n R u) (hv : SRegular k n R v) :
    SRegular k n R (u + v) where
  symm _ hx := ((hu.symm _ hx).and (hv.symm _ hx)).mono fun _ h => h.1.add h.2
  near_cd _ hx := ((hu.near_cd _ hx).and (hv.near_cd _ hx)).mono fun _ h => h.1.add h.2
  time _ hx t := congrArg₂ (· + ·) (hu.time _ hx t) (hv.time _ hx t)
  parity _ hx := (k.pull_add _ _ _).trans (congrArg₂ (· + ·) (hu.parity _ hx) (hv.parity _ hx))

lemma smul (hu : SRegular k n R u) (c : ℝ) : SRegular k n R (c • u) where
  symm _ hx := (hu.symm _ hx).mono fun _ h => h.smul c
  near_cd _ hx := (hu.near_cd _ hx).mono fun _ h => contDiffAt_const.smul h
  time _ hx t := congrArg (c • ·) (hu.time _ hx t)
  parity _ hx := (k.pull_smul _ _ _).trans (congrArg (c • ·) (hu.parity _ hx))

lemma neg (hu : SRegular k n R u) : SRegular k n R (-u) := by
  simpa using hu.smul (-1)

lemma sub (hu : SRegular k n R u) (hv : SRegular k n R v) :
    SRegular k n R (u - v) := by rw [sub_eq_add_neg]; exact hu.add hv.neg

end SRegular

namespace BRegular

variable {u v : Pair k}

lemma cd (hu : BRegular k n R u) : ∀ x ∈ boltDom R, ContDiffAt ℝ n u.1 x :=
  fun _ hx => (hu.near_cd _ hx).self_of_nhds

lemma of_le (hu : BRegular k n R u) (hm : m ≤ n) : BRegular k m R u :=
  { hu with
    near_cd := fun _ hx => (hu.near_cd _ hx).mono fun _ h => h.of_le hm
    wick_cd := fun _ hx => (hu.wick_cd _ hx).of_le hm
  }

lemma zero : BRegular k n R 0 where
  symm _ _ := Eventually.of_forall fun _ => k.symm_zero
  near_cd _ _ := Eventually.of_forall fun _ => contDiffAt_const
  both _ _ := k.both_zero _
  wick_symm _ _ := k.symm_zero
  wick_cd _ _ := contDiffAt_const
  linked := .zero

lemma add (hu : BRegular k n R u) (hv : BRegular k n R v) :
    BRegular k n R (u + v) where
  symm _ hx := ((hu.symm _ hx).and (hv.symm _ hx)).mono fun _ h => h.1.add h.2
  near_cd _ hx := ((hu.near_cd _ hx).and (hv.near_cd _ hx)).mono fun _ h => h.1.add h.2
  both _ hx := (hu.both _ hx).add (hv.both _ hx)
  wick_symm _ hx := (hu.wick_symm _ hx).add (hv.wick_symm _ hx)
  wick_cd _ hx := (hu.wick_cd _ hx).add (hv.wick_cd _ hx)
  linked := hu.linked.add hv.linked

lemma smul (hu : BRegular k n R u) (c : ℝ) : BRegular k n R (c • u) where
  symm _ hx := (hu.symm _ hx).mono fun _ h => h.smul c
  near_cd _ hx := (hu.near_cd _ hx).mono fun _ h => contDiffAt_const.smul h
  both _ hx := (hu.both _ hx).smul c
  wick_symm _ hx := (hu.wick_symm _ hx).smul_real c
  wick_cd _ hx := contDiffAt_const.smul (hu.wick_cd _ hx)
  linked := hu.linked.smul c

lemma neg (hu : BRegular k n R u) : BRegular k n R (-u) := by
  simpa using hu.smul (-1)

lemma sub (hu : BRegular k n R u) (hv : BRegular k n R v) :
    BRegular k n R (u - v) := by rw [sub_eq_add_neg]; exact hu.add hv.neg

end BRegular

lemma SOK.weak {u} (h : SOK k R u) : SWeak k R u := h.of_le (by decide)

lemma BOK.weak {u} (h : BOK k R u) : BWeak k R u := h.of_le (by decide)

lemma BRegular.zero_iff {u} :
    BRegular k n 0 u ↔ Valid u ∧ Regular n u := by
  constructor
  · intro h
    exact ⟨⟨by simpa only [boltDom_zero] using h.both,
      fun x hx => (h.symm x (boltDom_zero.symm ▸ hx)).self_of_nhds,
      h.wick_symm, h.linked⟩,
      ⟨by simpa only [boltDom_zero] using h.cd, h.wick_cd⟩⟩
  · rintro ⟨h,r⟩
    exact ⟨fun _ hx => (isOpen_extDom.eventually_mem (boltDom_sub hx)).mono h.symm,
      fun _ hx => (isOpen_extDom.eventually_mem (boltDom_sub hx)).mono r.cd,
      fun _ hx => h.both _ (boltDom_sub hx),
      h.wick_symm, r.wick_cd, h.linked⟩

/-! ## Two-jets -/

section
open SmoothBranching.Extensions
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u v : V 4 → E}

lemma jetTwo_const (e : E) (x : V 4) :
    jetTwo (fun _ => e) x = (e, 0, 0) :=
  Prod.ext rfl (Prod.ext (funext fun i => pds_const (l := [i]) (by simp) e)
    (funext fun i => funext fun j => pds_const (l := [i,j]) (by simp) e))

lemma jetTwo_zero : jetTwo (0 : V 4 → E) x = 0 := jetTwo_const 0 _

lemma jetTwo_add (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    jetTwo (u + v) x = jetTwo u x + jetTwo v x :=
  Prod.ext rfl (Prod.ext
    (funext fun i => pds_add (l := [i]) (hu.of_le (by simp)) (hv.of_le (by simp)))
    (funext fun i => funext fun j => pds_add (l := [i,j]) hu hv))

lemma jetTwo_smul (c : ℝ) :
    jetTwo (c • u) x = c • jetTwo u x :=
  Prod.ext rfl (Prod.ext (funext fun i => pds_const_smul (l := [i]) c)
    (funext fun i => funext fun j => pds_const_smul (l := [i,j]) c))

lemma jetTwo_neg : jetTwo (-u) x = -jetTwo u x := by
  simpa using jetTwo_smul (u := u) (x := x) (-1)

lemma jetTwo_sub (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    jetTwo (u - v) x = jetTwo u x - jetTwo v x := by
  rw [sub_eq_add_neg, jetTwo_add (v := -v) hu hv.neg, jetTwo_neg, sub_eq_add_neg]

lemma jetTwo_eqOn (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    {s} (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) (h : EqOn u v s) :
    jetTwo u x = jetTwo v x := by
  have e l (hl : (List.length l : ℕ∞ω) ≤ 2) : pds l u x = pds l v x := by
    rw [← pdsWithin_eq_pds hs hx (hu.of_le hl), ← pdsWithin_eq_pds hs hx (hv.of_le hl)]
    exact h.pdsWithin l hx
  exact Prod.ext (h hx) (Prod.ext (funext fun i => e [i] (by simp))
    (funext fun i => funext fun j => e [i,j] le_rfl))

lemma cd_jetTwo (hu : ContDiffAt ℝ n u x) (hle : m + 2 ≤ n) :
    ContDiffAt ℝ m (jetTwo u) x :=
  (hu.of_le ((le_self_add ..).trans hle)).prodMk
    ((contDiffAt_pi.mpr fun _ => hu.pd _ ((add_le_add le_rfl (by decide)).trans hle)).prodMk
      (contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => hu.pds [i,j] hle))

end

lemma jetTwo_zoom {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : V 4 → E) (x : V 4) (r : ℝ) (z : V 4) :
    jetTwo (fun y => u (x + r • y)) z = scale r (jetTwo u (x + r • z)) := by
  have e (i) (v : V 4 → E) :
      pd i (fun y => v (x + r • y)) = r • fun y => pd i v (x + r • y) := by
    funext y
    have h := fderiv_comp_smul (f := fun y => v (x + y)) (x := y) r
    rw [fderiv_comp_add_left] at h
    exact congrArg (fun L => L (Pi.single i 1)) h
  refine Prod.ext rfl (Prod.ext (funext fun i => congrFun (e i u) z)
    (funext fun i => funext fun j => ?_))
  change pd i (pd j (fun y => u (x + r • y))) z = r^2 • pd i (pd j u) (x + r • z)
  rw [e, pd_const_smul, e, sq, mul_smul]
  rfl

/-! ## Operator properties -/

section
variable {𝕜 : Type} [RCLike 𝕜]

lemma analytic_LC (k : Rank) {g : MS (Fin 4) 𝕜} (hd : g.1.det ≠ 0) :
    ContDiffAt ℝ ω (LC k) g := by
  have h : ContDiffAt ℝ ω (Function.uncurry (fun a => (LC k a : _ → _))) (g,0) := by
    cases k with
    | v => exact contDiffAt_vecForm contDiffAt_fst hd contDiffAt_snd
    | m => exact contDiffAt_waveForm contDiffAt_fst hd contDiffAt_snd
  simpa only [ContinuousLinearMap.fderiv] using
    h.fderiv (m := ω) (g := fun _ => 0) contDiffAt_const le_top

lemma LC_top (k : Rank) (g : MS (Fin 4) 𝕜) (H) :
    LC k g (0,0,H) = tr g.1⁻¹ H := by
  cases k with
  | v => exact vecForm_top g H
  | m => exact waveForm_top g H

lemma LC_flat (k : Rank) (g : Mx (Fin 4) 𝕜) (h) :
    LC k (g,0,0) h = tr g⁻¹ h.2.2 := by
  cases k with
  | v => exact vecForm_flat g h
  | m => exact waveForm_flat g h

lemma LC_scale (k : Rank) (g : MS (Fin 4) 𝕜) (h) (r : ℝ) :
    LC k (scale r g) (scale r h) = r^2 • LC k g h := by
  cases k with
  | v => exact vecForm_scale r g h
  | m => exact waveForm_scale r g h

variable {u v : V 4 → k.Ten 𝕜} (g : V 4 → Mx (Fin 4) 𝕜)

lemma L_eq (u : V 4 → k.Ten 𝕜) (x) :
    L k g u x = LC k (jetTwo g x) (jetTwo u x) := rfl

lemma L_zoom (u : V 4 → k.Ten 𝕜) (x) (r : ℝ) (z) :
    L k (fun y => g (x + r • y)) (fun y => u (x + r • y)) z =
      r^2 • L k g u (x + r • z) := by
  rw [L_eq, jetTwo_zoom, jetTwo_zoom, LC_scale, L_eq]

lemma L_zero (k : Rank) : L k g 0 = 0 := by
  funext x
  rw [L_eq, jetTwo_zero, map_zero]; rfl

lemma L_add (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    L k g (u + v) x = L k g u x + L k g v x := by
  rw [L_eq, jetTwo_add hu hv, map_add, L_eq, L_eq]

lemma L_sub (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    L k g (u - v) x = L k g u x - L k g v x := by
  rw [L_eq, jetTwo_sub hu hv, map_sub, L_eq, L_eq]

lemma L_smul (c : ℝ) (u : V 4 → k.Ten 𝕜) : L k g (c • u) = c • L k g u := by
  funext x
  rw [L_eq, jetTwo_smul, map_smul]; rfl

lemma L_neg : L k g (-u) = -L k g u := by simpa using L_smul g (-1) u

variable {g} {g' : V 4 → Mx (Fin 4) 𝕜}

lemma L_congr (h : g =ᶠ[𝓝 x] g') (hu : u =ᶠ[𝓝 x] v) :
    L k g u x = L k g' v x := by
  rw [L_eq, L_eq, jetTwo_congr h, jetTwo_congr hu]

lemma cd_L (hg : ContDiffAt ℝ n g x) (dg : (g x).det ≠ 0) (hu : ContDiffAt ℝ n u x)
    (hle : m + 2 ≤ n) :
    ContDiffAt ℝ m (L k g u) x :=
  (((analytic_LC k (g := jetTwo g x) dg).of_le le_top).comp x (cd_jetTwo hg hle)).clm_apply
    (cd_jetTwo hu hle)

end

lemma schwarzOp_smul (k : Rank) (c : ℝ) (u) :
    schwarzOp k (c • u) = c • schwarzOp k u := L_smul ..

lemma boltOp_smul (k : Rank) (c : ℝ) (u : Pair k) :
    boltOp k (c • u) = c • boltOp k u :=
  Prod.ext (L_smul _ _ u.1) (L_smul _ _ u.2)

namespace SEq
variable {u v f g : V 4 → k.R}

lemma zero : SEq k R 0 0 :=
  fun _ _ => congrFun (L_zero ..) _

lemma add (e : SEq k R u f) (d : SEq k R v g) (hu : SWeak k R u) (hv : SWeak k R v) :
    SEq k R (u + v) (f + g) := fun _ hx =>
  (L_add _ (hu.cd _ hx) (hv.cd _ hx)).trans (congrArg₂ (· + ·) (e hx) (d hx))

lemma smul (e : SEq k R u f) (c : ℝ) : SEq k R (c • u) (c • f) := by
  rw [SEq, schwarzOp_smul]
  exact fun _ hx => congrArg (c • ·) (e hx)

lemma neg (e : SEq k R u f) : SEq k R (-u) (-f) := by simpa using e.smul (-1)

lemma sub (e : SEq k R u f) (d : SEq k R v g) (hu : SWeak k R u) (hv : SWeak k R v) :
    SEq k R (u - v) (f - g) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact e.add d.neg hu hv.neg

end SEq

namespace BEq
variable {u v f g : Pair k}

lemma zero : BEq k R 0 0 :=
  ⟨fun _ _ => congrFun (L_zero ..) _, fun _ _ => congrFun (L_zero ..) _⟩

lemma add (e : BEq k R u f) (d : BEq k R v g) (hu : BWeak k R u) (hv : BWeak k R v) :
    BEq k R (u + v) (f + g) :=
  ⟨fun _ hx => (L_add _ (hu.cd _ hx) (hv.cd _ hx)).trans
    (congrArg₂ (· + ·) (e.1 hx) (d.1 hx)),
   fun _ hx => (L_add _ (hu.wick_cd _ hx) (hv.wick_cd _ hx)).trans
    (congrArg₂ (· + ·) (e.2 hx) (d.2 hx))⟩

lemma smul (e : BEq k R u f) (c : ℝ) : BEq k R (c • u) (c • f) := by
  rw [BEq, boltOp_smul]
  exact ⟨fun _ hx => congrArg (c • ·) (e.1 hx), fun _ hx => congrArg (c • ·) (e.2 hx)⟩

lemma neg (e : BEq k R u f) : BEq k R (-u) (-f) := by simpa using e.smul (-1)

lemma sub (e : BEq k R u f) (d : BEq k R v g) (hu : BWeak k R u) (hv : BWeak k R v) :
    BEq k R (u - v) (f - g) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact e.add d.neg hu hv.neg

end BEq

/-! ## Bound algebra -/

variable {E : Type*} [NormedAddCommGroup E]
variable {Z : Zone} {α β C D : ℝ}

namespace Zone

lemma ratio_range {x y} (h : dist y x ≤ Z.l x / 64) :
    dist y x / Z.l x ∈ Icc (0:ℝ) 1 := by
  have h' : 0 ≤ Z.l x := by linarith [@dist_nonneg _ _ y x]
  exact ⟨div_nonneg dist_nonneg h', div_le_one_of_le₀ (by linarith) h'⟩

namespace Bound

variable {P Q : V 4 → V 4 → E}

lemma nonneg (h : Z.Bound α C P) (hne : Z.set.Nonempty) : 0 ≤ C := by
  obtain ⟨_,hx⟩ := hne
  exact (norm_nonneg _).trans (h.bound _ hx)

lemma mono (h : Z.Bound α C P) (hCD : C ≤ D) : Z.Bound α D P where
  bound x hx := (h.bound x hx).trans hCD
  holder x hx y hy d :=
    (h.holder x hx y hy d).trans (mul_le_mul_of_nonneg_right hCD
      (Real.rpow_nonneg (ratio_range d).1 _))

lemma lower (h : Z.Bound α C P) (hb : 0 ≤ β) (hba : β ≤ α) : Z.Bound β C P where
  bound := h.bound
  holder x hx y hy d := by
    refine (h.holder x hx y hy d).trans (mul_le_mul_of_nonneg_left ?_ (h.nonneg ⟨x,hx⟩))
    exact Real.rpow_le_rpow_of_exponent_ge_of_imp (ratio_range d).1 (ratio_range d).2 hba
      (fun _ h => le_antisymm (hba.trans h.le) hb)

lemma zero : Z.Bound α 0 (0 : V 4 → V 4 → E) where
  bound := by simp
  holder := by simp

lemma add (h : Z.Bound α C P) (g : Z.Bound α D Q) :
    Z.Bound α (C+D) (P+Q) where
  bound _ hx := (norm_add_le _ _).trans (add_le_add (h.bound _ hx) (g.bound _ hx))
  holder x hx y hy d := by
    simp only [Pi.add_apply, add_sub_add_comm, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h.holder x hx y hy d) (g.holder x hx y hy d))

lemma congr (h : Z.Bound α C P) (e : ∀ x ∈ Z.set, ∀ y ∈ Z.set, P x y = Q x y) :
    Z.Bound α C Q where
  bound x hx := by rw [← e x hx x hx]; exact h.bound _ hx
  holder x hx y hy d := by rw [← e x hx x hx, ← e x hx y hy]; exact h.holder x hx y hy d

lemma smul [NormedSpace ℝ E] (h : Z.Bound α C P) (c : ℝ) :
    Z.Bound α (|c| * C) (c • P) where
  bound x hx := by
    simpa [norm_smul] using mul_le_mul_of_nonneg_left (h.bound x hx) (abs_nonneg c)
  holder x hx y hy d := by
    simp only [Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.holder x hx y hy d) (abs_nonneg c)

end Bound

variable [NormedSpace ℝ E] {u v : V 4 → E}

lemma scaled_add (s t : JetTwo E) :
    Z.scaled x (s+t) = Z.scaled x s + Z.scaled x t :=
  Prod.ext (smul_add ..) (Prod.ext (smul_add ..) (smul_add ..))

lemma scaled_smul (s : JetTwo E) (c : ℝ) :
    Z.scaled x (c • s) = c • Z.scaled x s :=
  Prod.ext (smul_comm ..) (Prod.ext (smul_comm ..) (smul_comm ..))

lemma scaled_zero : Z.scaled x (0 : JetTwo E) = 0 :=
  Prod.ext (smul_zero _) (Prod.ext (smul_zero _) (smul_zero _))

namespace BdX

lemma zero : Z.BdX α 0 (0 : V 4 → E) :=
  Bound.zero.congr fun _ _ _ _ => by rw [xQty, jetTwo_zero, scaled_zero]; rfl

lemma mono (h : Z.BdX α C u) (hle : C ≤ D) : Z.BdX α D u := Bound.mono h hle
lemma lower (h : Z.BdX α C u) (hb : 0 ≤ β) (hba : β ≤ α) : Z.BdX β C u :=
  Bound.lower h hb hba

lemma congr (h : Z.BdX α C u) (e : EqOn (jetTwo u) (jetTwo v) Z.set) : Z.BdX α C v :=
  Bound.congr h fun _ _ _ hy => congrArg _ (e hy)

lemma add (h : Z.BdX α C u) (g : Z.BdX α D v)
    (hu : ∀ x ∈ Z.set, ContDiffAt ℝ 2 u x) (hv : ∀ x ∈ Z.set, ContDiffAt ℝ 2 v x) :
    Z.BdX α (C+D) (u+v) :=
  (Bound.add h g).congr fun _ _ _ hy => by
    simp only [Pi.add_apply, xQty]
    rw [jetTwo_add (hu _ hy) (hv _ hy), scaled_add]

lemma smul (h : Z.BdX α C u) (c : ℝ) : Z.BdX α (|c| * C) (c • u) :=
  (Bound.smul h c).congr fun _ _ _ _ => by
    simp only [Pi.smul_apply, xQty, jetTwo_smul, scaled_smul]

lemma neg (h : Z.BdX α C u) : Z.BdX α C (-u) := by simpa using h.smul (-1)

lemma sub (h : Z.BdX α C u) (g : Z.BdX α D v)
    (hu : ∀ x ∈ Z.set, ContDiffAt ℝ 2 u x) (hv : ∀ x ∈ Z.set, ContDiffAt ℝ 2 v x) :
    Z.BdX α (C+D) (u-v) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg hu (fun _ hy => (hv _ hy).neg)

end BdX

namespace BdY

lemma zero : Z.BdY α 0 (0 : V 4 → E) :=
  Bound.zero.congr fun _ _ _ _ => (smul_zero _).symm

lemma mono (h : Z.BdY α C u) (hle : C ≤ D) : Z.BdY α D u := Bound.mono h hle
lemma lower (h : Z.BdY α C u) (hb : 0 ≤ β) (hba : β ≤ α) : Z.BdY β C u :=
  Bound.lower h hb hba

lemma congr (h : Z.BdY α C u) (e : EqOn u v Z.set) : Z.BdY α C v :=
  Bound.congr h fun _ _ _ hy => congrArg _ (e hy)

lemma add (h : Z.BdY α C u) (g : Z.BdY α D v) : Z.BdY α (C+D) (u+v) :=
  (Bound.add h g).congr fun _ _ _ _ => (smul_add ..).symm

lemma smul (h : Z.BdY α C u) (c : ℝ) : Z.BdY α (|c| * C) (c • u) :=
  (Bound.smul h c).congr fun _ _ _ _ => smul_comm ..

lemma neg (h : Z.BdY α C u) : Z.BdY α C (-u) := by simpa using h.smul (-1)

lemma sub (h : Z.BdY α C u) (g : Z.BdY α D v) : Z.BdY α (C+D) (u-v) := by
  rw [sub_eq_add_neg]; exact h.add g.neg

end BdY
end Zone

variable {h : ℝ} {u v : Pair k}

namespace BBdX

lemma zero : BBdX α h R 0 (0 : Pair k) := ⟨.zero, .zero⟩

lemma mono (b : BBdX α h R C u) (hle : C ≤ D) : BBdX α h R D u :=
  ⟨b.1.mono hle, b.2.mono hle⟩

lemma lower (b : BBdX α h R C u) (hb : 0 ≤ β) (hba : β ≤ α) : BBdX β h R C u :=
  ⟨b.1.lower hb hba, b.2.lower hb hba⟩

lemma smul (b : BBdX α h R C u) (c : ℝ) : BBdX α h R (|c| * C) (c • u) :=
  ⟨b.1.smul _, b.2.smul _⟩

lemma neg (b : BBdX α h R C u) : BBdX α h R C (-u) := ⟨b.1.neg, b.2.neg⟩

lemma add (b : BBdX α h R C u) (g : BBdX α h R D v)
    (hu : BWeak k R u) (hv : BWeak k R v) : BBdX α h R (C+D) (u+v) :=
  ⟨b.1.add g.1 (fun _ hx => hu.cd _ (boltTrim_sub hx)) (fun _ hx => hv.cd _ (boltTrim_sub hx)),
   b.2.add g.2 (fun _ hx => hu.wick_cd _ (wickTrim_sub hx))
     (fun _ hx => hv.wick_cd _ (wickTrim_sub hx))⟩

lemma sub (b : BBdX α h R C u) (g : BBdX α h R D v)
    (hu : BWeak k R u) (hv : BWeak k R v) : BBdX α h R (C+D) (u-v) := by
  rw [sub_eq_add_neg]; exact b.add g.neg hu hv.neg

end BBdX

namespace BBdY

lemma zero : BBdY α h R 0 (0 : Pair k) := ⟨.zero, .zero⟩

lemma mono (b : BBdY α h R C u) (hle : C ≤ D) : BBdY α h R D u :=
  ⟨b.1.mono hle, b.2.mono hle⟩

lemma lower (b : BBdY α h R C u) (hb : 0 ≤ β) (hba : β ≤ α) : BBdY β h R C u :=
  ⟨b.1.lower hb hba, b.2.lower hb hba⟩

lemma smul (b : BBdY α h R C u) (c : ℝ) : BBdY α h R (|c| * C) (c • u) :=
  ⟨b.1.smul _, b.2.smul _⟩

lemma neg (b : BBdY α h R C u) : BBdY α h R C (-u) := ⟨b.1.neg, b.2.neg⟩

lemma add (b : BBdY α h R C u) (g : BBdY α h R D v) : BBdY α h R (C+D) (u+v) :=
  ⟨b.1.add g.1, b.2.add g.2⟩

lemma sub (b : BBdY α h R C u) (g : BBdY α h R D v) : BBdY α h R (C+D) (u-v) :=
  ⟨b.1.sub g.1, b.2.sub g.2⟩

end BBdY

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Engine
