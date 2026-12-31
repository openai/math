module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.SolverTow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.WBaseDetuneSync
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.SolverAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Time
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.SolverPress
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.FG.WaveWBaseActionFix

/-!
# Jet correction and Taylor estimates (qecho)

## Forging clean metrics

The jet correction `snap` (and its derivative) on palettes. The tricky
wall datum in the quadratic correction can also be read off from
the quadratic Ricci defect, avoiding differentiating palettes in
patched boundary coordinates. Secant estimates recover the actual
price in the correction. Derivatives follow by coefficient extraction.

* `tangent_snap`: differentiating along a line
* `Family.Metric.snap`, `dsnap`: preserving families, with cost
* `Plan.Cool`: setting with relaxed speed threshold for geometry

## Taylor estimates for corrected geometry

Here all losses are bounded multiples of the palette parameter k.
Prices of bulk quantities are tested on the closed disk. The strategy
is disc interpolation, applied also to the variations themselves. Thus
we don't need to estimate second variations directly.

Our output of interest is the pair (residual,momentum), after
correcting. It's convenient to pack this with the corrected metric
and bare momentum (uncorrected). See `report`. In particular:

* `Plan.Cool.taylor`: simultaneous Taylor estimates.
* `Family.Metric.res`: residual with price bounds.
* `Plan.Metric.replace_empty`: derivative in a coframe direction
  compared to the empty-space one.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open Filter ZoomCalc Cal Collar Ext Wave Wave.Lab
open scoped Matrix

variable [Request] [Design] [Block] [Loom]

/-! ## Wall correction via the Ricci defect -/

section

variable {σ : Speed} {g : LabTen} {r : K}

def squareFix (C b : KMat 3 3) : KMat 3 3 :=
  (-C) + (EE.pair b⁻¹ C / 4) • b

theorem stamped_back (ν : Phase) (g : LabTen) (θ t) (w : KS2) (n) :
    FG.coef n (Lab.stamp ν g (θ - t • ν)) t w.1 = Lab.coef n g θ (t,w) := by
  rw [stamp_wallCoef, sub_add_cancel]

theorem unstamped (ν) (g : LabTen) (θ t) (w : KS2) (n) :
    FG.coef n (g (θ - t • ν)) t w.1 =
      Lab.coef n (Lab.unstamp ν g) θ (t,w) := rfl

theorem stamped_N_back (ν) (g : LabTen) (θ t) (w : KS2) (n) :
    FG.coef n (WAction.N z (Lab.stamp ν g (θ - t • ν))) t w.1 =
      Lab.coef n (N ν g) θ (t,w) :=
  unstamped ν (fun φ => WAction.N kZ (Lab.stamp ν g φ)) θ t w n

variable [ZoomTheory] [Collar.Theory] [FG.FixTheory]

theorem square_fix (h : FitG σ r g) (hv : Price 0 σ.ν) (θ t) (w : KS2) :
    FG.fix2 (Lab.stamp σ.ν g θ) t w.1 =
      squareFix (FG.coef 2 (WAction.N z (Lab.stamp σ.ν g θ)) t w.1)
        (FG.coef 0 (Lab.stamp σ.ν g θ) t w.1) := by
  rw [FG.coef_zero]
  refine FG.FixTheory.fix2_N w.2 (side_stamp h hv θ t w)
    (.of_forall fun t v he => radial3_stamp h hv θ t ⟨v,he⟩)
    (.of_forall fun t v he => ?_)
  exact (stamp_wallCoef 1 σ.ν g θ t ⟨v,he⟩).trans (by rw [h.coef1]; rfl)

theorem fix2_eq (h : FitG σ r g) (hv : Price 0 σ.ν) (θ x) :
    fix2 σ.ν g θ x = squareFix (Lab.coef 2 (N σ.ν g) θ x) (Lab.coef 0 g θ x) := by
  rw [fix2, square_fix h hv, stamped_back, stamped_N_back]

/-! Bounce covariance on the side germ -/

variable [WAction.Theory]

section
omit [Loom] [FG.FixTheory]

omit [Collar.Theory] [WAction.Theory] in
theorem Bounce.tendsto_side (b : Bounce K) (x) :
    Tendsto b.pos (FG.side x) (FG.side (b.pos x)) :=
  tendsto_inf.mpr ⟨(tendsto_hood (b.nice_pos x)).mono_left FG.side_le,
    tendsto_principal.mpr (FG.side_pos.mono fun _ hx => hx.trans_eq (b.z_pos _).symm)⟩

theorem Bounce.N_side (b : Bounce K) {x} {f g : FG.Disk K K}
    (hf : niceM f x) (hg : FG.MetricSide g (b.pos x))
    (e : f =ᶠ[FG.side x] b.ten g) :
    WAction.N z f =ᶠ[FG.side x] b.ten (WAction.N z g) := by
  filter_upwards [hf.eventually.filter_mono FG.side_le,
    (b.tendsto_side x).eventually hg.interior, FG.side_pos, FG.side_hood e] with y i j k l
  calc
    _ = WAction.N z (b.ten g) y :=
      congrArg (WAction.Raw.T .ric) (WAction.data_congr' (μ := 0) (μ' := 0) z i l rfl)
    _ = _ := by
      simpa only [Bounce.pull,Bounce.pullT] using
        (b.covariant (μ := 0) j k.ne' rfl).T_pull .ric

end

theorem sym_fix (b : Bounce K) (h : FitG σ r g) (hv : Price 0 σ.ν)
    (θ φ : Phase) (t t') (w w' : KS2) (ht : t + b.time = t') (hw : b.space w.1 = w'.1)
    (e : Lab.stamp σ.ν g (θ - t • σ.ν) =ᶠ[FG.side (put t w.1)]
      b.ten (Lab.stamp σ.ν g (φ - t' • σ.ν))) :
    fix2 σ.ν g φ (t',w') = fix2 σ.ν g θ (t,w) ∧
    fix3 σ.ν g φ (t',w') = fix3 σ.ν g θ (t,w) := by
  have p := side_stamp h hv (θ - t • σ.ν) t w
  have q := side_stamp h hv (φ - t' • σ.ν) t' w'
  rw [← ht, ← hw, ← b.pos_put] at q
  rw [ht] at q -- restore t' in phase
  have a := FG.coef_side w.2 p.nice (b.nice_ten q.nice) e
  have c := FG.coef_side w.2 (WAction.nice_N (nice_z _) p.nice p.det_ne)
    (b.nice_ten (WAction.nice_N (nice_z _) q.nice q.det_ne)) (b.N_side p.nice q e)
  simp only [Bounce.coef_ten, ht, hw] at a c
  constructor
  · simp only [fix2, square_fix h hv, a, c]
  · simp only [fix3, FG.fix3, ← FG.coef_zero, a]

section
omit [Loom] [ZoomTheory] [Collar.Theory] [FG.FixTheory] [WAction.Theory]

theorem put_ktx (t) (v : KV 3) : put t v = ktx t v := by
  funext i; fin_cases i <;> rfl

theorem mat_true (t : K) : (Bounce.mk t true).mat K = mirDisk := by
  apply congrArg Matrix.diagonal
  funext i; fin_cases i <;> rfl

end

theorem deck_fix (h : FitG σ r g) (hv : Price 0 σ.ν) (θ t) (w : KS2) :
    fix2 σ.ν g (θ + Phase.deck) (t + K.pi,w) = fix2 σ.ν g θ (t,w) ∧
    fix3 σ.ν g (θ + Phase.deck) (t + K.pi,w) = fix3 σ.ν g θ (t,w) := by
  refine sym_fix ⟨K.pi,false⟩ h hv _ _ _ _ _ _ rfl (one_smul ..) ?_
  refine (side_shell h.radii t w).mono fun x hx => ?_
  have he := h.deck (θ - t • σ.ν + x 0 • σ.ν) (x 0) (tail x)
  simp only [← put_ktx, put_tail] at he
  simp only [Bounce.ten,Bounce.mat_false,Bounce.pos,Bounce.space,Bounce.parity,
    Bool.false_eq_true, ↓reduceIte, one_smul, Lab.stamp, put_zero, one_mul, mul_one, add_smul]
  rw [← he hx, show θ + Phase.deck - (t • σ.ν + K.pi • σ.ν) + (x 0 • σ.ν + K.pi • σ.ν)
    = (θ - t • σ.ν + x 0 • σ.ν) + Phase.deck by abel]

theorem invt_fix (h : FitG σ r g) (hv : Price 0 σ.ν) (θ t) (w : KS2) :
    fix2 σ.ν g θ (t,-w) = fix2 σ.ν g θ (t,w) ∧
    fix3 σ.ν g θ (t,-w) = fix3 σ.ν g θ (t,w) := by
  refine sym_fix ⟨0,true⟩ h hv _ _ _ _ _ _ (add_zero _) (neg_one_smul ..) ?_
  refine (side_shell h.radii t w).mono fun x hx => ?_
  have he := h.invt (θ - t • σ.ν + x 0 • σ.ν) (x 0) (tail x)
  simp only [← put_ktx, put_tail, ← mat_true 0] at he
  simp only [Bounce.ten,Bounce.pos,Bounce.space,Bounce.parity, ↓reduceIte,
    neg_one_smul, Lab.stamp, put_zero, add_zero]
  rw [he hx, ← mul_assoc, ← mul_assoc, Bounce.mat_sq, one_mul, mul_assoc,
    Bounce.mat_sq, mul_one]

variable [FG.Theory]

theorem fix_letters (h : FitG σ r g) (hv : Price 0 σ.ν) :
    Letter (fix2 σ.ν g) ∧ Letter (fix3 σ.ν g) := by
  refine ⟨⟨?_,fun θ t w => (deck_fix h hv θ t w).1, fun θ t w => (invt_fix h hv θ t w).1⟩,
    ⟨?_,fun θ t w => (deck_fix h hv θ t w).2, fun θ t w => (invt_fix h hv θ t w).2⟩⟩
  · rintro θ ⟨t,w⟩
    have a := (side_stamp h hv (θ - t • σ.ν) t w).toSymSide
    exact (FG.target_symm w.2 a (wall_ne_stamp h hv _ t w)).sub (a.coef w.2 2)
  · rintro θ ⟨t,w⟩
    exact ((side_stamp h hv (θ - t • σ.ν) t w).toSymSide.wall w.2).smul _

end

/-! ## Tangent to a line -/

section

variable [ZoomTheory]

section
omit [Loom]

theorem nice_stitch {f g : FG.Disk K K} {x} (h : niceM f x) (j : niceM g x) :
    niceJointM (fun s => f + s • g) 0 x :=
  fun a b => (h a b).toJoint.add (niceAt.id.toJoint.mul (j a b).toJoint)

theorem vel_stitch (f g : FG.Disk K K) : WAction.vel (fun s => f + s • g) 0 = g := by
  funext x
  change dotM (fun s : K => f x + s • g x) 0 = _
  rw [dotM_add (.const _) ((niceAtM.const _).smul niceAt.id),
    dotM_const, dotM_smul niceAt.id (.const _), dot_id, one_smul, zero_smul, add_zero, zero_add]

theorem dot_has [ArcTheory] {n : ℕ} {f : K → KMat n n} (h : niceAtM f 0) :
    HasDifZ f 0 1 (dotM f 0) :=
  (dotM_zoom h).symm ▸ (niceAtM_zoom.mp h).hasDifZ 1

end

variable {σ : Speed} {g h : LabTen} {r : K}
variable [ArcTheory] [Collar.Theory]

def pour (s : Strip) (n : ℕ) (θ : Phase) (x : KV 4) : KMat 3 3 →ₗ[K] KMat 4 4 where
  toFun m := lay s n (fun _ _ => m) θ x
  map_add' m n' := congrFun (congrFun ((lay_linear s n).map_add
    (fun _ _ => m) (fun _ _ => n')) θ) x
  map_smul' c m := congrFun (congrFun ((lay_linear s n).map_smul
    c (fun _ _ => m)) θ) x

omit [ArcTheory] [ZoomTheory] [Collar.Theory] in
theorem lay_has (s n θ x) {f : K → WallTen} {g : WallTen}
    (e : HasDifZ (fun r => f r θ (brim x)) 0 1 (g θ (brim x))) :
    HasDifZ (fun r => lay s n (f r) θ x) 0 1 (lay s n g θ x) :=
  e.linear (pour s n θ x)

theorem tangent_snap (hi : FitG σ r g) (hv : Price 0 σ.ν)
    (hj : SmoothT h (shell r 1)) (s) :
    tangent (fun t => snap s σ (g + t • h)) = dsnap s σ g h := by
  funext θ x
  let t := (brim x).1
  let w := (brim x).2
  let A := Lab.stamp σ.ν g (θ - t • σ.ν)
  let B := Lab.stamp σ.ν h (θ - t • σ.ν)
  have a : niceM A (put t w.1) := (side_stamp hi hv _ t w).nice
  have b : niceM B (put t w.1) := nice_stamp hj hv _ (put_shell hi.radii.2.le t w)
  have d : (FG.wall (A + (0 : K) • B) t w.1).det ≠ 0 := by
    rw [zero_smul, add_zero]
    exact wall_ne_stamp hi hv _ t w
  have l := nice_stitch a b
  have p := dot_has (FG.niceWall_fix2 l d w.2).time
  have q := dot_has (FG.niceWall_fix3 l d).time
  rw [FG.dotM_fix2 l d w.2, vel_stitch, zero_smul, add_zero] at p
  rw [FG.dotM_fix3 l d, vel_stitch, zero_smul, add_zero] at q
  have k : HasDifZ (fun r => g θ x + r • h θ x) 0 (1:K) (h θ x) := by
    simpa using (HasDifZ.const (g θ x)).add
      (HasDifZ.id (v := (1:K)) (x := 0) |>.smul (.const (h θ x)))
  have v (r : K) : Lab.stamp σ.ν (g + r • h) (θ - (brim x).1 • σ.ν) =
      A + r • B := rfl
  have ep : HasDifZ (fun r : K => fix2 σ.ν (g + r • h) θ (brim x)) 0 1
      (dFix2 σ.ν g h θ (brim x)) := by
    simp only [fix2,dFix2,v]
    exact p
  have eq : HasDifZ (fun r : K => fix3 σ.ν (g + r • h) θ (brim x)) 0 1
      (dFix3 σ.ν g h θ (brim x)) := by
    simp only [fix3,dFix3,v]
    exact q
  simp only [tangent,snap,dsnap,Pi.add_apply,Pi.smul_apply]
  exact ((k.add (lay_has s 2 θ x ep)).add (lay_has s 3 θ x eq)).difZ

end

section

/-! ## A speed setting for the geometry -/

variable {P : Plan} {k w p : ℝ}
variable {X R : Type} [Reps X R] {F : Family X}

structure Plan.Cool (P : Plan) (k : ℝ) (σ : Speed) : Prop where
  valid : P.Valid k
  speed : Price k σ

structure Family.Cool (F : Family X) (σ : X → Speed) : Prop where
  valid : F.Valid
  speed : F.Item F.k σ

namespace Plan.Cool

variable {σ : Speed} (d : P.Cool k σ)

include d

theorem cost : 0 < k := echo_cost d.valid.lower

theorem high : High 0 σ := d.speed.high d.cost

theorem pos : 0 < 1 + σ.d0 := Trim.speed_pos d.high

theorem freq : Price 0 σ.ν := (Speed.price_iff.mp d.high.price).2.2

theorem single : (Family.singleton P k).Cool (fun _ => σ) :=
  ⟨Family.valid_singleton.mpr d.valid, .const d.speed⟩

theorem reel (q) : (P.reel k q).Cool (fun _ => σ) := ⟨d.valid.reel _, .const d.speed⟩

variable [LinearTheory]

theorem bg_clean : Clean σ.ν (bgT σ) := Lab.bg_clean d.pos

theorem bg [PhasePaletteTheory] (w) : P.Metric k σ w (bgT σ) := .bg d.pos

theorem snap_bg (s) : snap s σ (bgT σ) = bgT σ := snap_clean s σ d.bg_clean

end Plan.Cool

namespace Family.Cool

variable {σ : X → Speed} (d : F.Cool σ)

include d

theorem cost : 0 < F.k := echo_cost d.valid.lower

theorem eval (a) (ha : a ∈ F.dom) : (F.plan a).Cool F.k (σ a) :=
  ⟨d.valid.plan a ha,d.speed.price a ha⟩

theorem high (a) (ha : a ∈ F.dom) : High 0 (σ a) := (d.eval a ha).high

theorem pos (a) (ha : a ∈ F.dom) : 0 < 1 + (σ a).d0 := (d.eval a ha).pos

theorem bg [PhasePaletteTheory] [LinearTheory] (w) :
    F.Metric σ w (Family.bg σ) := .bg d.pos

end Family.Cool

theorem Plan.Run.cool {σ : Speed} (d : P.Run k σ) : P.Cool k σ :=
  ⟨d.valid,d.speed.mono (by unfold reserve toll; linarith only [echo_cost d.valid.lower])⟩

theorem Family.Run.cool {σ : X → Speed} (d : F.Run σ) : F.Cool σ :=
  ⟨d.valid,d.speed.mono (by unfold reserve toll; linarith only [echo_cost d.valid.lower])⟩

variable [PhasePaletteTheory]

theorem Family.Variation.relabel {σ} {f g : X → LabTen}
    (h : F.Variation σ w f) (d : F.Valid) (e : ∀ a ∈ F.dom, f a = g a) :
    F.Variation σ w g :=
  ⟨fun a ha => (e a ha) ▸ h.ready a ha, h.bulk.congr d fun a ha => by rw [e a ha]; intros; rfl⟩

variable [LinearTheory] [Box.StepTheory]

/-- Cast a line through the given direction; allow parameter
breadth `w-p` when direction price is `w` and minimum price is `p`. -/
theorem Plan.Metric.castLine {σ g h} (m : P.Metric k σ p g)
    (d : P.Cool k σ) (hp : 0 < p) (v : P.Variation k σ w h) (hw : p ≤ w) :
    (P.reel k (w-p)).Metric (fun _ => σ) p (fun t => g + t • h) :=
  let r := d.reel (w-p)
  (m.fixed _).add (((v.fixed _).smul .reel r.valid).mono
    (by rw [max_eq_right (sub_nonneg.mpr hw)]; linarith only)) r.high hp

variable [PaletteTheory] [ArcTheory] [KmanTheory] [ZoomTheory]
  [Collar.Theory] [FG.FixTheory]

/-! ## Correction coefficients -/

namespace Family.Metric

omit [LinearTheory] [Box.StepTheory]

variable {σ : X → Speed} {g : X → LabTen}

theorem fix2_base (m : F.Metric σ F.k g) (d : F.Cool σ) :
    F.Face (-8*F.k) (fun a => fix2 (σ a).ν (g a)) := by
  have s := m.seal d.valid d.speed d.cost
  have c : F.Face (-8*F.k) (fun a => Lab.coef 2 (Lab.N (σ a).ν (g a))) :=
    ((m.N d.valid d.speed d.cost).coef d.valid 2).mono (by push_cast; linarith only)
  have t := Face.const d.valid
    (show Price 0 (4:K)⁻¹ from Price.one.of_le (by norm_num) (by norm_num))
  refine (c.neg.add (((s.inv.lcontract c d.valid).rmul t d.valid).rsmul
    s.mat d.valid)).congr d.valid ?_
  intro a ha θ x
  rw [fix2_eq (m.ready a ha).toFitG (d.eval a ha).freq, squareFix, div_eq_mul_inv]

omit [FG.FixTheory] in
theorem fix3_bound (m : F.Metric σ w g) (d : F.Cool σ) (hw : F.k ≤ w) :
    F.Face (w - 6*F.k) (fun a => fix3 (σ a).ν (g a)) := by
  have s := (m.mono hw).seal d.valid d.speed d.cost
  have t := Face.const d.valid
    (show Price 0 (3:K)⁻¹ from Price.one.of_le (by norm_num) (by norm_num))
  refine (((s.inv.lcontract (m.cubic d.valid) d.valid).neg.rmul t d.valid).rsmul
    s.mat d.valid).congr d.valid ?_
  intro a _ θ x
  simp only [fix3, FG.fix3, ← FG.coef_zero, stamped_back, div_eq_mul_inv]

end Family.Metric

theorem Plan.Metric.fix2_price {σ g} (m : P.Metric k σ w g)
    (d : P.Cool k σ) (hw : k ≤ w) :
    Price (w - 9*k) (fix2 σ.ν g) := by
  have e : fix2 σ.ν (bgT σ) = 0 := funext fun θ => funext fun x =>
    (d.bg_clean _ x.1 x.2).fix2_zero
  have b := (((d.bg k).castLine d d.cost m.diff hw).fix2_base (d.reel (w-k))).lip
  change Price (-8*k + (w-k)) _ at b
  rw [zero_smul, add_zero, e, sub_zero, one_smul, add_sub_cancel] at b
  exact b.mono (by linarith only)

variable [FG.Theory] [WAction.Theory]

theorem Family.Metric.snap {σ g} (m : F.Metric σ w g)
    (d : F.Cool σ) (hw : 10*F.k ≤ w) :
    F.Metric σ (w - 9*F.k) (F.snap σ g) :=
  have hk : F.k ≤ w := by linarith only [d.cost, hw]
  have a := ((m.mono hk).fix2_base d).reprice
    (fun a ha => (m.eval a ha).fix2_price (d.eval a ha) hk)
  have b := m.fix3_bound d hk
  have l := fun a ha => fix_letters (m.ready a ha).toFitG (d.eval a ha).freq
  have p : 0 < w - 9*F.k := by linarith only [d.cost,hw]
  ((m.mono (by linarith only [d.cost])).add
    (a.insert d.valid d.pos (fun x hx => (l x hx).1) (by decide : 1 < 2)) d.high p).add
    ((b.insert d.valid d.pos (fun x hx => (l x hx).2) (by decide : 1 < 3)).mono
      (by linarith only [d.cost])) d.high p

theorem Plan.Metric.snap {σ g} (m : P.Metric k σ w g)
    (d : P.Cool k σ) (hw : 10*k ≤ w) :
    P.Metric k σ (w - 9*k) (Echo.snap P.s σ g) :=
  (m.single.snap d.single hw).eval () (Set.mem_univ _)

/-! ## Correction on variations -/

theorem Plan.Metric.linePencil {σ g h}
    (m : P.Metric k σ (10*k) g) (d : P.Cool k σ) (v : P.Variation k σ (10*k) h) :
    Lab.Pencil σ 0 (lipRadius k) (fun t => Echo.snap P.s σ (g + t • h)) := by
  have j := m.castLine d (by linarith only [d.cost]) v le_rfl
  have r := d.reel (10*k - 10*k)
  have a := j.snap r le_rfl
  have b := a.whole r.valid (r.speed.mono d.cost.le)
  exact {
    collar := lipRadius_range d.cost.le
    fit ht := (a.ready _ (delta_breadth ht)).toFitG
    radial ht := (a.ready _ (delta_breadth ht)).lip_radial d.valid.strip
    clean ht := clean_snap d.valid.strip (j.ready _ (delta_breadth ht)).toFitG d.freq
    width := ⟨2*k, fun _ ht => Trim.shell_full.symm ▸ (b.bulk _ (delta_breadth ht)).regularZ⟩
    price := ⟨_,fun _ ht θ x hx => b.price _ (delta_breadth ht) θ x (Trim.shell_full ▸ hx)⟩
    arc θ x hx := (b.tape θ x (Trim.shell_full ▸ hx)).arc }

variable [DetuneTheory]

namespace Family.Metric

variable {σ : X → Speed} {g h : X → LabTen}
variable (m : F.Metric σ (10*F.k) g) (d : F.Cool σ)
include m d

theorem dsnap_basic (v : F.Variation σ (10*F.k) h) :
    F.Variation σ 0 (F.dsnap σ g h) := by
  let u := fun t : K => F.snap σ (g + t • h)
  have B (t) (ht : t ∈ delta) : F.Bulk 0 (u t) :=
    have j := m.add ((v.const_smul (show High 0 t from ht).price).mono
      (zero_add _).ge) d.high (by linarith only [d.cost])
    (j.snap d le_rfl).unit d.valid (d.speed.mono d.cost.le) (by linarith only [d.cost])
  have A (a) (ha : a ∈ F.dom) : Lab.Pencil (σ a) 0 (lipRadius F.k) (fun t => u t a) :=
    (m.eval a ha).linePencil (d.eval a ha) (v.eval a ha)
  have e (a) (ha : a ∈ F.dom) : tangent (fun t => u t a) = F.dsnap σ g h a :=
    tangent_snap (m.ready a ha).toFitG (d.eval a ha).freq (v.ready a ha).toSmoothT _
  constructor
  · intro a ha
    refine ⟨(e a ha) ▸ (DetuneTheory.track (A a ha)).fit, fun θ x hx hc => ?_⟩
    simp only [FG.RadialVar, Family.dsnap, Echo.dsnap, Pi.add_apply, Matrix.add_mulVec]
    rw [(v.ready a ha).radialCollar θ x hx hc, radial_lay, radial_lay, add_zero, add_zero]
  · refine (Bulk.coeffZ d.valid B (fun a ha θ x hx =>
      (A a ha).arc θ x (Trim.shell_full.symm ▸ hx)) 1).congr d.valid ?_
    intro a ha θ x _
    rw [coeffZ_one]
    exact congrFun (congrFun (e a ha) θ) x

theorem dsnap (v : F.Variation σ w h) :
    F.Variation σ (w - 10*F.k) (F.dsnap σ g h) := by
  let q := 10*F.k - w
  have j := (m.dsnap_basic d ((v.const_smul (Price.mon q)).mono
    (sub_add_cancel _ _).ge)).const_smul (Price.mon (-q))
  rw [add_zero, show -q = w - 10*F.k from neg_sub _ _] at j -- also mon
  refine j.relabel d.valid fun a ha => ?_
  simp only [Family.dsnap, Pi.smul_apply]
  rw [(dsnap_linear_tube _ _ _ (d.eval a ha).freq).smul (v.ready a ha).smoothTube,
    smul_smul, ← mon_add, show w - 10*F.k + q = 0 from sub_add_sub_cancel _ _ _ |>.trans
      (sub_self _), mon_zero, one_smul]

end Family.Metric
theorem Plan.Metric.dsnap {σ g h} (m : P.Metric k σ (10*k) g)
    (d : P.Cool k σ) (v : P.Variation k σ w h) :
    P.Variation k σ (w - 10*k) (Echo.dsnap P.s σ g h) :=
  (m.single.dsnap d.single v.single).eval () (Set.mem_univ _)

end

/-! ## Uncorrected momentum

We will also need Taylor estimates when the metric is not corrected
before taking the momentum. Derivative formula in this case.
-/

variable [ZoomTheory]
open Ext.EE

variable [ArcTheory]

omit [Loom] in
theorem wallDensity_has {γ B : K → KMat 3 3}
    (h : niceAtM γ 0) (j : niceAtM B 0) (m : IsMetric (γ 0)) :
    HasDifZ (fun t => wallDensity (γ t) (B t)) 0 1
      (dWallDensity (γ 0) (B 0) (dotM γ 0) (dotM B 0)) := by
  have d := m.isUnit_det.ne_zero
  have i := h.inv d
  have r := (i.mul j).mul i
  have p := FG.niceAt_pair i j
  have k := i.smul p
  have a : niceAt (fun t => rt (γ t).det) 0 := nice_rt h.det.toNice d
  have H := dot_has ((r.sub k).smul a)
  rw [dotM_smul a (r.sub k), dotM_sub r k, dotM_mul (i.mul j) i,
    dotM_mul i j, dotM_smul p i, FG.dot_pair i j, dotM_inv h d, dot_rt_det h m] at H
  convert H using 1
  · rfl
  simp only [dWallDensity, wallDensity, linInv, raise, add_mul, add_smul, smul_sub, smul_add]
  abel

variable [Collar.Theory] {σ : Speed} {r : K} {g h : LabTen}

omit [ArcTheory] in
theorem metric_wall (m : FitG σ r g) (θ : Phase) (x : KCyl) :
    IsMetric (dDrive σ g θ x) := by
  have v : Price 0 (0 : Phase) := Price.zero
  have a := (side_stamp m v (θ - x.1 • 0) x.1 x.2).toSymSide.coef x.2.2 0
  have d := wall_ne_stamp m v (θ - x.1 • 0) x.1 x.2
  rw [stamped_back] at a
  rw [← FG.coef_zero, stamped_back] at d
  have e : (wCo σ x.2).det ≠ 0 := by
    rw [wCo, det_wtilt _ _ x.2.2]
    exact m.pos.ne'
  simp only [dDrive, inert]
  constructor
  · rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      a.eq, mul_assoc]
  · rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv]
    exact ((isUnit_iff_ne_zero.mpr e).inv.mul (isUnit_iff_ne_zero.mpr d)).mul
      (isUnit_iff_ne_zero.mpr e).inv

def projectAtf (w : KS2) : KMat 3 3 →ₗ[K] KMat 3 3 where
  toFun := atf w.1
  map_add' := atf_add _
  map_smul' := atf_smul _

theorem mom_has (m : FitG σ r g) (j : SmoothT h (shell r 1)) (θ x) :
    HasDifZ (fun t => mom σ (g + t • h) θ x) (0:K) 1 (dmom σ g h θ x) := by
  let V := fun n y a => inert σ (Lab.coef n a) θ y
  have data (n : ℕ) (y : KCyl) :
      niceAtM (fun t : K => V n y (g + t • h)) 0 ∧
      dotM (fun t : K => V n y (g + t • h)) 0 = V n y h := by
    have d := put_shell m.radii.2.le y.1 y.2
    have a := nice_stitch (niceM_zoom.mpr (hol_of_smoothT m.toSmoothT θ d))
      (niceM_zoom.mpr (hol_of_smoothT j θ d))
    let A := (wCo σ y.2)⁻¹
    let u := fun t : K => FG.coef n (g θ + t • h θ) y.1 y.2.1
    have p : niceAtM u 0 := (FG.niceWall_coef a n).time
    have q := (niceAtM.const Aᵀ).mul p
    refine ⟨q.mul (.const A), ?_⟩
    change dotM (fun t => Aᵀ * u t * A) _ = _
    rw [dotM_mul q (.const A), dotM_mul (.const Aᵀ) p, dotM_const, dotM_const,
      zero_mul, mul_zero, add_zero, zero_add]
    unfold u
    rw [FG.dotM_coef a, vel_stitch]
    rfl
  have H (y) :
      HasDifZ (fun t : K => wallDensity (V 0 y (g + t • h)) (V 3 y (g + t • h))) 0 1
        (dWallDensity (V 0 y g) (V 3 y g) (V 0 y h) (V 3 y h)) := by
    have a : IsMetric (V 0 y (g + (0 : K) • h)) := by
      rw [zero_smul,add_zero]
      exact metric_wall m _ _
    have e := wallDensity_has (data 0 y).1 (data 3 y).1 a
    rw [(data 0 y).2, (data 3 y).2, zero_smul, add_zero] at e
    exact e
  have D := fun y => (H y).linear (projectAtf y.2)
  exact ((D x).sub (D (x.1 + K.pi,x.2))).const_smul _

end

-- Additive instances for products of tensor field spaces

set_option synthInstance.maxSize 512

open ZoomCalc Wave Wave.Lab

variable [Request] [Design] [Block] [Loom]

/-! ## Simultaneous bulk and wall targets -/

abbrev Cargo := LabTen × WallTen

def SameC (a b : Cargo) : Prop := SameT a.1 b.1 ∧ a.2 = b.2

def PriceC (w : ℝ) (a : Cargo) : Prop := PriceT w a.1 ∧ Price w a.2

variable {k p q v w : ℝ}

namespace SameC

variable {a b c d : Cargo}

theorem of_eq (e : a = b) : SameC a b := e ▸ ⟨.refl _,rfl⟩

theorem symm (e : SameC a b) : SameC b a := ⟨e.1.symm,e.2.symm⟩

theorem trans (e : SameC a b) (i : SameC b c) : SameC a c := ⟨e.1.trans i.1,e.2.trans i.2⟩

theorem add (e : SameC a b) (i : SameC c d) : SameC (a+c) (b+d) :=
  ⟨e.1.add i.1, congrArg₂ (· + ·) e.2 i.2⟩

theorem sub (e : SameC a b) (i : SameC c d) : SameC (a-c) (b-d) :=
  ⟨e.1.sub i.1, congrArg₂ (· - ·) e.2 i.2⟩

end SameC

namespace PriceC

variable {a b c : Cargo}

theorem mono (h : PriceC w a) (l : v ≤ w) : PriceC v a :=
  ⟨h.1.mono l,h.2.mono l⟩

theorem congr (h : PriceC w a) (e : SameC a b) : PriceC w b :=
  ⟨h.1.congr e.1,e.2 ▸ h.2⟩

theorem zero : PriceC w 0 := ⟨PriceT.zero,Price.zero⟩

theorem neg (h : PriceC w a) : PriceC w (-a) := ⟨h.1.neg,h.2.neg⟩

theorem add (h : PriceC w a) (j : PriceC w b) : PriceC w (a + b) :=
  ⟨h.1.add j.1,h.2.add j.2⟩

theorem sub (h : PriceC w a) (j : PriceC w b) : PriceC w (a - b) :=
  ⟨h.1.sub j.1,h.2.sub j.2⟩

theorem sub_symm (h : PriceC w (a - b)) : PriceC w (b - a) := by
  simpa only [neg_sub] using h.neg

theorem sub_trans (h : PriceC w (a - b)) (j : PriceC w (b - c)) :
    PriceC w (a - c) := by
  simpa only [sub_add_sub_cancel] using h.add j

theorem same (h : ∀ v, PriceC v (a-b)) : SameC a b :=
  ⟨PriceT.same fun v => (h v).1, funext fun θ => funext fun x =>
    eq_of_price (fun v => (h v).2 θ x)⟩

end PriceC

variable {P : Plan} {X R : Type} [Reps X R] {F : Family X}

namespace Plan

structure Load (P : Plan) (k : ℝ) (w : ℝ) (a : Cargo) : Prop where
  source : P.Source k w a.1
  signal : P.Signal k w a.2

namespace Load

variable {a b : Cargo}

theorem mono (h : P.Load k w a) (l : v ≤ w) : P.Load k v a :=
  ⟨h.source.mono l,h.signal.mono l⟩

theorem price (h : P.Load k w a) : PriceC w a :=
  ⟨h.source.price,h.signal.price⟩

variable [PhasePaletteTheory]

theorem zero : P.Load k w 0 := ⟨.zero,.zero⟩

theorem add (h : P.Load k w a) (j : P.Load k w b) : P.Load k w (a+b) :=
  ⟨h.source.add j.source,h.signal.add j.signal⟩

theorem sub (h : P.Load k w a) (j : P.Load k w b) : P.Load k w (a-b) :=
  ⟨h.source.sub j.source,h.signal.sub j.signal⟩

end Load
end Plan

namespace Family

structure Load (F : Family X) (w : ℝ) (a : X → Cargo) : Prop where
  source : F.Source w (fun x => (a x).1)
  signal : F.Signal w (fun x => (a x).2)

namespace Load

variable {a b : X → Cargo}

theorem mono (h : F.Load w a) (l : v ≤ w) : F.Load v a :=
  ⟨h.source.mono l,h.signal.mono l⟩

theorem eval (h : F.Load w a) (x) (hx : x ∈ F.dom) :
    (F.plan x).Load F.k w (a x) := ⟨h.source.eval x hx,h.signal.eval x hx⟩

theorem price (h : F.Load w a) (x) (hx : x ∈ F.dom) : PriceC w (a x) :=
  (h.eval x hx).price

variable [PhasePaletteTheory]

theorem zero : F.Load w 0 := ⟨.zero,.zero⟩

theorem add (h : F.Load w a) (j : F.Load w b) : F.Load w (a+b) :=
  ⟨h.source.add j.source,h.signal.add j.signal⟩

theorem sub (h : F.Load w a) (j : F.Load w b) : F.Load w (a-b) :=
  ⟨h.source.sub j.source,h.signal.sub j.signal⟩

end Load
end Family

theorem Plan.Load.single {a} (h : P.Load k w a) :
    (Family.singleton P k).Load w (fun _ => a) :=
  ⟨h.source.single,h.signal.single⟩

/-- Equation and boundary momentum. -/
def readout (σ : Speed) (g : LabTen) : Cargo := (res σ.ν g, mom σ g)

def dReadout (σ : Speed) (g h : LabTen) : Cargo := (linRes σ.ν g h, dmom σ g h)

/-! ## Full report -/

abbrev Report := Cargo × Cargo

def report (s : Strip) (σ : Speed) (g : LabTen) : Report :=
  (readout σ (snap s σ g), snap s σ g, mom σ g)

def dReport (s : Strip) (σ : Speed) (g h : LabTen) : Report :=
  (dReadout σ (snap s σ g) (dsnap s σ g h), dsnap s σ g h, dmom σ g h)

def PriceR (w : ℝ) (r : Report) : Prop :=
  PriceC w r.1 ∧ PriceC w r.2

namespace PriceR

variable {a b : Report}

theorem mono (h : PriceR w a) (l : v ≤ w) : PriceR v a := ⟨h.1.mono l,h.2.mono l⟩

theorem add (h : PriceR w a) (j : PriceR w b) : PriceR w (a+b) :=
  ⟨h.1.add j.1,h.2.add j.2⟩

end PriceR

namespace Family

structure Reports (F : Family X) (w : ℝ) (u : X → Report) : Prop where
  load : F.Load w (fun x => (u x).1)
  bulk : F.Bulk w (fun x => (u x).2.1)
  face : F.Face w (fun x => (u x).2.2)

namespace Reports

variable [Box.StepTheory] [ArcTheory]
variable {u : K → Report}

theorem lip (h : (P.reel k q).Reports p u) : PriceR (p+q) (u 1 - u 0) :=
  ⟨⟨h.load.source.bulk.lip,h.load.signal.face.lip⟩,h.bulk.lip,h.face.lip⟩

end Reports
end Family

/-- Joining two metrics on a reel. -/
theorem Plan.Metric.chord [PhasePaletteTheory] [Box.StepTheory] [LinearTheory]
    {σ g j} (m : P.Metric k σ p g) (n : P.Metric k σ p j)
    (d : P.Cool k σ) (hp : 0 < p) (e : PriceT w (g-j)) :
    (P.reel k (w-p)).Metric (fun _ => σ) p (Echo.chord g j) := by
  let f := bgT σ
  have t := d.reel (w-p)
  have s := m.diff.chord n.diff (q := w-p) d.valid (by
    rw [sub_sub_sub_cancel_right, add_sub_cancel]
    exact e)
  have H : (P.reel k (w-p)).Variation (fun _ => σ) p
      (fun x => Echo.chord g j x - f) := by
    simp only [chord_sub]; exact s
  convert (t.bg p).add H t.high hp using 1
  funext x
  exact (add_sub_cancel _ _).symm

theorem Family.Load.reprice {a} (h : F.Load w a) (e : ∀ x ∈ F.dom, PriceC p (a x)) : F.Load p a :=
  ⟨⟨h.source.ready, h.source.bulk.reprice fun x hx => (e x hx).1⟩,
   h.signal.signal, h.signal.face.reprice fun x hx => (e x hx).2⟩

theorem pull_plain (h) : pullT 0 h = h := by
  funext θ x
  simp [pullT, co_plain]

theorem pull_linear (σ) : IsLinearMap K (pullT σ) where
  map_add h j := by funext θ x; simp [pullT,mul_add,add_mul]
  map_smul c h := by funext θ x; simp [pullT]

section
variable [PaletteTheory] [PhasePaletteTheory] [ArcTheory] [KmanTheory]
  [LinearTheory] [DetuneTheory] [Cal.ZoomTheory] [Collar.Theory]

omit [DetuneTheory] [Cal.ZoomTheory] [Collar.Theory] [ArcTheory] [KmanTheory] in
theorem Plan.Variation.pull {σ} {h} (m : P.Variation k 0 w h) (d : P.Cool k σ) :
    P.Variation k σ w (pullT σ h) :=
  (m.single.pull d.single.valid d.single.speed d.cost).eval () (Set.mem_univ _)

omit [DetuneTheory] [Cal.ZoomTheory] [Collar.Theory] [ArcTheory] [KmanTheory] in
theorem Plan.Variation.push {σ} {h} (m : P.Variation k σ w h) (d : P.Cool k σ) :
    P.Variation k 0 w (pushT σ h) :=
  (m.single.push d.single.valid d.single.speed d.cost).eval () (Set.mem_univ _)

theorem Family.Metric.readout_basic {σ g} (m : F.Metric σ (6*F.k) g) (d : F.Cool σ)
    (c : ∀ a ∈ F.dom, Clean (σ a).ν (g a)) :
    F.Load (-20*F.k) (fun a => readout (σ a) (g a)) :=
  ⟨((m.mono (by linarith only [d.cost])).res_basic d.valid d.speed d.cost c).mono
    (by linarith only [d.cost]),
   (m.mom d.valid d.speed d.cost (by linarith only [d.cost])).mono
    (by linarith only [d.cost])⟩

theorem Family.Metric.dReadout {σ g h} (m : F.Metric σ (6*F.k) g) (d : F.Cool σ)
    (c : ∀ a ∈ F.dom, Clean (σ a).ν (g a)) (v : F.Variation σ w h)
    (b : ∀ a ∈ F.dom, CleanVar (σ a).ν (g a) (h a)) :
    F.Load (w - 12*F.k) (fun a => dReadout (σ a) (g a) (h a)) :=
  ⟨(m.mono (by linarith only [d.cost])).linRes d.valid d.speed d.cost c v b,
    (m.dmom d.valid d.speed d.cost le_rfl v).mono (by linarith only [d.cost])⟩

variable [Box.StepTheory] [WAction.Theory] [FG.Theory] [FG.FixTheory]

namespace Family.Metric

variable {σ g} {h : X → LabTen} (m : F.Metric σ (20*F.k) g) (d : F.Cool σ)
include m d

theorem report :
    F.Reports (-20*F.k) (fun a => Echo.report (F.strip a) (σ a) (g a)) := by
  have n := m.snap d (by linarith only [d.cost])
  exact {
    load := (n.mono (by linarith only [d.cost])).readout_basic d
      (fun a ha => clean_snap (d.eval a ha).valid.strip (m.ready a ha).toFitG (d.eval a ha).freq)
    bulk := (n.unit d.valid (d.speed.mono d.cost.le) (by linarith only [d.cost])).mono
      (by linarith only [d.cost])
    face := (m.mom d.valid d.speed d.cost (by linarith only [d.cost])).face.mono
      (by linarith only [d.cost]) }

theorem dReport (v : F.Variation σ w h) :
    F.Reports (w - 30*F.k) (fun a => Echo.dReport (F.strip a) (σ a) (g a) (h a)) := by
  have n := m.snap d (by linarith only [d.cost])
  have j := (m.mono (by linarith only [d.cost])).dsnap d v
  have y := (n.mono (by linarith only [d.cost])).dReadout d
    (fun a ha => clean_snap (d.eval a ha).valid.strip (m.ready a ha).toFitG (d.eval a ha).freq)
    j
    (fun a ha => cleanVar_dsnap (d.eval a ha).valid.strip (m.ready a ha).toFitG
      (d.eval a ha).freq (v.ready a ha).toFitH)
  exact {
    load := y.mono (by linarith only [d.cost])
    bulk := j.bulk.mono (by linarith only [d.cost])
    face := (m.dmom d.valid d.speed d.cost (by linarith only [d.cost]) v).face.mono
      (by linarith only [d.cost]) }

end Family.Metric

/-! ## Taylor -/

namespace Plan

variable {σ : Speed} {g h j : LabTen}

namespace Metric

variable (m : P.Metric k σ (20*k) g) (d : P.Cool k σ)
include m d

theorem report_lip (n : P.Metric k σ (20*k) j) (e : PriceT w (g-j)) :
    PriceR (w - 40*k) (report P.s σ g - report P.s σ j) := by
  have a := ((m.chord n d (by linarith only [d.cost]) e).report (d.reel _)).lip
  change PriceR (-20*k + (w-20*k)) _ at a
  rw [chord_one,chord_zero] at a
  exact a.mono (by linarith only)

theorem report_dlip (n : P.Metric k σ (20*k) j) (e : PriceT w (g-j))
    (a : P.Variation k σ v h) :
    PriceR (v + w - 50*k) (dReport P.s σ g h - dReport P.s σ j h) := by
  have b := ((m.chord n d (by linarith only [d.cost]) e).dReport (d.reel _) (a.fixed _)).lip
  change PriceR (v - 30*k + (w-20*k)) _ at b
  rw [chord_one,chord_zero] at b
  exact b.mono (by linarith only)

theorem report_quad (a : P.Variation k σ v h) (hv : 20*k ≤ v) :
    PriceR (2*v - 60*k)
      (report P.s σ (g+h) - report P.s σ g - dReport P.s σ g h) := by
  have ten : 10*k ≤ 20*k := by linarith only [d.cost]
  have t := tangent_snap m.ready.toFitG d.freq a.ready.toSmoothT P.s
  have l := DetuneTheory.track ((m.mono ten).linePencil d (a.mono (ten.trans hv)))
  have r := l.res
  have n := l.mom
  rw [t, zero_smul, add_zero] at r n
  have H : (P.reel k (v - 20*k)).Reports (-20*k)
      (fun s => report P.s σ (g + s • h)) :=
    (m.castLine d (by linarith only [d.cost]) a hv).report (d.reel _)
  rw [show 2*v - 60*k = -20*k + 2*(v-20*k) by ring]
  suffices PriceR (-20*k + 2*(v-20*k)) (report P.s σ (g+(1:K) • h)
      - report P.s σ (g+(0:K) • h) - dReport P.s σ g h) by
    rwa [one_smul,zero_smul,add_zero] at this
  let v := dReport P.s σ g h
  exact ⟨⟨H.load.source.bulk.quad (D := v.1.1) (fun θ x hx =>
      (r θ x (Trim.shell_full.symm ▸ hx)).difZ),
    H.load.signal.face.quad (D := v.1.2) (fun θ x => (n θ x).difZ)⟩,
    H.bulk.quad (D := v.2.1) (fun θ x _ => congrFun (congrFun t θ) x),
    H.face.quad (D := v.2.2) (fun θ x => (mom_has m.ready.toFitG a.ready.toSmoothT θ x).difZ)⟩

end Metric

theorem Cool.taylor (d : P.Cool k σ) {u} (hu : 60*k ≤ u) :
    P.Taylor k σ u PriceR (report P.s σ) (dReport P.s σ) :=
  have l : 20*k ≤ u := by linarith only [hu,d.cost]
  {
    lip m n e := ((m.mono l).report_lip d (n.mono l) e).mono (by linarith only [hu,d.cost])
    dlip m n e a := ((m.mono l).report_dlip d (n.mono l) e a).mono (by linarith only [hu,d.cost])
    sec m n e a hv hw := by
      rw [← sub_add_sub_cancel _ (dReport _ _ _ _) _]
      exact (((m.mono l).report_quad d a (l.trans hv)).mono
        (by linarith only [hw,hu])).add
        (((m.mono l).report_dlip d (n.mono l) e a).mono (by linarith only [hu,d.cost]))
  }

/-! ## Sharpening by comparison to background -/

theorem Metric.report_price
    (m : P.Metric k σ w g) (d : P.Cool k σ) (hw : 20*k ≤ w) :
    PriceC (w - 40*k) (report P.s σ g).1 := by
  have h := ((m.mono hw).report_lip d (d.bg _) m.price).1
  change PriceC _ ((report P.s σ g).1 - readout σ (Echo.snap P.s σ (bgT σ))) at h
  rw [d.snap_bg] at h
  have e : SameC (readout σ (bgT σ)) 0 :=
    ⟨fun θ x hx => bg_res d.pos θ x (Trim.shell_full.symm ▸ hx), bg_mom d.pos⟩
  exact h.congr (by simpa only [sub_zero] using (SameC.of_eq rfl).sub e)

theorem Metric.res_price
    (m : P.Metric k σ w g) (d : P.Cool k σ) (hw : 20*k ≤ w) (c : Clean σ.ν g) :
    PriceT (w - 40*k) (res σ.ν g) := by
  have h := (m.report_price d hw).1
  change PriceT _ (res σ.ν (Echo.snap P.s σ g)) at h
  rwa [snap_clean _ _ c] at h

end Plan

theorem Family.Metric.res {σ g} (m : F.Metric σ w g)
    (d : F.Cool σ) (hw : 20*F.k ≤ w) (c : ∀ a ∈ F.dom, Clean (σ a).ν (g a)) :
    F.Source (w - 40*F.k) (fun a => Lab.res (σ a).ν (g a)) :=
  have h := (m.mono (show F.k ≤ w by linarith only [d.cost,hw])).res_basic
    d.valid d.speed d.cost c
  ⟨h.ready, h.bulk.reprice fun a ha => (m.eval a ha).res_price (d.eval a ha) hw (c a ha)⟩

theorem Family.Metric.report_load {σ g} (m : F.Metric σ w g)
    (d : F.Cool σ) (hw : 20*F.k ≤ w) :
    F.Load (w - 40*F.k) (fun a => (Echo.report (F.strip a) (σ a) (g a)).1) :=
  ((m.mono hw).report d).load.reprice fun a ha => (m.eval a ha).report_price (d.eval a ha) hw

/-! ## Replacing a derivative by the empty-space one -/

namespace Plan.Metric

variable {σ : Speed} {g h : LabTen}

/-- The comparison can be made at price `w` if both the metric
perturbation (from its own detuned background) and the speed
are that small. Directions have arbitrary price. -/
theorem replace_empty
    (m : P.Metric k σ w g) (d : P.Cool k σ) (hw : 20*k ≤ w)
    (s : Price w σ) (j : P.Variation k 0 v h) :
    PriceR (v + w - 50*k) (dReport P.s σ g (pullT σ h) - dReport P.s 0 (bgT 0) h) := by
  rw [← sub_add_sub_cancel _ (dReport _ _ _ _) _]
  refine ((m.mono hw).report_dlip d (d.bg _) m.price (j.pull d)).add ?_
  have r : (P.reel k (w-k)).Cool (Echo.chord σ 0) :=
    ⟨d.valid.reel _,Family.Item.chord d.speed Price.zero
      (by change Price (k + (w-k)) _; rw [sub_zero, add_sub_cancel]; exact s)⟩
  have b := ((r.bg _).dReport r ((j.fixed _).pull r.valid r.speed d.cost)).lip
  simp only [Family.bg, chord_one, chord_zero, pull_plain] at b
  change PriceR (v - 30*k + (w-k)) _ at b
  exact b.mono (by linarith only [d.cost])

/-- Nonlinear step comparison. -/
theorem replace_empty_sec
    (m : P.Metric k σ w g) (d : P.Cool k σ) (hw : 20*k ≤ w)
    (s : Price w σ) (j : P.Variation k 0 v h) (hv : w ≤ v) :
    PriceR (v + w - 60*k)
      (report P.s σ (g + pullT σ h) - report P.s σ g - dReport P.s 0 (bgT 0) h) := by
  rw [← sub_add_sub_cancel _ (dReport _ _ _ _) _]
  exact (((m.mono hw).report_quad d (j.pull d) (hw.trans hv)).mono
    (by linarith only [hv])).add
    ((m.replace_empty d hw s j).mono (by linarith only [d.cost]))

end Plan.Metric

end

/-! ## Linear variation -/

variable {σ τ : Speed} {g h j : LabTen}

theorem dReadout_sub [LinearTheory]
    (m : FitG σ 0 g) (a : FitH σ 0 h) (b : FitH σ 0 j) :
    SameC (dReadout σ g (h-j)) (dReadout σ g h - dReadout σ g j) :=
  ⟨fun θ _ hx => (linRes_linear m θ (Trim.shell_full.symm ▸ hx)).sub a.toSmoothT b.toSmoothT,
   (dmom_linear σ g).sub a.wall_smooth b.wall_smooth⟩

/-! ## Orbit agreement -/

def MatchT (r : Phase → Phase → Prop) (g h : LabTen) := AgreeT r g h kTube

def MatchC (r : Phase → Phase → Prop) (a b : Cargo) := MatchT r a.1 b.1 ∧ AgreeW r a.2 b.2

variable {r : Phase → Phase → Prop} {l u : LabTen}

theorem MatchT.add (e : MatchT r g j) (i : MatchT r h l) : MatchT r (g+h) (j+l) :=
  fun _ _ p _ hx => congrArg₂ (· + ·) (e p hx) (i p hx)

theorem MatchT.sub (e : MatchT r g j) (i : MatchT r h l) : MatchT r (g-h) (j-l) :=
  fun _ _ p _ hx => congrArg₂ (· - ·) (e p hx) (i p hx)

theorem MatchC.zero : MatchC r 0 0 := ⟨fun _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem MatchC.sub {a b c d} (e : MatchC r a b) (i : MatchC r c d) :
    MatchC r (a-c) (b-d) :=
  ⟨e.1.sub i.1, fun _ _ p => congrArg₂ (· - ·) (e.2 p) (i.2 p)⟩

theorem MatchT.pull (e : MatchT r g j) (hr : Relation σ τ r) :
    MatchT r (pullT σ g) (pullT τ j) :=
  fun _ _ p _ hx => by simp only [pullT, e p hx, co, hr.d0, hr.omega]

theorem MatchT.bg (hr : Relation σ τ r) : MatchT r (bgT σ) (bgT τ) :=
  fun _ _ _ _ _ => by simp only [bgT, hr.d0, hr.omega]

abbrev Duet (r : Phase → Phase → Prop) (g j : LabTen) := Synced r g j 0 1

theorem MatchT.duet (e : MatchT r g j) (a : SmoothT g (shell 0 1)) (b : SmoothT j (shell 0 1)) :
    Duet r g j :=
  ⟨⟨le_rfl,zero_lt_one⟩,a,b, by rw [Trim.shell_full]; exact e⟩

namespace Duet

variable [KShellTheory]

theorem register (e : Duet r g j) : InRegister r g j := e.coef

theorem readout (e : Duet r g j) (hr : Relation σ τ r) :
    MatchC r (readout σ g) (readout τ j) :=
  ⟨show AgreeT _ _ _ kTube from Trim.shell_full ▸ e.res hr, e.mom hr⟩

theorem dReadout (e : Duet r g j) (i : Duet r h l) (hr : Relation σ τ r) :
    MatchC r (dReadout σ g h) (dReadout τ j l) :=
  ⟨show AgreeT _ _ _ kTube from Trim.shell_full ▸ e.linRes hr i, e.dmom hr i⟩

variable [Cal.ZoomTheory] [Collar.Theory] {s t : Strip}

theorem snap (e : Duet r g j) (hr : Relation σ τ r) (hs : s = t) :
    MatchT r (snap s σ g) (snap t τ j) := by
  subst t
  exact e.register.snap hr (Trim.shell_full ▸ e.agree) s

theorem dsnap (e : Duet r g j) (i : Duet r h l) (hr : Relation σ τ r) (hs : s = t) :
    MatchT r (dsnap s σ g h) (dsnap t τ j l) := by
  subst t
  exact e.register.dsnap hr i.register (Trim.shell_full ▸ i.agree) s

end Duet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo
