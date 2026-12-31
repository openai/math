module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge.Cusp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.SolverAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.RaysPhaseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.WaveWBaseActionTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.WBaseDetuneLinearAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Regular filling

We use the Echo solution and apply the cusp gauge. At the wall nothing
changes; at the centre the detuned equation is simply the ordinary
Einstein equation in a chart. We also use a quadratic estimate in the
response sector, by looking at families and using a parity in the
momentum.

Provides `Screen.Tidy` and `Screen.TidyTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section
open ZoomCalc Ext Ext.EE.Spot Wave Wave.Lab Echo Filter
open scoped Matrix

variable [Request] [Design] [Block] [Loom]
    {P : Plan} {k v : ℝ}

omit [Loom] in
theorem fg_coef_zero (n : ℕ) (t : K) (w) : FG.coef n (0:Field4) t w = 0 := by
  have it : Cal.dot^[n] (fun _ : K => (0:K)) = fun _ => 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      funext x
      rw [Function.iterate_succ_apply', ih, Cal.dot_zoom, difZ_const]
  ext i j
  simp [FG.coef, Cal.coeffM, Cal.coeff, FG.gamma, FG.pack, it]

variable [ArcTheory] [Cal.ZoomTheory] [ElemTheory] [Collar.ShiftAPI] [Hyp.ZoomAPI]
  [PaletteTheory] [Box.StepTheory] [Hyp.API] [BellTheory]

-- Grouping hypotheses for results on a Clear family

set_option linter.unusedSectionVars false

namespace Clear
variable {X R : Type} [Reps X R] {F : Family X}
  {σ : X → Speed} {g : X → LabTen} (h : Clear F v σ g) {a : X} {x : KV 4}
include h

theorem symm (hu : (a,x) ∈ (sky F).dom) :
    (centerMetric (g a) x).IsSymm := by
  have hx := Cloud.tube (h.valid.plan a hu.1) hu.2
  rw [← Trim.shell_full] at hx
  rw [centerMetric, Matrix.IsSymm, Matrix.transpose_smul,
    ((h.metric.ready a hu.1).symm 0 _ hx).eq]

theorem physical (hu : (a,x) ∈ (sky F).dom) :
    IsMetricAt (centerMetric (g a)) x where
  nice := Cal.niceM_zoom.mpr (h.sharp.holAt hu)
  eventually_isSymm := (eventually_cloud (h.valid.plan a hu.1) hu.2).mono
    fun _ hy => h.symm ⟨hu.1, hy⟩
  det_ne := (h.sharp.low _ hu).ne_zero

theorem invt (hu : (a,x) ∈ (sky F).dom) :
    centerMetric (g a) (flipX x) = mirDisk * centerMetric (g a) x * mirDisk := by
  have hx := Cloud.tube (h.valid.plan a hu.1) hu.2
  rw [← Trim.shell_full] at hx
  have e : g a 0 (flipX x) = mirDisk * g a 0 x * mirDisk := by
    simpa only [flipX, ktx_ksp] using
      (h.metric.ready a hu.1).invt 0 (x 0) (ksp x) (by rwa [ktx_ksp])
  rw [centerMetric, centerMetric, e, z_flipX, Matrix.mul_smul, Matrix.smul_mul]

theorem trim_zero (ha : a ∈ F.dom) (hx : ¬Cloud (F.strip a) x) :
    trim (F.strip a) (g a) x = 0 :=
  (trim_fell h.valid g).out h.valid ha hx

theorem trim_symm (ha : a ∈ F.dom) (x) :
    (trim (F.strip a) (g a) x).IsSymm := by
  by_cases c : Cloud (F.strip a) x
  · have hu : (a,x) ∈ (sky F).dom := ⟨ha,c⟩
    rw [trim, pulled, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_sub,
      (h.symm hu).eq, Matrix.transpose_mul, Matrix.transpose_mul,
      (h.symm (h.slip.mem hu)).eq, Matrix.transpose_transpose, mul_assoc]
  · rw [h.trim_zero ha c]; exact Matrix.isSymm_zero

theorem trim_flip (ha : a ∈ F.dom) (x) :
    trim (F.strip a) (g a) (flipX x) =
      mirDisk * trim (F.strip a) (g a) x * mirDisk := by
  by_cases c : Cloud (F.strip a) x
  · have hu : (a,x) ∈ (sky F).dom := ⟨ha,c⟩
    have hv : (a,flipX x) ∈ (sky F).dom := ⟨ha,(cloud_flip ..).mpr c⟩
    rw [trim, trim, pulled_flip (h.slip.chart hu).nice (h.slip.chart hv).nice
      (cusp_flip _ _) (h.invt (h.slip.mem hu)),
      h.invt hu, z_flipX, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul]
  · rw [h.trim_zero ha c, h.trim_zero ha ((cloud_flip ..).not.mpr c), mul_zero, zero_mul]

theorem trim_coef (ha : a ∈ F.dom) (n) :
    coef n (fun _ => trim (F.strip a) (g a)) = 0 := by
  have v := h.valid.plan a ha
  funext _ x
  exact (fg_eq n ((eventually_out v (sphere_out v x.1 x.2)).mono
    fun _ hx => h.trim_zero ha hx)).trans (fg_coef_zero ..)

theorem trim_dd (ha : a ∈ F.dom) :
    dDrive (σ a) (fun _ => trim (F.strip a) (g a)) = 0 := by
  rw [dDrive, h.trim_coef ha]
  funext θ x
  simp [inert]

theorem trim_ready (a) (ha : a ∈ F.dom) :
    ReadyH (F.strip a) (σ a) (fun _ => trim (F.strip a) (g a)) where
  toSmoothT := by rw [Trim.shell_full]; exact (h.bulk_trim.bulk a ha).smoothT
  radii := (h.metric.ready a ha).radii
  pos := (h.metric.ready a ha).pos
  symm _ x _ := h.trim_symm ha x
  deck := by
    rw [Trim.shell_full]
    exact (trim_fell h.valid g).deck h.sky_trim h.valid ha
  invt _ t y _ := by
    simpa only [flipX, ksp_ktx, ktx_zero] using h.trim_flip ha (ktx t y)
  radial := by
    exact ⟨2⁻¹,by constructor <;> norm_num,fun _ x hx => by
      dsimp only
      rw [FG.RadialVar,h.trim_zero ha (outer_out (h.valid.plan a ha) hx.1),Matrix.zero_mulVec]⟩
  coef1 := h.trim_coef ha _
  atf := by rw [h.trim_dd ha]; simp [ATFW,Matrix.IsSymm]
  odd := by rw [h.trim_dd ha]; simp [OddW]
  radialCollar _ x _ hc := by
    rw [FG.RadialVar,h.trim_zero ha (collar_out (h.valid.plan a ha) hc),Matrix.zero_mulVec]

theorem run : F.Run σ := ⟨h.valid, h.speed.mono h.buffer⟩

variable [SecNorm] [SolverOps] [SolverTheory]

theorem polished (l : 2 * reserve F.k ≤ v) :
    Clear F (v - 22*F.k) σ (fun a => polish (F.strip a) (g a)) := by
  have e : v - 22*F.k ≤ v := by price [h.valid.lower]
  exact ⟨h.toCold, h.speed.mono e,
    h.run.solver.metric_add (h.metric.mono e) ⟨h.trim_ready,h.bulk_trim⟩ (by price [l,h.valid.lower]),
    by price [l,h.valid.lower]⟩

theorem polish_centered (l : 2 * reserve F.k ≤ v) (ha : a ∈ F.dom) :
    Centered (polish (F.strip a) (g a)) := by
  obtain ⟨_,_,k,e⟩ := h.polish_jet ha
  exact (round ((h.polished l).still ha) e).centered k

end Clear

@[instance_reducible] def mkTidy [SolverOps] : Tidy where
  regular s σ p := polish s (solve s σ p)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.Bridge.mkTidy
attribute [local instance] mkTidy

variable [SecNorm] [SolverOps] [SolverTheory]
variable [EE.Theory]

section
variable {X R : Type} [Reps X R] {F : Family X}
  {σ : X → Speed} {p : X → WallTen} (h : UseOpen F v σ p)
include h

theorem band : 2 * reserve F.k ≤ v - toll F.k := by price [h.enough,h.valid.lower]

theorem green : Clear F (v - toll F.k) σ (F.solve σ p) := by
  have r : F.Run σ := ⟨h.valid,h.speed.mono (by price [h.enough,h.valid.lower])⟩
  refine ⟨⟨h.valid,h.cold⟩,h.speed.mono ?_,r.solver.solve ?_ ⟨h.signal,h.face⟩,?_⟩ <;>
    price [h.enough,h.valid.lower]

theorem family_metric :
    F.Metric σ (v - tidyLoss F.k) (fun a => regular (F.strip a) (σ a) (p a)) :=
  ((green h).polished (band h)).metric.mono (by price [h.valid.lower])

theorem family_obs :
    MovingFrame F (fun a => regular (F.strip a) (σ a) (p a)) :=
  ((green h).polished (band h)).motion (fun _ ha => (green h).polish_centered (band h) ha)

end

section
variable {σ : Speed} {p : WallTen} (h : OpenDoor k v P σ p)
include h

theorem white : P.Run k σ := (green h.single).run.eval () (Set.mem_univ _)

theorem signal : P.Signal k (2*toll k) p :=
  ⟨h.signal,h.face,fun θ x => (h.cost θ x).mono (by price [h.enough,h.valid.lower])⟩

theorem metric :
    P.Metric k σ (v - tidyLoss k) (regular P.s σ p) :=
  (family_metric h.single).eval () (Set.mem_univ _)

theorem orbit {Q : Plan} {k' v' τ q r}
    (i : OpenDoor k' v' Q τ q)
    (e : P.s = Q.s) (hr : Relation σ τ r) (hp : AgreeW r p q) :
    AgreeT r (regular P.s σ p) (regular Q.s τ q) kTube := by
  let ha := Set.mem_univ ()
  have g : P.Metric k σ (v - toll k) (solve P.s σ p) := (green h.single).metric.eval () ha
  have f : Q.Metric k' τ (v' - toll k') (solve Q.s τ q) := (green i.single).metric.eval () ha
  exact polish_agree h.valid i.valid e g f
    ((SolverTheory.sync (white h) (white i) e hr).solve (signal h) (signal i) hp)
    hr.nonempty (fun _ c => ((green h.single).slip.mem ⟨ha,c⟩).2)

end

theorem empty {σ} (h : OpenDoor k v P σ 0) :
    regular P.s σ 0 = bgT σ := by
  change polish _ (solve _ _ _) = _
  rw [(white h).solver.solve_zero]
  exact polish_zero _ (key_zero (frame_bg σ (metric h).ready.pos).2.2.2.1)

theorem odd_even {σ p} (h : OpenDoor k v P σ p) (i : OpenDoor k v P σ (-p)) :
    centerConn (regular P.s σ p) = centerConn (regular P.s σ (-p)) ∧
    lapse (regular P.s σ p) = lapse (regular P.s σ (-p)) ∧
    lamp (regular P.s σ p) = lamp (regular P.s σ (-p)) := by
  have r := Relation.translate σ Phase.deck
  refine obs_eq (axis_agree h.valid i.valid (metric h) (metric i) (orbit h i rfl r ?_) r.nonempty)
  rintro θ _ rfl
  funext ⟨t,y⟩
  exact (h.signal.deck θ t y).symm.trans (h.signal.odd (θ + Phase.deck) t y)

/-! ## Quadratic response -/

variable [Plan.Face.Spectrum]

abbrev slack (k : ℝ) : ℝ := lumen / 2 - PredMeter - tidyReq k

section
variable {σ : Speed} {p : WallTen} (h : BaseDoor k P σ p)
include h

theorem inflate :
    UseOpen (P.reel k (slack k)) (tidyReq k)
      (fun z => (z*z) • σ) (fun z => z • p) := by
  have b : 0 ≤ slack k := by price [h.ceiling]
  have j := h.valid.reel (slack k)
  have t : (P.reel k (slack k)).Item (-slack k) id := by
    simpa only [max_eq_right b] using (Family.Item.reel (P := P) (k := k) (q := slack k))
  exact ⟨j,fun _ _ => h.cold, le_rfl,
    ((t.smul t).smul (.const h.speed)).mono (by price [h.valid.lower]),
    ((Family.Face.of_itemK t j).smul (h.face.fixed h.cost _) j).mono (by price []),
    fun z _ => h.signal.smul z⟩

omit h in
theorem even_price {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A]
    [Cart A] {q : ℝ} {f : K → A}
    (m : Tape v q f) (e : ∀ z ∈ breadth q, f z = f (-z)) :
    Price (v + 2*q) (f 1 - f 0) := by
  have d : difZ f 0 1 = 0 := by
    suffices k : - difZ f 0 1 = difZ f 0 1 by
      exact (smul_eq_zero.mp (show (2:K) • difZ f 0 1 = 0 by rw [two_smul]; nth_rw 1 [← k]; exact neg_add_cancel _)).resolve_left (by norm_num)
    rw [← ((m.hol.mono breadth_disc).at_disc mem_disc_self).difZ_dir_neg]
    symm
    exact difZ_congr_line ⟨-q,fun t ht => by
      simpa [smul_eq_mul] using e t (breadth_disc ht)⟩
  simpa only [d,sub_zero] using m.quad

theorem response : RegularResponse k (regular P.s σ p) := by
  let g := fun z : K => regular P.s ((z*z) • σ) (z • p)
  have j : MovingFrame (P.reel k (slack k)) g := family_obs (inflate h)
  have r z (hz : z ∈ breadth (slack k)) : OpenDoor k (tidyReq k) P ((z*z) • σ) (z • p) :=
    (inflate h).eval z hz
  have e z (hz : z ∈ breadth (slack k)) :
      centerConn (g z) = centerConn (g (-z)) ∧ lapse (g z) = lapse (g (-z)) ∧
        lamp (g z) = lamp (g (-z)) := by
    have i := r (-z) (by change Price _ (-z); exact Price.neg hz)
    rw [neg_mul_neg, neg_smul] at i
    dsimp only [g]
    rw [neg_mul_neg, neg_smul]
    exact odd_even (r z hz) i
  have a := r _ zero_mem_breadth
  rw [zero_mul, zero_smul, zero_smul] at a
  have z : g 0 = bgT 0 := by dsimp only [g]; rw [zero_mul,zero_smul,zero_smul, empty a]
  have u : regular P.s σ p = g 1 := by dsimp only [g]; rw [one_mul,one_smul,one_smul]
  obtain ⟨_,b,c,_,d⟩ := frame_bg 0 (metric a).ready.pos
  change centerConn _ = -0 at b
  change lapse _ = 1 + 0 at c
  rw [u]
  constructor
  · have x := even_price j.conn.tape (fun _ h => (e _ h).1)
    rw [z,b,neg_zero,sub_zero] at x
    exact x.mono (by price [h.valid.lower])
  · have x := even_price j.lapse.tape (fun _ h => (e _ h).2.1)
    rw [z,c,add_zero] at x
    exact x.mono (by price [h.valid.lower])
  · intro t
    have m : Tape (-lumen) (slack k) (fun z => lamp (g z) t) :=
      ⟨fun z hz => (j.lamp.bell z hz).price t,
       fun _ a b => j.lamp.arc ⟨a,b,rfl⟩ t⟩
    have x := even_price m (fun _ h => congrFun (e _ h).2.2 t)
    rw [z,d,Pi.zero_apply,sub_zero] at x
    exact x.mono (by price [h.valid.lower])

end

end

/-! ## Vacuum equation

Off the FG wall the stamped residual equation is the physical one.
-/

open ZoomCalc Ext Ext.EE.Spot Wave Wave.Lab Echo Filter
open scoped Matrix

section
variable [Zoom]

def defect (Λ : K) (g : Field4) (x : KV 4) :=
  ricci g x + Λ • g x

variable {x : KV 4} {g h : Field4}

theorem defect_eq (e : g =ᶠ[nhdsZ x] h) (Λ) : defect Λ g x = defect Λ h x := by
  rw [defect, defect, ricci_eq e, spot e]

variable [Cal.ZoomTheory]

theorem defect_pull [EE.Theory] {f}
    (a : IsChartAt f x) (m : IsMetricAt g (f x)) (Λ) :
    defect Λ (pulled f g) x = pulled f (defect Λ g) x := by
  rw [defect, pulled_eq, a.ricci_pull m, ← pulled_eq, ← pulled_eq,
    pulled, pulled, pulled, defect, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]

variable [Collar.Theory]

omit [Collar.Theory] in
theorem conformal (m : IsMetricAt g x) {f} (a : Cal.nice f x) (n : f x ≠ (0:K)) :
    IsMetricAt (fun y => f y • g y) x :=
  ⟨m.nice.smul a,m.eventually_isSymm.mono (fun _ h => h.smul _),
    by rw [Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ n) m.det_ne⟩

variable [WAction.Theory]

theorem physical (z : kZ x ≠ 0) (m : IsMetricAt g x) :
    FG.res (vol g) g x = 0 ↔ defect 3 (WAction.phys kZ g) x = 0 := by
  have j : FG.res (vol g) g x =
      (kZ x ^ 4)⁻¹ • WAction.S kZ (vol g) g x := by
    have hz : Collar.z x ≠ 0 := z
    ext i j
    rw [FG.res, FG.stripM, Matrix.of_apply, FG.strip, ite_eq_right hz]
    rfl
  have nz : Cal.nice kZ x := Collar.nice_z x
  have h := WAction.Theory.interior (Fintype.card_fin 4) nz m z
  have u := h.phys_metric.isMetric
  rw [j, h.phys_S, ← WAction.vol_phys (Fintype.card_fin 4),
    smul_eq_zero_iff_right (inv_ne_zero (pow_ne_zero _ z)),
    smul_eq_zero_iff_right (pow_ne_zero _ z), density,
    u.density_zero_iff _ (isUnit_iff_ne_zero.mpr h.phys_metric.vol_ne),
    u.einstein_zero_iff (Fintype.card_fin 4), neg_smul,
    defect, add_eq_zero_iff_eq_neg, ricci]

theorem res_iff (z : ∀ᶠ y in nhdsZ x, kZ y ≠ 0)
    (e : h =ᶠ[nhdsZ x] fun y => kZ y ^ 2 • g y) (m : IsMetricAt g x) :
    FG.res (vol h) h x = 0 ↔ defect 3 g x = 0 := by
  have p := mem_of_mem_nhdsZ z
  have j : IsMetricAt h x :=
    (conformal m ((Collar.nice_z x).pow 2) (pow_ne_zero _ p)).congr e.symm
  have u : WAction.phys kZ h =ᶠ[nhdsZ x] g :=
    (z.and e).mono fun y h => by rw [WAction.phys,h.2,inv_smul_smul₀ (pow_ne_zero _ h.1)]
  rw [physical p j,defect_eq u]

end

variable [Request] [Design] [Block] [Loom]
variable [ArcTheory] [Cal.ZoomTheory] [ElemTheory] [Collar.ShiftAPI] [Hyp.ZoomAPI]
  [PaletteTheory] [Box.StepTheory] [Hyp.API] [BellTheory]
variable [EE.Theory] [Collar.Theory] [WAction.Theory]

-- Again group hypotheses

set_option linter.unusedSectionVars false

namespace Clear
variable {X R : Type} [Reps X R] {F : Family X}
  {v : ℝ} {σ : X → Speed} {g : X → LabTen}
  (h : Clear F v σ g) {a : X} {x : KV 4}
include h

theorem compact (hu : (a,x) ∈ (sky F).dom) (θ) :
    g a θ x = kZ x ^ 2 • centerMetric (g a) x := by
  rw [centerMetric, smul_inv_smul₀ (pow_ne_zero _ (tiny_z (sky_high h.valid hu)).low.ne_zero)]
  exact cloud_eq (h.valid.plan a hu.1) (h.metric.eval a hu.1) hu.2 θ

theorem at_iff (hu : (a,x) ∈ (sky F).dom) (ν θ) :
    Lab.res ν (g a) θ x = 0 ↔ defect 3 (centerMetric (g a)) x = 0 := by
  have b : ∀ᶠ y in nhdsZ x, (a,y) ∈ (sky F).dom :=
    (eventually_cloud (h.valid.plan a hu.1) hu.2).mono fun _ hy => ⟨hu.1,hy⟩
  exact res_iff (b.mono fun _ hy => (tiny_z (sky_high h.valid hy)).low.ne_zero)
    (b.mono fun _ hy => h.compact hy _) (h.physical hu)

theorem equation (w : Vac (σ a) (g a)) (hu : (a,x) ∈ (sky F).dom) :
    defect 3 (centerMetric (g a)) x = 0 :=
  (h.at_iff hu (σ a).ν 0).mp (w.res _ _ (Cloud.tube (h.valid.plan a hu.1) hu.2))

variable [SecNorm] [SolverOps] [SolverTheory]

theorem vacuum (l : 2 * reserve F.k ≤ v) (ha : a ∈ F.dom)
    (w : Vac (σ a) (g a)) : Vac (σ a) (polish (F.strip a) (g a)) := by
  have p := h.valid.plan a ha
  refine ⟨polish_clean p w.clean, fun θ x hx => ?_⟩
  by_cases c : Cloud (F.strip a) x
  · have hu : (a,x) ∈ (sky F).dom := ⟨ha,c⟩
    have hv := h.slip.mem hu
    apply ((h.polished l).at_iff hu _ _).mpr
    rw [defect_eq ((eventually_cloud p c).mono fun _ hy => h.center_eq ⟨ha,hy⟩),
      defect_pull (h.slip.chart hu) (h.physical hv), pulled, h.equation w hv, mul_zero, zero_mul]
  · exact (polish_res_out p c _ _ _).trans (w.res _ _ hx)

end Clear

/-! ## Assembly -/

variable [SecNorm] [SolverOps] [SolverTheory]
attribute [local instance] mkTidy

theorem fill {k v P σ p} (h : OpenDoor k v P σ p) :
    RegularFill k v P σ p (regular P.s σ p) := by
  have s := (white h).solver
  have e := s.solve_eqs (signal h)
  have g := green h.single
  have l := band h.single
  exact ⟨metric h, g.vacuum l (Set.mem_univ ()) e.1,
    (polish_mom h.valid σ _).trans e.2, s.drive (metric h), g.polish_centered l (Set.mem_univ ())⟩

theorem mkTidyTheory [PhasePaletteTheory] : TidyTheory where
  fill := fill
  empty h := by rw [empty h]; exact ⟨SameT.refl _,(white h).solver.bg_drive⟩
  response := response
  orbit h i e hr hp :=
    ⟨orbit h i e hr hp, drive_agree hr (orbit h i e hr hp)⟩
  family_metric := family_metric
  family_drive h := (green h).run.solver.drive (family_metric h)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.Bridge.mkTidyTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge
