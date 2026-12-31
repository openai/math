module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UltraHalo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Implicit
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Shell.Payments
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Shell

open scoped Names

open_stabilization_methods

open scoped Extensions.Matrix

/-!
# Ray occupancy of strong shell unions

Ml3 (finite-stop version), and input to Mn1.

* Compare a norm ray to a physical ray over a short interval.
* Two visits separated on that ray force alignment with a label,
  hence the physical ray approaches that site.
* The degree test now gives a count bound and we charge time per site.

-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
sb_fix_matrix

@[expose] public section
noncomputable section
open scoped SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Shell

open Set Filter SmoothBranching.Ultra SmoothBranching.Rig.Zoom Bench Dome Matrix
open SmoothBranching.Cyl hiding back
open SmoothBranching.Rig.Flight hiding age Cone
open Branching.Rig.Flight hiding age Cone
open SmoothBranching.Bichar hiding mom
open Optic SmoothBranching.Rig.Spaces MeasureTheory
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

-- Bundle the scale hypotheses for all lemmas.

set_option linter.unusedSectionVars false

/-! ## First-exit and Lipschitz lemmas -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma block {d : ℝ} (hd : 0 < d)
    {f f' : ℝ → E} (hf : f 0 = 0)
    (dh : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (f' t) t ∧ (‖f t‖ ≤ d → ‖f' t‖ ≤ d/2)) :
    ‖f 1‖ ≤ d := by
  let s := (fun t => ‖f t‖) ⁻¹' Iic d
  have c : IsClosed (s ∩ Icc 0 1) := by
    rw [inter_comm]
    have g : ContinuousOn (fun t => ‖f t‖) (Icc (0:ℝ) 1) :=
      fun _ ht => (dh _ ht).1.continuousAt.norm.continuousWithinAt
    exact g.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have h : 0 ∈ s := show ‖f 0‖ ≤ d by rw [hf,norm_zero]; exact hd.le
  refine c.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset h ?_ (right_mem_Icc.mpr zero_le_one)
  intro t ht hu
  have sub : Icc 0 t ⊆ Icc 0 1 := Icc_subset_Icc_right ht.2.le
  have m := (convex_Icc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun _ hr => (dh _ (sub hr)).1.hasDerivWithinAt)
    (fun _ hr => (dh _ (sub hr)).2 (hu hr)) (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
  rw [hf,sub_zero,sub_zero,Real.norm_of_nonneg ht.1] at m
  apply mem_nhdsWithin_of_mem_nhds
  apply (dh t ⟨ht.1,ht.2.le⟩).1.continuousAt.norm
  exact Iic_mem_nhds (by nlinarith only [hd,m,ht.2])

lemma stop {β : Budget} {f f' : Hy (ℝ → E)} {d s t : Hy ℝ}
    (ds : Ev (f s = 0)) (dt : t-s ≺[β] 1) (hd : Ev (0 < d))
    (dh : ∀ q : Hy ℝ, Ev (q ∈ uIcc s t) →
      Ev (HasDerivAt f (f' q) q) ∧ (Ev (‖f q‖ ≤ d) → ‖f' q‖ ≲[β] d)) :
    Ev (‖f t‖ ≤ d) := by
  have g : Ev (∀ q ∈ uIcc s t,
      HasDerivAt f (f' q) q ∧ (‖f q‖ ≤ d → ‖(t-s) • f' q‖ ≤ d/2)) := by
    simp only [ev_forall,ev_imp,ev_and,norm_smul]
    exact fun q h => ⟨(dh q h).1,fun m => by ugrow [dt,hd,(dh q h).2 m]⟩
  filter_upwards [ds,hd,g] with _ h p hh
  let L : ℝ → ℝ := AffineMap.lineMap s t
  have b : ‖(f ∘ L) 1‖ ≤ d := by
    refine block (f' := fun q => (t-s) • f' (L q)) p (by simpa [L]) ?_
    intro q hq
    have k := hh (L q) (by rw [←segment_eq_uIcc,segment_eq_image_lineMap]; exact ⟨q,hq,rfl⟩)
    exact ⟨k.1.scomp q AffineMap.hasDerivAt_lineMap,k.2⟩
  simpa [L] using b

lemma speed {β : Budget} {f f' : Hy (ℝ → E)} {s t : Hy ℝ}
    (dh : ∀ q : Hy ℝ, Ev (q ∈ uIcc s t) →
      Ev (HasDerivAt f (f' q) q) ∧ ‖f' q‖ ≲[β] 1) :
    ‖f t - f s‖ ≲[β] t-s := by
  obtain ⟨C,c,p,b⟩ := β.uniform (· ∈ uIcc s t) (fun q => ‖f' q‖) (fun _ => 1)
    (fun q h => (dh q h).2)
  have d : Ev (∀ q ∈ uIcc s t, HasDerivAt f (f' q) q) :=
    ev_forall.mpr fun q => ev_imp.mpr fun h => (dh q h).1
  have u : Ev (‖f t-f s‖ ≤ C * ‖t-s‖) := by
    filter_upwards [d,b] with _ d b
    exact (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun _ h => (d _ h).hasDerivWithinAt) (by simpa using b) left_mem_uIcc right_mem_uIcc
  ugrow [u,β.bound_one.mpr c]

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma mac_lip {a x y : Hy E} (h : NearStd 2 a x) (f : E → F)
    (hf : Ev (ContDiffAt ℝ 1 f a)) (hy : ‖y-x‖ ≺[mac] 1) :
    ‖f y-f x‖ ≲[mac] ‖y-x‖ := by
  refine lip_of_halo_jet (fun z hz => ?_) hy
  have u : NearStd 2 a z := h.of_close (by simpa [dist_eq_norm] using hz)
  exact (u.nearJet (.const 1) (.const f) (by simpa using hf)).jet

lemma prod_norms (a : Hy (E × F)) :
    Ev (‖a.1‖ ≤ ‖a‖ ∧ ‖a.2‖ ≤ ‖a‖ ∧ ‖a‖ ≤ ‖a.1‖ + ‖a.2‖) :=
  .of_forall ⟨le_max_left _ _,le_max_right _ _,max_le
    (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))⟩

end

/-! ## A smooth symbol for the ODE -/

abbrev MatGrad := V 4 →L[ℝ] Mat 4 4
abbrev Input := (Mat 4 4 × V 3) × MatGrad
abbrev State := V 4 × V 3

def symbol (u : Input) : State :=
  (tang u.1.1 u.1.2, fun i =>
    -fderiv ℝ (fun z : Mat 4 4 × V 3 => ham z.1 z.2) u.1 (u.2 (tx 0 (Pi.single i 1)),0))

lemma cd_symbol {m : Mat 4 4} {p : V 3} {g : MatGrad}
    (hm : Sliced m) (hp : p ≠ 0) :
    ContDiffAt ℝ 1 symbol ((m,p),g) := by
  unfold symbol
  apply ContDiffAt.prodMk
  · exact (cd_tang hm hp).comp (f := Prod.fst) ((m,p),g) contDiffAt_fst
  apply contDiffAt_pi.mpr
  intro i
  exact ((((cd_ham hm hp).fderiv_right le_rfl).comp ((m,p),g) contDiffAt_fst).clm_apply
    ((contDiffAt_snd.clm_apply contDiffAt_const).prodMk contDiffAt_const)).neg

def drive (g : Met) (c : ℝ) (x : V 4) (p : V 3) : State :=
  (tang (g x) p,c • force g x p)

lemma driven {g : Met} {x : V 4} {p : V 3}
    (h : Regular g x) (hp : p ≠ 0) (c : ℝ) :
    drive g c x p = symbol ((g x,p), c • fderiv ℝ g x) := by
  let D := fderiv ℝ (fun z : Mat 4 4 × V 3 => ham z.1 z.2) (g x,p)
  have df := (cd_ham (n:=1) h.sliced hp).differentiableAt (by simp)
  have e := df.hasFDerivAt.comp x
    ((h.cd.differentiableAt (by decide)).hasFDerivAt.prodMk (hasFDerivAt_const p x))
  refine Prod.ext rfl (funext fun i => ?_)
  let u : V 3 := Pi.single i 1
  have a : force g x p i = -D (fderiv ℝ g x (tx 0 u),0) := by
    calc
      _ = force g x p ⬝ᵥ u := by simp [u]
      _ = _ := by
        rw [force_dot]
        exact congrArg Neg.neg (DFunLike.congr_fun e.fderiv (tx 0 u))
  change c * force g x p i = -D ((c • fderiv ℝ g x) (tx 0 u),0)
  rw [a,mul_neg,← smul_eq_mul,← map_smul]
  simp

lemma symbol_lip {m : Hy (Mat 4 4)} {p : Hy (V 3)} {g : Hy MatGrad}
    (hm : Temper m) (hp : ‖p‖ ≐[mac] 1) (hg : ‖g‖ ≲[mac] 1)
    {i : Hy Input} (hi : ‖i-((m,p),g)‖ ≺[mac] 1) :
    ‖symbol i - symbol ((m,p),g)‖ ≲[mac] ‖i-((m,p),g)‖ := by
  obtain ⟨K,s,e⟩ := hm
  obtain ⟨m',h',nm⟩ := NearStd.of_compact s e.right.left e.left
  obtain ⟨p',np⟩ := NearStd.of_bounded hp.1
  obtain ⟨g',ng⟩ := NearStd.of_bounded hg
  have b := np.close
  simp only [dist_eq_norm] at b
  have ne : Ev (‖p'‖ ≠ 0) := by
    have : Ev (‖p‖ ≤ ‖p-p'‖ + ‖p'‖) := .of_forall (norm_le_norm_sub_add ..)
    ugrow [b,hp,this]
  refine mac_lip ((nm.prod np).prod ng) symbol ?_ hi
  filter_upwards [e,h',ne] with _ e h ne
  exact cd_symbol (e.2.2 _ h) (norm_ne_zero_iff.mp ne)

/-! ## Metric estimates in the interior -/

variable [Zoom] [Depth] [Bench] [Scene] [Early] [Slow] [Brief] [Deep]
  {g : Hy Fabric} {n : Hy ℤ} {x y : Hy (V 4)} {p : Hy (V 3)}

def Inside (x : Hy (V 4)) :=
  ∀ y : Hy (V 4), ‖y-x‖ ≺[mac] 1 → Ev (y ∈ interior ringSet)

lemma inside {K : Set (V 4)} (hc : IsCompact K) (hs : K ⊆ interior ringSet)
    (hx : Ev (x ∈ K)) : Inside x := by
  obtain ⟨d,p,u⟩ := hc.exists_thickening_subset_open isOpen_interior hs
  intro y hy
  have h : Ev (dist y x < d) := by simp only [dist_eq_norm]; ugrow [hy,p]
  exact (hx.and h).mono fun ⟨g,l⟩ => u (Metric.mem_thickening_iff.mpr ⟨x,g,l⟩)

lemma still (x : Hy (V 4)) : ‖x-x‖ ≺[mac] 1 := by simp only [sub_self,norm_zero]; ugrow []

lemma Inside.move (h : Inside x) (m : ‖y-x‖ ≺[subp] 1) : Inside y :=
  fun z k => h z (by ugrow [k,m,tri z y x,mac_subp])

lemma Inside.ann (h : Inside x) : Ev (x ∈ ringSet) :=
  (h _ (still x)).mono fun e => interior_subset e

lemma real_halo (h : Inside x) (n : Hy ℤ) :
    HaloJet mac 1 1 (recenter n gph) x where
  pos := by ugrow []
  solo k :=
    have e := (h _ k).mono fun e => interior_subset e
    recentered e (by ugrow []) ((cd_iff_raw.mp good.fair.norm).2 _ (ann_ne n e))

lemma tor_gap (hg : Like kit g) (h : Inside x)
    (reg : Ev (Regular (torus g n) x)) :
    ‖torus g n x - recenter n gph x‖ ≲[poly] r ∧
      ‖fderiv ℝ (torus g n) x - fderiv ℝ (recenter n gph) x‖ ≲[poly] r := by
  have j : Solo poly r 1 (recenter n (met g-gph)) x := by
    apply recentered h.ann (by ugrow [])
    change Solo _ _ (1*_) _ _
    simp only [one_mul]
    exact met_close hg (ann_ne n h.ann)
  have eq : Ev (torus g n - recenter n gph =ᶠ[𝓝 x] recenter n (met g-gph)) := by
    filter_upwards [h _ (still x)] with _ e
    filter_upwards [mem_interior_iff_mem_nhds.mp e] with y ey
    rw [Pi.sub_apply,torus,torMet_eq _ _ ey]
    rfl
  constructor
  · exact (Budget.Bound.trans (.of_ev_eq (eq.mono fun e =>
      congrArg norm e.self_of_nhds)) j.val)
  have d := (solo_der j (by ugrow [])).val
  simp only [div_one] at d
  refine Budget.Bound.trans (.of_ev_eq ?_) d
  filter_upwards [eq,reg,(real_halo h n).diff (still x)] with _ e f g'
  rw [← fderiv_sub (f.cd.differentiableAt (by decide)) g', e.fderiv_eq]

abbrev slitWidth : Hy ℝ := sep ^ 30

lemma slit_tick : Ev (0 < slitWidth) ∧ slitWidth ≺[subp] 1 ∧ 1 ≲[poly] slitWidth := by
  unfold slitWidth
  ugrow [clear_tick]

lemma drive_compare (hg : Like kit g) (h : Inside x) {p' : Hy (V 3)}
    (hp : ‖p‖ ≐[mac] 1)
    (real : Ev (Regular gph (dy n x) ∧ p ≠ 0))
    (tor : Ev (Regular (torus g n) y ∧ p' ≠ 0))
    (gap : Ev (‖(y,p')-(x,p)‖ ≤ slitWidth)) :
    ‖drive (torus g n) 1 y p' - drive gph (2^n) (dy n x) p‖ ≲[subp] slitWidth := by
  let a : Hy Input := ((recenter n gph x,p), fderiv ℝ (recenter n gph) x)
  let z : Hy Input := ((torus g n y,p'), fderiv ℝ (torus g n) y)
  have e : ‖y-x‖ ≺[subp] 1 := by ugrow [prod_norms ((y,p')-(x,p)),gap,slit_tick]
  have em : ‖y-x‖ ≺[mac] 1 := by ugrow [e,mac_subp]
  have k := real_halo h n
  have m : ‖z-a‖ ≲[subp] slitWidth := by
    have d := tor_gap hg (h.move e) tor.left
    ugrow [prod_norms (z-a), prod_norms (z-a).1, prod_norms ((y,p')-(x,p)),
      tri (torus g n y) (recenter n gph y) (recenter n gph x), d, k.lip em, k.der.lip em,
      tri (fderiv ℝ (torus g n) y) (fderiv ℝ (recenter n gph) y) (fderiv ℝ (recenter n gph) x),
      mac_subp,subp_poly,r_tiny,slit_tick,gap]
  have b : ‖symbol z-symbol a‖ ≲[mac] ‖z-a‖ :=
    symbol_lip (m := recenter n gph x) (temp (ann_ne n h.ann)) hp
      (by ugrow [(k.der.solo (still x)).val]) (by ugrow [m,mac_subp,slit_tick])
  refine Budget.Bound.trans (.of_ev_eq ?_) ((b.mono mac_subp).trans m)
  filter_upwards [real,tor] with _ r t
  have eq : fderiv ℝ (recenter n gph) x = _ := fderiv_comp_smul (f:=gph) (2^n)
  unfold z a
  rw [driven t.1 t.2,one_smul,driven r.1 r.2,eq]
  rfl

/-! ## The physical short ray in recentered coordinates -/

abbrev stroke : Hy (ℤ → V 4 → V 3 → ℝ → V 4) :=
  fun n x p q => dy (-n) (pos gph (dy n x) p (2^n*q))
abbrev ink : Hy (ℤ → V 4 → V 3 → ℝ → V 3) :=
  fun n x p q => Flight.mom gph (dy n x) p (2^n*q)

structure Line (n : Hy ℤ) (x : Hy (V 4)) (p : Hy (V 3)) : Prop where
  safe : Inside x
  unit : Ev (rad p = 1)

variable [TrailTheory] {q s t : Hy ℝ}

namespace Line

variable (l : Line n x p)
include l

lemma short (hq : q-x 0 ≺[subp] 1) :
    Ev (Reach gph (dy n x) p (2^n*q)) ∧ Inside (stroke n x p q) ∧
    ‖ink n x p q‖ ≐[mac] 1 := by
  let c : Hy ℝ := ((2:ℝ)^n)⁻¹
  have a := scale n l.safe.ann
  have hop : Hop subp gph (dy n x) (c • p) (dy n x 0) :=
    (good.fair.air.mono mac_subp).atStart (by
      simp only [rad_smul,c]; ugrow [a,l.unit])
  have k : (2^n*q - dy n x 0) ≺[subp] rad (dy n x) := by
    change _ - 2^n * x 0 ≺[subp] _
    simp only [← mul_sub]
    ugrow [a,hq]
  have h := hop.follow_near (x' := dy n x) (p' := c • p) (q' := 2^n*q)
    (by simp only [sub_self,norm_zero]; ugrow [a])
    (by simp only [sub_self,norm_zero]; ugrow [a]) (by simpa only [radius_start])
  simp only [radius_start,pos_start,mom_start] at h
  have cp : Ev (0 < c) := by unfold c; ugrow [a]
  have j : Ev (‖pos gph (dy n x) (c • p) (2^n*q)-dy n x‖ = 2^n*‖stroke n x p q-x‖ ∧
      ‖Flight.mom gph (dy n x) (c • p) (2^n*q)-c • p‖ = |c| * ‖ink n x p q - p‖) := by
    filter_upwards [cp,dy_gap n (stroke n x p q) x] with _ cp g
    rw [pos_smul cp,← g,stroke,dy_dy_neg,mom_smul cp,← smul_sub,norm_smul]
    exact ⟨rfl,rfl⟩
  refine ⟨((hop.short k).reach.and cp).mono (fun ⟨g,h⟩ => (reach_smul h).mp g),
    l.safe.move (by ugrow [h.1,j,a]), ?_⟩
  have i : ‖ink n x p q-p‖ ≺[mac] rad p := by
    have cc : c ≐ 1/2^n := by unfold c; ugrow []
    ugrow [h.2,j,a,l.unit,cc,mac_subp]
  ugrow [Hop.change_rad i,l.unit,Hop.radial (ink n x p q)]

lemma start : Ev (stroke n x p (x 0) = x ∧ ink n x p (x 0) = p) := by
  apply Eventually.of_forall
  intro
  unfold stroke ink
  rw [show (2^n*x 0) = dy n x 0 from rfl,pos_start,mom_start,dy_neg_dy]
  exact ⟨rfl,rfl⟩

lemma deriv (hq : q-x 0 ≺[subp] 1) :
    Ev (HasDerivAt (fun t => (stroke n x p t, ink n x p t))
      (drive gph (2^n) (dy n (stroke n x p q)) (ink n x p q)) q ∧
      Regular gph (dy n (stroke n x p q)) ∧ ink n x p q ≠ 0) := by
  filter_upwards [(l.short hq).1] with _ h
  unfold stroke ink
  rw [dy_dy_neg]
  refine ⟨HasDerivAt.prodMk ?_ ?_,h.reverse.regular,h.reverse.nonzero⟩
  · refine ((h.deriv.scomp q (show HasDerivAt (fun q : ℝ => 2^n*q) (2^n) q by
      simpa using (hasDerivAt_id' q).const_mul ((2:ℝ)^n))).const_smul
        ((2:ℝ)^(-n))).congr_deriv ?_
    rw [_root_.zpow_neg,inv_smul_smul₀ (by positivity)]
  exact HasDerivAt.scomp q (g₁ := Flight.mom gph (dy n x) p) h.lives.deriv.snd
    (show HasDerivAt (fun q : ℝ => 2^n*q) (2^n) q by
    simpa using (hasDerivAt_id' q).const_mul ((2:ℝ)^n))

end Line

lemma between (h : Ev (q ∈ uIcc s t)) : q-s ≲ t-s := by
  ugrow [h.mono fun g => abs_sub_le_of_uIcc_subset_uIcc (uIcc_subset_uIcc_left g)]

lemma steps (x y z : Hy ℝ) : Ev (x-z = x-y+(y-z)) :=
  .of_forall (sub_add_sub_cancel ..).symm

namespace Line

variable (l : Line n x p)
include l

lemma dstroke (hq : q-x 0 ≺[subp] 1) :
    Ev (HasDerivAt (stroke n x p) (tang (gph (dy n (stroke n x p q))) (ink n x p q)) q) :=
  (l.deriv hq).mono fun g => g.1.fst

lemma shift (hs : s-x 0 ≺[subp] 1) (dt : t-s ≺[subp] 1) :
    ‖stroke n x p t-stroke n x p s‖ ≲[subp] t-s := by
  refine speed (f' := fun q => tang (gph (dy n (stroke n x p q))) (ink n x p q))
    fun q hq => ?_
  have e : q-x 0 ≺[subp] 1 := by ugrow [hs,dt,between hq,steps q s (x 0)]
  refine ⟨l.dstroke e,?_⟩
  have h := (temp (ann_ne n (l.short e).2.1.ann)).coercive
    (tang (gph (dy n (stroke n x p q))) (ink n x p q))
  simp only [tang_time] at h
  ugrow [h,(l.deriv e).mono fun g => tang_null g.2.1.sliced g.2.2,mac_subp]

lemma compare (hg : Like kit g) (hq : q-x 0 ≺[subp] 1)
    (tor : Ev (Lives (torus g n) (x 0) (sp x,p) q)) :
    ‖pos (torus g n) x p q-stroke n x p q‖ ≲[subp] slitWidth := by
  let err : Hy (ℝ → State) := fun t =>
    (pos (torus g n) x p t,Flight.mom (torus g n) x p t)-(stroke n x p t,ink n x p t)
  have e : Ev (err (x 0) = 0) := l.start.mono fun h => by
    unfold err; rw [pos_start,mom_start,h.1,h.2,sub_self]
  suffices b : Ev (‖err q‖ ≤ slitWidth) by
    change ‖(err q).1‖ ≲[subp] _
    ugrow [prod_norms (err q),b]
  refine stop (f' := fun t =>
    drive (torus g n) 1 (pos (torus g n) x p t) (Flight.mom (torus g n) x p t) -
      drive gph (2^n) (dy n (stroke n x p t)) (ink n x p t)) e hq slit_tick.1 fun t ht => ?_
  have h : t-x 0 ≺[subp] 1 := by ugrow [between ht,hq]
  have d := l.deriv h
  have vt := (tor.and ht).mono fun ⟨g,h⟩ => g.sub h
  refine ⟨?_,drive_compare hg (l.short h).2.1 (l.short h).2.2 d.right (vt.mono Lives.finish)⟩
  filter_upwards [d,vt] with _ d vt
  refine HasDerivAt.sub ?_ d.1
  rw [drive,one_smul]
  exact HasDerivAt.prodMk vt.base_deriv vt.deriv.snd

end Line

abbrev atRay (g : Spaces.Coeff) (s : ℝ) (e : Phase) (t : ℝ) :=
  tx t (ray g s e t).1

lemma shadow (hg : Like kit g) {e : Hy Phase}
    (l : Ev (Lives (torus g n) s e t)) (h : Inside (atRay (torus g n) s e t)) :
    ∃ p : Hy (V 3), Line n (atRay (torus g n) s e t) p ∧
      ∀ q : Hy ℝ, Ev (Lives (torus g n) s e q) → q-t ≺[subp] 1 →
        ‖atRay (torus g n) s e q-stroke n (atRay (torus g n) s e t) p q‖ ≲[subp] slitWidth := by
  let x : Hy (V 4) := atRay (torus g n) s e t
  let v : Hy (V 3) := (ray (torus g n) s e t).2
  have k : Line n x (dir v) := ⟨h,l.mono fun g => rad_dir g.finish.2⟩
  refine ⟨_,k,fun q w dt => ?_⟩
  have u : Ev (Lives (torus g n) (x 0) (sp x,dir v) q ∧
      atRay (torus g n) s e q = pos (torus g n) x (dir v) q) := by
    filter_upwards [l,w] with _ l w
    have p := inv_pos.mpr (rad_pos_iff.mpr l.finish.2)
    rw [dir,pos_smul p,pos]
    rw [show x 0 = t from rfl]
    simp only [x,v,atRay,sp_tx,Prod.mk.eta,l.comp w]
    exact ⟨(lives_rescale p).mpr (l.changeStart w), trivial⟩
  refine Budget.Bound.trans (.of_ev_eq ?_) (k.compare hg dt u.left)
  exact u.right.mono fun eq => congrArg (fun z => ‖z-stroke n x (dir v) q‖) eq

/-! ## Tracing sites -/

variable {i : Hy Lift}

def Traces : Hy (V 4 → V 3 → Lift → Prop) :=
  fun x p i =>
    kit.has i ∧ ∃ q, Reach gph x p q ∧ Around sep (site i) (pos gph x p q)

lemma traced (hw : weak = false) (x : Hy (V 4)) (p : Hy (V 3)) :
    ∃ S : Hy (Finset Lift), S.card ≲[subp] 1 ∧ Ev (∀ i, Traces x p i → i ∈ S) := by
  by_cases t : Ev (∃ i, Traces x p i)
  · obtain ⟨i,h⟩ := ev_exists.mp t
    obtain ⟨S,b,c⟩ := neighbors i
    refine ⟨insert i S,?_,?_⟩
    · have e : Ev (0 ≤ ((insert i S).card:ℝ) ∧ ((insert i S).card:ℝ) ≤ S.card + 1) :=
        .of_forall ⟨Nat.cast_nonneg _,by exact_mod_cast Finset.card_insert_le ..⟩
      ugrow [b,e]
    · filter_upwards [h,c] with _ hi c j hj
      by_cases he : i = j
      · exact Finset.mem_insert.mpr (.inl he.symm)
      obtain ⟨ii,s,a,v⟩ := hi
      obtain ⟨jj,t,g,w⟩ := hj
      refine Finset.mem_insert_of_mem (c j ⟨hw,ii,jj,he,_,v,_,t,a.changeStart g,?_⟩)
      rwa [a.pos_go g]
  exact ⟨∅, by simp only [Finset.card_empty,Nat.cast_zero]; ugrow [],
    (ev_not.mpr t).mono fun h i e => (h ⟨_,e⟩).elim⟩

variable {h : Hy Half}

lemma Strike.aligns_dir (c : Strike i h y) (hp : ‖p‖ ≐[subp] 1) :
    ‖dir p-dir (arrived i h y)‖^2 ≲[subp] κ i h y ⬝ᵥ tang (gph y) p := by
  let u : Hy (V 4) := wav (gph y) p
  have m := c.arrow.field_ok
  have b : Arrow (gph y) u := Arrow.of_wav m hp
  have ne : Ev (p ≠ 0) := (show Ev (‖p‖ ≠ 0) by ugrow [hp]).mono norm_ne_zero_iff.mp
  refine Budget.Bound.trans (.of_ev_eq ?_) ((c.arrow.cross b).trans ?_)
  · exact c.direction.mono fun e => by unfold u; rw [e,sp_wav,norm_sub_rev]
  · have g : Ev (bil (gph y)⁻¹ (κ i h y) u =
        -rate (gph y) u * (κ i h y ⬝ᵥ tang (gph y) p)) := by
      filter_upwards [m.sliced,ne] with _ hm hp
      unfold bil rate u
      rw [raise_wav hm hp,dotProduct_smul,Pi.smul_apply,tang_time,smul_eq_mul,
        smul_eq_mul,mul_one,neg_neg]
    ugrow [b.positive,g]

lemma Strike.traces (c : Strike i h y) (hw : weak = false) (hp : ‖p‖ ≐[subp] 1)
    (thin : d i y ≺[subp] sep)
    (z : κ i h y ⬝ᵥ tang (gph y) p ≲[subp] sep^4) :
    Ev (Traces y p i) := by
  have turn := c.reverse.turn (e := sep^2) (by ugrow [clear_tick]) (p' := p)
    ((show Ev (‖p‖ ≠ 0) by ugrow [hp]).mono norm_ne_zero_iff.mp) (by ugrow [c.aligns_dir hp,z])
  let g : Hy (V 4) := birth i h y
  let v : Hy (V 4) := pos fph y p (g 0)
  have e : ‖v-g‖ ≲[subp] sep^2 * rad g := by
    refine Budget.Bound.trans (.of_ev_eq ?_) (turn.2.1.trans ?_)
    · exact c.reverse_hit.mono fun r => congrArg (fun w => ‖v-w‖) r.symm
    · ugrow [c.reverse_radius]
  have j : Ev (Around sep (site i) v) := by
    unfold Around
    have b := birth_small ⟨c.toSeat,thin⟩ c.cone
    ugrow [e,b.1,b.2.1,tri v g (site i),c.spos,clear_tick,mac_subp]
  have eq : Ev (fph = gph) := (good.fake_eq hw).mono fun e => congrArg met e
  filter_upwards [c.has,j,eq,turn.1] with _ h j eq t
  refine ⟨h,g 0,?_⟩
  rw [←eq]
  exact ⟨t,j⟩

namespace Line

variable (l : Line n x p)
include l

lemma records (hq : q-x 0 ≺[subp] 1)
    (a : Ev (Traces (dy n (stroke n x p q)) (ink n x p q) i)) :
    Ev (Traces (dy n x) p i) := by
  filter_upwards [a,(l.short hq).1] with _ a e
  rw [stroke,dy_dy_neg] at a
  obtain ⟨h,t,g,j⟩ := a
  refine ⟨h,t,e.trans g,?_⟩
  rwa [←e.pos_go (e.trans g)]

lemma ink_read (hq : q-x 0 ≺[subp] 1)
    (c : Strike i h (dy n (stroke n x p q))) :
    Ev (HasDerivAt (fun q => stamp n i h (stroke n x p q))
      (2^n * ((κ i h (dy n (stroke n x p q)) ⬝ᵥ
        tang (gph (dy n (stroke n x p q))) (ink n x p q)) /
        rad (dy n (stroke n x p q)))) q) := by
  filter_upwards [c.stamp_cd,l.dstroke hq,c.dot
    (tang (gph (dy n (stroke n x p q))) (ink n x p q))] with _ cd k v
  refine (((cd.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt q k).congr_deriv ?_
  rw [← v]
  unfold stamp dy
  rw [fderiv_comp_smul]
  rfl

end Line

lemma mean {f f' : Hy (ℝ → ℝ)} (lt : Ev (s < t))
    (hf : ∀ q : Hy ℝ, Ev (q ∈ uIcc s t) → Ev (HasDerivAt f (f' q) q)) :
    ∃ q : Hy ℝ, Ev (q ∈ uIcc s t) ∧ Ev (f' q = (f t-f s)/(t-s)) := by
  have h : Ev (∀ q ∈ uIcc s t, HasDerivAt f (f' q) q) :=
    ev_forall.mpr fun q => ev_imp.mpr (hf q)
  suffices e : Ev (∃ q ∈ uIcc s t, f' q = (f t-f s)/(t-s)) by
    simpa only [ev_exists,ev_and] using e
  filter_upwards [h,lt] with _ h k
  rw [uIcc_of_le k.le] at h ⊢
  obtain ⟨q,g,u⟩ := exists_hasDerivAt_eq_slope f f' k
    (fun _ hx => (h _ hx).continuousAt.continuousWithinAt)
    (fun _ hx => h _ (Ioo_subset_Icc_self hx))
  exact ⟨q,Ioo_subset_Icc_self g,u⟩

/-- A narrow shell visit in coordinates of the physical ray. -/
structure Dot (n : Hy ℤ) (x : Hy (V 4)) (p : Hy (V 3)) (i : Hy Lift)
    (L s : Hy ℝ) : Prop extends Line n x p where
  close : s-x 0 ≺[subp] 1
  seat : Seat i (dy n (stroke n x p s))
  age : R i (dy n (stroke n x p s)) ≲[subp] |L| + slitWidth
  width : d i (dy n (stroke n x p s)) ≲[subp] slitWidth

variable {L D : Hy ℝ}

lemma grain_dot (l : Line n x p) (dt : s-x 0 ≺[subp] 1)
    (a : Grain n i D L y) (size : D ≲[subp] slitWidth)
    (h : ‖stroke n x p s-y‖ ≲[subp] slitWidth) :
    Dot n x p i L s := by
  have k := scale n a.annulus
  have d := dy_gap n (stroke n x p s) y
  have j : ‖dy n (stroke n x p s)-dy n y‖ ≺[subp] rad (dy n y) := by
    ugrow [slit_tick,k,d,h]
  exact ⟨l,dt,a.seat.shift j,by ugrow [a.seat.sizes j,d,k,h,a.age,slit_tick],
    by ugrow [a.seat.sizes j,d,k,h,a.width,size]⟩

lemma width_eq : Ev (slitWidth = sep^30) := .of_forall rfl

namespace Dot

variable (c : Dot n x p i L s)
  (no : ¬ Ev (Traces (dy n x) p i))
include c no

lemma gap : sep ≲[subp] R i (dy n (stroke n x p s)) := by
  by_contra h
  let a : Hy (V 4) := dy n (stroke n x p s)
  have u : Ev (Around sep (site i) a) := by
    unfold Around
    ugrow [c.seat.loc,c.seat.spos,h,clear_tick,radius_diff (site i) a,c.seat.ticks,
      swapn a (site i)]
  apply no
  filter_upwards [c.seat.has,(c.short c.close).1,u] with _ hi k t
  exact ⟨hi,_,k,by simpa only [a,stroke,dy_dy_neg] using t⟩

lemma long : sep ≲[subp] L := by ugrow [c.gap no,c.age,clear_tick,width_eq]

lemma repeated (hw : weak = false) (b : Dot n x p i L t)
    (lt : Ev (s < t)) (high : t-s ≲[subp] sep^6) (low : sep^9 ≲[subp] t-s) :
    False := by
  let a : Hy (ℝ → V 4) := fun q => dy n (stroke n x p q)
  have k := scale n (c.short c.close).2.1.ann
  have g := c.gap no
  have slim : d i (a s) ≺ R i (a s) := by ugrow [c.width,g,width_eq,clear_tick]
  obtain ⟨h,hc⟩ := c.seat.strike slim
  have along (q : Hy ℝ) (hq : Ev (q ∈ uIcc s t)) :
      (q-x 0 ≺[subp] 1) ∧ Strike i h (a q) ∧ d i (a q) ≺[subp] sep := by
    have u : q-s ≺[subp] sep := by ugrow [high,between hq,clear_tick]
    have d : ‖a q-a s‖ ≺[subp] sep * rad (a s) := by
      ugrow [u,dy_gap n (stroke n x p q) (stroke n x p s),k,
        c.shift c.close (t:=q) (by ugrow [u,clear_tick])]
    have w := c.seat.sizes (y:=a q) (by ugrow [d,clear_tick])
    exact ⟨by ugrow [u,clear_tick,c.close,steps q s (x 0)],
      hc.local_strike slim (by ugrow [d,g]),
      by ugrow [w,c.width,d,width_eq,clear_tick,k]⟩
  have end_label := (along t (.of_forall right_mem_uIcc)).2.1.label_size
  obtain ⟨q,j,e⟩ := mean
    (f := fun q => σ i h (a q))
    (f' := fun q => 2^n * ((κ i h (a q) ⬝ᵥ tang (gph (a q)) (ink n x p q))/rad (a q)))
    lt (fun q j => c.ink_read (along q j).1 (along q j).2.1)
  obtain ⟨dt,z,v⟩ := along q j
  have w := (c.short dt).2
  refine no (c.records dt (z.traces hw (by ugrow [w.2,mac_subp]) v ?_))
  ugrow [scale n w.1.ann,e,hc.label_size,end_label,c.width,b.width,width_eq,clear_tick,low]

end Dot

/-! ## Heavy visits -/

variable {F : Hy (Set ℝ)}

lemma Heavy.double (h : Heavy subp volume.real (sep^9) F) :
    ∃ s t : Hy ℝ, Ev (s ∈ F) ∧ Ev (t ∈ F) ∧ Ev (s < t) ∧ sep^9 ≲[subp] t-s := by
  obtain ⟨s,hs⟩ := h.point
  obtain ⟨t,ht,g⟩ := h.spread s
  by_cases k : Ev (s < t)
  · exact ⟨s,t,hs,ht,k,by ugrow [g]⟩
  · exact ⟨t,s,ht,hs,by ugrow [k,g],by ugrow [g,rev s t]⟩

lemma single_dot (hw : weak = false) (h : Heavy subp volume.real (sep^2) F)
    (dots : ∀ s : Hy ℝ, Ev (s ∈ F) → Dot n x p i L s ∧ s ≲[subp] 1) :
    Ev (Traces (dy n x) p i) := by
  by_contra no
  obtain ⟨W,wf,u,dt⟩ := h.grid (s := sep^6) (q := sep^9)
    (fun s => s) (fun _ hs => (dots _ hs).2)
    (by ugrow [h.high,clear_tick])
  obtain ⟨s,t,hs,ht,lt,low⟩ := u.double
  exact (dots s (wf hs)).1.repeated no hw (dots t (wf ht)).1 lt
    (by ugrow [dt t s ht hs]) low

lemma slots_cost (n : Hy ℤ) : (slots n).card ≲[subp] sep⁻¹ := by
  unfold sep Kit.clearance
  rw [show (10 ^ 6 : ℕ) = 1000000 from rfl]
  ugrow [slot_count n,count_tick,b_tick]

lemma label_times {β : Budget} {w : Hy ℝ}
    (h : Heavy β volume.real w F) (S : Hy (Finset Lift)) (c : S.card ≲[β] 1)
    (tag : Hy (ℝ → Lift))
    (inc : ∀ q : Hy ℝ, Ev (q ∈ F) → Ev (tag q ∈ S))
    (span : ∀ q : Hy ℝ, Ev (q ∈ F) → ∀ i : Hy Lift, Ev (tag q = i) →
      q-dy (-n) (site i) 0 ≲[β] w) :
    False := by
  obtain ⟨i,W,_,wf,g,s⟩ := h.label S c tag inc
  exact g.false (volume_span (fun q e => span q (wf e) i (s q e)))

lemma many_dots {w : Hy ℝ} (hw : weak = false) (size : L ≲[subp] w)
    (h : Heavy subp volume.real w F) (tag : Hy (ℝ → Lift))
    (inc : ∀ q : Hy ℝ, Ev (q ∈ F) → Ev (tag q ∈ slots n))
    (b : ∀ q : Hy ℝ, Ev (q ∈ F) → q ≲[subp] 1)
    (dots : ∀ q : Hy ℝ, Ev (q ∈ F) → ∀ i : Hy Lift, Ev (tag q = i) → Dot n x p i L q)
    (span : ∀ q : Hy ℝ, Ev (q ∈ F) → ∀ i : Hy Lift, Ev (tag q = i) →
      q-dy (-n) (site i) 0 ≲[subp] w) :
    False := by
  obtain ⟨S,c,m⟩ := traced hw (dy n x) p
  obtain ⟨W,wf,g,t|no⟩ := h.either (fun q => Traces (dy n x) p (tag q))
  · exact label_times g S c tag
      (fun _ e => (m.and (t e)).mono fun ⟨g,t⟩ => g _ t) (fun _ e => span _ (wf e))
  obtain ⟨s,hs⟩ := g.point
  have z := (dots s (wf hs) _ (.of_forall rfl)).long (ev_not.mp (no hs))
  obtain ⟨i,Y,_,yw,t,k⟩ := g.take (slots n) (fun i => {q | tag q = i})
    (fun q e => ⟨_,inc _ (wf e),.of_forall rfl⟩)
  have d := k (sep^2) (by ugrow [z,size,clear_tick,g.high,slots_cost n])
  have tr := single_dot hw d (fun q e => ⟨dots q (wf (yw e)) i (t e), b _ (wf (yw e))⟩)
  obtain ⟨q,hq⟩ := d.point
  have ti : Ev (tag q = i) := t hq
  exact ev_not.mp (no (yw hq)) ((ti.and tr).mono fun ⟨e,g⟩ => by rwa [e])

/-! ## Shell unions -/

lemma vol_heavy {β : Budget} {w : Hy ℝ}
    (h : Heavy β volume.real w F → False) :
    volume.real F ≲[β] w := by
  by_contra k
  have m : Ev (volume F < ⊤) := by
    by_contra n
    apply k
    have z : Ev (volume.real F = 0) := (ev_not.mpr n).mono fun e => by
      rw [Measure.real,not_lt_top_iff.mp e]; simp
    ugrow [z]
  exact h ⟨m.mono Mass.measure,k⟩

lemma tickets {α ι : Type} [Nonempty ι] (U : Hy (Set α)) (P : Hy (α → ι → Prop))
    (h : ∀ x : Hy α, Ev (x ∈ U) → Ev (∃ i, P x i)) :
    ∃ f : Hy (α → ι), ∀ x : Hy α, Ev (x ∈ U) →
      ∀ i : Hy ι, Ev (f x = i) → Ev (P x i) := by
  classical
  refine ⟨fun x => Classical.epsilon (P x), fun x hx i e => ?_⟩
  filter_upwards [h x hx,e] with _ k e
  rw [←e]; exact Classical.epsilon_spec k

structure Cloth (n : Hy ℤ) (D L : Hy ℝ) (U : Hy (Set (V 4)))
    (tag : Hy (V 4 → Lift)) : Prop where
  meas : Ev (MeasurableSet U)
  size : Ev (0 < D) ∧ Ev (0 < L) ∧ D ≲[subp] L ∧ L ≲[subp] 1
  grain {x : Hy (V 4)} : Ev (x ∈ U) → ∀ i : Hy Lift, Ev (tag x = i) → Grain n i D L x
  safe {x : Hy (V 4)} : Ev (x ∈ U) → Inside x
  narrow : weak = false → D ≲[subp] slitWidth
  loc : weak = false → ∀ {x y : Hy (V 4)}, Ev (x ∈ U) → ‖y-x‖ ≺[poly] 1 →
    Ev (tag x ∈ nearby (dy n y))

namespace Cloth

variable {U : Hy (Set (V 4))} {tag : Hy (V 4 → Lift)} (c : Cloth n D L U tag)
include c

lemma ring : U ⊏ ringSet := fun hx => Inside.ann (c.safe hx)

lemma tag_slot (hx : Ev (x ∈ U)) : Ev (tag x ∈ slots n) :=
  slot (c.ring hx) (c.grain hx _ (.of_forall rfl)).seat

lemma ball_tags {l : Hy ℝ} (y : Hy (V 4)) (hl : l ≺[poly] 1) :
    ∃ S : Hy (Finset Lift), S.card ≲[subp] 1 ∧
      ∀ x : Hy (V 4), Ev (x ∈ U ∩ Metric.closedBall y l) → Ev (tag x ∈ S) := by
  cases hw : weak with
  | false =>
    refine ⟨_, nearby_count (dy n y), fun x h => c.loc hw h.left ?_⟩
    have b := h.right
    simp only [Metric.mem_closedBall,dist_eq_norm] at b
    ugrow [hl,b,swapn y x]
  | true =>
    exact ⟨slots n, by ugrow [slot_count n, weak_cost hw], fun _ h => c.tag_slot h.left⟩

lemma thin : Thin subp D L U where
  meas := c.meas
  sub := Part.sub c.ring
  sizes := c.size
  vol := vol_contra c.ring fun h =>
    let ⟨i,W,_,wu,g,t⟩ := h.label _ (slot_poly n) tag (fun _ e => c.tag_slot e)
    have s : Swatch n i D L W := ⟨c.size, fun e => c.grain (wu e) _ (t _ e)⟩
    g.false s.vol_small
  localVol x l p hl := vol_contra
    (U := U ∩ Metric.closedBall x l) (fun e => c.ring e.left) fun h =>
    let ⟨_,cs,b⟩ := c.ball_tags x hl
    let ⟨i,W,_,wu,g,t⟩ := h.label _ cs tag b
    have s : Swatch n i D L W := ⟨c.size, fun e => c.grain (wu e).left _ (t _ e)⟩
    g.false (s.vol_local p (fun _ _ e f => ball_diam (wu e).right (wu f).right))

variable {l : Hy ℝ} (lp : Ev (0 < l))
include lp

lemma span (hx : Ev (x ∈ U)) (g : Ev (|x 0-q| < l)) (e : Ev (tag x = i)) :
    q-dy (-n) (site i) 0 ≲[subp] L+l := by
  ugrow [(c.grain hx i e).dur,g,lp,c.size,rev q (x 0),steps q (x 0) (dy (-n) (site i) 0)]

lemma times_bound :
    volume.real (times (fatten U l slitWidth)) ≲[poly] L+l := by
  refine vol_heavy fun h => ?_
  obtain ⟨f,v⟩ := tickets (times (fatten U l slitWidth))
    (fun q x => x ∈ U ∧ |x 0-q| < l) (fun _ h => h.mono (by
      rintro _ ⟨_,⟨x,hx,g,_⟩,e⟩; exact ⟨x,hx,by rwa [←e]⟩))
  have u := fun (q : Hy ℝ) h => v q h _ (.of_forall rfl)
  exact label_times h _ (slot_poly n) (fun q => tag (f q))
    (fun _ h => c.tag_slot (u _ h).left)
    (fun q h _ e => (c.span lp (u q h).left (u q h).right e).mono subp_poly)

lemma visit_bound (hl : l ≺[poly] 1) (hg : Like kit g) {e : Hy Phase}
    (live : Ev (Lives (torus g n) s e t)) :
    volume.real (visits (fatten U l slitWidth) (torus g n) s e t) ≲[subp] L+l := by
  let Y : Hy (ℝ → V 4) := atRay (torus g n) s e
  let A : Hy (Set ℝ) := visits (fatten U l slitWidth) (torus g n) s e t
  obtain ⟨f,v⟩ := tickets A
    (fun q x => x ∈ U ∧ |x 0-q| < l ∧ dist (sp x) (sp (Y q)) < slitWidth)
    (fun _ h => h.right)
  have u := fun (q : Hy ℝ) h => v q h _ (.of_forall rfl)
  have bound (q : Hy ℝ) (h : Ev (q ∈ A)) : q ≲[subp] 1 := by
    have b : Ev (|(f q) 0| ≤ rad (f q)) :=
      .of_forall ((norm_le_pi_norm _ _).trans (norm_le_rad _))
    have e := (u q h).right.left
    ugrow [ann (c.ring (u q h).left),b,e,hl,subp_poly,
      show Ev (q = (f q) 0 - ((f q) 0-q)) from .of_forall (sub_sub_cancel ..).symm]
  have near (q : Hy ℝ) (h : Ev (q ∈ A)) : ‖Y q-f q‖ ≲[subp] slitWidth := by
    have b : Ev (‖Y q-f q‖ ≤ slitWidth) := by
      filter_upwards [(u q h).right,show Ev (l ≤ slitWidth) by ugrow [hl,slit_tick]]
        with _ hx k
      rw [norm_sub_rev]
      rw [← tx_sp (f q-Y q),norm_tx]
      rw [dist_eq_norm] at hx
      exact max_le (hx.1.le.trans k) hx.2.le
    ugrow [b]
  have r (q : Hy ℝ) (h : Ev (q ∈ A)) : Ev (Lives (torus g n) s e q) :=
    (live.and h).mono fun ⟨j,h⟩ => j.sub (Icc_subset_uIcc h.1)
  refine vol_heavy (F := A) fun high => ?_
  obtain ⟨W,w,g',dt⟩ := high.shrink (fun q => q) bound
  have inc := fun (q : Hy ℝ) h => c.tag_slot (u q (w h)).left
  have span := fun (q : Hy ℝ) h (i : Hy Lift) =>
    c.span (i:=i) lp (u q (w h)).left (u q (w h)).right.left
  cases hw : weak with
  | true =>
    exact label_times g' _ (by ugrow [slot_count n,weak_cost hw])
      (fun q => tag (f q)) inc span
  | false =>
    obtain ⟨z,hz⟩ := g'.point
    have safe : Inside (Y z) :=
      (c.safe (u z (w hz)).left).move (by ugrow [near z (w hz),slit_tick])
    obtain ⟨p,k,m⟩ := shadow hg (r z (w hz)) safe
    refine many_dots (x:=Y z) (p:=p) (L:=L) hw (by ugrow [c.size,lp]) g'
      (fun q => tag (f q)) inc (fun q h => bound q (w h)) ?_ span
    intro q h i eq
    have d := dt q z h hz
    refine grain_dot k d (c.grain (u q (w h)).left i eq) (c.narrow hw) ?_
    ugrow [tri (stroke n (Y z) p q) (Y q) (f q), swapn (Y q) (stroke n (Y z) p q),
      near q (w h),m q (r q (w h)) d]

omit lp

lemma shell (hg : Like kit g) : IsShell (torus g n) D L U where
  toThin := c.thin
  occupancy :=
    ⟨slitWidth,1,slit_tick.1,by ugrow [],slit_tick.2.2,by ugrow [],fun _ p h =>
      ⟨c.times_bound p,fun _ _ _ _ _ => c.visit_bound p h hg⟩⟩

end Cloth

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Shell
