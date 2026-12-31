module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Play.Ray.Chain.Chain
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Play.Ray.Local
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wiring
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPlayWedgeCalculus
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.MoldStencil
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.ClipRad
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Play.Ray.Chain

open scoped Names

open_stabilization_methods

/-!
# Jordan lift: station geometry, correction and song

Continuation of `Chain` (Hh3.1 and Hj5.2).

* Wiring and deck properties, and geometry of D around and away
  from the red curve. In particular we separate the station operators
  `df`, `dc` (with actuation) from the tip versions `op`, `cons`; and we
  show how to get smooth, arbitrarily fading errors on D given rapid
  and low-flat errors on the aligned sector.
* Given a correction to `Patch.W` (subtracted), produce the final song.
  Here the middle gauge condition needs some care as the total field
  doesn't have high regularity.
* Construct that correction to achieve smooth pullback error in
  the wave equation. We cut the source for the correction to enforce
  exact deck symmetry. We can first correct modulo smooth at weight
  S+1, and then the same correction actually has weight prominence − 2.
  So the correction extends with high regularity. We use the D extension
  procedure (dress) followed by a spatial cutoff to restore canonical
  representation.

* Constraint wave: here `Buff` is a simple sector calculus class
  (physical field smooth on the lower part, some weight on the band).
  Smooth on the whole aligned sector plus low flatness gives Buff
  of all weights by Taylor bounds along paths. So the constraint
  satisfies an indicial equation with smooth source despite nonsmooth
  coefficients. Exploit its low flatness too: the equation then gives
  estimates at every order (`finish_lc`: extend from the lower part
  and apply indicial gain on the difference). This completes the lift.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped SmoothBranching.Ultra.UPar

section
open SmoothBranching SmoothBranching.Stab

open SmoothBranching.Ultra Branching.Wedge SmoothBranching.Wedge Branching.Cusp SmoothBranching.Cusp Branching.EAlg SmoothBranching.EAlg Branching.WJ SmoothBranching.WJ Filter Set
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.Weyl.Fast

variable [Engine] [Gear.Climate] [Tracks] {θ : Turf} (d : Chain θ)
local notation "F" => Ground (Ten ℝ)

lemma u_can : d.Canon d.τ.u :=
  ⟨d.on.smooth.of_le (Nat.div_le_div_left (by decide) (by decide)), d.on.per,d.on.fits⟩

open Branching.Ha SmoothBranching.Ha

lemma ordered : 600 ≤ d.k := by unfold k Turf.xt; upar at d.valid.tower

lemma shape : Shape ⊤ d.τ.scene := by
  rw [d.on.shrink]; exact d.on.studio.setup.shape

lemma good {x : V 4} (hx : sp x ∈ ki) : Reduced.Good (d.τ.u.uncurry x) :=
  d.on.studio.good _ _ hx

lemma receive {x} (h : x ∈ d.τ.scene.region univ) : sp x ∈ ki := by
  have : rad (sp x) < 0.120 := by
    rcases h.1 with hx | hx
    · exact d.on.studio.setup.supp (.inl hx)
    · exact d.on.studio.recv hx
  exact this.le.trans (by norm_num)

abbrev df := d.τ.scene.dF d.τ.u
abbrev dc := d.τ.scene.dC d.τ.u

lemma feed : orthodox.FeedCont d.τ.scene d.τ.u (d.τ.scene.region univ) :=
  Doctrine.ListenOK.feed ⟨d.τ.scene.oneNear d.u_can.c1,
    fun _ hx => Reduced.C_cd contDiffAt_id (d.good (d.receive hx))⟩
    (d.shape.smooth.of_le le_top)

section
variable {u v : F}

lemma Canon.c2 {d : Chain θ} (h : d.Canon u) : u.Class 2 univ :=
  h.smooth.of_le ((by decide : 2 ≤ 600).trans d.ordered)

lemma df_add (h : d.Canon u) (g : d.Canon v) :
    d.df (u+v) = d.df u + d.df v :=
  funext fun _ => d.feed.deval_add d.shape .univ h.c2 g.c2 trivial

lemma df_smul (a : ℝ) (u : F) : d.df (a • u) = a • d.df u :=
  Doctrine.deval_smul ..

abbrev env := d.τ.scene.env d.τ.u
abbrev denv := orthodox.denv d.τ.scene d.τ.u

lemma dc_eq (u t x) :
    d.dc u t x = fderiv ℝ Reduced.C (d.env t x, d.τ.u.j1 t x)
      (d.denv u t x, u.j1 t x) := rfl

lemma dc_add (h : d.Canon u) (g : d.Canon v) :
    d.dc (u+v) = d.dc u + d.dc v := by
  have e : d.denv (u+v) = d.denv u + d.denv v :=
    funext fun _ => d.feed.denv_add d.shape .univ (d.τ.scene.oneNear h.c1)
      (d.τ.scene.oneNear g.c1) trivial
  funext t x
  simp only [Pi.add_apply, d.dc_eq, e]
  rw [j1_add_at (h.c1 _ trivial _) (g.c1 _ trivial _), ← Prod.mk_add_mk, map_add]

lemma dc_smul (a : ℝ) (u : F) : d.dc (a • u) = a • d.dc u := by
  have e : d.denv (a • u) = a • d.denv u := Doctrine.denv_smul ..
  funext t x
  simp only [Pi.smul_apply, d.dc_eq, e]
  rw [j1_smul_at, ← Prod.smul_mk, map_smul]

lemma undamped (v) : d.τ.dF v = d.df v := by simp [Take.dF,d.off]

lemma df_step (u t) :
    d.df u (t + d.τ.P) = d.df (fun r => u (r + d.τ.P)) t := by
  have hu : Function.Periodic d.τ.u d.τ.P := d.on.periodic.u
  simpa only [Int.cast_one, one_mul, hu _] using
    d.on.studio.periodic.deval_shift orthodox d.τ.u u 1 t

lemma dc_step (u t) :
    d.dc u (t + d.τ.P) = d.dc (fun r => u (r + d.τ.P)) t := by
  have hu : Function.Periodic d.τ.u d.τ.P := d.on.periodic.u
  simpa only [Int.cast_one, one_mul, hu _] using
    d.on.studio.periodic.dCfull_shift orthodox d.τ.u u 1 t

lemma df_zero [LawAPI] (w t) :
    EqOn (d.df (d.x 0 w).u t) 0 ki := by
  rw [← d.undamped]
  simpa [d.force,Take.linF] using (d.tune 0 w).eqn t trivial

lemma hitch [LawAPI] {v : Cx F} (h : ∀ w, d.Canon (v w)) {w}
    (he : defect d.τ.P d.z v w = (d.x 0 w).u) (t) :
    EqOn (d.df (v w) (t + d.τ.P)) (d.df (v (w*d.z)) t) ki ∧
    EqOn (d.dc (v w) (t + d.τ.P)) (d.dc (v (w*d.z)) t) ki := by
  have e : (fun r => v w (r+d.τ.P)) = (d.x 0 w).u + v (w*d.z) :=
    sub_eq_iff_eq_add.mp he
  rw [df_step,dc_step,e,d.df_add (d.xu_canon _ _) (h _), d.dc_add (d.xu_canon _ _) (h _)]
  exact ⟨fun _ hx => add_eq_right.mpr (d.df_zero w t hx),
    fun _ hx => add_eq_right.mpr (d.chain.clear w t hx)⟩

/-! ## Uniform neighborhood of the red curve -/

def Local (x : V 4) : Prop :=
  sp x ∈ ki ∧
  Reduced.form.resid (d.τ.tip.env x, j2 d.τ.u.uncurry x) = 0 ∧
  d.τ.tip.constraint x = 0 ∧
  ∀ v, (d.df v).uncurry x = op d.τ.tip v.uncurry x ∧
    (d.dc v).uncurry x = cons d.τ.tip v.uncurry x

lemma of_tips {x} (h : Tips d.τ x) : d.Local x :=
  ⟨h.chamber,h.wave,h.constraint.symm.trans (d.strong.constraint _ h.chamber),fun v =>
    ⟨by rw [← d.undamped]; exact h.dF v, h.dC v⟩⟩

lemma loc_periodic : Function.Periodic d.Local (T d.τ.P) := by
  intro x
  let f : (F) → F := fun v t => v (t + d.τ.P)
  have sur : Function.Surjective f :=
    fun v => ⟨fun t => v (t-d.τ.P), funext fun t => congrArg v (add_sub_cancel_right ..)⟩
  have e (v : F) : (f v).uncurry = fun x => v.uncurry (x + T d.τ.P) :=
    funext fun _ => (unT ..).symm
  have hi := d.on.periodic
  have hu : Function.Periodic d.τ.u.uncurry (T d.τ.P) := periodic_uncurry hi.u
  have hc : Function.Periodic d.τ.tip.constraint (T d.τ.P) := by
    intro x; unfold T; rw [Input.constraint,Input.constraint,env_periodic hi,j1_periodic (periodic_uncurry hi.u)]
  unfold Local
  rw [spT,j2_periodic hu,hc]
  rw [(show Function.Periodic d.τ.tip.env (T _) from env_periodic hi)]
  congr 3
  conv_rhs => rw [sur.forall]
  refine forall_congr (fun v => ?_)
  rw [unT,unT,d.df_step,d.dc_step,e]; unfold T; rw [op_shift hi,cons_shift hi]
  rfl

lemma red (t) : d.X (T t) = d.τ.tip.tip t := by
  simp [X,T,Frame.chart,Input.tip,Frame.Slot.pt]
  rfl

lemma tube {p : V 4 → Prop} (hp : Function.Periodic p (T d.τ.P))
    (h : ∀ t, ∀ᶠ x in 𝓝 (T t), p x) : ∃ ε > 0, ∀ x, ‖sp x‖ < ε → p x := by
  let s := {z : ℝ × V 3 | p (tx z.1 z.2)}
  have hs : Icc 0 d.τ.P ×ˢ {0} ⊆ _root_.interior s := by
    rintro ⟨t,y⟩ ⟨-,hy⟩
    obtain rfl : y = 0 := hy
    have c : Continuous (fun z : ℝ × V 3 => tx z.1 z.2) := by
      refine continuous_pi (fun j => ?_)
      cases j using Fin.cases with
      | zero => exact continuous_fst
      | succ k => exact (continuous_apply k).comp continuous_snd
    exact mem_interior_iff_mem_nhds.mpr ((c.continuousAt (x := (t,0))).tendsto.eventually (h t))
  obtain ⟨_,_,_,ov,hu,hv,hp'⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton isOpen_interior hs
  obtain ⟨ε,he,hb⟩ := Metric.mem_nhds_iff.mp (ov.mem_nhds (hv rfl))
  refine ⟨ε,he,fun x hx => ?_⟩
  have step : Function.Periodic (fun t => p (tx t (sp x))) d.τ.P := by
    intro t; dsimp only; rw [← hp (tx t _)]
    congr 1
    exact tx_sp_ext rfl (by rw [spT,sp_tx,sp_tx])
  obtain ⟨j,hj⟩ := (existsUnique_sub_zsmul_mem_Ico d.Ppos (x 0) 0).exists
  rw [zero_add] at hj
  have hm : (x 0 - j • d.τ.P, sp x) ∈ s :=
    interior_subset (hp' ⟨hu ⟨hj.1,hj.2.le⟩, hb (by simpa)⟩)
  rw [← tx_sp x]
  exact ((step.zsmul j).neg (x 0)) ▸ hm

lemma rad_lt {x} (hx : ‖sp x‖ ≤ d.τ.cut) :
    rad (sp (d.X x)) < 0.12 := by
  unfold X Frame.chart; rw [sp_tx]
  exact (d.on.foot (x 0) trivial _ ⟨_,by simpa,rfl⟩).1

lemma collar [SteerAPI] [RegularityAPI] :
    ∃ ε > 0, ∀ x, ‖sp x‖ < ε → d.Local (d.X x) := by
  refine d.tube ?_ (fun t => ?_)
  · intro x; dsimp only; rw [d.Xstep,d.loc_periodic]
  · have h := d.interior.tips t; rw [← d.red] at h
    exact d.Xcd.continuous.continuousAt.tendsto.eventually (h.mono fun _ => d.of_tips)

/-! ## Geometry of D -/

lemma inside {x} (hx : x ∈ d.D) : rad (sp x) < 0.133 :=
  d.vocal.built.inside x hx.1.le

lemma in_ki {x} (hx : x ∈ d.D) : sp x ∈ ki := (d.inside hx).le

lemma coord (x) : d.τ.view.coord x = sp (d.Y x) := rfl

lemma domain_periodic : Function.Periodic (· ∈ d.D) (T d.τ.P) := by
  intro x
  have e : d.τ.view.coord (x + T d.τ.P) = d.τ.view.coord x := by
    rw [d.coord,d.coord,d.Ystep,spT]
  have f : d.M.f (x + T d.τ.P) = d.M.f x := d.vocal.built.periodic x
  simp only [D,Mold.D,Mold.dip,Mold.region,Mold.cap,View.v,Wedge.View.ρ, mem_ofPred_eq, e, f]

section
variable [MoldAPI]

lemma fit : ∃ ε, d.M.Fit d.s.ref d.τ.view ε := by
  obtain ⟨_,_,h⟩ := MoldAPI.fit d.vocal.built
  exact ⟨_,h⟩

lemma roomy : ∃ ε > 0, Roomy ε d.D := by
  obtain ⟨_,h⟩ := d.fit
  exact ⟨_,h.pos,h.roomy_D (by norm_num) (by norm_num)⟩

lemma openD : IsOpen d.D :=
  let ⟨_,_,h⟩ := d.roomy; h.isOpen

lemma y_map : ∃ ε > 0, ∀ x ∈ d.D, ‖sp (d.Y x)‖ ≤ ε → d.Y x ∈ d.S.domain := by
  obtain ⟨_,h⟩ := d.fit
  exact ⟨_,h.pos,fun _ hx hc =>
    ⟨trivial,h.sector_of_mem (by norm_num) (by norm_num) hx hc⟩⟩

lemma x_map : MapsTo d.X d.S.domain d.D := by
  obtain ⟨_,h⟩ := d.fit
  intro x hx
  have e : d.τ.view.coord (d.X x) ∈ d.S.space := by rw [d.coord,d.YX]; exact hx.2
  have hb := d.vocal.built.box_fits (d.X x) (h.box_of_sector (by norm_num) e)
  refine h.mem_of_sector (by norm_num) (by norm_num) ?_ e
  exact ⟨rad_nonneg _, (d.vocal.built.patch_small hb.1.le).1.le⟩

end

section
omit [Engine] [Gear.Climate] [Tracks]

lemma lip {f : V 4 → V 4} (h : ContDiff ℝ ∞ f) {x y : Hy (V 4)}
    (hx : ‖x‖ ≲ 1) (hy : ‖y‖ ≲ 1) :
    ‖f x - f y‖ ≲ ‖x - y‖ := by
  obtain ⟨R,hr⟩ := bound_one_iff.mp (bmax hx hy)
  obtain ⟨C,hc⟩ := h.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall ..) (isCompact_closedBall 0 R)
  refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) (Bound.rfl.const_mul (C : ℝ))
  filter_upwards [hr] with i hr
  obtain ⟨a,b⟩ := max_le_iff.mp ((le_abs_self _).trans hr)
  simpa [dist_eq_norm] using hc.dist_le_mul x (by simpa) y (by simpa)

lemma nsp (x : V 4) : ‖x - T (x 0)‖ = ‖sp x‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
    cases j using Fin.cases with
    | zero => simp [T]
    | succ k => change ‖sp x k - 0‖ ≤ _; rw [sub_zero]; exact norm_le_pi_norm ..
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
    simpa [T,sp] using norm_le_pi_norm (x - T (x 0)) j.succ

lemma t_bound {t : Hy ℝ} (ht : t ≲ 1) : ‖T t‖ ≲ 1 := by
  simpa only [mul_comm ‖T 1‖, ← Real.norm_eq_abs, ← norm_smul, ← T_eq]
    using ht.abs.const_mul ‖T 1‖

end

lemma limitedD {x : Hy (V 4)} (hx : Ev (x ∈ d.D)) (ht : x 0 ≲ 1) :
    ‖x‖ ≲ 1 := by
  have hs : ‖x - T (x 0)‖ ≲ 1 :=
    .of_le (.of_forall (norm_nonneg _)) (hx.mono fun h =>
      le_trans (le_of_eq (nsp x)) ((norm_le_rad _).trans ((d.inside h).le.trans (by norm_num))))
  simpa using normAdd hs (t_bound ht)

lemma comparable [RegularityAPI] {x : Hy (V 4)} (hx : Ev (x ∈ d.D)) (ht : x 0 ≲ 1) :
    ‖sp (d.Y x)‖ ≐ ‖x - d.τ.tip.tip (x 0)‖ := by
  have hb := d.limitedD hx ht
  have hr := Budget.bound_base.mp ((limited d.Xcd (t_bound ht)).val)
  have hy := Budget.bound_base.mp ((limited d.Ycd hb).val)
  have e (x : V 4) : ‖d.Y x - T (x 0)‖ = ‖sp (d.Y x)‖ := nsp (d.Y x)
  constructor
  · have h := lip d.Ycd hb hr
    simp_rw [d.YX,e] at h
    simpa only [d.red] using h
  · simpa only [d.XY, d.red, e] using lip d.Xcd hy (t_bound ht)

lemma deck [RegularityAPI] {x : Hy (V 4)} (hx : Ev (x ∈ d.D)) (ht : x 0 ≲ 1)
    (hs : 1 ≲ ‖sp (d.Y x)‖) : d.Deck x :=
  ⟨hx,d.limitedD hx ht,ht,hs.trans (d.comparable hx ht).1⟩

lemma Deck.dist [RegularityAPI] {d : Chain θ} {x : Hy (V 4)} (h : d.Deck x) :
    1 ≲ ‖sp (d.Y x)‖ :=
  h.away.trans (d.comparable h.mem h.time).2

lemma standard [RegularityAPI] [MoldAPI] {x} (hx : x ∈ d.D) : d.Deck x := by
  have hn : sp (d.Y x) ≠ 0 := by
    intro he
    obtain ⟨ε,hε,hy⟩ := d.y_map
    have hg := (hy x hx (by rw [he, norm_zero]; exact hε.le)).2
    rw [he] at hg
    simpa [Sector.ρ] using hg.2.2
  exact d.deck (.of_forall hx) (.const _) (.of_big
    (Asymptotics.isBigO_const_const _ (norm_ne_zero_iff.mpr hn) _))

lemma envCd : ContDiff ℝ ∞ d.env.uncurry :=
  (Shape.env (k := ⊤) (by simpa using d.shape) _ _).cd

lemma denvCd (u : F) : ContDiff ℝ ∞ (d.denv u).uncurry :=
  (Shape.denvξ (k := ⊤) (by simpa using d.shape) _ _ _ 0).cd

lemma Canon.cd2 {d : Chain θ} (h : d.Canon u) (x) :
    ContDiffAt ℝ 2 u.uncurry x := h.c2.at trivial

lemma Canon.jt {d : Chain θ} (h : d.Canon u) :
    Continuous (j2 u.uncurry) :=
  continuous_iff_continuousAt.mpr fun x =>
    (j2_cd (m := 0) (h.cd2 x) (by decide)).continuousAt

lemma Loose.jt {d : Chain θ} (h : d.Loose u.uncurry) :
    d.Loose (j2 u.uncurry) := by
  intro x hx
  have h := h hx
  exact (h.prodMk (AllJetAt.pi fun i : Fin 4 => h.pd i)).prodMk
    (.pi fun i : Fin 4 => .pi fun j : Fin 4 => (h.pd j).pd i)

lemma loose_station [RegularityAPI] : d.Loose d.τ.u.uncurry := by
  intro x hx
  exact d.vocal.sounds.away.jet_phys hx.mem (Budget.base.of_bound hx.away)

set_option synthInstance.maxSize 2048

abbrev Z := Reduced.Param × Jet2 (Ten ℝ)

def vals (u : F) (x : V 4) : Z × Z :=
  ((d.env.uncurry x, j2 d.τ.u.uncurry x), ((d.denv u).uncurry x, j2 u.uncurry x))

def readF (z : Z × Z) := fderiv ℝ Reduced.form.resid z.1 z.2
def readC (z : Z × Z) := fderiv ℝ Reduced.C (z.1.1,z.1.2.1) (z.2.1,z.2.2.1)

lemma readF_ok {x} (h : sp x ∈ ki) :
    ContDiffAt ℝ ∞ readF (d.vals u x) := by
  have g : ContDiffAt ℝ ∞ Reduced.form.resid (d.vals u x).1 :=
    Reduced.form_resid_cd contDiffAt_id (d.good h)
  exact ((g.fderiv_right le_rfl).comp _ contDiffAt_id.fst).clm_apply contDiffAt_id.snd

lemma readC_ok {x} (h : sp x ∈ ki) :
    ContDiffAt ℝ ∞ readC (d.vals u x) := by
  have g : ContDiffAt ℝ ∞ Reduced.C ((d.vals u x).1.1, (d.vals u x).1.2.1) :=
    Reduced.C_cd contDiffAt_id (d.good h)
  have i := contDiffAt_id (𝕜 := ℝ) (n := ∞) (x := d.vals u x)
  exact ((g.fderiv_right le_rfl).comp (d.vals u x) (i.fst.fst.prodMk i.fst.snd.fst)).clm_apply
    (i.snd.fst.prodMk i.snd.snd.fst)

lemma df_read (u) : (d.df u).uncurry = readF ∘ d.vals u := by
  funext x
  rw [Function.comp_apply, vals, ← Ground.uncurry_j2, ← Ground.uncurry_j2]
  rfl

lemma dc_read (u) : (d.dc u).uncurry = readC ∘ d.vals u := by
  funext x
  rw [Function.comp_apply, vals, ← Ground.uncurry_j2, ← Ground.uncurry_j2]
  rfl

lemma vals_cont (h : d.Canon u) : Continuous (d.vals u) :=
  (d.envCd.continuous.prodMk d.u_can.jt).prodMk ((d.denvCd u).continuous.prodMk h.jt)

lemma vals_loose [RegularityAPI] (h : d.Loose u.uncurry) : d.Loose (d.vals u) := by
  intro x hx
  exact ((limited d.envCd hx.bound).prodMk (d.loose_station.jt hx)).prodMk
    ((limited (d.denvCd u) hx.bound).prodMk (h.jt hx))

section
omit [Engine] [Gear.Climate] [Tracks]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma outer {f : V 4 → E} {g : E → G} (hf : Continuous f)
    (hg : ∀ x, sp x ∈ ki → ContDiffAt ℝ ∞ g (f x)) {x : Hy (V 4)}
    (hx : ‖x‖ ≲ 1) (hk : Ev (sp x ∈ ki)) : AllJetAt .base 1 g (f x) := by
  obtain ⟨R,hr⟩ := bound_one_iff.mp hx
  have h : IsClosed {x | sp x ∈ ki} :=
    isClosed_le (continuous_rad.comp continuous_sp) continuous_const
  refine AllJetAt.of_compact (((isCompact_closedBall 0 R).inter_right h).image hf) ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩; exact hg x hx.2
  · exact (hr.and hk).mono fun h => ⟨x, ⟨by simpa using h.1, h.2⟩, rfl⟩

end

/-! ## Reading out smooth, flat errors -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Fine (g : V 4 → E) : Prop where
  low : LowFlat d.τ g
  rapid {x : Hy (V 4)} (hx : Ev (x ∈ d.S.domain)) (n : ℕ) :
    AllJetAt .base (d.big (x 0) * ‖sp x‖ ^ n) (g ∘ d.X) x

variable {d} {g f : V 4 → E}

lemma faded_congr [MoldAPI] (h : Faded d.τ d.M g)
    (he : EqOn f g d.D) (ht : ∀ t, f (d.τ.tip.tip t) = g (d.τ.tip.tip t)) :
    Faded d.τ d.M f :=
  ⟨fun t => (ht t).trans (h.tip t),
    fun hx ht n => (h.jet hx ht n).congr (hx.mono fun hx =>
      he.eventuallyEq_of_mem (d.openD.mem_nhds hx))⟩

omit [Engine] [Gear.Climate] [Tracks] in
lemma away_split (x : Hy ℝ) {ε : ℝ} (he : 0 < ε) :
    1 ≲ x ∨ Ev (x < ε) := by
  refine or_iff_not_imp_right.mpr fun h =>
    Bound.trans (.of_big (Asymptotics.isBigO_const_const _ he.ne' _)) ?_
  exact .of_le (.of_forall he.le) ((ev_not.mpr h).mono fun h => le_of_not_gt h)

lemma Fine.tip [SteerAPI] (h : d.Fine g)
    (he : ∀ x, d.Local x → f x = g x)
    (hc : ∀ x, sp x ∈ ki → ContinuousAt f x)
    (t) : f (d.τ.tip.tip t) = 0 := by
  have loc := fun t => (d.interior.tips t).mono (fun _ => d.of_tips)
  obtain ⟨v,cv,bv,fv⟩ := h.low
  have e := d.interior.below (fun t => (loc t).mono he)
  have eq := (d.interior.frequently (e.trans bv) t).mono fun _ h => h.eq_of_nhds
  refine (tendsto_nhds_unique_of_frequently_eq
    (hc _ (loc t).self_of_nhds.1) (cv t).continuousAt eq).trans ?_
  simpa using DFunLike.congr_fun (fv t 0) 0

variable (d) [RegularityAPI] [SteerAPI]

lemma local_red :
    ∃ ε > 0, ∀ x, ‖sp (d.Y x)‖ < ε → ∀ᶠ y in 𝓝 x, d.Local y := by
  obtain ⟨ε,h,c⟩ := d.collar
  exact ⟨ε,h,fun x hx => (((continuous_sp.comp d.Ycd.continuous).norm.continuousAt
    (x := x)).eventually (gt_mem_nhds hx)).mono fun y hy => by simpa [d.XY] using c _ hy⟩

lemma faded [MoldAPI] (hg : d.Fine g) (he : ∀ x, d.Local x → f x = g x)
    (hc : ∀ x, sp x ∈ ki → ContinuousAt f x) (hf : d.Loose f) :
    Faded d.τ d.M f := by
  refine ⟨hg.tip he hc, ?_⟩
  intro x hx ht n
  obtain ⟨ε,hε,hy⟩ := d.y_map
  obtain ⟨δ,hδ,hd⟩ := d.local_red
  rcases away_split ‖sp (d.Y x)‖ (lt_min hε hδ) with hs | hs
  · have h := d.deck hx ht hs
    exact (hf h).mono (Budget.base.of_bound (by simpa using h.away.pow n))
  · have h := hg.rapid ((hx.and hs).mono fun h => hy _ h.1 (lt_min_iff.mp h.2).1.le) n
    have ha := amp_bound d.big_breath.toSteady ht
    have hb := ha.mul (Budget.base.of_bound ((d.comparable hx ht).1.pow n))
    simp only [one_mul] at hb
    refine ((limited d.Ycd (d.limitedD hx ht)).comp_left (h.mono hb)).congr ?_
    exact hs.mono fun h => (hd _ (lt_min_iff.mp h).2).mono fun y hy => by
      simp only [Function.comp_apply,d.XY]; exact he y hy

lemma faded_read [MoldAPI] (h : d.Canon u) (hl : d.Loose u.uncurry)
    (hg : d.Fine g) (he : ∀ x, d.Local x → f x = g x)
    {read : Z × Z → E} (e : f = read ∘ d.vals u)
    (ok : ∀ x, sp x ∈ ki → ContDiffAt ℝ ∞ read (d.vals u x)) :
    Faded d.τ d.M f := by
  subst f
  refine d.faded hg he (fun x hx =>
    (ok x hx).continuousAt.comp (d.vals_cont h).continuousAt) ?_
  exact fun _ hx => (d.vals_loose hl hx).comp_left
    (outer (d.vals_cont h) ok hx.bound (hx.mem.mono fun hx => d.in_ki hx))

end

structure FineErrors (u : F) : Prop where
  equation : d.Fine (op d.τ.tip u.uncurry)
  constraint : d.Fine (cons d.τ.tip u.uncurry)

lemma FineErrors.faded [MoldAPI] [RegularityAPI] [SteerAPI]
    {d : Chain θ} (h : d.FineErrors u) (c : d.Canon u) (hl : d.Loose u.uncurry) :
    Faded d.τ d.M (d.df u).uncurry ∧ Faded d.τ d.M (d.dc u).uncurry :=
  ⟨d.faded_read c hl h.equation (fun _ hx => (hx.2.2.2 u).1) (d.df_read u)
     (fun _ => d.readF_ok),
   d.faded_read c hl h.constraint (fun _ hx => (hx.2.2.2 u).2) (d.dc_read u)
     (fun _ => d.readC_ok)⟩

end

/-! ## Final song -/

/-- High enough to contribute to the middle gauge. -/
abbrev pitch (_ : Chain θ) := θ.S + 59

lemma pitched : θ.mid ≤ d.pitch + (1 : ℝ) := by
  unfold pitch Turf.mid; push_cast; linarith

structure Correction where
  y : Cx F
  canon (w) : d.Canon (y w)
  twist : y.Twist d.τ.P d.z
  high (w) : (y w).Class (d.pitch + 1) univ
  loose (w) : d.Loose (y w).uncurry
  pure (w) : WPure.Std d.S d.big d.Low (d.pull (y w))

open Classical in
def lock : F →ₗ[ℝ] F where
  toFun u t x := if x ∈ ki then u t x else 0
  map_add' _ _ := by funext t x; by_cases hx : x ∈ ki <;> simp [hx]
  map_smul' _ _ := by funext t x; by_cases hx : x ∈ ki <;> simp [hx]

omit [Engine] [Gear.Climate] [Tracks] in
lemma lock_ki (u : F) (t) : EqOn (u t) (lock u t) ki :=
  fun _ hx => (ite_eq_left hx).symm

namespace Correction

variable {d} (c : d.Correction) (r : d.Patch)

def v : Cx F := r.W - c.y

variable [RegularityAPI] [StateAPI] [EmitAPI] [LawAPI] [Ha.PanelAPI]

lemma control (w) : d.Canon (c.v r w) :=
  (r.canon w).sub (c.canon w)

def song : Cx (Song θ) where
  toFun w := ((lock (d.df (c.v r w)),0,0),c.v r w,r.slots w)
  map_add' a b := by
    simp only [map_add,d.df_add (c.control r a) (c.control r b)]
    exact Prod.ext (Prod.ext rfl (add_zero _).symm) rfl
  map_smul' a b := by
    simp only [map_smul,d.df_smul,RingHom.id_apply]
    exact Prod.ext (Prod.ext rfl (smul_zero _).symm) rfl

lemma linear : IsLinearMap ℝ (fun w => d.dc (c.v r w)) :=
  ⟨fun a b => by rw [map_add,d.dc_add (c.control r a) (c.control r b)],
    fun a b => by rw [map_smul,d.dc_smul]⟩

variable [SteerAPI]

omit [StateAPI] [EmitAPI] [LawAPI] [Ha.PanelAPI] in
lemma below (w) : Below d.τ (c.v r w).uncurry (r.W w).uncurry := by
  have h := ev_const.mp (c.pure w).lower
  exact d.below (fun x hx =>
    (show d.pull (r.W w) x - d.pull (c.y w) x = _ from sub_eq_self.mpr (h hx)))

lemma step (w) : defect d.τ.P d.z (c.v r) w = (d.x 0 w).u := by
  funext t
  rw [← r.defectW]
  change r.W w _ - c.y w (t+_) - (r.W (w*d.z) t - c.y (w*d.z) t) = _
  rw [c.twist, sub_sub_sub_cancel_right]
  rfl

lemma force_step (w t) :
    (c.song r w).force (t + d.τ.P) = (c.song r (w*d.z)).force t := by
  classical
  funext x
  exact if_ctx_congr Iff.rfl (fun hx => (d.hitch (c.control r) (c.step r w) t).1 hx) (fun _ => rfl)

lemma song_step (w) :
    Song.shift d.τ.P 1 (c.song r w) - c.song r (w*d.z) = d.x 0 w := by
  have p (t : ℝ) : t + ((1 : ℤ):ℝ) * d.τ.P = t + d.τ.P := by simp
  refine Song.ext ?_ (Body.ext (funext fun t => ?_) (funext fun t => ?_))
  · rw [d.chain.drive]
    refine Drive.ext (funext fun t => ?_) (sub_self _) (sub_self _)
    exact sub_eq_zero.mpr ((congrArg _ (p t)).trans (c.force_step r w t))
  · exact (congrArg₂ _ (congrArg (c.v r w) (p t)) rfl).trans (congrFun (c.step r w) t)
  · exact (congrArg₂ _ (congrArg (r.slots w) (p t)) rfl).trans (congrFun (r.ds w) t)

variable [StationAPI]

lemma rem (w) :
    d.τ.drem (c.song r w) = d.u w + (r.h w - c.y w) := by
  change c.v r w - d.τ.dcusp (c.song r w) = _
  rw [Take.dcusp_apply]
  change c.v r w - d.play (c.v r w) (r.slots w) = _
  rw [r.play_eq w (c.control r w) (c.below r w)]
  change d.u w + r.h w + r.cusp w - c.y w - r.cusp w = _
  abel

variable [LowerAPI]

lemma plays (w) : d.τ.Plays (c.song r w) := by
  have h := c.control r w
  have t : d.τ.TuneOn true univ (c.song r w) := by
    refine ⟨h.smooth,h.per,h.fits,qclass _ (r.slotcd w) _,r.law w h (c.below r w),
      fun t _ => ?_⟩
    change EqOn (d.τ.dF (c.v r w) t) _ ki
    rw [d.undamped]
    exact lock_ki _ t
  have b := d.on.toBasic
  refine ⟨t.flow b .univ, (t.slice_mem b Take.Spool.zero .univ trivial).mpr ?_⟩
  obtain ⟨u,e⟩ := d.rest w
  have v := (d.canon_soft (r.soft w)).sub (c.canon w)
  rw [c.rem,u.c1.pair_add v.c1 trivial,e,zero_add]
  refine phase ((Ground.Class.sub ?_ (c.high w))) v.per 0 d.pitched
  exact fun _ _ _ => ((r.soft w).smooth.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt

lemma link [MoldAPI] (hf : ∀ w, d.FineErrors (c.v r w)) :
    JordanLift d.τ d.M d.z (d.x 0) := by
  have h := c.control r
  have hl (w) : d.Loose (c.v r w).uncurry :=
    (r.loose w).sub (c.loose w)
  have faded := fun w => (hf w).faded (h w) (hl w)
  refine ⟨c.song r, c.plays r, fun _ => rfl, fun _ => rfl,
    c.song_step r, fun w => ?_,fun w => (faded w).2,c.force_step r,
    fun w t => (d.hitch h (c.step r w) t).2,c.linear r,
    fun w t => lock_ki _ t, fun w => ?_,fun w x hx => ?_⟩
  · exact faded_congr (faded w).1
      (fun _ hx => (lock_ki _ _ (d.in_ki hx)).symm)
      (fun t => (lock_ki _ _ (d.interior.tips t).self_of_nhds.chamber).symm)
  · exact ⟨contDiff_iff_contDiffAt.mpr fun _ =>
      ((h w).smooth.of_le d.ordered).at trivial, fun t => (h w).per t trivial⟩
  · exact contDiffAt_infty.mpr fun k => ev_const.mp (hl w (d.standard hx) k).cd

end Correction

/-! ## A few sector calculations -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : V 4 → E} {A : ℝ → ℝ} {b : ℝ} {x : Hy (V 4)}
variable [RegularityAPI]

lemma rho_pow (hx : Ev (x ∈ d.S.band)) (hz : 1 ≲ ‖sp x‖) (b : ℝ) :
    d.S.ρ (sp x) ^ b ≲[Budget.base] 1 := by
  have h4 : 1 ≲ 4 * ‖sp x‖ :=
    hz.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall
      (by intro; linarith [norm_nonneg (sp x)])))
  obtain ⟨n,hn⟩ := d.ws.exists_pow (.const (-b)) hx
  have h := ((h4.pow n).trans hn).mul (Bound.refl (d.S.ρ (sp x) ^ b))
  simp only [one_pow, one_mul] at h
  exact Budget.base.of_bound (h.trans (.of_ev_eq (hx.mono fun hx =>
    by rw [← Real.rpow_add (d.validS.ρ_pos hx), neg_add_cancel, Real.rpow_zero])))

lemma away_band (h : WBand.Std d.S A b f)
    (hx : Ev (x ∈ d.S.band)) (hz : 1 ≲ ‖sp x‖) :
    AllJetAt .base (A (x 0)) f x :=
  fun k => (h.jet d.ws k x hx).mono (by
    simpa using (Budget.Bound.refl (A (x 0))).mul (d.rho_pow hx hz (b-k)))

lemma away_field (h : WField.Std d.S A b f) (hb : 0 ≤ b)
    (hx : Ev (x ∈ d.S.domain)) (hz : 1 ≲ ‖sp x‖) :
    AllJetAt .base (A (x 0)) f x := by
  rcases domain_cases hx with h'|h'
  · exact h.lower d.ws x h'
  · exact d.away_band (h.band d.ws (.of_forall hb)) h' hz

lemma smooth_field (h : WField.Std d.S A b f) (hb : 0 ≤ b)
    {ε : ℝ} (he : 0 < ε) (hf : ∀ x, ‖sp x‖ < ε → f x = 0) :
    WSmooth.Std d.S.domain A f := by
  intro x hx
  rcases away_split ‖sp x‖ he with h'|h'
  · exact d.away_field h hb hx h'
  · exact AllJetAt.zero.congr (h'.mono fun h =>
      (continuous_sp.norm.continuousAt.eventually (gt_mem_nhds h)).mono hf)

end

lemma apply_pull {ι : Type} [Fintype ι] [DecidableEq ι] [RegularityAPI]
    (l : V 4 → LC ι ℝ) {u : V 4 → ι → ℝ} {x}
    (h : ContDiffAt ℝ 2 (u ∘ d.X) x) :
    applyLC l u (d.X x) = applyLC (d.τ.tip.al l) (u ∘ d.X) x := by
  have h' : ContDiffAt ℝ 2 (u ∘ d.X) (d.Y (d.X x)) := by rw [d.YX]; exact h
  have e := j2_comp h' (d.Ycd.contDiffAt.of_le (by decide))
  rw [show (u ∘ d.X) ∘ d.Y = u from funext fun x => congrArg u (d.XY x),d.YX] at e
  change (l (d.X x)).resid (j2 u (d.X x)) = ((l (d.X x)).push _).resid _
  rw [LC.resid_push, e]
  rfl

abbrev pullOp (u : F) := op d.τ.tip u.uncurry ∘ d.X

lemma pullOp_add {u v : F} (h : d.Canon u) (g : d.Canon v) :
    d.pullOp (u+v) = d.pullOp u + d.pullOp v := by
  funext x
  change (d.τ.tip.lc (d.X x)).resid (j2 (u.uncurry + v.uncurry) (d.X x)) = _
  rw [j2_add (h.cd2 _) (g.cd2 _),LC.resid_add]
  rfl

lemma pullOp_smul (a : ℝ) (u : F) :
    d.pullOp (a • u) = a • d.pullOp u :=
  funext fun x => congrFun (op_smul d.τ.tip a u.uncurry) (d.X x)

lemma k_le : d.k ≤ d.pitch + 1 := by
  unfold pitch k Turf.xt; upar at d.valid.tower

abbrev Plus (_ : Chain θ) : ℝ := θ.S + 1
abbrev tuned := d.pitch + 1 + 8

lemma room : (d.tuned : ℝ) ≤ d.High - 2 := by
  unfold tuned pitch High Turf.prominence; push_cast; upar at d.valid.tower

lemma room' : d.Plus ≤ d.High - 2 := by
  refine le_trans ?_ d.room
  unfold tuned pitch Plus; push_cast; linarith

lemma hi : 0 ≤ d.High - 3 := by
  have : (0 : ℝ) ≤ θ.S := by positivity
  linarith only [this, show θ.S + (1:ℝ) ≤ d.High - 2 from d.room']

lemma into : d.Low ≤ d.Plus := by
  have : (0 : ℝ) ≤ θ.S := by positivity
  unfold Low Plus; linarith

lemma windows [StationAPI] : WWindows d.τ d.M 2 :=
  d.vocal.windows (.of_forall (by norm_num))

/-! ## Indicial correction of the forcing -/

local notation "H" => V 4 → Ten ℝ

namespace Patch

variable {d} (r : d.Patch)
variable [RegularityAPI] [StateAPI] [EmitAPI] [LawAPI] [Ha.PanelAPI]

def source (χ : V 3 → ℝ) : Cx H where
  toFun w x := χ (sp x) • d.pullOp (r.W w) x
  map_add' a b := by
    funext x; simp only [map_add,d.pullOp_add (r.canon a) (r.canon b), Pi.add_apply,smul_add]
  map_smul' a b := by
    funext x; simp only [map_smul,d.pullOp_smul]; exact smul_comm (χ (sp x)) a (d.pullOp (r.W b) x)

variable [SteerAPI]

lemma op_step (w : ℂ) {x} (h : d.Local (d.X x)) :
    d.pullOp (r.W w) (x + T d.τ.P) = d.pullOp (r.W (w*d.z)) x := by
  have g : d.Local (d.X x + T d.τ.P) := (d.loc_periodic _).symm ▸ h
  simp only [pullOp, Function.comp_apply, d.Xstep, ← (h.2.2.2 _).1, ← (g.2.2.2 _).1]
  rw [unT]
  exact (d.hitch r.canon (r.defectW w) _).1 h.1

variable [StationAPI] [LowerAPI]

lemma forcing : ∃ f : Cx H,
    (∀ w, WField.Std d.S d.big (d.High - 3) (f w)) ∧
    (∀ w, WSmooth.Std d.S.domain d.big (d.pullOp (r.W w) - f w)) ∧
    f.Twist (T d.τ.P) d.z := by
  obtain ⟨ε,hε,c⟩ := d.collar
  let χ := PDE.cutRad (ε/2) ε
  have cd : ContDiff ℝ ∞ (χ ∘ sp) := (PDE.contDiff_cutRad ..).comp contDiff_sp
  have sw : WSmooth.Std d.S.domain 1 (χ ∘ sp) := by
    intro x hx
    refine periodic d.Ppos (T 1) cd ?_ (center_four x (d.sp_bound hx))
    rw [← T_eq]
    exact fun _ => congrArg χ (spT ..)
  have hi w : WField.Std d.S d.big (d.High - 3) (r.source χ w) := by
    simpa only [one_mul] using! sw.field.smul (r.op_w w) d.ws (.of_forall d.hi)
  refine ⟨_,hi,?_,?_⟩
  · have he := (continuous_rad (n := 3)).continuousAt (x := 0)
    obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp
      (he.eventually (gt_mem_nhds (show rad (0:V 3) < ε/2 by simpa)))
    intro w
    refine d.smooth_field ((r.op_w w).sub (hi w)) d.hi hδ (fun x hx => ?_)
    have eq : χ (sp x) = 1 := PDE.cutRad_one (half_pos hε).le (half_lt_self hε)
      (hd (by simpa)).le
    change d.pullOp (r.W w) x - χ (sp x) • _ = _
    rw [eq,one_smul]; exact sub_self _
  · intro w x
    change χ (sp (x + _)) • d.pullOp _ _ = χ (sp x) • d.pullOp _ _
    rw [spT]
    rcases lt_or_ge ‖sp x‖ ε with hx|hx
    · rw [r.op_step w (c x hx)]
    · have eq : χ (sp x) = 0 := PDE.cutRad_zero (half_pos hε).le (half_lt_self hε)
        (hx.trans (norm_le_rad _))
      rw [eq,zero_smul,zero_smul]

end Patch

structure Plug (r : d.Patch) (δ : ℝ) where
  g : Cx H
  twist : g.Twist (T d.τ.P) d.z
  support (w x) : δ ≤ ‖sp x‖ → g w x = 0
  pure (w) : WPure.Std d.S d.big (d.High - 2) (g w)
  residual (w) :
    WSmooth.Std d.S.domain d.big (d.pullOp (r.W w) - applyLC d.τ.tip.alc (g w))

omit [Engine] [Gear.Climate] [Tracks] in
lemma txT (t P : ℝ) (y : V 3) : tx (t + P) y = tx t y + T P :=
  tx_sp_ext rfl (by rw [spT,sp_tx,sp_tx])

section
variable [RegularityAPI] [StateAPI] [EmitAPI] [LawAPI] [Ha.PanelAPI] [SteerAPI] [StationAPI] [LowerAPI]

lemma solve [CorrectAPI] [ZoomAPI] (r : d.Patch) {δ} (hd : 0 < δ) :
    Nonempty (Plug d r δ) := by
  obtain ⟨f,fw,sm,ft⟩ := r.forcing
  let g := d.S.correct d.τ.tip.alc (0.44 * θ.α) d.big d.Plus δ f
  have hf w : WField.Std d.S d.big (d.Plus - 1) (f w) :=
    (fw w).mono_b d.ws (.of_forall (by intro; linarith only [d.room']))
  have h := d.windows.alc
  have gap := h.gap d.big_breath
  have sol := Sector.correct_works.solves gap hd hf
  refine ⟨g,?_,fun w x => Sector.correct_works.support _ _ _ _ _ _ _ _, fun w => ?_, fun w => ?_⟩
  · intro w x
    rw [← tx_sp x, ← txT]
    exact Sector.correct_works.echo gap hd hf rfl
      (fun t y _ => ev_const.mp h.periodic t y) (fun w t y _ => by rw [txT]; exact ft ..)
      w (x 0) (sp x)
  · refine gap.gain (sol w).1 (.const _) ?_
    have e : d.High - 2 - 1 = d.High - 3 := by ring
    simp only [e]
    simpa only [sub_add_cancel] using! (sol w).2.field.add (fw w)
  · simpa only [sub_sub_sub_cancel_right] using! (sm w).sub (sol w).2

end

structure Sleeve (δ : ℝ) : Prop where
  cut : δ ≤ d.τ.cut
  maps {x} : x ∈ d.D → ‖sp (d.Y x)‖ ≤ δ → d.Y x ∈ d.S.domain

lemma sleeve [MoldAPI] : ∃ δ > 0, d.Sleeve δ := by
  obtain ⟨δ,h,m⟩ := d.y_map
  exact ⟨_,lt_min h d.on.reg.pos,min_le_right .., fun hx hy =>
    m _ hx (hy.trans (min_le_left ..))⟩

namespace Plug

variable {d} {r : d.Patch} {δ : ℝ} (p : d.Plug r δ)

def localY : Cx H where
  toFun w := p.g w ∘ d.Y
  map_add' a b := by funext x; rw [map_add]; rfl
  map_smul' a b := by funext x; rw [map_smul]; rfl

lemma local_step : p.localY.Twist (T d.τ.P) d.z := by
  intro w x
  change p.g w (d.Y _) = _
  rw [d.Ystep,p.twist]; rfl

lemma shy (s : d.Sleeve δ) (w x) (hh : 0.12 < rad (sp x)) : p.localY w x = 0 :=
  p.support w _ (le_of_not_gt fun g => hh.not_ge (by
    simpa only [d.XY] using (d.rad_lt (g.le.trans s.cut)).le))

variable [RegularityAPI]

lemma germ (w x) (hx : δ < ‖sp (d.Y x)‖) : p.localY w =ᶠ[𝓝 x] 0 :=
  (((continuous_sp.comp d.Ycd.continuous).norm.continuousAt
    (x := x)).eventually (lt_mem_nhds hx)).mono fun _ h => p.support w _ h.le

lemma casesY (s : d.Sleeve δ) (w) {x : Hy (V 4)} (hx : Ev (x ∈ d.D)) :
    Ev (d.Y x ∈ d.S.domain) ∨ Ev (p.localY w =ᶠ[𝓝 x] 0) := by
  by_cases h : Ev (‖sp (d.Y x)‖ ≤ δ)
  · exact .inl ((hx.and h).mono fun h => s.maps h.1 h.2)
  · exact .inr ((ev_not.mpr h).mono fun h => p.germ _ _ (lt_of_not_ge h))

lemma loose (s : d.Sleeve δ) (w) : d.Loose (p.localY w) := by
  intro x hx
  rcases p.casesY s w hx.mem with h | h
  · have h := d.away_field (p.pure w).field
      ((Nat.cast_nonneg _).trans d.room) h hx.dist
    exact (limited d.Ycd hx.bound).comp_left
      (h.mono (amp_bound d.big_breath.toSteady hx.time))
  · exact AllJetAt.zero.congr h

lemma bound (s : d.Sleeve δ) (w) {x : Hy (V 4)}
    (hx : Ev (x ∈ d.D)) (ht : x 0 ≲ 1) :
    JetAt .base d.tuned 1 (p.localY w) x := by
  rcases p.casesY s w hx with h | h
  · have h := (p.pure w).jet d.ws d.tuned (.of_forall d.room) _ h
    exact (limited d.Ycd (d.limitedD hx ht) d.tuned).comp_left
      (h.mono (amp_bound d.big_breath.toSteady ht)) (.const _)
  · exact JetAt.zero.congr h

end Plug

section
omit [Engine] [Gear.Climate] [Tracks]

abbrev leaf := PDE.cutRad 0.12 0.132
def edge := PDE.periodize leaf

private lemma leaf0 {x} (h : 0.132 ≤ rad x) : leaf x = 0 :=
  PDE.cutRad_zero (by norm_num) (by norm_num) h
private lemma leafZ (x) (h : 0.132 < ‖x‖) : leaf x = 0 :=
  leaf0 (h.le.trans (norm_le_rad _))

lemma edge0 {x} (hx : x ∈ cube) (h : 0.132 < rad x) : edge x = 0 := by
  have : ‖x‖ ≤ 1/2 := by simpa [cube] using hx
  exact (PDE.periodize_eq' (by norm_num) leafZ (this.trans_lt (by norm_num))).trans (leaf0 h.le)

lemma edge1 {x} (h : rad x ≤ 0.12) : edge x = 1 :=
  (PDE.periodize_eq _ (((norm_le_rad x).trans h).trans_lt (by norm_num))).trans
    (PDE.cutRad_one (by norm_num) (by norm_num) h)

lemma edge_cd : ContDiff ℝ ∞ edge :=
  PDE.contDiff_periodize (PDE.contDiff_cutRad ..) (by norm_num) leafZ

lemma edge_per : Micro.TPer edge := PDE.isPeriodic_periodize _

def trim : (H) →ₗ[ℝ] F where
  toFun g t y := edge y • g (tx t y)
  map_add' _ _ := funext fun _ => funext fun _ => smul_add ..
  map_smul' a f := funext fun t => funext fun y => smul_comm (edge y) a (f (tx t y))

lemma trim_uncurry (g : H) :
    (trim g).uncurry = (fun x => edge (sp x) • g x) := by
  funext x; exact congrArg (fun y => edge (sp x) • g y) (tx_sp x)

end

namespace Plug

variable {d} {r : d.Patch} {δ ε : ℝ} (p : d.Plug r δ)

def sewn (ε : ℝ) := Cx.map trim (Cx.map (dress ε d.τ.P d.D) p.localY)

variable (s : d.Sleeve δ)
variable (h : dresser.Stats ε d.τ.P d.D (Ten ℝ))
include h

lemma per (w) : (p.sewn ε w).Per univ :=
  fun t _ x k => congrArg₂ (· • ·) (edge_per x k) (h.per _ t x k)

lemma sewn_twist : (p.sewn ε).Twist d.τ.P d.z := by
  intro w t
  funext y
  change edge y • dresser.op ε d.τ.P d.D (p.localY w) (tx (t+d.τ.P) y) = _
  rw [txT]
  unfold T
  have e := funext (p.local_step w)
  unfold T at e
  rw [h.echo d.domain_periodic,e]
  rfl

include s
lemma sewn_eq (w) : EqOn (p.sewn ε w).uncurry (p.localY w) d.D := by
  intro x hx
  change (trim (dresser.op ε d.τ.P d.D (p.localY w))).uncurry x = _
  rw [trim_uncurry]
  dsimp only
  rw [h.eqOn _ hx]
  rcases le_or_gt (rad (sp x)) 0.12 with hh | hh
  · rw [edge1 hh, one_smul]
  · rw [p.shy s _ _ hh, smul_zero]

variable [MoldAPI]

lemma pull_sewn (w) : EqOn (d.pull (p.sewn ε w)) (p.g w) d.S.domain :=
  fun x hx => (p.sewn_eq s h w (d.x_map hx)).trans (congrArg (p.g w) (d.YX x))

variable [RegularityAPI]

lemma loose_sewn (w) : d.Loose (p.sewn ε w).uncurry :=
  fun _ hx => (p.loose s w hx).congr (hx.mem.mono fun hx =>
    (p.sewn_eq s h w).eventuallyEq_of_mem (d.openD.mem_nhds hx))

omit h [MoldAPI] in
lemma high [MoldStencilAPI] (he : 0 < ε) (hd : Roomy ε d.D) (w) :
    (p.sewn ε w).Class (d.pitch + 1) univ := by
  intro t ht y
  change ContDiffAt ℝ _ (trim _).uncurry (tx t y)
  rw [trim_uncurry]
  have c := (edge_cd.comp contDiff_sp).of_le (WithTop.coe_le_coe.mpr
    (le_top (a := ((d.pitch + 1 : ℕ) : ℕ∞))))
  refine c.contDiffAt.smul ?_
  have j : JetAt .base (d.pitch + 1) 1
      (dress ε d.τ.P d.D (p.localY w)) (tx t y) := by
    refine jet_dress he d.Ppos (.of_forall le_rfl) (.of_forall hd)
      (fun x hx => p.bound s w (hx.mono fun h => h.1) ?_)
    have h : x 0 - t ≲ 1 := bound_one_iff.mpr ⟨1, hx.mono fun h => h.2.le⟩
    simpa using h.add (.const t)
  exact ev_const.mp j.cd

omit h in
lemma extension [MoldStencilAPI] [PanelAPI] :
    ∃ c : d.Correction, ∀ w, EqOn (d.pull (c.y w)) (p.g w) d.S.domain := by
  obtain ⟨ε,he,hd⟩ := d.roomy
  have h := hd.dress_stats (E := Ten ℝ) he d.Ppos
  refine ⟨⟨p.sewn ε,fun w => ?_,p.sewn_twist h,p.high s he hd,p.loose_sewn s h,
    fun w => ?_⟩, p.pull_sewn s h⟩
  · refine d.compact_canon ((p.high s he hd w).of_le d.k_le) (p.per h w)
      (fun t x hx hg => ?_)
    change edge x • dress ε d.τ.P d.D (p.localY w) (tx t x) = 0
    rw [edge0 hx hg, zero_smul]
  · have a := (p.pure w).mono_b d.ws (.of_forall (d.into.trans d.room'))
    exact a.congr d.ws (.of_forall (fun hx => p.pull_sewn s h w hx))

end Plug

variable [RegularityAPI] [StateAPI] [EmitAPI] [LawAPI] [Ha.PanelAPI] [SteerAPI]
variable [StationAPI] [LowerAPI] [MoldAPI] [ZoomAPI]

lemma correct [MoldStencilAPI] [CorrectAPI] (r : d.Patch) :
    ∃ c : d.Correction, ∀ w,
      WSmooth.Std d.S.domain d.big (d.pullOp (c.v r w)) := by
  obtain ⟨δ,hd,s⟩ := d.sleeve
  obtain ⟨p⟩ := d.solve r hd
  obtain ⟨c,hc⟩ := p.extension s
  refine ⟨c,fun w => (p.residual w).congr d.ws.isOpen_domain (.of_forall ?_)⟩
  intro _ x hx
  rw [Pi.sub_apply,eq_sub_iff_add_eq]
  have h : ContDiffAt ℝ 2 (d.pull (c.y w)) x :=
    ((c.canon w).cd2 _).comp _ (d.Xcd.contDiffAt.of_le (by decide))
  have e := j2_congr ((hc w).eventuallyEq_of_mem (d.validS.isOpen_domain.mem_nhds hx))
  have a : d.pullOp (c.y w) x = applyLC d.τ.tip.alc (p.g w) x :=
    (d.apply_pull d.τ.tip.lc (u := (c.y w).uncurry) h).trans
      (congrArg ((d.τ.tip.alc x).resid) e)
  rw [← a, ← Pi.add_apply, ← d.pullOp_add (c.control r w) (c.canon w),
    show c.v r w + c.y w = r.W w from sub_add_cancel ..]

end

section
open SmoothBranching SmoothBranching.Stab

open SmoothBranching.Ultra Branching.Wedge SmoothBranching.Wedge Branching.Cusp SmoothBranching.Cusp Branching.EAlg SmoothBranching.EAlg Branching.WJ SmoothBranching.WJ Filter Set
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.Weyl.Fast

open SmoothBranching.Extensions

variable [Engine] [Gear.Climate] [Tracks] {θ : Turf} (d : Chain θ)

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

abbrev Calm (A : ℝ → ℝ) (f : V 4 → E) :=
  WSmooth.Std d.S.domain A (f ∘ d.X)

structure Buff (A : ℝ → ℝ) (b : ℝ) (f : V 4 → E) : Prop where
  lower : WSmooth.Std d.S.lower A (f ∘ d.X)
  band : WBand.Std d.S A b (f ∘ d.X)

variable {d} {A : ℝ → ℝ} {b c : ℝ} {f : V 4 → E} {g : V 4 → F}

lemma Buff.prod (h : d.Buff A b f) (k : d.Buff A b g) :
    d.Buff A b (fun x => (f x, g x)) :=
  ⟨h.lower.prodMk k.lower,h.band.prodMk k.band⟩

lemma Buff.pi {f : V 4 → Fin 4 → E}
    (h : ∀ i, d.Buff A b (fun x => f x i)) :
    d.Buff A b f :=
  ⟨.pi (fun i => (h i).lower),.pi (fun i => (h i).band)⟩

lemma Buff.zero : d.Buff A b (0 : V 4 → E) := ⟨.zero,.zero⟩

variable [RegularityAPI]

lemma Buff.clm (L : E →L[ℝ] F →L[ℝ] G)
    (h : d.Buff 1 0 f) (k : d.Buff A b g) :
    d.Buff A b (fun x => L (f x) (g x)) :=
  ⟨by simpa using! h.lower.bilinear L k.lower,
    by simpa using! h.band.bilinear L k.band d.ws⟩

lemma Buff.lin [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (L : E →ₗ[ℝ] F →ₗ[ℝ] G) (h : d.Buff 1 0 f) (k : d.Buff A b g) :
    d.Buff A b (fun x => L (f x) (g x)) :=
  h.clm ((LinearMap.toContinuousLinearMap.toLinearMap.comp L).toContinuousLinearMap) k

lemma Buff.mono (h : d.Buff A b f) (e : c ≤ b) : d.Buff A c f :=
  ⟨h.lower,h.band.mono_b d.ws (.of_forall e)⟩

lemma buff (h : WField.Std d.S A b (f ∘ d.X)) (hb : 0 ≤ b) : d.Buff A 0 f :=
  ⟨h.lower d.ws,h.band d.ws (.of_forall hb)⟩

lemma buff_calm (h : d.Calm A f) : d.Buff A 0 f := buff h.field (le_refl 0)

lemma Buff.away (h : d.Buff A b f) {x : Hy (V 4)}
    (hx : Ev (x ∈ d.S.domain)) (hz : 1 ≲ ‖sp x‖) :
    AllJetAt .base (A (x 0)) (f ∘ d.X) x := by
  rcases domain_cases hx with g | g
  · exact h.lower x g
  · exact d.away_band h.band g hz

lemma calm_all (h : ∀ c, d.Buff A c f) : d.Calm A f := by
  intro x hx k
  rcases domain_cases hx with g | g
  · exact (h 0).lower x g k
  · simpa using (h k).band.jet d.ws k x g

lemma Buff.cd (h : d.Buff A b f) {x} (hx : x ∈ d.S.domain) :
    ContDiffAt ℝ ∞ (f ∘ d.X) x := by
  rcases domain_cases (.of_forall hx) with g | g
  · exact h.lower.contDiffAt (ev_const.mp g)
  · exact h.band.contDiffAt d.validS (ev_const.mp g)

lemma periodic_calm (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f (T d.τ.P)) :
    d.Calm 1 f := by
  intro x hx
  refine periodic d.Ppos (T 1) (hf.comp d.Xcd) ?_ (center_four x (d.sp_bound hx))
  rw [← T_eq]
  intro y; simp only [Function.comp_apply,d.Xstep,hp _]

lemma Ybuff (d : Chain θ) (i : Fin 4) :
    d.Buff 1 0 (pd i d.Y) := by
  apply buff_calm
  refine periodic_calm ?_ (fun x => ?_)
  · exact contDiff_iff_contDiffAt.mpr fun x => d.Ycd.contDiffAt.pd i le_rfl
  · rw [← pd_shift,funext d.Ystep,pd_add_const]

lemma Buff.partial (h : d.Buff A b f) (i)
    (k : ∀ j, WBand.Std d.S A c (pd j (f ∘ d.X))) :
    d.Buff A c (pd i f) := by
  let y (j) (x) := pd i d.Y (d.X x) j • pd j (f ∘ d.X) x
  let r (x) := ∑ j, y j x
  have e : EqOn (pd i f ∘ d.X) r d.S.domain := by
    intro x hx
    have v : ContDiffAt ℝ ∞ (f ∘ d.X) (d.Y (d.X x)) := by rw [d.YX]; exact h.cd hx
    have g := j1_comp (v.differentiableAt (by decide))
      (d.Ycd.differentiable (by decide) (d.X x))
    rw [show (f ∘ d.X) ∘ d.Y = f from funext fun z => congrArg f (d.XY z),d.YX] at g
    exact congrArg (fun z => z.2 i) g

  have w : WBand.Std d.S A c r := WBand.sum_apply (f := y) fun j _ => by
    simpa using! ((d.Ybuff i).band.apply j).smul (k j) d.ws
  have l : WSmooth.Std d.S.lower A r := WSmooth.sum_apply (f := y) fun j _ => by
    simpa using! ((d.Ybuff i).lower.apply j).smul (h.lower.pd j)
  exact ⟨l.congr d.ws.isOpen_lower (.of_forall fun hx => e (d.validS.lower_subset hx)),
    w.congr d.ws (.of_forall fun hx => e hx)⟩

lemma Buff.pder (h : d.Buff A b f) (i) :
    d.Buff A (b-1) (pd i f) :=
  h.partial i fun j => (h.band.pd j d.ws).mono_b d.ws
    (.of_forall (sub_le_sub_left (d.validS.weights.weight4 j).2 _))

lemma Buff.jet1 (h : d.Buff A b f) : d.Buff A (b-1) (j1 f) :=
  (h.mono (sub_le_self _ zero_le_one)).prod (.pi (fun i => h.pder i))

lemma Buff.jet2 (h : d.Buff A b f) : d.Buff A (b-1-1) (j2 f) :=
  (h.jet1.mono (sub_le_self _ zero_le_one)).prod (.pi (fun i =>
    .pi (fun j => (h.pder j).pder i)))

lemma buff_jet1 (h : WField.Std d.S A b (f ∘ d.X)) (hb : 1 ≤ b) :
    d.Buff A 0 (j1 f) := by
  have g := buff h (zero_le_one.trans hb)
  exact g.prod (.pi fun i => g.partial i fun j =>
    (h.pd j d.ws).band d.ws (.of_forall
      (sub_nonneg.mpr ((d.validS.weights.weight4 j).2.trans hb))))

lemma buff_jet1' (h : ∀ b, d.Buff A b f) (c) : d.Buff A c (j1 f) := by
  simpa using (h (c+1)).jet1

omit [RegularityAPI] in
lemma sp_outer (hf : Continuous f) (hp : Function.Periodic f (T d.τ.P))
    {r : E → F} (hr : ∀ x, sp x ∈ Ha.ki → ContDiffAt ℝ ∞ r (f x)) {x : Hy (V 4)}
    (hx : Ev (sp x ∈ Ha.ki)) : AllJetAt .base 1 r (f x) := by
  have hs : ‖sp x‖ ≲ 1 :=
    .of_le (.of_forall (norm_nonneg _)) (hx.mono fun h =>
      (norm_le_rad _).trans (le_trans h (by norm_num)))
  obtain ⟨j,_,h⟩ := recenter d.Ppos (T 1) (center_four x hs)
  simp only [← T_eq] at h
  have v := outer hf hr h
    (hx.mono fun hh => by
      rw [add_comm, ((show Function.Periodic (@sp 3) (T d.τ.P) from
        fun _ => spT ..).zsmul j).neg]
      exact hh)
  have e (j : ℤ) (x) : f (-(j • T d.τ.P) + x) = f x := by
    rw [add_comm,(hp.zsmul j).neg]
  simpa only [e] using v

lemma Buff.post [MoldAPI] (h : d.Buff 1 0 f) (hf : Continuous f)
    (hp : Function.Periodic f (T d.τ.P))
    {r : E → F} (hr : ∀ x, sp x ∈ Ha.ki → ContDiffAt ℝ ∞ r (f x)) :
    d.Buff 1 0 (r ∘ f) := by
  have hh (x : Hy (V 4)) (hx : Ev (x ∈ d.S.domain)) :=
    sp_outer hf hp hr (hx.mono fun h => d.in_ki (d.x_map h))
  constructor
  · exact h.lower.comp (H := r) fun x hx =>
      hh x (hx.mono fun h => d.validS.lower_subset h)
  · exact h.band.comp (H := r) fun x hx => by
      simpa using! hh x (hx.mono fun h => h.1)

variable [SteerAPI]

omit [SteerAPI] in
lemma Buff.post_der [MoldAPI] (h : d.Buff 1 0 f) (hf : Continuous f)
    (hp : Function.Periodic f (T d.τ.P)) (r : E → F)
    (hr : ∀ x, sp x ∈ Ha.ki → ContDiffAt ℝ ∞ r (f x))
    {v : V 4 → E} (g : d.Buff A b v) :
    d.Buff A b (fun x => fderiv ℝ r (f x) (v x)) :=
  (h.post hf hp (r := fderiv ℝ r) (fun _ h => (hr _ h).fderiv_right le_rfl)).clm
    (ContinuousLinearMap.id ℝ _) g

lemma flat_axis (h : LowFlat d.τ f) (k : ℕ) :
    Ev (∀ t ∈ d.S.time, Tendsto (fun v => jnorm k (f ∘ d.X) (tx t (tx v 0)))
      (𝓝[<] 0) (𝓝 0)) := by
  obtain ⟨r,cr,e,fr⟩ := h
  refine .of_forall fun t _ => ?_
  have h := d.interior.axis_tendsto t
  change Tendsto (fun v => d.X (tx t (tx v 0))) _ _ at h
  rw [← d.red] at h
  have ha := d.Ycd.continuous.continuousAt.tendsto.comp h
  simp only [Function.comp_def,d.YX] at ha
  have hk : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hr : ContDiffAt ℝ k r (d.X (T t)) := by rw [d.red]; exact (cr t).of_le hk
  have hx := (d.Xcd.of_le hk).contDiffAt (x := T t)
  have z : jnorm k r (d.X (T t)) = 0 := by
    rw [d.red]
    exact le_antisymm (jnorm_le_iff.mpr fun i _ => by simp [fr t i]) (jnorm_nonneg ..)
  have z' := jnorm_comp hr hx
  rw [z,mul_zero,zero_mul] at z'
  have lim := (hr.comp (T t) hx).continuousAt_jnorm.tendsto.comp ha
  rw [le_antisymm z' (jnorm_nonneg ..)] at lim
  exact lim.congr' ((e t).mono fun _ he =>
    jnorm_congr (he.symm.comp_tendsto d.Xcd.continuous.continuousAt.tendsto))

lemma all_buff (h : d.Calm A f) (g : LowFlat d.τ f) (c) :
    d.Buff A c f :=
  ⟨(buff_calm h).lower,h.band_flat d.ws (.const _) (flat_axis g)⟩

lemma fine (h : d.Calm d.big f) (g : LowFlat d.τ f) : d.Fine f := by
  refine ⟨g,fun {x} hx n => (h.rapid d.ws (flat_axis g) n x hx).mono (.mul .rfl ?_)⟩
  simp only [mul_pow]
  exact Budget.base.of_bound (Bound.rfl.const_mul _)

omit [SteerAPI] [RegularityAPI] in
lemma low_congr {r : V 4 → E} (e : Below d.τ r f) (g : LowFlat d.τ f) : LowFlat d.τ r :=
  let ⟨_,h,w,v⟩ := g
  ⟨_,h,e.trans w,v⟩

variable [FiniteDimensional ℝ E]

lemma split_lower [LowerAPI] (h : d.Buff d.big 0 f) (g : LowFlat d.τ f) :
    ∃ r, (∀ c, d.Buff d.big c r) ∧ WPure.Std d.S d.big 0 (f ∘ d.X - r ∘ d.X) := by
  let r := d.S.extend (f ∘ d.X) ∘ d.Y
  have eq : r ∘ d.X = d.S.extend (f ∘ d.X) := by funext x; simp [r,d.YX]
  have s : d.Calm d.big r := by
    unfold Calm; rw [eq]
    exact h.lower.extend_domain d.ws (d.big_breath.cont.mono fun h => h.continuousOn)
  have el : EqOn (r ∘ d.X) (f ∘ d.X) d.S.lower := by rw [eq]; exact d.S.extend_eqOn _
  have e : Below d.τ r f :=
    d.interior.below_of_lower d.validS rfl fun _ =>
      eventually_mem_nhdsWithin.mono fun _ ⟨_,hx,hy⟩ => hy ▸ el hx
  have a := all_buff s (low_congr e g)
  exact ⟨r,a,h.band.sub (a 0).band,.of_forall fun hx => sub_eq_zero.mpr (el hx).symm⟩

end

section Wave

variable {ι : Type} [Fintype ι]
variable {l : V 4 → LC ι ℝ} {f : V 4 → ι → ℝ} {b : ℝ}
variable [RegularityAPI]

lemma buff_lc (hc : d.Buff 1 0 l) (h : d.Buff d.big b f) :
    d.Buff d.big (b-1-1) (applyLC l f) := by
  let m : LC ι ℝ →ₗ[ℝ] Jet2 (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    LinearMap.mk₂ ℝ LC.resid (fun _ _ _ => LC.add_resid ..)
      (fun _ _ _ => LC.smul_resid ..) (fun _ _ _ => LC.resid_add ..)
      (fun _ _ _ => LC.resid_smul ..)
  exact hc.lin m h.jet2

lemma all_lc (hc : d.Buff 1 0 l) (h : ∀ b, d.Buff d.big b f) :
    d.Calm d.big (applyLC l f) :=
  calm_all fun b => by simpa using d.buff_lc hc (h (b+1+1))

variable [DecidableEq ι]

lemma shifted_lc (h : d.Buff d.big 0 f) (s : d.Calm d.big (applyLC l f)) :
    WSmooth.Std d.S.domain d.big (applyLC (d.τ.tip.al l) (f ∘ d.X)) := by
  refine s.congr d.ws.isOpen_domain (.of_forall ?_)
  intro _ x hx
  exact (d.apply_pull l ((h.cd hx).of_le (by decide))).symm

/-- The final bootstrap: an output with smooth source and vanishing lower jets. -/
lemma finish_lc [LowerAPI] [SteerAPI] [ZoomAPI]
    (w : WWindow d.τ d.S 0 (d.τ.tip.al l)) (hc : d.Buff 1 0 l)
    (h : d.Buff d.big 0 f) (s : d.Calm d.big (applyLC l f)) (g : LowFlat d.τ f) :
    d.Fine f := by
  obtain ⟨r,a,p⟩ := split_lower h g
  have q := (d.shifted_lc h s).sub
    (d.shifted_lc (a 0) (d.all_lc hc a))
  have q' : WSmooth.Std d.S.domain d.big
      (applyLC (d.τ.tip.al l) (f ∘ d.X - r ∘ d.X)) := by
    refine q.congr d.ws.isOpen_domain (.of_forall ?_)
    intro _ x hx
    have m := (h.cd hx).of_le (by decide : (2:ℕ∞ω) ≤ ∞)
    have n := ((a 0).cd hx).of_le (by decide : (2:ℕ∞ω) ≤ ∞)
    rw [Pi.sub_apply,eq_sub_iff_add_eq]
    unfold applyLC
    have z : ContDiffAt ℝ 2 (f ∘ d.X - r ∘ d.X) x := m.sub n
    rw [← LC.resid_add, ← j2_add z n, sub_add_cancel]
  have gap := w.gap d.big_breath
  have smooth := WSmooth.of_all d.ws (fun k => (gap.gain p (.const _) q'.field).field)
  refine fine ?_ g
  simpa using! smooth.add (calm_all a)

end Wave

/-! ## Tip coefficients -/

local notation "F" => Ground (Ten ℝ)

lemma s_smooth : ContDiff ℝ ∞ d.τ.tip.s.uncurry :=
  d.on.studio.setup.smooth.localS.cd

lemma tip_smooth : ContDiff ℝ ∞ d.τ.tip.env :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    (j1_cd d.s_smooth.contDiffAt le_rfl).prodMk contDiffAt_const

lemma one_low : 1 ≤ d.Low := by unfold Low; upar at d.valid.tower

open scoped _root_.Matrix

def config (x : V 4) := (d.τ.tip.env x, j1 d.τ.u.uncurry x)

lemma config_cont : Continuous d.config := d.tip_smooth.continuous.prodMk d.u_can.jt.fst

lemma config_per : Function.Periodic d.config (T d.τ.P) :=
  fun _ => Prod.ext (env_periodic d.on.periodic _)
    (j1_periodic (periodic_uncurry d.on.periodic.u) _)

lemma one_m : 1 ≤ d.τ.rates.m := by
  have h : |d.τ.rates.s - θ.Splan| < 0.01 := d.on.reg.bright.near
  have hs : 4 ≤ θ.Splan := by unfold Turf.Splan; upar at d.valid.tower
  unfold Frame.Rates.m Frame.Rates.mean
  linarith only [(abs_lt.mp h).1, hs,(d.weights.α 0).2,(d.weights.α 1).2]

variable [RegularityAPI]

lemma config_buff : d.Buff 1 0 d.config :=
  (buff_calm (periodic_calm d.tip_smooth (env_periodic d.on.periodic))).prod
    (buff_jet1 d.vocal.sounds.whole d.one_m)

set_option synthInstance.maxSize 2048
lemma mv {n m : Type} [Fintype n] [Fintype m]
    {M : V 4 → Matrix m n ℝ} {v : V 4 → n → ℝ} {b}
    (h : d.Buff 1 0 M) (g : d.Buff d.big b v) :
    d.Buff d.big b (fun x => M x *ᵥ v x) := by
  let L : Matrix m n ℝ →ₗ[ℝ] (n → ℝ) →ₗ[ℝ] (m → ℝ) :=
    LinearMap.mk₂ ℝ Matrix.mulVec Matrix.add_mulVec Matrix.smul_mulVec
      Matrix.mulVec_add (fun _ _ _ => Matrix.mulVec_smul ..)
  exact h.lin L g

variable [MoldAPI]

lemma post {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : Reduced.Param × Jet1 (Ten ℝ) → E)
    (hr : ∀ x, Reduced.Good x.2.1 → ContDiffAt ℝ ∞ r x) :
    d.Buff 1 0 (r ∘ d.config) :=
  d.config_buff.post d.config_cont d.config_per fun _ h => hr _ (d.good h)

lemma cw_buff : d.Buff 1 0 (cw d.τ.tip) :=
  d.post Reduced.cw (fun _ => Reduced.cw_cd contDiffAt_id)

lemma cons_buff {u : F}
    (h : WField.Std d.S d.big d.Low (d.pull u)) :
    d.Buff d.big 0 (cons d.τ.tip u.uncurry) :=
  d.config_buff.post_der d.config_cont d.config_per Reduced.C
    (fun _ h => Reduced.C_cd contDiffAt_id (d.good h))
    (Buff.zero.prod (buff_jet1 h d.one_low))

lemma D_buff : d.Buff 1 0 (Reduced.D ∘ d.config) :=
  d.post _ (fun _ => Reduced.D_cd contDiffAt_id)

lemma normE_buff : d.Buff 1 0 (Reduced.normE ∘ d.τ.u.uncurry) :=
  d.post (fun x => Reduced.normE x.2.1)
    (fun _ => Reduced.normE_cd contDiffAt_id.snd.fst)

lemma normC_buff : d.Buff 1 0 (fun x => (Reduced.normC (d.τ.u.uncurry x))⁻¹) :=
  d.post (fun x => (Reduced.normC x.2.1)⁻¹)
    (fun _ g => (Reduced.normC_cd contDiffAt_id.snd.fst g).matrix_inv g.normC_det)

lemma dif_buff {f : V 4 → Ten ℝ} (h : ∀ b, d.Buff d.big b f) (b) :
    d.Buff d.big b (dif d.τ.tip f) := by
  have je := buff_jet1' (fun c => d.mv d.normE_buff (h c)) b
  exact d.mv d.normC_buff (d.D_buff.clm (ContinuousLinearMap.id ℝ _) je)

variable [SteerAPI] [Reduced.ReducedAPI]

omit [RegularityAPI] [MoldAPI] [SteerAPI] [Reduced.ReducedAPI] in
lemma canon3 {u : F} (h : d.Canon u) (x) : ContDiffAt ℝ 3 u.uncurry x :=
  (h.smooth.of_le ((by decide : 3 ≤ 600).trans d.ordered)).at trivial

omit [RegularityAPI] [MoldAPI] [SteerAPI] in
lemma propagate {u : F} (h : d.Canon u) {x} (hx : ∀ᶠ y in 𝓝 x, d.Local y) :
    applyLC (cw d.τ.tip) (cons d.τ.tip u.uncurry) x =
      dif d.τ.tip (op d.τ.tip u.uncurry) x :=
  cw_eq (d.s_smooth.contDiffAt.of_le (by decide)) (d.canon3 d.u_can x)
    (d.good hx.self_of_nhds.1)
    (hx.mono fun _ h => h.2.2.1) (hx.mono fun _ h => h.2.1) (d.canon3 h x)

lemma source {u : F} (h : d.Canon u) (hc : d.Buff d.big 0 (cons d.τ.tip u.uncurry))
    (ho : ∀ b, d.Buff d.big b (op d.τ.tip u.uncurry)) :
    d.Calm d.big (applyLC (cw d.τ.tip) (cons d.τ.tip u.uncurry)) := by
  obtain ⟨ε,hε,loc⟩ := d.local_red
  intro x hx
  rcases away_split ‖sp x‖ hε with w | w
  · exact (d.buff_lc d.cw_buff hc).away hx w
  · refine (calm_all (d.dif_buff ho) x hx).congr (w.mono fun w => ?_)
    exact (continuous_sp.norm.continuousAt.eventually (gt_mem_nhds w)).mono fun _ hy =>
      d.propagate h (loc _ (by rw [d.YX]; exact hy))

variable [LowerAPI] [ZoomAPI] [StationAPI]

lemma fine_errors {u : F} (h : d.Canon u)
    (hv : WField.Std d.S d.big d.Low (d.pull u))
    (s : WSmooth.Std d.S.domain d.big (d.pullOp u))
    (o : LowFlat d.τ (op d.τ.tip u.uncurry)) (c : LowFlat d.τ (cons d.τ.tip u.uncurry)) :
    d.FineErrors u :=
  have hc := d.cons_buff hv
  ⟨fine s o, d.finish_lc d.windows.cw d.cw_buff hc (d.source h hc (all_buff s o)) c⟩

variable [StateAPI] [EmitAPI] [LawAPI] [Ha.PanelAPI] [MoldStencilAPI] [CorrectAPI]

lemma lift_jordan : JordanLift d.τ d.M d.z (d.x 0) := by
  obtain ⟨r⟩ := d.repair
  obtain ⟨c,s⟩ := d.correct r
  refine c.link r (fun w => d.fine_errors (c.control r w)
    ((r.low w).sub (c.pure w).field) (s w) ?_ ?_)
  · refine low_congr (fun t => (((c.below r w).trans (r.below w)) t).mono fun _ e =>
      e.eventually_nhds.mono fun _ e => ?_) (r.fixed w).2.1
    unfold op
    rw [j2_congr e]
    rfl
  · refine low_congr (fun t => (((c.below r w).trans (r.below w)) t).mono fun _ e =>
      e.eventually_nhds.mono fun _ e => ?_) (r.fixed w).2.2
    unfold cons
    rw [j1_congr e]
    rfl

theorem provides : JordanAPI where
  lift hs hv hz hx := lift_jordan ⟨_,_,_,_,hs,hv,hz,hx⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Play.Ray.Chain.provides

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Play.Ray.Chain
