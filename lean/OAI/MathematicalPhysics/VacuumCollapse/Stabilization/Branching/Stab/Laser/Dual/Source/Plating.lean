module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.Source.Shelter
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Micro.PhysicalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.Compare
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Wrap.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.AlmanacCabinet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.Cooling
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabDeskLatch
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.RenderBase
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.AlmanacLoader
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wiring
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabCuspPlayer
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBCarrier
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.Rim
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.Source

open scoped Names

open_stabilization_methods

open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.Ultra.UPar

/-!
# Plating the tip

Produces the shelter for Hm3. First we extract from the wedge
construction the smooth lower representatives: they limit smoothly
on the whole torus-sized patch even while only representing the
true field in a small sector near the tip. They also determine the
exact genuine tip readings. From this we make a well-behaved local
model and then "plate" a rough global backdrop with this smooth
metal. The global model agrees with the actual equation where
needed *and* has cold powers.

Next we show how this transfers the obstruction prices.
-/

set_option autoImplicit false

noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Dual
open _root_.Set _root_.Filter Topology
open scoped _root_.ContDiff

open SmoothBranching.Ultra Branching.Micro SmoothBranching.Micro Branching.Wedge SmoothBranching.Wedge Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg
open scoped SmoothBranching.FastInstances Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {e : Cal.Env} {N : Theater e}

set_option genInjectivity false
set_option genSizeOf false

open Foil Play Branching.Stab.Laser.Ray Play.Ray SmoothBranching.Stab.Laser.Ray

variable {θ : Turf}

private abbrev field (τ : Take θ) := τ.u.uncurry

private abbrev env (τ : Take θ) := (τ.scene.env τ.u).uncurry

private abbrev LC0 (τ : Take θ) := (τ.scene.lc τ.u).uncurry

private abbrev Membrane := V 4 → Ten ℝ

variable [Cusp.Engine]

/-- The smooth patch and limiting base station. -/
private structure Porch (N : Theater e) where
  base : Take e.θ
  period : base.P = N.P
  rates : base.rates = N.R.r
  ray (t) : base.tip.tip t = N.src t
  interior : Ray.Interior base
  basic : base.Basic
  steers : Ray.Steers base
  clears : Ev (Clears N.τ.rates N.rim.lo N.τ.tape)
  settings : Ev (N.τ.tip.s = base.tip.s)
  slot (t : ℝ) : TendsCAt ∞ uf (fun _ => N.τ.slots) base.slots t
  param : Fam ∞ (env base) (env N.τ)
  bottom : Membrane
  patch : Hy Membrane
  old : Time N.P bottom
  shift : Ev (Time N.P patch)
  tends : Fam ∞ bottom patch
  below : Below base bottom (field base)
  germ (x : Hy (V 4)) : Halo N x → Ev (Low N x) → Ev (patch =ᶠ[𝓝 x] field N.τ)

/-! ## Harvest from exterior registration -/

section
open Port.Control.Base (show0)
open Branching.Stab.Laser.Exterior SmoothBranching.Stab.Laser.Exterior

variable [Keys] [Port.Control.Base] [Album.Base] [Piano] [Requested] [Optics.Booth]
  [Aperture.Data] [Fill.Rim] [Next.West] [Fill.Data] [CompareAPI]
  [Tracks] [Plan] [Ray.Layout] [Mount] [Ray.Layout.Suit] [Wrap.Data] [Wrap.API]
  [Plan.API] [Fill.Aux] [Fill.API] [MoldAPI]
  {p : Hy (Cue e)} {z : Hy ℂ} {pin : Prop}

private abbrev base (e : Cal.Env) := (show0 e).toTake

private lemma harvest (h : Active p z pin) (g : (hall p z pin).Stage)
    (basic : (base e).Basic) (steers : Steers (base e)) (interior : Interior (base e)) :
    ∃ a : Porch (hall p z pin), a.base = base e := by
  let N := hall p z pin
  change N.Stage at g
  have comp := h.compare
  have pose0 := Wrap.API.metadata h.valid
  have plan := Plan.good h.valid
  have pose := pose0.pose p h.six
  have fill := Fill.grown h.valid
  obtain ⟨u, per, eq, tends⟩ := pose0.shadow
  have slots : Ev (Wrap.slots e p = N.τ.slots) :=
    comp.aperture.mono fun c => c.slots.symm
  have param : Ev (Wrap.param e (Exterior.board e) p = env N.τ) :=
    comp.aperture.mono fun c => congrArg Ground.uncurry c.env.symm
  let s := (Plan.mold e).core N.R.view 2
  have valid : s.Valid := plan.built.core_valid
  refine ⟨⟨base e, rfl, rfl, fun _ => rfl, interior, basic, steers, ?_, .of_forall rfl,
    ?_, ?_, u, Wrap.under e p, per, pose.under_periodic, tends p h.six, ?_, ?_⟩, rfl⟩
  · have e : N.rim.lo = (Plan.mold e).lo := fill.refines.lo
    change Ev (Clears _ N.rim.lo _)
    rw [e]
    filter_upwards [comp.fill, (fill.round.chair _ h.six).box] with i c b
    rw [c.tape]
    rw [Band.tape_apply]
    exact (Plan.mold _).clears ((Page.tsupport_long _ _).trans
      ((closure_minimal b (Page.isClosed_box _)).trans plan.box))
  · intro t
    exact (pose.reg.tends_slots t).congr ((tendsto_fst.eventually slots).mono
      (fun _ e => congrFun e _)) .rfl
  · intro x
    exact (pose.tends_param x).congr ((tendsto_fst.eventually param).mono
      (fun _ e => congrFun e _)) .rfl
  · apply interior.below_of_lower valid rfl
    intro t
    filter_upwards [self_mem_nhdsWithin] with y hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact eq (subset_closure hx)
  intro x hx low
  change Halo N x at hx
  change Ev (Low N x) at low
  have lower : Ev (Frame.unchart N.slot x ∈ s.lower) := by
    have v : Near (𝓝 0) (N.view.v x) := (hx.tiny g).apply 0
    filter_upwards [hx.coord g, g.rates_view, low, Near.ev_lt (.const _) v valid.bot_neg,
      (hx.rho g).ev_lt (.const _) valid.R.1] with i c r low bot rad
    rw [Sector.lower, mem_ofPred_eq, Frame.unchart, sp_tx, ← c]
    have e₁ : N.view.ρ x = s.ρ (N.view.coord x) := by rw [View.ρ, r]; rfl
    have e₂ : N.rim.lo = s.lo := fill.refines.lo
    rw [Low, e₁, e₂] at low
    exact ⟨trivial, e₁ ▸ rad, bot, low⟩
  have chart : Ev (Wrap.X e p = Frame.chart N.slot) :=
    slots.mono fun h => congrArg (fun q : ℝ → Cusp.Slots e.θ =>
      Frame.chart (fun t => (q t).frame)) h
  filter_upwards [chart, g.slot_ok, pose.lower, lower, comp.aperture,
    hx.wedge g low, g.wedge_open, g.basic] with i map ok same lo cmp hw op hb
  have c : ContinuousAt (Frame.unchart N.slot) x :=
    (Frame.cd_unchart (k := 0) (by
      apply contDiffAt_zero.mpr
      exact ⟨univ, univ_mem, fun t _ =>
        (hb.aligned.hasDerivAt t).continuousAt.continuousWithinAt⟩) (ok _)).continuousAt
  filter_upwards [op.mem_nhds hw, c (valid.isOpen_lower.mem_nhds lo)] with y yw yz
  have eq := (same (Frame.unchart N.slot y) yz).2.1
  rw [map, Frame.chart_unchart (ok _)] at eq
  exact eq.symm.trans (cmp.u (subset_closure yw)).symm

end

/-! ## Smooth convergence toolkit -/

section
omit [Cusp.Engine]

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x : E} {u : E → F} {U : Hy (E → F)}

private abbrev Shines (x : E) (u : E → F) (U : Hy (E → F)) :=
  TendsCAt ∞ uf @U u x

private lemma top (k : ℕ) : (k : ℕ∞ω) ≤ ∞ := by
  exact_mod_cast (show (k : ℕ∞) ≤ ⊤ from le_top)

private lemma Shines.pi {ι : Type} [Fintype ι] {u : E → ι → F} {U : Hy (E → ι → F)}
    (h : ∀ j, Shines x (fun y => u y j) (fun y => U y j)) : Shines x u U :=
  TendsCAt.infty fun k => .of_nearJet fun _ hx =>
    .pi hx fun j => ((h j).of_le (top k)).nearJet hx

private lemma Shines.pd {x : V 4} {u : V 4 → F} {U : Hy (V 4 → F)}
    (h : Shines x u U) (i : Fin 4) :
    Shines x (SmoothBranching.pd i u) (SmoothBranching.pd i U) :=
  TendsCAt.infty fun k => .of_nearJet fun _ hx =>
    ((h.of_le (top (k+1))).nearJet hx).pd i le_rfl

private lemma Shines.pds {x : V 4} {u : V 4 → F} {U : Hy (V 4 → F)}
    (h : Shines x u U) (l : List (Fin 4)) :
    Shines x (SmoothBranching.pds l u) (SmoothBranching.pds l U) := by
  induction l with
  | nil => exact h
  | cons i l ih => exact ih.pd i

private lemma Shines.post (h : Shines x u U) {p : F → G}
    (hp : ContDiffAt ℝ ∞ p (u x)) :
    Shines x (p ∘ u) (p ∘ U) :=
  h.andThen hp.tendsCAt

private lemma Shines.switch (h : Shines x u U)
    {w : E → F} {W : Hy (E → F)}
    (eq : ∀ y, u y = w y)
    (he : ∀ y : Hy E, Near (𝓝 x) y → Ev (U y = W y)) :
    Shines x w W := by
  obtain ⟨s, hs, e⟩ := exists_set_of_near (fun y => U y = W y) he
  refine h.congr ?_ (.of_forall eq)
  filter_upwards [tendsto_fst.eventually e, tendsto_snd.eventually hs] with z hz hs
  exact hz _ hs

private def Spot (u w : E → F) (x : E) :=
  ∃ᶠ y in 𝓝 x, u =ᶠ[𝓝 y] w

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private lemma Spot.eq {u w : E → F} (h : Spot u w x)
    (cu : ContinuousAt u x) (cw : ContinuousAt w x) :
    u x = w x := by
  by_contra e
  obtain ⟨y, g, ne⟩ := (h.and_eventually ((cu.sub cw).eventually_ne (sub_ne_zero.mpr e))).exists
  exact ne (sub_eq_zero.mpr g.self_of_nhds)

private lemma Spot.read_pds {x : V 4} {u w : V 4 → F} {m : ℕ} (h : Spot u w x)
    (cu : ContDiffAt ℝ m u x) (cw : ContDiffAt ℝ m w x)
    {l : List (Fin 4)} (hl : l.length ≤ m) :
    pds l u x = pds l w x := by
  have h' : Spot (pds l u) (pds l w) x :=
    h.mono fun _ e => e.eventuallyEq_nhds.mono fun _ e => e.pds_eq
  have le : 0 + (l.length : ℕ∞ω) ≤ m := by rw [zero_add]; exact_mod_cast hl
  exact h'.eq (cu.pds _ le).continuousAt (cw.pds _ le).continuousAt

end

namespace Porch

variable (a : Porch N)

private lemma tip (t : ℝ) :
    Shines t a.base.tip.tip N.τ.tip.tip :=
  Shines.post ((a.slot t).prodMk contDiffAt_id.tendsCAt)
    (p := fun x => x.1.frame.pt x.2)
    (Frame.Slot.cd_pt contDiffAt_fst.fst contDiffAt_snd)

private lemma oldSpot (t : ℝ) : Spot a.bottom (field a.base) (a.base.tip.tip t) :=
  a.interior.frequently a.below t

private lemma spot [Tracks] (g : N.Stage) {t : ℝ} {y : Hy ℝ} (hy : Near (𝓝 t) y) :
    Ev (Spot a.patch (field N.τ) (N.tip y)) := by
  let path : Hy (ℝ → V 4) := fun d => tx y ((N.slot y).X (tx d 0))
  have halo (d : Hy ℝ) (h : Near (𝓝[<] 0) d) : Halo N (path d) := by
    have hd : Near (𝓝 (0 : V 3)) (tx d 0) := by
      have h' : Near (𝓝 0) d := h.mono nhdsWithin_le_nhds
      have n : Near (𝓝 (tx 0 (0 : V 2))) (tx d 0) :=
        h'.map_nhds (continuous_id.tx continuous_const).continuousAt
      simpa using n
    exact ⟨t, (hy.prodMk (((seat g hy).prodMk hd).map_nhds
      (Frame.Slot.cd_X (k := 0) contDiffAt_fst contDiffAt_snd).continuousAt)).map_nhds
        (continuous_fst.tx continuous_snd).continuousAt⟩
  obtain ⟨s, hs, e⟩ := exists_set_of_near (l := 𝓝[<] (0 : ℝ))
    (fun d => a.patch =ᶠ[𝓝 (path d)] field N.τ) (by
      intro d h
      apply a.germ _ (halo d h)
      filter_upwards [(halo d h).coord g, g.slot_ok, h.ev self_mem_nhdsWithin] with i eq ok neg
      rw [Low, View.v, View.ρ, eq]
      simp only [path, tx_zero, sp_tx, (ok _).inv_X, Frame.Rates.rho_zero, zero_mul]
      exact neg)
  filter_upwards [e] with i e
  have c : Continuous path :=
    continuous_const.tx ((Frame.Slot.contDiff_X (k := 0) _).continuous.comp
      (continuous_id.tx continuous_const))
  have tend : Tendsto path (𝓝[<] 0) (𝓝 (N.tip y)) := by
    have same : path 0 = N.tip y := by
      change tx _ _ = tx y ((N.slot y).X 0)
      simp
    rw [← same]
    exact c.continuousWithinAt
  exact tend.frequently ((eventually_mem_set.mpr hs).mono (fun d => e d)).frequently

private lemma cd_field {τ : Take e.θ} (basic : τ.Basic) (t : ℝ) :
    ContDiffAt ℝ (Cusp.buffer e.θ) (field τ) (τ.tip.tip t) :=
  basic.reg.base.u _ (mem_univ _) _

private lemma waves [Tracks] (g : N.Stage) (t : ℝ) (k : Receipt.Key e.θ) :
    Shines t (pds k.val.toList (field a.base) ∘ a.base.tip.tip)
      (pds k.val.toList (field N.τ) ∘ N.τ.tip.tip) := by
  have len : k.val.toList.length ≤ Cusp.buffer e.θ :=
    (Receipt.key_length k).trans (by unfold Cusp.buffer Receipt.depth; omega)
  have h : Shines t (pds k.val.toList a.bottom ∘ a.base.tip.tip)
      (pds k.val.toList a.patch ∘ N.τ.tip.tip) :=
    (a.tip t).andThen (Shines.pds (a.tends _) _)
  apply h.switch
  · intro t
    exact (a.oldSpot t).read_pds ((a.tends _).contDiffAt.of_le (top _)) (cd_field a.basic t) len
  intro y hy
  filter_upwards [a.spot g hy, g.basic,
    ((a.tends _).of_le (top (Cusp.buffer e.θ))).nearJet ((a.tip t).near hy) |>.cd]
    with i spot basic cd
  exact spot.read_pds cd (cd_field basic y) len

private lemma pile [Tracks] (g : N.Stage) (t : ℝ) :
    Shines t (Receipt.pile a.base.tip) (Receipt.pile N.τ.tip) := by
  have settings (x : V 4) : Shines x a.base.tip.s.uncurry N.τ.tip.s.uncurry :=
    Shines.switch (U := a.base.tip.s.uncurry)
      (show Shines x a.base.tip.s.uncurry _ from ContDiffAt.tendsCAt
        a.basic.studio.setup.smooth.localS.cd.contDiffAt) (fun _ => rfl)
      (fun _ _ => a.settings.mono (fun e => by rw [e]))
  have rates : Shines t (fun _ => a.base.rates) (fun _ => N.τ.rates) :=
    Shines.switch (U := fun _ => a.base.rates)
      (show Shines t (fun _ => a.base.rates) _ from contDiffAt_const.tendsCAt)
      (fun _ => rfl) (fun _ _ => g.rates.mono fun e => a.rates.trans e.symm)
  exact (rates.prodMk ((Shines.pi (fun k : Receipt.Key e.θ =>
    (a.tip t).andThen ((settings _).pds k.val.toList))).prodMk
      (Shines.pi (fun k => a.waves g t k)))).prodMk (a.slot t)

/-! ## The local model -/

private def smear (τ : Take e.θ) (u : Membrane) : Sheet SymIx :=
  Reduced.form.lin ∘ fun x => (env τ x, j2 u x)

private abbrev oldLocal : Sheet SymIx := smear (e := e) a.base a.bottom

private abbrev localActual : Hy (Sheet SymIx) := smear (e := e) N.τ a.patch

omit [Cusp.Engine] in
private lemma j_shine {x} {u : Membrane} {U : Hy Membrane} (h : Shines x u U) :
    Shines x (j2 u) (j2 U) :=
  (h.prodMk (Shines.pi fun i => h.pd i)).prodMk
    (Shines.pi fun i => Shines.pi fun j => (h.pd j).pd i)

private lemma shine {x} (h : Reduced.Good (a.bottom x)) :
    Shines x a.oldLocal a.localActual := by
  have j := ((a.param x).prodMk (j_shine (a.tends x)))
  have d := Reduced.lin_cd (z := (env a.base x, j2 a.bottom x)) h
  have c := Shines.post (p := Reduced.form.lin) j d
  exact c

omit [Cusp.Engine] in
private lemma smear_eq (τ : Take e.θ) {u : Membrane} {x}
    (h : u =ᶠ[𝓝 x] field τ) :
    smear (e := e) τ u x = LC0 τ x := by
  have eq : j2 u x = τ.u.j2.uncurry x := by
    rw [Ground.uncurry_j2]
    exact Prod.ext (Prod.ext h.self_of_nhds (funext fun i => h.pd_eq))
      (funext fun i => funext fun j => h.pds_eq (l := [i, j]))
  rw [smear, Function.comp_apply, eq]; rfl

private lemma smear_period {τ : Take e.θ} (basic : τ.Basic)
    {u : Membrane} (p : Time τ.P u) :
    Time τ.P (smear (e := e) τ u) := by
  have pdper {v : Membrane} (h : Time τ.P v) (i : Fin 4) : Time τ.P (pd i v) := by
    intro x; rw [pd, ← fderiv_comp_add_right, funext h]; rfl
  intro x
  have eq : j2 u (x + tx τ.P 0) = j2 u x :=
    Prod.ext (Prod.ext (p x) (funext fun i => pdper p i x))
      (funext fun i => funext fun j => pdper (pdper p j) i x)
  have ep : env τ (x + tx τ.P 0) = env τ x := by
    have pe := basic.studio.periodic.env Ha.orthodox basic.toLive.period
    simp only [env, Ground.uncurry, sp_add, Pi.add_apply, tx_zero, sp_tx, add_zero]
    exact congrFun (pe _) _
  simp only [smear, Function.comp_apply, eq, ep]

private lemma oldTime : Time N.P a.oldLocal :=
  a.period ▸ smear_period a.basic (a.period.symm ▸ a.old)

private lemma shiftTime [Tracks] (g : N.Stage) : Ev (Time N.P a.localActual) := by
  filter_upwards [g.basic, g.period, a.shift] with i b e p
  exact e ▸ smear_period b (e.symm ▸ p)

variable [Tracks]

omit [Tracks] in
private lemma good (t : ℝ) : Reduced.Good (a.bottom (N.src t)) := by
  rw [← a.ray, (a.oldSpot t).eq (a.tends _).contDiffAt.continuousAt
    (cd_field a.basic t).continuousAt]
  exact a.basic.reg.good _ (mem_univ _)

include a in
private lemma locates (g : N.Stage) :
    ∃ s : Line, (∀ t, s.atTime t = N.src t) ∧ Function.Periodic s.loc N.P := by
  have sm : ContDiff ℝ ∞ N.src := by
    rw [← funext a.ray]
    exact contDiff_iff_contDiffAt.mpr fun t => (a.tip t).contDiffAt
  refine ⟨⟨fun t => sp (N.src t), sm.sp, ?_⟩, fun t => tx_sp (N.src t), ?_⟩
  · intro t
    have c := g.mem_chamber.mp (g.cap_sub (by norm_num) (g.src_cap t))
    exact (norm_le_rad _).trans (le_trans c (by norm_num : (0.133 : ℝ) ≤ 1/5))

  · intro t
    have h := g.ok.aligned.periodic t
    change sp (tx (t + N.P) ((N.R.s (t + N.P)).X 0)) = sp (tx t ((N.R.s t).X 0))
    rw [sp_tx, sp_tx, h]

private lemma radius (g : N.Stage) {s : Line} (hs : ∀ t, s.atTime t = N.src t)
    (per : Function.Periodic s.loc N.P) :
    ∃ r : ℝ, 0 < r ∧ ∀ x, ‖s.off x‖ ≤ r → Shines x a.oldLocal a.localActual := by
  let f (y : V 3) t := a.bottom (tx t (y + s.loc t))
  have p y : Function.Periodic (f y) N.P := by
    intro t; simp only [f, per t]
    simpa only [← tx_add, add_zero] using a.old (tx t (y + s.loc t))
  have o : IsOpen {z : ℝ × V 3 | Reduced.Good (f z.2 z.1)} :=
    Reduced.isOpen_good.preimage (a.tends.cd.continuous.comp
      (continuous_fst.tx (continuous_snd.add (s.smooth.continuous.comp continuous_fst))))
  obtain ⟨u, v, _, ov, time, zero, h⟩ := generalized_tube_lemma
    (isCompact_Icc (a := 0) (b := N.P)) (isCompact_singleton (x := 0)) o (by
      rintro ⟨t, y⟩ ⟨_, hy⟩
      obtain rfl := mem_singleton_iff.mp hy
      simpa [f, ← hs, Line.atTime] using a.good t)
  obtain ⟨r, pos, ball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ov.mem_nhds (zero rfl))
  refine ⟨r, pos, fun x hx => a.shine ?_⟩
  obtain ⟨n, m, _⟩ := existsUnique_sub_zsmul_mem_Ico g.pos (x 0) 0
  rw [zero_add] at m
  have e := h (a := (_, s.off x))
    ⟨time (Ico_subset_Icc_self m), ball (mem_closedBall_zero_iff.mpr hx)⟩
  change Reduced.Good (f (s.off x) (x 0 - n • N.P)) at e
  rw [(p _).sub_zsmul_eq] at e
  simpa [f, Line.off] using e

omit [Tracks] in
private lemma ref : Below a.base a.oldLocal (LC0 a.base) := by
  intro t
  filter_upwards [a.below t] with d hd
  exact hd.eventuallyEq_nhds.mono fun _ germ => smear_eq a.base germ

private lemma raw_match (g : N.Stage) (x : Hy (V 4)) (hx : Halo N x)
    (low : Ev (Low N x)) :
    Ev (polish (a.localActual x) = N.real x) := by
  filter_upwards [a.germ x hx low, g.good_real, hx.cap g] with i germ good cap
  change polish (smear _ _ x) = LC0 N.τ x
  rw [smear_eq _ germ]
  exact polish_eq (good x (g.cap_sub (by norm_num) cap))

omit [Tracks] in
private lemma flat {s : Line} (hs : ∀ t, s.atTime t = N.src t) {f : Sheet SymIx}
    (cd : ContDiff ℝ (↑(200000:ℕ)) f)
    (eq : Below a.base f (LC0 a.base)) :
    s.Flat (a.oldLocal - f) 1 := by
  intro t
  rw [hs]
  have c : ContDiffAt ℝ (↑(3:ℕ)) (a.oldLocal - f) (N.src t) :=
    ((a.shine (a.good t)).contDiffAt.of_le (top _)).sub
      (cd.contDiffAt.of_le (by norm_num))
  refine ⟨c, fun j hj => ?_⟩
  have e : Spot (iteratedFDeriv ℝ j (a.oldLocal - f)) 0 (N.src t) := by
    rw [← a.ray]
    refine (a.interior.frequently (a.ref.trans eq.symm) t).mono (fun y h => ?_)
    have z : a.oldLocal - f =ᶠ[𝓝 y] 0 := h.mono fun _ hy => sub_eq_zero.mpr hy
    simpa using z.iteratedFDeriv (𝕜 := ℝ) (n := j)
  exact e.eq (c.continuousAt_iteratedFDeriv (by exact_mod_cast hj.le)) continuousAt_const

private lemma shelter [He.RenewalAPI] (g : N.Stage) {f : Sheet SymIx}
    (bi : Bi N.P f) (cd : ContDiff ℝ (↑(200000:ℕ)) f)
    (good : ∀ x, (f x).good) (eq : Below a.base f (LC0 a.base))
    (cold : He.Cold N.P (sound f) (J e 3000) (He.inflate {sp (N.src 0)}) (bar N)) :
    Nonempty (Shelter N) := by
  obtain ⟨s, hs, per⟩ := a.locates g
  obtain ⟨r, pos, rad⟩ := a.radius g hs per
  have loc : sp (N.src 0) = s.loc 0 := by rw [← hs, Line.atTime, sp_tx]
  rw [loc] at cold
  obtain ⟨q, Q, pl, c, d, p, m, live⟩ := plate g.one per bi cd good cold a.oldTime
    (a.flat hs cd eq) (a.shiftTime g) pos rad
  have patch (t : ℝ) : ∀ᶠ x in 𝓝 (N.src t), ‖s.off x‖ ≤ d := by
    have ct : Continuous s.off :=
      continuous_sp.sub (s.smooth.continuous.comp (continuous_apply 0))
    exact ct.norm.continuousAt (ge_mem_nhds (by simpa [← hs, Line.atTime, Line.off]))
  refine ⟨⟨s, a.base, q, Q, hs, a.ray, a.period, a.rates, a.basic, a.steers, ?_, ?_,
    pl, c, a.pile g, a.clears⟩⟩
  · apply Below.trans _ eq
    have step : Below a.base q (polish ∘ a.oldLocal) := by
      apply a.interior.below
      intro t; rw [a.ray]
      exact (patch t).mono fun _ h => m h
    apply step.trans
    intro t
    filter_upwards [(a.ref.trans eq.symm) t] with _ e
    filter_upwards [e] with x e
    rw [Function.comp_apply, e, polish_eq (good x)]
  · intro x hx low
    have got := a.raw_match g x hx low
    obtain ⟨t, h⟩ := hx
    filter_upwards [got, h.ev (patch t), live] with _ e sm fit
    exact (fit sm).trans e

end Porch

/-! ## Finding a cold backdrop at the base -/

private lemma rate {τ : Take e.θ} (h : τ.Basic) :
    1 - τ.rates.κ * (J e 3000 - 1/2) < -2 * (e.θ.α ^ 9 * τ.rates.κ) := by
  have v : τ.rates.κ⁻¹ + 1/2 - (e.θ.S - 0.2) < 1e-2 :=
    (le_abs_self _).trans_lt h.reg.bright.near
  have p := h.aligned.valid.κ_pos
  have lt : τ.rates.κ⁻¹ < J e 3000 - 1/2 - 2 * e.θ.α ^ 9 := by
    unfold J; push_cast
    linarith only [v, show e.θ.α ^ 9 < 1 by upar at h.valid.tower]
  linarith only [(inv_lt_iff_one_lt_mul₀' p).mp lt]

omit [Cusp.Engine] in
private lemma inj : Function.Injective (LC.toComplex (I := SymIx)) := by
  intro x y e
  have same := congrArg Prod.fst e
  refine Prod.ext same (Prod.ext ?_ ?_)
  · ext i j k
    exact Complex.ofReal_injective (congrArg (fun z : LC SymIx ℂ => z.2.1 i j k) e)
  · ext i j
    exact Complex.ofReal_injective (congrArg (fun z : LC SymIx ℂ => z.2.2 i j) e)

omit [Cusp.Engine] in
private lemma backdrop {f : Sheet SymIx} {P : ℝ} (h : Gear.Reel P (sound f)) :
    Bi P f ∧ ∀ x, (f x).good := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x
    rw [← tx_sp x, ← tx_add, add_zero]
    exact inj (congrFun (h.period _) _)
  · intro t _ q k
    exact inj (h.region.per (mem_univ t) q k)
  intro x
  rw [← tx_sp x]
  obtain ⟨_, hx⟩ := h.region.hyp (mem_univ (x 0))
  exact hx.goodA (sp x)

variable [Tracks] [Gear.Climate] [Gear.ClimateAPI] [Gear.EnclosureAPI] [Gear.CoolingAPI]
  [He.RenewalAPI] [Ha.ThermostatAPI] [Gear.ThermalLaw] [CabinetAPI] [FamiliarAPI]

private lemma shelter (g : N.Stage) (a : Porch N) (r)
    (tune : a.base.Tuned r) : Nonempty (Shelter N) := by
  have live := a.basic.toLive.of_le (m := 500000) le_top
  obtain ⟨k, hk⟩ := live.ready_eventually.exists
  let p : Props := ⟨k, 0, 0, 0⟩
  let f : Sheet SymIx := (a.base.real p).lc.uncurry
  have same : sound f = (a.base.mach p).w := by
    funext t x
    unfold sound f
    rw [Ground.uncurry_tx]
    rfl
  have real := same.symm ▸ live.realizes (p := p) hk
  obtain ⟨bi, good⟩ := backdrop real.toReel
  refine a.shelter g (a.period ▸ bi) ?_ good ?_ ?_
  · apply contDiff_iff_contDiffAt.mpr
    intro x; rw [← tx_sp x]
    refine ((a.basic.machine_classes p).1 (x 0) (mem_univ _) (sp x)).of_le ?_
    exact_mod_cast (show 200000 ≤ e.θ.xt / 100 by
      have : 2000000000000 ≤ e.θ.S := by upar at g.valid.tower
      unfold Turf.xt; omega)
  · apply a.interior.below
    intro t; rw [a.ray]
    have op : IsOpen (N.rim.cap (-2)) :=
      isOpen_lt g.built.smooth.continuous continuous_const
    filter_upwards [op.mem_nhds (g.src_cap t)] with x hx
    exact (CabinetAPI.match_clip (p := p) live.studio hk).lc _
      (g.mem_chamber.mp (g.cap_sub (by norm_num) hx))
  · have red : a.base.red.1 = sp (N.src 0) := by
      rw [← a.ray]
      exact (sp_tx _ _).symm
    have cold := Gear.Climate.Warm.tip_cold tune.warm
      (tune.toMellow.rated live) real
      (by unfold J; push_cast; linarith) (rate a.basic)
    rw [red, a.period, a.rates] at cold
    exact cold

open Branching.Stab.Laser.Exterior SmoothBranching.Stab.Laser.Exterior

public theorem shelterProvider [Booking] [StageAPI] [MoldAPI] [Keys] [Requested]
    [Album.Base] [Port.Control.Base] [Ray.Layout] [Plan] [Mount] [Ray.Layout.Suit]
    [Aperture.Data] [Optics.Booth] [Piano] [Wrap.Data] [Wrap.API]
    [Fill.Rim] [Next.West] [Fill.Data] [Fill.Aux] [CompareAPI] [Roster] [Plan.API] [Fill.API]
    [Stab.Stage] [Port.Control.RenderBaseAPI] [Wedge.StageAPI] [Ray.SteerAPI]
    [Cal.SiteCore] [Cal.SiteData] [StoryAPI] [PaletteAPI] [PaletteGearAPI] [LatchAPI] :
    ShelterAPI where
  safe h := by
    obtain ⟨_, _, _, act, rfl⟩ := book_iff.mp h
    have g := stage h
    have station := Port.Control.RenderBaseAPI.rendered act.valid
    have b := station.bare
    obtain ⟨r, tune⟩ := b.exists_tuned
    obtain ⟨a, eq⟩ := harvest act g tune.toBasic
      (Ray.SteerAPI.wave (sealed station b.ready b.circle))
      (Ray.SteerAPI.interior tune.toPlaying tune.off)
    exact shelter g a r (eq.symm ▸ tune)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Dual.Source.shelterProvider

end

/-!
# Echoes under the source line

For Hm3 (cf. V.M6), use short-time exact agreement with
true evolution below an outgoing surface to transfer prices.
-/

noncomputable section

open scoped SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Dual
open _root_.Set _root_.Filter Topology
open scoped _root_.ContDiff

open SmoothBranching.Ultra Branching.Micro SmoothBranching.Micro Branching.Wedge SmoothBranching.Wedge Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg
open scoped SmoothBranching.FastInstances Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {e : Cal.Env} {N : Theater e}

set_option genSizeOf false
set_option genInjectivity false

/-! ## No playing under the lower sector -/

private lemma dil_miss {r : Frame.Rates} (w : r.Weights) {p : Page} {lo : ℝ}
    (c : Clears r lo p) {y : V 3} (h : y 0 < r.rho (sp y) * lo) (s) :
    r.dil s * y ∉ tsupport p := by
  rw [← w.scale_exp]
  intro hs
  have e := c _ hs
  rw [Pi.mul_apply, Frame.Rates.scale_zero,
    show r.rho (sp (r.scale _ * y)) = _ from w.rho_scale (Real.exp_pos _) (sp y)] at e
  have a : y 0 < (lo + 5) * r.rho (sp y) := by linarith [w.rho_nonneg (sp y)]
  exact not_lt.mpr e (by rw [mul_left_comm (lo + 5)]; gcongr)

variable [Cusp.Engine] {θ : Turf}

private lemma dcusp [Cusp.EmitAPI] [Cusp.FlashAPI] {τ : Take θ} {s : Song θ} (g : τ.Basic)
    (w : τ.rates.Weights) (hd : s.tape = 0) {lo} (c : Clears τ.rates lo τ.tape)
    {x : V 4} (hz : ‖sp x‖ ≤ 0.6)
    (h : let y := (τ.frame (x 0)).inv (sp x); y 0 < τ.rates.rho (sp y) * lo) :
    (τ.dcusp s).uncurry x = 0 := by
  obtain ⟨R, r, page⟩ := g.tape
  have v := g.reg.toWell.view (mem_univ (x 0))
  rw [Take.dcusp_apply, hd, Ground.uncurry_apply, Cusp.EmitAPI.dplay g.valid g.pos _ _ v,
    tx_sp, map_zero, Pi.zero_apply, add_zero]
  have sum := (Cusp.EmitAPI.sum g.valid g.pos (Cusp.fed_const r page) hz v).2
  rw [sum.unique (a₂ := 0)]
  · rfl
  refine (hasSum_zero (α := _)).congr_fun fun j => ?_
  rw [(Cusp.FlashAPI.vanish g.valid τ.cut (j * τ.P) v.toFine
    (dil_miss w c h _)).fderiv_eq]
  simp

/-! ## An ordinary patch argument -/

private abbrev Sheet := Foil.Sheet SymIx

private def Speed (C : ℝ) (g : Mat 4 4) : Prop :=
  ∀ v, 0 < v 0 → bil g v v < 0 → ‖v‖ ≤ C * v 0

private structure Match (τ : Take θ) (m : Sheet) (x : V 4) : Prop where
  shop : sp x ∈ Ha.shopI.out
  cusp (s : Song θ) (h : s.tape = 0) : (τ.dcusp s).uncurry x = 0
  model : m x = (τ.scene.lc τ.u).uncurry x
  symbol : (m x).a = Gear.symbol (τ.I x)

open Metric

private structure Box (τ : Take θ) (m : Sheet) (W : Set (V 4))
    (z : V 4) (a b r C ε : ℝ) : Prop where
  ward : Life.Ward τ ε W (Icc a b)
  radius : 0 < r
  fast : 0 < C
  clear : Life.Clear τ
  smooth : ContDiff ℝ 1 m
  good : ∀ x, (m x).good
  ab : a < b
  short : C * (b - a) ≤ r
  locate : ∀ t ∈ Icc a b, τ.tip.tip t ∈ ball z r
  speed : ∀ x ∈ ball z (4*r), Speed C (τ.I x) ∧ Sliced (τ.I x)
  agree : ∀ x ∈ ball z (4*r) ∩ W, Match τ m x

omit [Cusp.Engine] in
private lemma finish_eq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {x : X} {U V : Set X} (n : U ∈ 𝓝 x) (m : x ∈ closure V)
    {f g : X → Y} (cf : ContinuousAt f x) (cg : ContinuousAt g x)
    (h : ∀ y ∈ U ∩ V, f y = g y) : f x = g x :=
  closure_minimal (show (fun y => (f y, g y)) '' (U ∩ V) ⊆ diagonal Y from
      image_subset_iff.mpr fun _ => h _) isClosed_diagonal
    (mem_closure_image (cf.prodMk_nhds cg) (mem_closure_iff_frequently.mpr
      ((mem_closure_iff_frequently.mp m).mp (eventually_mem_set.mpr n |>.mono fun _ h v => ⟨h, v⟩))))

section
variable {τ : Take θ} {m : Sheet} {W : Set (V 4)} {z x : V 4} {a b r C ε : ℝ}
  (B : Box τ m W z a b r C ε)
include B

private lemma transfer (hx : x ∈ ball z (4*r)) (w : x ∈ closure W)
    {v : V 4} (hv : bil (m x).a⁻¹ v v < 0) : bil (τ.I x) v v < 0 := by
  have hs := (B.speed x hx).2
  have sym : (m x).a = Gear.symbol (τ.I x) :=
    finish_eq (isOpen_ball.mem_nhds hx) w B.smooth.continuous.continuousAt.fst
      ((Gear.symbol_cd (n := 1) hs).continuousAt.comp
        (Reduced.decode_cd (B.clear.smooth.at (mem_univ _))).continuousAt)
      fun y hy => (B.agree y hy).symbol
  obtain ⟨s, pos, t⟩ := Gear.symbol_inv hs
  rw [sym, t, bil, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hv
  exact neg_of_mul_neg_right hv pos.le

private def Box.zone (_B : Box τ m W z a b r C ε) : Set (V 4) :=
  closure W ∩ {x | x 0 ∈ Icc a b} ∩ {x | dist x z ≤ r + C * (b - x 0)}

private lemma holds (hx : x ∈ ball z r) (w : x ∈ closure W) (t : x 0 ∈ Icc a b) :
    x ∈ B.zone :=
  ⟨⟨w, t⟩, (le_of_lt hx).trans (le_add_of_nonneg_right
    (mul_nonneg B.fast.le (sub_nonneg.mpr t.2)))⟩

private lemma inside (hx : x ∈ B.zone) : x ∈ ball z (4*r) := by
  rw [mem_ball]
  dsimp [Box.zone] at hx
  refine lt_of_le_of_lt hx.2 ?_
  calc
    _ ≤ r + C * (b-a) := by gcongr; exact B.fast.le; exact hx.1.2.1
    _ < _ := by linarith only [B.short, B.radius]

private lemma domain :
    PDE.Depends (fun x => (m x).a⁻¹) B.zone {x | x 0 = a} := by
  apply PDE.Depends.forward
  · exact (isCompact_closedBall z (4*r)).of_isClosed_subset
      ((isClosed_closure.inter (isClosed_Icc.preimage (continuous_apply _))).inter
        (isClosed_le (by fun_prop) (by fun_prop)))
      fun _ h => ball_subset_closedBall (inside B h)
  intro x hx
  rcases hx.1.2.1.eq_or_lt with eq|lt
  · exact .inr eq.symm
  left
  intro v t hv
  have neg := transfer B (inside B hx) hx.1.1 hv
  filter_upwards [B.ward.step x hx.1.1 hx.1.2 v t neg,
    Ioo_mem_nhdsGT (div_pos (sub_pos.mpr lt) t)] with s w hs
  refine ⟨⟨w, le_sub_comm.mpr ((lt_div_iff₀ t).mp hs.2).le,
    (sub_le_self _ (mul_pos hs.1 t).le).trans hx.1.2.2⟩, ?_⟩
  change dist _ _ ≤ _ + _ * (_ - (x 0 - s * v 0))
  refine (dist_triangle _ x _).trans ?_
  rw [dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg, norm_smul,
    Real.norm_of_nonneg hs.1.le]
  refine (add_le_add (mul_le_mul_of_nonneg_left
    ((B.speed x (inside B hx)).1 v t neg) hs.1.le) hx.2).trans ?_
  exact le_of_eq (by ring)

end

variable [Tracks]

private structure Duel (τ : Take θ) (m : Sheet) (W : Set (V 4)) (z : V 4)
    (a b r C ε : ℝ) (u : Tone) (q : Chords θ) (s : Song θ) : Prop
    extends Box τ m W z a b r C ε where
  plays : Plays τ (Icc a b) u q
  eqn : ∀ x ∈ ball z (4*r), x 0 ∈ Icc a b → wc m u.uncurry x = 0
  high : (raw θ 6).mem (stamp u q a)
  flow : τ.FlowOn false (Icc a b) s
  quiet : s.drive = 0
  initial : τ.slice a s = can (stamp u q a)

namespace Duel

variable {τ : Take θ} {m : Sheet} {W : Set (V 4)} {z : V 4} {a b r C ε : ℝ}
  {u : Tone} {q : Chords θ} {s : Song θ}
  (D : Duel τ m W z a b r C ε u q s) {x : V 4}
include D

private lemma tape : s.tape = 0 := by rw [Song.tape, D.quiet, map_zero]

private lemma plain (hx : x ∈ ball z (4*r) ∩ W) :
    (τ.drem s).uncurry =ᶠ[𝓝 x] s.u.uncurry := by
  filter_upwards [(isOpen_ball.inter D.ward.roomy.isOpen).mem_nhds hx] with y hy
  rw [Take.drem_apply]
  exact sub_eq_self.mpr ((D.agree y hy).cusp s D.tape)

private lemma cd (ht : x 0 ∈ Icc a b) :
    ContDiffAt ℝ 2 u.uncurry x := by
  apply (D.plays.cd.at ht).of_le
  exact_mod_cast show 2 ≤ Cusp.buffer θ from by
    unfold Cusp.buffer Cusp.N; upar at D.clear.valid.tower

variable [LawAPI]

private lemma true_cd (ht : x 0 ∈ Icc a b) : ContDiffAt ℝ 2 s.u.uncurry x :=
  (free_wave D.clear D.flow D.quiet).1 x ht

private lemma slice {t p} (hx : tx t p ∈ ball z (4*r) ∩ W) (ht : t ∈ Icc a b) :
    s.u.uncurry (tx t p) = (τ.slice t s).pair.1 p ∧
    pd 0 s.u.uncurry (tx t p) = (τ.slice t s).pair.2 p := by
  have g := D.clear.toBasic
  have eq := D.plain hx
  rw [(D.flow.tune g .free).slice_pair g (D.tape.symm ▸ Take.Spool.zero) ht,
    ← eq.self_of_nhds, ← (eq.pd 0).self_of_nhds]
  refine ⟨Ground.uncurry_tx .., dt_pair ?_⟩
  exact ((D.true_cd ht).differentiableAt (by decide)).congr_of_eventuallyEq eq

variable [MoldStencilAPI] [ParaPhysAPI]

private lemma data {p} (hx : tx a p ∈ ball z (4*r) ∩ W) :
    s.u.uncurry (tx a p) = u.uncurry (tx a p) ∧
    pd 0 s.u.uncurry (tx a p) = pd 0 u.uncurry (tx a p) := by
  have t := left_mem_Icc.mpr D.ab.le
  obtain ⟨v, w⟩ := D.slice hx t
  rw [v, w, D.initial, u.uncurry_tx, dt_pair ((D.cd t).differentiableAt (by decide))]
  apply agree le_rfl D.high
  simpa using (D.agree _ hx).shop

private lemma ic_open {p} (hx : tx a p ∈ ball z (4*r) ∩ W) :
    j1 s.u.uncurry (tx a p) = j1 u.uncurry (tx a p) := by
  refine Prod.ext (D.data hx).1 (funext ?_)
  intro i
  cases i using Fin.cases with
  | zero => exact (D.data hx).2
  | succ i =>
    have near := ((isOpen_ball.inter D.ward.roomy.isOpen).preimage
      (continuous_const.tx continuous_id)).mem_nhds hx
    have eq : (fun y => s.u.uncurry (tx a y)) =ᶠ[𝓝 p] (fun y => u.uncurry (tx a y)) := by
      filter_upwards [near] with y hy
      exact (D.data hy).1
    have t := left_mem_Icc.mpr D.ab.le
    change pd i.succ _ _ = pd i.succ _ _
    rw [← pd_tx_right ((D.true_cd t).differentiableAt (by decide)),
      ← pd_tx_right ((D.cd t).differentiableAt (by decide))]
    exact (eq.pd i).self_of_nhds

private lemma ic (hx : x ∈ D.toBox.zone) (t : x 0 = a) :
    j1 s.u.uncurry x = j1 u.uncurry x := by
  apply finish_eq (isOpen_ball.mem_nhds (inside D.toBox hx))
    (V := tx a '' {p | tx a p ∈ W}) _
    (j1_cd (m := 0) (D.true_cd hx.1.2) (by decide)).continuousAt
    (j1_cd (m := 0) (D.cd hx.1.2) (by decide)).continuousAt
  · rintro _ ⟨hy, p, hp, rfl⟩
    exact D.ic_open ⟨hy, hp⟩
  · rw [← t]
    simpa using mem_closure_image ((continuous_const (y := x 0)).tx continuous_id).continuousAt
      ((D.ward.roomy.closure_slice D.ward.pos (x 0)).symm.subset
        (show tx (x 0) (sp x) ∈ closure W by simpa using hx.1.1))

omit [ParaPhysAPI] in
private lemma op (hx : x ∈ D.toBox.zone) :
    wc m s.u.uncurry x = 0 := by
  apply finish_eq (isOpen_ball.mem_nhds (inside D.toBox hx))
    (dense_slab D.ward.roomy D.ward.pos D.ab hx.1.1 hx.1.2)
    (wc_cd (m := 0) (D.smooth.contDiffAt.of_le (by decide))
      (D.true_cd hx.1.2) (by decide)).continuousAt continuousAt_const
  rintro y ⟨hy, w, t⟩
  have T := Ioo_subset_Icc_self t
  rw [wc, (D.agree y ⟨hy, w⟩).model]
  exact (free_wave D.clear D.flow D.quiet).2 y T
    (D.ward.inside y (subset_closure w) T).2

variable [PDE.FinitePropagation]

private lemma win (hx : x ∈ ball z r) (w : x ∈ closure W) (ht : x 0 ∈ Icc a b) :
    j1 s.u.uncurry x = j1 u.uncurry x := by
  refine Ha.lc_unique (domain D.toBox) (fun x _ => D.good x)
    D.smooth.continuous.continuousOn
    (fun x _ => D.smooth.contDiffAt.fst.matrix_inv (D.good x).1.det_ne)
    (fun _ hy => D.true_cd hy.1.2) (fun _ hy => D.cd hy.1.2)
    (fun _ hy => (D.op hy).trans (D.eqn _ (inside D.toBox hy) hy.1.2).symm)
    (fun _ hy => D.ic hy.1 hy.2) (holds D.toBox hx w ht)

private lemma end_pair {p} (hx : tx b p ∈ ball z r) (w : tx b p ∈ W) :
    (τ.slice b s).pair.1 p = (stamp u q b).pair.1 p ∧
    (τ.slice b s).pair.2 p = (stamp u q b).pair.2 p := by
  have t := right_mem_Icc.mpr D.ab.le
  have h := D.win hx (subset_closure w) t
  obtain ⟨v, h₂⟩ := D.slice
    ⟨inside D.toBox (holds D.toBox hx (subset_closure w) t), w⟩ t
  rw [← v, ← h₂]
  refine ⟨(congrArg Prod.fst h).trans (u.uncurry_tx ..), ?_⟩
  exact (congrFun (congrArg Prod.snd h) 0).trans
    (dt_pair ((D.cd t).differentiableAt (by decide)))

private lemma slots [Receipt.Register] :
    (τ.slice b s).slots = q b := by
  rw [LawAPI.slice_slots]
  let v := s.tip - request u q
  have g := D.clear.toBasic
  have tune := D.flow.tune g .free
  have ready : Receipt.Ready τ.tip v (Icc a b) := by
    have reg := g.reg.mono (subset_univ (Icc a b))
    refine ⟨reg.toFine, reg.base, ?_, ?_⟩
    · have e : v.s = 0 := sub_self _
      rw [e]
      exact .zero
    · refine (tune.smooth.of_le ?_).sub D.plays.cd
      unfold Turf.xt Cusp.buffer Cusp.N
      upar at g.valid.tower
  apply sub_eq_zero.mp
  refine Receipt.zero g.valid D.ab.le ready
    (fun t _ => (g.slots _ (mem_univ t)).continuousAt.continuousWithinAt)
    ?_ ?_ ?_ (right_mem_Icc.mpr D.ab.le)
  · simpa only [v, sub_eq_add_neg, neg_one_smul] using tune.law.add (D.plays.law.smul (-1))
  swap
  · change s.slots a - q a = 0
    rw [← LawAPI.slice_slots τ, D.initial]
    exact sub_self _
  intro t ht
  refine Prod.ext ?_ (Prod.ext (funext fun k => ?_) (funext fun k => ?_))
  · change s.rates - 0 = 0
    rw [Song.rates, D.quiet, map_zero, sub_self]
  · have e : v.s = 0 := sub_self _
    change pds _ v.s.uncurry _ = 0
    rw [show v.s.uncurry = 0 from congrArg Ground.uncurry e]
    exact pds_zero
  · have cl := dense_slab D.ward.roomy D.ward.pos D.ab
      (D.ward.sees _ ht) ht
    have c := (ready.var.u.at (z := τ.tip.tip t) ht).pds (m := 0) k.val.toList (by
      rw [zero_add]
      exact_mod_cast (Receipt.key_length k).trans
        (show Receipt.depth θ ≤ Cusp.buffer θ from by
          unfold Receipt.depth Cusp.buffer; omega))
    refine finish_eq (isOpen_ball.mem_nhds (D.locate t ht)) cl c.continuousAt
      (continuousAt_const (y := 0)) (fun y hy => ?_)
    have eq : v.u.uncurry =ᶠ[𝓝 y] 0 := by
      filter_upwards [(isOpen_ball.inter (D.ward.roomy.isOpen.inter
        (isOpen_Ioo.preimage (continuous_apply 0)))).mem_nhds hy] with x hx
      exact sub_eq_zero.mpr (congrArg Prod.fst
        (D.win hx.1 (subset_closure hx.2.1) (Ioo_subset_Icc_self hx.2.2)))
    rw [(eq.pds _).self_of_nhds]
    exact pds_zero

end Duel

/-! ## Setting up the local box -/

private structure Hood (N : Theater e) (ε : ℝ) (W : Hy (Set (V 4))) : Prop where
  ward : Ev (Life.Ward N.τ ε W N.interval)
  tip {t} (ht : t ∈ N.interval) {x : Hy (V 4)} (hx : Near (𝓝 (N.src t)) x) :
    Ev ((x ∈ W → Low N x) ∧ (gap N x < 0 → x ∈ W))

private lemma hood [MoldAPI] (g : N.Stage) : ∃ ε W, Hood N ε W := by
  obtain ⟨d, ⟨d₀, d₁⟩, ε, _, h⟩ := g.ward_move
  let p := d / Real.exp (N.R.r.κ * (N.P + 1))
  let f (t) := p * Real.exp (N.R.r.κ * t)
  have pos : 0 < p := div_pos d₀ (Real.exp_pos _)
  have small (t : ℝ) (ht : t ≤ N.P + 1) : f t ≤ d := calc
    _ ≤ p * Real.exp (N.R.r.κ * (N.P + 1)) := by
      have := g.ok.aligned.valid.κ_pos
      unfold f
      gcongr
    _ = _ := div_mul_cancel₀ _ (Real.exp_pos _).ne'
  refine ⟨ε, N.move N.rim.lo .tip p,
    h.mono (fun a => a _ _ _ _ (by simp) pos.le fun t ht =>
      small _ (ht.2.trans (lt_add_one _).le)), ?_⟩
  intro t ht x hx
  have time : Near (𝓝 t) (x 0) := hx.apply 0
  have a : Halo N x := ⟨t, hx⟩
  have fpos (s) : 0 < f s := mul_pos pos (Real.exp_pos _)
  have near := time.map_nhds (show Continuous f from by unfold f; fun_prop).continuousAt
  filter_upwards [time.ev_lt (.const _) (ht.2.trans_lt (lt_add_one _)),
    a.small g, a.cap g, g.rho_nn, g.rates_view,
    (a.rho g).ev_lt near (fpos t), (a.rho g).ev_lt (.const _) one_pos]
    with i qt close cap nn rate less lt
  have eq : N.rim.scale N.view p (x 0) = f (x 0) := by
    rw [g.built.scale_eq, rate]
    rw [rate]
    exact (small _ qt.le).trans d₁
  constructor
  · intro h
    have lt := h.2 close
    rw [eq, Mold.bar_tip _ _ _ (fpos _) less.le] at lt
    exact lt.trans_le (mul_le_mul_of_nonneg_left
      (sub_le_self _ (Real.rpow_nonneg (nn _) _)) (nn _))
  · intro h
    refine ⟨cap, fun _ => ?_⟩
    rw [eq, Mold.bar_tip _ _ _ (fpos _) less.le]
    exact (sub_neg.mp h).trans_le (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (Real.rpow_le_one (nn _) lt.le g.built.core_valid.δ.1.le) _)
      (nn _))

variable [Cusp.EmitAPI] [Cusp.FlashAPI]

private lemma match_halo (g : N.Stage) (S : Shelter N) {x : Hy (V 4)}
    (hx : Halo N x) (hl : Ev (Low N x)) :
    Ev (Match N.τ S.model x) := by
  filter_upwards [S.lower _ hx hl, S.clears, g.rates, g.rates_view,
    hx.coord g, hl, g.basic, hx.cap g] with i model clear rates rv eq gap basic cap
  refine ⟨cap_ball g (t := x 0) (by simpa), fun s tape => ?_, model,
    by rw [model, Theater.real_symbol]⟩
  apply dcusp basic (rates.symm ▸ g.built.core_valid.weights) tape clear
  · have h := g.built.inside x (le_trans (le_of_lt cap) (by norm_num))
    rw [g.radius] at h
    exact (norm_le_rad _).trans (h.le.trans (by norm_num))
  · rw [Low, View.v, View.ρ, eq, rv, ← rates] at gap
    exact gap

private structure RichTune (S : Shelter N) (u : Hy Tone) (q : Hy (Chords e.θ)) : Prop where
  path : Ev (Plays N.τ N.interval u q)
  rich {t : ℝ} (ht : t ∈ N.interval) : Rich N (stamp u q t) 2300
  music {x : Hy (V 4)} (ht : Ev (x 0 ∈ N.interval)) (hx : Halo N x) :
    Ev (wc S.model u.uncurry x = 0)

section
variable (g : N.Stage) {S : Shelter N} {u : Hy Tone} {q : Hy (Chords e.θ)}
  (T : RichTune S u q)
include g T

private lemma local_boxes [MoldAPI] {t} (ht : t ∈ N.interval) :
    ∃ δ > 0, ∀ a ∈ N.interval, ∀ b ∈ N.interval, a < b → a ∈ ball t δ → b ∈ ball t δ →
    ∃ ε r C, ∃ W : Hy (Set (V 4)), Hood N ε W ∧ N.src b ∈ ball (N.src t) r ∧
      Ev (Box N.τ S.model W (N.src t) a b r C ε ∧
        ∀ x ∈ ball (N.src t) (4*r), x 0 ∈ Icc a b → wc S.model u.uncurry x = 0) := by
  obtain ⟨ε, W, H⟩ := hood g
  have center := g.cap_sub (by norm_num) (g.src_cap t)
  obtain ⟨C, pos, fast⟩ := (g.ref_sliced center).eventually_speed_abs
  let ok : Hy (V 4 → Prop) := fun x =>
    (Speed C (N.τ.I x) ∧ Sliced (N.τ.I x)) ∧
    (x ∈ W → Match N.τ S.model x) ∧
    (x 0 ∈ N.interval → wc S.model u.uncurry x = 0)
  have near (x : Hy (V 4)) (hx : Near (𝓝 (N.src t)) x) : Ev (ok x) := by
    have halo : Halo N x := ⟨t, hx⟩
    refine ev_and.mpr ⟨?_, ev_and.mpr ⟨ev_imp.mpr (fun hw => match_halo g S halo ?_),
      ev_imp.mpr fun h => T.music h halo⟩⟩
    · have inCh := (halo.cap g).mono (fun hx => g.cap_sub (by norm_num) hx)
      filter_upwards [(g.chamber_limit hx center inCh).eventually fast, g.sliced, inCh]
        with i s h c
      exact ⟨fun v p l => by simpa only [abs_of_pos p] using s v l.le, h x c⟩
    · filter_upwards [H.tip ht hx, hw] with i h w using h.1 w
  obtain ⟨U, n, h⟩ := exists_set_of_near ok near
  obtain ⟨s, spos, sub⟩ := Metric.mem_nhds_iff.mp n
  let r := s / 4
  have rp : 0 < r := div_pos spos (by norm_num)
  have ok_ball := ball_subset_ball (show 4*r ≤ s by unfold r; linarith) |>.trans sub
  obtain ⟨d, dp, dsub⟩ := Metric.mem_nhds_iff.mp
    ((g.src_diff t).continuousAt (ball_mem_nhds _ (half_pos rp)))
  have near_tip : Ev (∀ t, dist (N.tip t) (N.src t) < r/2) :=
    ev_forall.mpr fun t => by simp only [dist_eq_norm]; ugrow [g.tip_close t, half_pos rp]
  refine ⟨min d (r/2/C), by positivity, ?_⟩
  intro a ha b hb ab a' b'
  rw [Real.ball_eq_Ioo] at a' b'
  have current := Icc_subset_Icc ha.1 hb.2
  have stay (t') (h : t' ∈ Icc a b) : N.src t' ∈ ball (N.src t) (r/2) := by
    apply dsub
    rw [Real.ball_eq_Ioo]
    constructor
    · exact lt_of_le_of_lt (sub_le_sub_left (min_le_left ..) _) (a'.1.trans_le h.1)
    · exact (h.2.trans_lt b'.2).trans_le (by gcongr; exact min_le_left ..)
  refine ⟨ε, r, C, W, H, ball_subset_ball (half_le_self rp.le)
    (stay b (right_mem_Icc.mpr ab.le)), ?_⟩
  have short : C * (b-a) ≤ r := by
    rw [mul_comm, ← le_div_iff₀ pos, ← add_halves r, add_div]
    linarith only [a'.1, b'.2, min_le_right d (r/2/C)]
  filter_upwards [H.ward, g.clear, h, near_tip, S.metal.cd 1, S.metal.safe.good]
    with i w clear h near cd good
  refine ⟨⟨w.mono current, rp, pos, clear, by simpa, good, ab, short, ?_,
    fun x hx => (h x (ok_ball hx)).1,
    fun x hx => (h x (ok_ball hx.1)).2.1 hx.2⟩,
    fun x hx ht => (h x (ok_ball hx)).2.2 (current ht)⟩
  intro t' ht'
  exact (dist_triangle _ (N.src t') _).trans_lt
    ((add_lt_add (near t') (stay _ ht')).trans_eq (add_halves r))

end

/-! ## A local echo -/

variable [MoldAPI] [LawAPI] [MoldStencilAPI] [ParaPhysAPI] [StateAPI]
  [Life.LifeAPI] [Take.LawMajor] [PDE.FinitePropagation] [Receipt.Register]
  [Booking] [Dual.StageAPI] [LongAPI]

section
variable (h : booked N) (L : Ledger N) {S : Shelter N}
  {u : Hy Tone} {q : Hy (Chords e.θ)} (T : RichTune S u q)
include h T

private lemma local_price {t} (ht : t ∈ N.interval) :
    ∃ δ > 0, ∀ a ∈ N.interval, ∀ b ∈ N.interval, a < b → a ∈ ball t δ → b ∈ ball t δ →
      Parity N.poly (L.pay b (stamp u q b)) (L.pay a (stamp u q a)) := by
  have g := stage h
  obtain ⟨δ, p, B⟩ := local_boxes g T ht
  refine ⟨_, p, ?_⟩
  intro a ha b hb ab aa bb
  obtain ⟨ε, r, C, W, H, center, box⟩ := B a ha b hb ab aa bb
  have le : J e 1500 ≤ J e 2300 := Nat.cast_le.mpr (by omega)
  have high := (six e).trans le
  obtain ⟨s, f, quiet, start⟩ := g.priced.homog ab (.of_forall .free)
    (level_of g.valid (n := 2300) (by decide)) ((T.rich ha).can_st high)
  have duel : Ev (Duel N.τ S.model W (N.src t) a b r C ε u q s) := by
    filter_upwards [box, T.path, ((T.rich ha).raw_down high).mem, f.flow, quiet, start]
      with i b play hi flow d eq
    have sub := Icc_subset_Icc ha.1 hb.2
    exact ⟨b.1, ⟨play.cd.mono sub, play.law.mono sub⟩, b.2, hi, flow, d, eq⟩
  have f₀ := f.slice_std (left_mem_Icc.mpr ab.le)
  have f₁ := f.slice_std (right_mem_Icc.mpr ab.le)
  have low : till e.θ ≤ J e 2300 := till_eq.symm ▸ le
  refine Parity.trans (Parity.symm ?_)
    ((L.free ha.1 ab hb.2 f.flow quiet (state_down f₀ low) (state_down f₁ low)).trans
      (Parity.of_eq ?_))
  · apply L.diff
    refine excise h hb (raw_v.sub f₁.st_raw (T.rich hb))
      (duel.mono fun d => sub_eq_zero.mpr d.slots) ?_
    intro x hx gap
    have near : Near (𝓝 (N.src b)) (tx b x) :=
      near_nhds_iff.mpr (by simpa [dist_eq_norm] using hx.close g)
    filter_upwards [duel, near.open isOpen_ball center, H.tip hb near, gap] with i d small w z
    obtain ⟨v, v'⟩ := d.end_pair small (w.2 z)
    exact ⟨sub_eq_zero.mpr v, sub_eq_zero.mpr v'⟩
  · filter_upwards [start, L.equal_can a (Rich.cut (T.rich ha) (by decide))]
      with i eq p
    rwa [eq]

private lemma price :
    Parity Budget.base (L.pay 0 (stamp u q N.P)) (N.z * L.pay 0 (stamp u q 0)) := by
  have g := stage h
  have eP := right_mem_Icc.mpr g.pos.le
  refine (L.twist (Rich.cut (T.rich eP) (by decide))).base.trans
    (Parity.mul (Parity.base (b := N.poly) ?_) (by ugrow [g.z_upper]))
  refine isPreconnected_Icc.induction₂
    (fun x y => Parity N.poly (L.pay x (stamp u q x)) (L.pay y (stamp u q y))) ?_
    (fun _ _ _ _ _ _ => Parity.trans) (fun _ _ _ _ => Parity.symm)
    eP (left_mem_Icc.mpr g.pos.le)
  intro x hx
  obtain ⟨δ, p, step⟩ := local_price h L T hx
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x p),
    self_mem_nhdsWithin] with y b hy
  rcases lt_trichotomy x y with h|rfl|h
  · exact (step _ hx _ hy h (mem_ball_self p) b).symm
  · rfl
  · exact step _ hy _ hx h b (mem_ball_self p)

end

/-! ## A small-tube version -/

public theorem echoProvider : EchoAPI where
  echo {e N} h S L := by
    let test : Hy (ℝ → Prop) := fun d =>
      ∀ u q, Plays N.τ N.interval u q →
        (∀ t ∈ N.interval, purse e 2400 (stamp u q t) d⁻¹) →
        (∀ x : V 4, x 0 ∈ N.interval → ‖x - N.src (x 0)‖ ≤ d →
          wc S.model u.uncurry x = 0) →
        ‖L.pay 0 (stamp u q N.P) - N.z * L.pay 0 (stamp u q 0)‖ ≤ d
    have std (d : ℝ) (p : 0 < d) : Ev (test d) := by
      refine ev_forall.mpr fun u => ev_forall.mpr fun q => ev_imp.mpr fun hp =>
        ev_imp.mpr fun hr => ev_imp.mpr fun hw => ?_
      have T : RichTune S u q := by
        refine ⟨hp, fun {t} ht => Rich.cut (n := 2400)
          ⟨_, hr.mono (fun r => r t ht), by ugrow []⟩ (by decide), fun {x} ht hx => ?_⟩
        have le : Ev (‖x - N.src (x 0)‖ ≤ d) := by ugrow [hx.close (stage h), p]
        filter_upwards [hw, ht, le] with i w t l using w x t l
      have z := price h L T
      unfold Parity at z
      ugrow [z, p]
    obtain ⟨d, near, w⟩ : ∃ d : Hy ℝ, Near (𝓝[>] 0) d ∧ Ev (test d) := by
      by_contra! fail
      obtain ⟨s, m, f⟩ := exists_set_of_near (fun d => ¬ test d)
        (fun d hd => ev_not.mpr (fail d hd))
      obtain ⟨d, m, p⟩ := Filter.nonempty_of_mem (inter_mem m self_mem_nhdsWithin)
      exact ev_not.mp (f.mono fun a => a d m) (std d p)
    have p : Ev (0 < d) := near self_mem_nhdsWithin
    have small := near_zero_iff.mp (near.mono_right nhdsWithin_le_nhds)
    refine ⟨d, p, small, ?_⟩
    intro u q plays rich music
    have bound : Ev (∀ t ∈ N.interval, purse e 2400 (stamp u q t) d⁻¹) := by
      refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
      obtain ⟨r, b, c⟩ := rich t ht
      have le : Ev (r ≤ d⁻¹) := by ugrow [c, p, small]
      filter_upwards [b, le] with i a l using raw_ok.mono a l
    unfold Parity
    have cheap : Ev (‖L.pay 0 (stamp u q N.P) - N.z * L.pay 0 (stamp u q 0)‖ ≤ d) := by
      filter_upwards [w, plays, bound, music] with i a b c f using a u q b c f
    ugrow [cheap, small]

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Dual.Source.echoProvider

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.Source
