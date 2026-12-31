module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabRegAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNearJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometryPinDevicePlot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Seat.LiftModels

/-!
# Smallness of the mixed output change (Ah5)

Allocator estimates essentially come with the extension.
The less immediately quantitative response of the pin readout
requires a little care. We interpolate the fields (not solutions
of course) bilinearly and apply smooth convergence of the shooting
solve through the resulting plot near the pin. By projecting to
plots one doesn't need any Banach smoothness or quantitative
neighborhoods of metric space.

One wrinkle is that the extension gives good estimates near the pin,
not on all the rays of the shooting ball. Therefore: shrink the
device, and check via a separate much weaker estimate that we get
the same readings at vertices.

Closes the generic generation contract.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Seat

set_option autoImplicit false

noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Set Filter Ultra Stab Wedge Packet Bichar
open Cal hiding Device
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise Weyl.Fast

sb_fix_matrix

open Pin

/-! ## Narrow device

Pass to a smaller shooting ball to follow rays in a tighter area.
-/

structure Trim (D D' : Device) : Prop where
  dir : D'.dir = D.dir
  ball : D'.ball ⊆ D.ball

section
variable {D D' : Device} {g : Met} {P : ℝ} {U U' : Set (V 4)}

lemma Trim.scale (t : Trim D D') (h : D.Armed g P 1 U) (h' : D'.Armed g P 1 U') :
    D'.scale g P = D.scale g P := by
  have eq : D'.shot g P =ᶠ[𝓝 1] D.shot g P := by
    filter_upwards [h.eventually_freq, h'.eventually_freq] with k a b
    exact a.unique _ (t.ball (interior_subset b.inside))
      (by simpa only [Device.residual, t.dir] using b.solves)
  unfold Device.scale Device.shape Device.read Device.state Device.axis
  rw [eq.self_of_nhds, eq.deriv_eq, t.dir]

lemma trim_exists {e : Phase} (c : D.Centered g P U e)
    (th : Through g (interior U') 0 e P) :
    ∃ D', Trim D D' ∧ D'.Centered g P U' e := by
  let z := D.shot g P 1
  have e₀ : (e, 0) = z := Prod.ext c.state_eq.symm c.read_zero.symm
  have ev : ∀ᶠ w in 𝓝 z, Through g (interior U') 0 w.1 P :=
    (tendsto_const_nhds.prodMk_nhds ((continuous_fst.tendsto z).prodMk_nhds tendsto_const_nhds)).eventually
      ((c.state_eq.symm ▸ th).eventually isOpen_interior)
  obtain ⟨r, hp, b⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (ev.and (mem_interior_iff_mem_nhds.mp c.inside))
  let d : Device := ⟨D.dir, e, r⟩
  have ball : d.ball = Metric.closedBall z r := e₀ ▸ rfl
  have i : z ∈ interior d.ball := by
    rw [ball]
    exact mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds z hp)
  rw [←ball] at b
  have sub : d.ball ⊆ D.ball := fun _ hw => (b hw).2
  obtain ⟨a, shot⟩ := Device.armed_of_root (D := d) (k := 1) (fun _ hw => (b hw).1)
    z i c.solves c.sign c.invertible (fun _ hw => c.unique _ (sub hw))
  exact ⟨d, ⟨rfl, sub⟩, a, (congrArg Prod.fst shot).trans c.state_eq,
    (congrArg Prod.snd shot).trans c.read_zero⟩

end

/-! ## A smooth convergence lemma

A mixed divided difference is a difference of first divided
differences, so here two applications of secant convergence.
-/

abbrev Plane := ℝ × ℝ

section
variable {n m : ℕ∞ω} {f : Hy (Plane → ℝ)} {c : ℝ}

lemma dif (h : TendsCAt n uf @f (fun _ => c) 0)
    {a : Hy ℝ} (ha : Near (𝓝 0) a) (p : ∀ [UIdx], a ≠ 0)
    (e : Plane) (hm : m+1 ≤ n) (fin : m ≠ ω) :
    TendsCAt m uf (fun i z => (@a i)⁻¹ • (@f i (z + @a i • e) - @f i z))
      (fun _ => 0) 0 := by
  have g : TendsCAt m uf (fun i (z : Plane) => z + @a i • e) (fun z => z) 0 := by
    simpa only [zero_smul, add_zero] using (tendsCAt_id (x := (0:Plane)) (n := m)).add
      ((tendsCAt_const ha).smul (tendsCAt_fixed (c := e)))
  have d : TendsCAt m uf (fun i z => (@a i)⁻¹ • ((z + @a i • e) - z)) (fun _ => e) 0 := by
    simp only [add_sub_cancel_left, inv_smul_smul₀, p, ne_eq, not_false_eq_true]
    exact tendsCAt_fixed
  simpa only [fderiv_fun_const, Pi.zero_apply, zero_apply] using
    tendsCAt_id.smul_sub_post g d h hm fin

lemma mixed (h : TendsCAt 2 uf @f (fun _ => c) 0)
    {a b : Hy ℝ} (ha : Near (𝓝 0) a) (hb : Near (𝓝 0) b)
    (pa : ∀ [UIdx], a ≠ 0) (pb : ∀ [UIdx], b ≠ 0) :
    Near (𝓝 0) (b⁻¹ * (a⁻¹ * (f (a, b) - f (0, b)) - a⁻¹ * (f (a, 0) - f 0))) := by
  have d := dif (m := 1) h ha pa (1, 0) (by norm_num) (by simp)
  have j := (dif (m := 0) d hb pb (0, 1) (by simp) (by simp)).tendsto_apply tendsto_const_nhds
  simpa only [Near, smul_eq_mul, Prod.smul_mk, mul_zero, mul_one, zero_add, Prod.mk_add_mk, add_zero] using j

end

lemma Kpos [UIdx] : 0 < K := lt_of_lt_of_le (by norm_num) (le_max_left 2 _)
lemma sqrtpos [UIdx] : 0 < √K := Real.sqrt_pos_of_pos Kpos

abbrev leftStep : Hy ℝ := step / √K
lemma left_pos [UIdx] : 0 < leftStep := div_pos step_pos sqrtpos

lemma step_near : Near (𝓝 0) step := near_zero_iff.mpr step_tiny.strict

lemma left_near : Near (𝓝 0) leftStep := by
  refine squeeze_zero (fun _ => left_pos.le) (fun _ => ?_) step_near
  exact div_le_self step_pos.le (Real.one_le_sqrt.mpr (LE.le.trans (by norm_num) (le_max_left 2 _)))

/-- Coordinates of the four corners for a plot with step sizes a and b. -/
def rect (a b : ℝ) (s : Finset ℕ) : Plane :=
  ((if 0 ∈ s then a else 0), (if 1 ∈ s then b else 0))

lemma rect_near (s : Finset ℕ) : Near (𝓝 0) (rect leftStep step s) := by
  unfold rect
  exact Tendsto.prodMk_nhds (by split <;> [exact left_near; exact tendsto_const_nhds])
    (by split <;> [exact step_near; exact tendsto_const_nhds])

lemma coef_two [UIdx] {A : Type} [AddCommGroup A] [Module ℝ A] (x : Cu A) :
    coef two x = step⁻¹ •
      (step⁻¹ • (vertex two x - vertex {1} x) - step⁻¹ • (vertex {0} x - vertex ∅ x)) := by
  rw [two, coef_insert (by simp), coef_singleton]
  rw [show ({0, 1} : Finset ℕ) = ∅ ∪ {1} ∪ {0} by decide]
  rfl

lemma mix_dim {x : HC ℝ} {f : Hy (Plane → ℝ)} {c : ℝ}
    (h : TendsCAt 2 uf @f (fun _ => c) 0)
    (hx : ∀ s ⊆ two, Ev (vertex s x = f (rect leftStep step s))) :
    Dim (coef two x) := by
  have n := mixed h left_near step_near (fun [_] => left_pos.ne') (fun [_] => step_pos.ne')
  refine near_zero_iff.mp (Tendsto.congr' ?_ n)
  filter_upwards [hx two (by rfl), hx {0} (by decide), hx {1} (by decide), hx ∅ (by decide)]
    with _ a b d e
  rw [coef_two, a, b, d, e]
  simp only [smul_eq_mul]
  rw [show leftStep⁻¹ = √K * step⁻¹ by rw [leftStep, inv_div, div_eq_mul_inv]]
  rw [mul_assoc (√K), mul_assoc (√K), ←mul_sub, mul_left_comm]; rfl

/-! ## Plotting the fields -/

section
variable {A : Type} [AddCommGroup A] [Module ℝ A] [UIdx]

/-- Scale factors for each axis let us magnify the effects of the
extension estimates. -/
def patch (x : Cu A) (p q : ℝ) (z : Plane) : A :=
  vertex ∅ x + z.1 • (p • coef {0} x) + z.2 • (q • coef {1} x) +
    (z.1*z.2) • ((p*q) • coef two x)

lemma patch_rect (x : Cu A) {a b p q : ℝ}
    (ha : a*p = step) (hb : b*q = step) {s : Finset ℕ} (hs : s ⊆ two) :
    patch x p q (rect a b s) = vertex s x := by
  have single (i : ℕ) : step • coef {i} x = vertex {i} x - vertex ∅ x := by
    simp [coef_eq, cdif_singleton, smul_inv_smul₀ step_pos.ne']
  have m : (a*b) * (p*q) = step * step := by rw [mul_mul_mul_comm, ha, hb]
  have h : s ∈ ({∅, {0}, {1}, two} : Finset (Finset ℕ)) :=
    (show ({∅, {0}, {1}, two} : Finset (Finset ℕ)) = two.powerset by decide) ▸ Finset.mem_powerset.mpr hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl
  · simp [patch, rect]
  · simp [patch, rect, ←mul_smul, ha, single]
  · simp [patch, rect, ←mul_smul, hb, single]
  rw [show rect a b two = (a, b) by rfl, patch]
  dsimp only
  rw [←mul_smul, ha, single, ←mul_smul, hb, single, ←mul_smul, m, mul_smul, coef_two]
  rw [smul_inv_smul₀ step_pos.ne', ←smul_sub, smul_inv_smul₀ step_pos.ne']
  abel
end

open EAlg.Reduced

variable (t : Seat)

abbrev base := t.s.v.uncurry
abbrev part (s : Finset ℕ) : Hy (V 4 → EAlg.Ten ℝ) :=
  (coef s t.play.v).uncurry

abbrev cageAll := cage t.env.K
def cageSmall := t.cageAll ∩ cage t.env.farm.locus

def canvas (p q : Hy ℝ) : Hy (Plane → Met) :=
  fun z => Ha.met (patch t.play.v p q z)

lemma canvas_rect [UIdx] (p q : Hy ℝ) {a b : ℝ}
    (ha : a*p = step) (hb : b*q = step) {s : Finset ℕ} (hs : s ⊆ two) :
    t.canvas p q (rect a b s) = vertex s t.play.E :=
  congrArg Ha.met (patch_rect _ ha hb hs)

structure Colors (U : Set (V 4)) (p q : Hy ℝ) : Prop where
  left : TendsCOn 4 uf (fun (_ : UIdx) => p • t.part {0}) 0 (interior U)
  right : TendsCOn 4 uf (fun (_ : UIdx) => q • t.part {1}) 0 (interior U)
  both : TendsCOn 4 uf (fun (_ : UIdx) => (p*q) • t.part two) 0 (interior U)

namespace Live
open scoped Ultra.UPar
variable [Cut] [Stadium] [Tracks] [Stage] [Cusp.Engine] [SiteCore] [SiteData] [Costumer] [Gear.Climate]
variable {t : Seat} (h : t.Live)
include h

lemma part_reg {s : Finset ℕ} (hs : s ⊆ two) (x : Hy (V 4)) :
    Ev (ContDiffAt ℝ 4 (t.part s) x) ∧ jnorm 4 (t.part s) x ≲[poly] 1 := by
  have depth : 4+1 ≤ t.θ.pitch := by unfold Turf.pitch Turf.sound Turf.cash; upar at h.turf.tower
  obtain ⟨_, e, b⟩ := h.letter.played.v.coeff (.of_forall (fun [_] => hs))
  have d := e.mono fun e' => Ground.Iso_of_le e' depth
  exact ⟨d.mono (fun j => (Ground.Iso_class j isOpen_univ).at trivial),
    Budget.Bound.trans (.of_le (.of_forall (jnorm_nonneg ..)) (d.mono fun j =>
      Ground.Iso_jnorm j isOpen_univ trivial)) b⟩

lemma root : Ev ((vertex ∅ t.play.v).uncurry = t.base) :=
  h.root_play.mono fun e => congrArg (fun k => k.v.uncurry) e

lemma basecd (x : V 4) : ContDiffAt ℝ 4 t.base x := by
  have e := (h.part_reg (s := ∅) (by simp) x).1
  simp only [part, coef_empty] at e
  obtain ⟨_, c, r⟩ := Eventually.exists (e.and h.root)
  rwa [←r]

lemma part_tends {s : Finset ℕ} (hs : s ⊆ two) {U : Set (V 4)} {p : Hy ℝ}
    (small : ∀ y ∈ interior U, ∀ x : Hy (V 4), Near (𝓝 y) x →
      jnorm 4 (t.part s) x ≲[poly] 1 → ‖p‖ * jnorm 4 (t.part s) x ≺ 1) :
    TendsCOn 4 uf (fun (_ : UIdx) => p • t.part s) 0 (interior U) := by
  intro y hy
  refine TendsCAt.of_nearJet (n := 4) (fun x hx => ?_)
  obtain ⟨j, b⟩ := h.part_reg hs x
  exact NearJet.of_jnorm hx (j.mono fun c => c.const_smul p)
    (Tendsto.congr' (j.mono fun c => (jnorm_const_smul p c).symm)
      (near_zero_iff.mpr (small y hy x hx b)))

lemma full : t.Colors t.cageAll step step := by
  constructor <;> apply h.part_tends (by decide) <;> intro _ _ _ _ j
  all_goals
    apply Budget.StrictBound.strict (b := poly)
    ugrow [step_tiny, j]

end Live

lemma Kbig : 1 ≺ K := huge_K.one_strict.strict

lemma sqrt_bound : √K ≲ K :=
  .of_le (.of_forall sqrtpos.le) (huge_K.one_lt.mono fun k =>
    (Real.sqrt_le_left Kpos.le).mpr (le_self_pow₀ k.le (by decide)))

lemma decays_dim {c : Hy ℝ} (hc : c ≲ (K ^ 2)⁻¹) : Dim c := by
  unfold Dim
  ugrow [sqrt_bound, hc, Kbig]

abbrev g₀ := t.sh.e
abbrev P₀ := t.sh.P

namespace Live
open SmoothBranching.Extensions
variable [Cut] [Stadium] [Tracks] [Stage] [Cusp.Engine] [SiteCore] [SiteData] [Costumer] [Gear.Climate] [HeaderWorld]
variable {t : Seat} (h : t.Live)
include h

lemma band {x : V 4} (hx : x ∈ t.cageAll) : rad (sp x) ∈ Ioo 0.123 0.194 := by
  obtain ⟨a, b⟩ := h.story.legit.farm.pinZone.sub hx
  exact ⟨lt_of_lt_of_le (by norm_num [World.rim]) a, b.trans_lt (by norm_num [World.stop])⟩

lemma narrow_part (ext : Extension.Small t.env t.s t.play.v) {p : Hy ℝ}
    (hp : p ≲ K) {s : Finset ℕ} (hs : s ⊆ two) (ne : s.Nonempty) :
    TendsCOn 4 uf (fun (_ : UIdx) => p • t.part s) 0 (interior t.cageSmall) := by
  apply h.part_tends hs
  intro _ hy x hx _
  have cage : Ev (x ∈ t.cageSmall) := hx.eventually (mem_interior_iff_mem_nhds.mp hy)
  obtain ⟨C, _, b⟩ := hx.bounded
  have bd : ‖x‖ ≲ 1 := Bound.trans
    (.of_le (.of_forall (norm_nonneg _)) (b.mono fun a => a.le)) (.const _)
  have r := ext.reader _ hs ne x bd (cage.mono fun m => h.band m.1) (cage.mono fun m => m.2)
  have j : jnorm 4 (t.part s) x ≲ (K ^ 2)⁻¹ := Bound.trans
    (.of_le (.of_forall (jnorm_nonneg ..)) (.of_forall (jnorm_mono (by decide : 4 ≤ 100)))) r
  ugrow [j, hp, Kbig]

lemma zoom (ext : Extension.Small t.env t.s t.play.v) :
    t.Colors t.cageSmall (√K) 1 :=
  ⟨h.narrow_part ext sqrt_bound (by decide) (by decide),
   h.narrow_part ext Kbig.bound (by decide) (by decide),
   h.narrow_part ext (by simpa using sqrt_bound) (by decide) (by decide)⟩

lemma mantle {x : V 4} (hx : x ∈ t.cageAll) : t.g₀ x = decode (t.base x) := by
  obtain ⟨a, b⟩ := h.band hx
  exact h.story.mantle.e _ ⟨a.le, b.le.trans (by rw [h.story.cap]; norm_num)⟩

lemma sliced {x : V 4} (hx : x ∈ t.cageAll) : Sliced (t.g₀ x) :=
  (h.site.header.pinSetup.regular _ hx).sliced

variable {U : Set (V 4)} {p q : Hy ℝ}

omit [HeaderWorld] in
lemma pigment (f : t.Colors U p q) (z : Plane) {x : V 4} (hx : x ∈ interior U) :
    TendsCAt 4 uf
      (fun (_ : UIdx) y => (patch t.play.v p q y.1).uncurry y.2)
      (fun y => t.base y.2) (z, x) := by
  have b : TendsCAt 4 uf (fun (_ : UIdx) => (vertex ∅ t.play.v).uncurry) t.base x :=
    (h.basecd x).tendsCAt.congr
      ((tendsto_fst.eventually h.root).mono fun _ e => congrFun e.symm _) .rfl
  have i := tendsCAt_id (n := 4) (l := uf) (x := (z, x))
  refine ((((i.snd.andThen b).add (i.fst.fst.smul (i.snd.andThen (f.left _ hx)))).add
    (i.fst.snd.smul (i.snd.andThen (f.right _ hx)))).add
    ((i.fst.fst.mul i.fst.snd).smul (i.snd.andThen (f.both _ hx)))).congr (.of_forall fun _ => rfl)
      (.of_forall fun _ => by simp)

lemma plot (sub : U ⊆ t.cageAll) (f : t.Colors U p q) (z : Plane) (x : V 4) (hx : x ∈ interior U) :
    PlotAt 4 uf (@t.canvas p q) (fun _ => t.g₀) (z, x) := by
  have b := h.pigment f z hx
  have y : ∀ᶠ y in 𝓝 (z, x), y.2 ∈ t.cageAll :=
    (continuous_snd.tendsto _).eventually
      (mem_interior_iff_mem_nhds.mp (interior_mono sub hx))
  have g : EAlg.Reduced.Good (t.base x) :=
    (sliced_decode _).mp (h.mantle y.self_of_nhds ▸ h.sliced y.self_of_nhds)
  refine plotAt_of_sliced ?_ (by norm_num) (y.mono fun _ m => h.sliced m)
    ((b.tendsto.eventually (isOpen_good.mem_nhds g)).mono fun _ m => (sliced_decode _).mpr m)
  exact (b.post (decode_cd contDiffAt_id)).congr (.of_forall fun _ => rfl)
    (y.mono fun _ m => (h.mantle m).symm)

end Live

/-! ## Shooting -/

abbrev D := t.shot.cmd.device
abbrev target := t.D.state t.g₀ t.P₀

abbrev SetUp (U : Set (V 4)) (D : Device) :=
  D.Centered t.g₀ t.P₀ U t.target

namespace Live
variable [Cut] [Stadium] [Tracks] [Stage] [Cusp.Engine] [SiteCore] [SiteData] [Costumer] [Gear.Climate] [HeaderWorld]
variable {t : Seat} (h : t.Live)
include h
variable (hp : t.env.pinned = true)
include hp

omit [HeaderWorld] in
lemma armed : t.SetUp t.cageAll t.D := h.keyed.centered hp

omit [HeaderWorld] in
lemma tangent : Tangency t.g₀ t.P₀ t.env.K t.target := h.keyed.tangent hp

lemma sharpen : ∃ d, Trim t.D d ∧ t.SetUp t.cageSmall d := by
  refine trim_exists (h.armed hp) ?_
  have wide : Through t.g₀ (interior t.cageAll) 0 t.target t.P₀ :=
    (h.keyed.centered hp).toArmed.path_state
  have tight := (h.site.header.egood.localized _ (h.tangent hp).toUp).stays t.P₀
  refine ⟨wide.lives, fun u hu => ?_⟩
  rw [cageSmall, interior_inter]
  exact ⟨wide.mem _ hu, mem_interior_iff_mem_nhds.mpr
    (continuous_sp.continuousAt (mem_interior_iff_mem_nhds.mp (tight.mem _ hu)))⟩

variable {d : Device} {U : Set (V 4)} {p q : Hy ℝ}

lemma converge (sub : U ⊆ t.cageAll) (f : t.Colors U p q) (c : t.SetUp U d) :
    TendsCAt 2 uf (fun (_ : UIdx) z => d.scale (t.canvas p q z) t.P₀)
      (fun _ => d.scale t.g₀ t.P₀) 0 :=
  c.toArmed.tends_scale (n := 2) (g := fun _ : Plane => t.g₀) (P := fun _ => t.P₀)
     (h.plot sub f _) tendsCAt_fixed (c.pos_shape (h.tangent hp)).ne'

lemma persists (sub : U ⊆ t.cageAll) (f : t.Colors U p q) (c : t.SetUp U d)
    {z₀ : Plane} {z : Hy Plane} (hz : Near (𝓝 z₀) z) :
    Ev (d.Armed (t.canvas p q z) t.P₀ 1 U) := by
  have a := c.toArmed.persists_plot (g := fun _ : Plane => t.g₀) (P := fun _ => t.P₀)
    (fun x hx => (h.plot sub f z₀ x hx).of_le (by norm_num)) (tendsCAt_fixed (c := t.P₀))
    (c.pos_shape (h.tangent hp))
  exact ((tendsto_id.prodMk hz).eventually a).mono fun _ e => e.1

lemma wide (s : Finset ℕ) (hs : s ⊆ two) :
    Ev (t.D.Armed (vertex s t.play.E) t.P₀ 1 t.cageAll) := by
  filter_upwards [h.persists hp Subset.rfl h.full (h.armed hp) (Near.const (rect 1 1 s))] with _ a
  rwa [t.canvas_rect _ _ (one_mul _) (one_mul _) hs] at a

variable (ext : Extension.Small t.env t.s t.play.v)
include ext

/-- The mixed released pin reading is small at the required scale.
Center the pin device onto its narrower shooting ball; this is the
one we follow through the extended interpolation. Full-scale
persistence verifies the agreement needed at the vertices. -/
lemma pin : Dim (coef two (t.D.scale t.play.E t.P₀)) := by
  obtain ⟨_, b, c⟩ := h.sharpen hp
  have sub : t.cageSmall ⊆ t.cageAll := inter_subset_left
  have f := h.zoom ext
  refine mix_dim (h.converge hp sub f c) (fun s hs => ?_)
  filter_upwards [h.wide hp s hs, h.persists hp sub f c (rect_near s)] with _ a a'
  have r : t.canvas (√K) 1 (rect leftStep step s) = vertex s t.play.E :=
    t.canvas_rect _ _ (div_mul_cancel₀ _ sqrtpos.ne') (mul_one _) hs
  rw [r] at a' ⊢
  exact (b.scale a a').symm

omit hp

lemma output (i : Meter) (hb : i ∈ t.arena.B) (hi : ∀ r, i ≠ .row r) :
    Dim (coef two (t.play.outputs i)) := by
  cases i with
  | row r => exact (hi r rfl).elim
  | alloc i =>
    refine (decays_dim (ext.output two (by rfl) (by decide) i.1 i.2)).congr ?_
    filter_upwards [h.settings] with _ g
    refine coef_congr (fun (_ : CIdx) hs => ?_)
    have m := g hs
    change (t.shot.east.expand t.shot.xi).output _ _ _ = _
    rw [m.east, m.xi]
    rfl
  | pin =>
    have mem : Meter.pin ∈ t.shot.board := by
      rw [show t.shot.board = _ from (h.dress.chart.cast _ h.page).board]
      exact hb
    have hp := h.keyed.pinned.symm.trans ((pin_mem_board ..).mp mem)
    refine (h.pin hp ext).congr ?_
    filter_upwards [h.settings] with _ g
    refine coef_congr (fun (_ : CIdx) hs => ?_)
    have m := g hs
    have j : t.shot.P = t.P₀ := h.story.period
    change t.shot.cmd.device.scale _ _ = _
    rw [←j, m.period, m.device]
    rfl

lemma release : Panel.Change t.q := by
  intro i hi
  refine (h.output ext _ i.property hi).congr ?_
  exact h.read.mono fun r => coef_congr (fun _ hs => congrFun (r hs) i)

end Live

/-- Generation theorem by realization for every selected seat. -/
public theorem generator
    [Cut] [Stadium] [Tracks] [Stage] [Cusp.Engine] [SiteCore] [SiteData] [Costumer] [Gear.Climate]
    [Entrance] [Wardrobe] [PrimedAPI] [HeaderFace] [HeaderWorld] [StageAPI] [MusicAPI] [Audio]
    [LawAPI] [DeployAPI] [BeamAPI] [Extension.API] [ActualAPI] [CompareAPI]
    [ScreenAPI] [Hb.MarkAPI] [Hb.TransitionAPI] [SiteAssets] [StateAPI] :
    GenAPI := by
  refine generate_of_realize (fun _ r => ?_)
  have h := r.live
  have p := h.pass
  exact h.realized p (h.release (h.small p))

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Generic.Waves.Seat.generator

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Seat
