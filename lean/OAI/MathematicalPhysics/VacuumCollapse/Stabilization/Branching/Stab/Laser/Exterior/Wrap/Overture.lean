module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Wrap.Advect
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Wrap.Upper
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Wrap

open scoped Names

open_stabilization_methods

/-!
# Red patch conclusions

On a high piece in a small moving ray patch, both cusps (slow and final)
vanish and the actual field is seen through a high regularity proxy.
In a buffer *inside* the wedge the final field there is exactly slow,
and after removing its guide and advection one is left with a
high-regularity **small** field. To extend the latter, first do
all the differencing on the fixed patch, globally including the
cusps in the subtraction — i.e., use the aligned remainder gap —
and then dress. This is the Helmet hypothesis for the razor extension.

Then we derive outflow compatibility and red-band estimates. For
outflow we compare with the auxiliary smooth "underneath" field,
whose frame slot solves the exact frame ODE. At small red radii the
actual wave values (even including cusp and oscillation) agree with
the auxiliary values to high order. Thus we have the quadratic
accuracy needed by the outflow test. For this, only value bounds are
needed from the band estimates; others are useful for later readings.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow

section
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Topology Branching.Ultra SmoothBranching.Ultra Branching.Wedge SmoothBranching.Wedge Set Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open Board Branching.EAlg SmoothBranching.EAlg Branching.Stab.Port.Control SmoothBranching.Stab.Port.Control Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray
open Aperture (Outer)
open Branching.Stab.Laser.GlobalK (Request)
open scoped SmoothBranching.Weyl.Fast Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

attribute [local instance] makeOuter makeData

-- Elementary lemmas in the common campaign context.

set_option linter.unusedSectionVars false
variable [Keys] [Album.Base] [Base] [Layout] [Plan] [Mount]
variable [Process] [Finale] [Cusp.Engine]
variable [Layout.Suit] [Tracks] [Aperture.Data]
variable [Capsule.ForwardAPI] [Capsule.ClipAPI] [MoldAPI] [MoldStencilAPI]
variable [Cusp.EmitAPI] [Cusp.LocatorAPI]
variable {e : Cal.Env}

local notation "P" => Cue e
local notation "B" => board e
local notation "pa" => Finale.path e
local notation "m" => Finale.env e
local notation "U" => disk e
local notation "Φ" => Beam.φ (Layout.Suit.beam e)
local notation "r₀" => Process.root e
local notation "τ₀" => Base.show0 e
local notation "l(" q ")" => Scroll.l (Process.path e q)
local notation "σ" => Scale.σ pulse

open Fill Fill.Helmet
namespace Canvas
open scoped SmoothBranching.RealArith

open Knot
local notation "k" => e.θ.S + 10500 * e.θ.B
local notation "va(" q ")" => Aperture.view e q
local notation "truth" => Arc.map (Fill.flatten.comp Laser.Band.u) (Aperture.band e)
local notation "force" => Arc.map (Fill.flatten.comp Laser.Band.source) (Aperture.band e)
local notation "target" => Arc.map (Fill.flatten.comp (Laser.Band.u.comp Album.band)) (Album.guide e)

variable (h : Canvas e) {p : Hy (Cue e)} (hp : Ev (p ∈ disk e))

/-! ## The patch -/

include h
lemma window : ∃ δ, Window e δ := by
  have s := h.axle.sector_valid
  have hr : (B).S.ρ 0 < (B).S.R := by
    rw [Sector.ρ, sp_zero, Frame.Rates.rho_zero]; exact s.R_pos
  obtain ⟨δ, p, hf⟩ := Metric.eventually_nhds_iff.mp
    ((show ∀ᶠ z in 𝓝 0, z ∈ (B).M.box (B).tag from h.box_nhds).and
     (((continuous_apply 0).continuousAt.eventually (lt_mem_nhds s.bot_neg)).and
      ((s.continuous_ρ.continuousAt.eventually (gt_mem_nhds hr)).and
       (continuous_norm.continuousAt.eventually (ge_mem_nhds (by simpa using h.axle.rad_pos))))))
  exact ⟨δ, p, fun z hz => hf (by rwa [dist_zero_right])⟩

variable {δ : ℝ} (g : Window e δ)

include g in
lemma patch [UIdx] {p : P} (fit : (B).Fitted l(p)) {y : Sp} (hc : ‖va(p).coord y‖ < δ)
    (hu : Fill.Upper (B).M va(p) y) :
    ∃ z ∈ (B).top, y = l(p).Y ((B).X z) ∧ y ∈ Outer.visible e ∧
      (y ∈ (B).M.D va(p) 0 0.2 → z ∈ (B).S.domain) := by
  let z := (B).unX (l(p).Z y)
  have e₁ : y = l(p).Y ((B).X z) := by rw [h.axle.X_unX, fit.right]
  have e₂ : sp z = va(p).coord y := by rw [(B).sp_unX, h.view]; rfl
  have e₃ : (B).S.ρ (sp z) = va(p).ρ y := by rw [e₂, h.view]; rfl
  have e₄ : sp z 0 = va(p).v y := by rw [e₂]; rfl
  obtain ⟨b, bot, r, patch⟩ := g.sees (sp z) (by rwa [e₂])
  rw [e₂] at patch
  unfold Fill.Upper at hu
  rw [← e₃, ← e₄] at hu
  have chip : y ∈ (B).chip := e₁.symm ▸ (h.axle.Y_chip fit).mpr (h.axle.X_box_chip b)
  have s := h.axle.sector_valid
  have rn := s.ρ_nonneg (sp z)
  refine ⟨z, ⟨b, ?_⟩, e₁, ⟨h.axle.chip_isClear chip, ?_⟩, ?_⟩
  · have v : (B).S.ρ (sp z) ^ (B).M.δ ≤ 1 :=
      Real.rpow_le_one rn (r.trans s.R.2).le s.δ.1.le
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by rarith [v]) rn) hu
  · exact mem_closedBall_zero_iff.mpr ((h.axle.chip_sp chip).trans (by norm_num))
  · intro hy
    have hr := (((B).M.mem_D ..).mp hy).2 patch
    rw [← e₃, ← e₄] at hr
    exact ⟨trivial, r, bot, hr.trans_le (mul_le_mul_of_nonneg_left
      (sub_le_sub (add_le_add le_rfl (by norm_num)) le_rfl) rn)⟩

lemma whole {l d : Lilt e.θ} (fit : (B).Fitted l) (hl : (B).Lit l d) {z}
    (ht : z ∈ (B).top) (hs : z ∈ (B).S.domain) :
    Shot.take .rem d =ᶠ[𝓝 (l.Y ((B).X z))] d.g :=
  (h.axle.high_germ fit ht hs hl.high).mono fun x hx => by
    change _ - d.cusp x = _
    rw [hx, Pi.zero_apply, sub_zero]

lemma whole₀ {d : Lilt e.θ} (hl : (B).Lit r₀ d) {z}
    (ht : z ∈ (B).top) (hs : z ∈ (B).S.domain) :
    Shot.take .rem d =ᶠ[𝓝 ((B).X z)] d.g := by
  simpa only [h.compliant.origin.Y, id_eq] using h.whole h.root_proper.fit hl ht hs

/-! ## Helmet data -/

omit h in
def dome (δ : ℝ) (c : Hy (P → Lilt e.θ)) (a : Hy ℝ) : Helmet.Data e (Ten ℝ) where
  δ := δ
  err := |a|
  Z := Z e
  ξ := fun p => (σ • (c p).ξ) ∘ l(p).Z
  H := fun p => (B).hem (gap .rem c p) ∘ l(p).Z
  proxy := fun p => (B).web pulse.K (reel e) (pa p)

variable {c : Hy (Cue e → Lilt e.θ)} {a : Hy ℝ} (hc : Mark c a)

include hp g hc in
lemma upper : Ev (∀ y, ‖va(p).coord y‖ < δ → Fill.Upper (B).M va(p) y →
    u e p y = (dome δ c a).proxy p y ∧
    (y ∈ (B).M.D va(p) 0 0.2 → u e p y = (dome δ c a).H p y +
      guideU e p (l(p).Z y) + fderiv ℝ (guideU e 0) (l(p).Z y) ((dome δ c a).ξ p y))) := by
  filter_upwards [hp, h.fit hp, (h.tie p hp).fn, h.pleat.showtime, h.pleat.collar,
    hc.reads, hc.ahead.proper] with _ hp fit tie hh col read pair y hc hu
  obtain ⟨z, ht, rfl, hv, hs⟩ := h.patch g fit hc hu
  have hu := tie.u hv
  change u e p _ = ((B).sew ..).u.uncurry _ at hu
  rw [hu]
  constructor
  · erw [sew_u, Pi.add_apply, h.axle.Y_box fit ht.1, (hh p hp).high_cusp z ht, add_zero]
    rfl
  · intro hy
    have hs := hs hy
    have he := h.axle.X_sector hs
    have hr := h.whole₀ h.root_proper.lit ht hs
    have hb : (c p).g ((B).X z) = beamlet p ((B).X z) := (read p hp).field he
    simp only [dome, Function.comp_apply]
    erw [fit.left, col p hp z (.inr ⟨ht, hs⟩), h.guide_zero, h.guide,
      h.axle.hem_face _ (h.axle.sector_face ⟨z, hs, rfl⟩), h.gap_apply p he,
      (h.whole fit (hh p hp).scroll.lilt.lit ht hs).self_of_nhds,
      hr.self_of_nhds, h.root_base he, hr.fderiv_eq, h.root_deriv he,
      (h.whole₀ ((pair p hp).lit false) ht hs).self_of_nhds, hb,
      Pi.add_apply, Pi.smul_apply, Pi.smul_apply, map_smul, smul_add]
    abel

local notation "sh" => tx (Board.P B) 0

omit h in
lemma rem_echo {l d z} (r : (B).LiltEcho l z d) :
    Repeats z sh ((B).now l) (fun i => Shot.rem.take (d i)) :=
  fun x hx => (r.g x hx).sub (r.cusp x trivial)

lemma rooted {x} (hx : x ∈ (B).E) : x ∈ (B).now r₀ := by
  rwa [now, h.compliant.origin.Y, image_id]

include hp hc in
lemma periodic : Ev (Function.Periodic ((dome δ c a).H p) sh ∧
    Function.Periodic ((dome δ c a).ξ p) sh) := by
  filter_upwards [h.licensed hp, hc.ahead.proper, hp] with _ hl pair hp
  have t := (pair p hp).echo
  have u := repeats_one_diag.mp t.ξ
  have he : Repeats 1 sh (B).E (fun _ => gap .rem c p) := by
    have v := repeats_one_diag.mp (rem_echo h.root_proper.echo)
    refine repeats_one_diag.mpr fun x hx => ?_
    have g : (fun y => Shot.rem.take r₀ (y + sh)) =ᶠ[𝓝 x] Shot.rem.take r₀ :=
      (h.axle.isOpen_E.eventually_mem hx).mono fun _ hy => v _ (h.rooted hy)
    rw [h.gap_apply _ ((h.axle.E_per _).mpr hx), h.gap_apply _ hx, hl.Y_add, u _ trivial,
      ← fderiv_comp_add_right, g.fderiv_eq,
      repeats_one_diag.mp (rem_echo hl.echo) _ ⟨_, hx, rfl⟩, v _ (h.rooted hx),
      repeats_one_diag.mp (rem_echo t) _ (h.rooted hx)]
  constructor <;> intro y <;> simp only [dome, Function.comp_apply, hl.Z_add]
  · exact repeats_one_diag.mp (h.axle.repeats_hem he) _ trivial
  · exact congrArg (σ • ·) (u _ trivial)

include hc in
lemma at_zero : Ev ((dome δ c a).Z 0 = id ∧ (dome δ c a).ξ 0 = 0 ∧ (dome δ c a).H 0 = 0) := by
  filter_upwards [h.compliant.start, hc.ahead.zero] with _ s z
  have hz : Shot.rem.take ((r₀).dfilm (c 0)) = 0 := by
    funext x
    rw [z]
    change ((0 : TenField) _ + fderiv ℝ _ _ ((0 : Sp → Sp) x)) -
      ((0 : TenField) _ + fderiv ℝ _ _ ((0 : Sp → Sp) x)) = 0
    simp
  have hg : gap .rem c 0 = 0 := by
    rw [gap, s.slow, Shot.take_sub, Shot.take_sub, Shot.take_smul, hz, sub_self,
      smul_zero, sub_self]
  have hξ : (c 0).ξ = 0 := by rw [z]; rfl
  have hh : (B).hem (0 : TenField) = 0 := by
    unfold hem
    rw [show (fun x => (B).mask x • (0 : TenField) x) = 0 from funext fun _ => smul_zero _, map_zero]
  refine ⟨show l(0).Z = id by rw [s.slow, h.compliant.origin.Z], ?_, ?_⟩
  · simp only [dome, hξ, smul_zero]; rfl
  · simp only [dome, hg, hh]; rfl

/-! ## Error sizes -/

lemma roomOrder : k+9 ≤ e.θ.prominence := by
  have := h.room
  unfold Aperture.order weftOrder at this
  omega

lemma scope_rem (x : Hy Sp) : Scope (e := e) .rem x (k+8+1) := .inr (by
  simp only [Shot.depth]; exact_mod_cast h.roomOrder)

include hp in
lemma dressError {a : Hy ℝ} (ha : Ev (0 < a)) {f : Hy (P → TenField)}
    (hg : Grain .base U (fun _ => (B).E) (fun _ => a) (k+8) f) (y : Hy Sp) :
    JetAt .base k a (fun u => (B).hem (f u.1) (l(u.1).Z u.2)) (p, y) :=
  (h.axle.grain_hem h.pleat.openU (steady_const ha) hg p hp (l(p).Z y) (.of_forall trivial)).comp_centered
    (x := (p, y)) (f := fun u : P × Sp => (u.1, l(u.1).Z u.2))
    (Motion.centered_Y (f := fun p => l(p).ζ) ((h.pleat.motion .base).jet_ζ hp y) k)
    (.const k)

omit h in
lemma pos {a : Hy ℝ} (ha : σ*σ ≲ a) : Ev (0 < |a|) := by
  ugrow [pulse.σ_pos, ha]

include hp hc in
lemma H_error (y : Hy Sp) :
    JetAt .base k |a| (Function.uncurry (dome δ c a).H) (p, y) :=
  h.dressError hp (pos hc.sq) (f := gap .rem c)
    (fun _ hp x hx => relax_jet (h.gap_jet hp hx hc (h.scope_rem x).pred) (by ugrow [])) y

include hp hc in
lemma ξ_error (y : Hy Sp) : JetAt .base k |a|
    (fun z => z.2 - l(z.1).Z z.2 - (dome δ c a).ξ z.1 z.2) (p, y) := by
  have hz := Motion.centered_Y (f := fun p => l(p).ζ) ((h.pleat.motion .base).jet_ζ hp y) k
  have g := (h.gap_ξ hp hc (l(p).Z y) k).comp_centered
    (x := (p, y)) (f := fun u : P × Sp => (u.1, l(u.1).Z u.2)) hz (.const k)
  refine (relax_jet g (b := |a|) (by ugrow [])).congr ?_
  filter_upwards [hp, h.pleat.fit] with _ hp hf
  filter_upwards [continuousAt_fst.eventually (h.pleat.openU.eventually_mem hp)] with u hu
  have eh : u.2 - l(u.1).Z u.2 = l(u.1).ξ (l(u.1).Z u.2) :=
    sub_eq_of_eq_add' ((hf u.1 hu).right u.2).symm
  rw [eh]; rfl

omit h in
lemma source_scale {x : Hy ℝ} (hx : x ≺₀[pulse.poly] 1) : x ≲ σ*σ :=
  (show x ≺[pulse.poly] σ*σ by ugrow [hx, pulse.σ_poly]).strict.bound

include hp hc in
lemma source_error (y : Hy Sp) :
    JetAt .base k |a| (Function.uncurry (force).fn) (p, y) := by
  have hi := h.good.cradle.high p (Loom.mem.mpr hp)
  refine JetAt.of_le ⟨(hi.source y).cd,
    Budget.of_bound _ ((source_scale (hi.negligible y)).trans ?_)⟩
    (.of_forall (by unfold Aperture.order; omega))
  ugrow [hc.sq]

lemma web_room : Ev (k ≤ weftOrder e.θ) :=
  .of_forall (by have := h.room; unfold Aperture.order at this; omega)

/-! ## Nil data -/

variable {ζ : Hy ℂ} (hz : Ev (‖ζ‖ = 1)) (i : OKey e)
local notation "rq" => Request.nil p ζ i
local notation "dr" => Finale.response rq
local notation "dl(" j ")" => Scroll.l (Process.response rq j)

omit h in section

variable (p ζ)

def domeD (d : Hy (Duo (Lilt e.θ))) : Hy (Duo TenField) :=
  fun j => (B).hem (gapD p ζ i .rem d j) ∘ l(p).Z

def proxyD : Hy (Duo TenField) :=
  fun j => (B).dweb pulse.K (reel e) (spool rq) (pa p) (dr j)
end

variable {b : Hy ℝ} {d : Hy (Duo (Lilt e.θ))} (gd : MarkD p ζ i d b)

include hp hz gd

lemma twistD :
    Ev (Repeats ζ sh univ (domeD p ζ i d)) := by
  filter_upwards [h.licensed hp, hp, gd.ahead.proper,
    (h.twist (Loom.nil hp hz i)).showtime] with _ hl hp pair pp
  have he : Repeats ζ sh (B).E (gapD p ζ i .rem d) := by
    intro x hx
    simp only [gapD, Pi.sub_apply, Pi.smul_apply, Function.comp_apply, hl.Y_add]
    exact (rem_echo ((pp p hp).scroll.lilt.echo) _ ⟨_, hx, rfl⟩).sub
      ((rem_echo (pair p hp).echo x (h.rooted hx)).smul _)
  intro y _
  simp only [domeD, Function.comp_apply, hl.Z_add]
  exact h.axle.repeats_hem he _ trivial

lemma errorD (j) (y : Hy Sp) : JetAt .base k |b| (domeD p ζ i d j) y := by
  refine fix_jet (h.dressError hp (pos gd.sq) (f := fun _ => gapD p ζ i .rem d j) ?_ y)
  intro q _ x hx
  have f := h.gapD_jet hp hx hz i gd j (h.scope_rem x)
  exact (relax_jet f (show b ≲ |b| by ugrow [])).comp_centered
    (f := Prod.snd) ((center_id (q, x)).snd _) (.const _)

omit gd in
lemma proxyD_jet (j) (y : Hy Sp) : JetAt pulse.poly k 1 (proxyD p ζ i j) y :=
  (fix_jet (((h.freeze (Loom.nil hp hz i)).dweb_jet
    (h.twist (Loom.nil hp hz i)) hp j y).of_le h.web_room)).mono
    (by simpa only [one_mul] using! unfee (b := B) (x := y) (r := 1) hz pulse.poly)

omit h hp hz gd in
lemma shaft_eq [UIdx] (j) :
    (target).nil p ζ i (Duo.key j) = σ • shaft ζ i j := by
  simp only [Arc.map, Cx.map_apply, ← grad_key, guide_nil, map_smul]; rfl

include g in
lemma upperD (j) : Ev (∀ y, ‖va(p).coord y‖ < δ → Fill.Upper (B).M va(p) y →
    (truth).nil p ζ i (Duo.key j) y = proxyD p ζ i j y ∧
    (y ∈ (B).M.D va(p) 0 0.2 → (truth).nil p ζ i (Duo.key j) y =
      domeD p ζ i d j y + (target).nil p ζ i (Duo.key j) (l(p).Z y))) := by
  have ht := h.twist (Loom.nil hp hz i)
  filter_upwards [hp, h.fit hp, h.nil_agree hp hz i j, ht.showtime,
    (h.freeze (Loom.nil hp hz i)).dcollar ht, gd.reads, gd.ahead.proper]
    with _ hp fit tie hh col read pair y hc hu
  obtain ⟨z, ht, rfl, hv, hs⟩ := h.patch g fit hc hu
  rw [shaft_eq]
  simp only [Arc.map, Cx.map_apply, ← grad_key]
  have et := tie.u hv
  refine ⟨et.trans ?_, fun hy => et.trans ?_⟩
  · unfold shuttle
    erw [dsew_u, Pi.add_apply, h.axle.Y_box fit ht.1, (hh p hp).high_cusp z ht, add_zero]
    rfl
  · refine (col p hp j z (.inr ⟨ht, hs hy⟩)).trans ?_
    have hb : (d j).g ((B).X z) = shaft ζ i j ((B).X z) :=
      (read j).field (h.axle.X_sector (hs hy))
    erw [domeD, Function.comp_apply, fit.left, h.axle.hem_face _ (h.axle.sector_face ⟨z, hs hy, rfl⟩),
      gapD, Pi.sub_apply, Function.comp_apply, Pi.smul_apply, Pi.smul_apply,
      (h.whole fit ((hh p hp).scroll.lilt.lit j) ht (hs hy)).self_of_nhds,
      (h.whole₀ ((pair p hp).lit j) ht (hs hy)).self_of_nhds, hb, sub_add_cancel]
    rfl

omit hz gd

omit h hp in
lemma jet_cx {f : Hy (Duo TenField)} {n : ℕ} {β} {w : Hy ℂ} {y : Hy Sp}
    (hw : ‖w‖ ≲ 1) (hf : ∀ j, JetAt β n a (f j) y) : JetAt β n a (f.cx w) y := by
  conv => arg 4; ext; rw [twist_repr _ w, Duo.cx_key, Duo.cx_key]
  simpa only [one_mul] using! ((hf false).const_smul (β.of_bound (KnitD.re_bound hw))).add
    ((hf true).const_smul (β.of_bound (KnitD.im_bound hw)))

include g hc hz in
lemma nil_data : ∃ r u v, Helmet.Nil (τ₀).ref (B).M truth target (Aperture.view e) k
    (dome δ c a) p ζ i r u v := by
  obtain ⟨d, b, gd⟩ := h.markD hp hz i
  obtain ⟨r, hr, ha, hb⟩ := lump hc.lt gd.lt
  refine ⟨r, (domeD p ζ i d).cx, (proxyD p ζ i).cx, show |a| ≲ r by ugrow [ha], hr,
    (h.twistD hp hz i gd).mono fun t w y => (t y trivial).probe w,
    fun w hw y _ => ⟨relax_jet (jet_cx hw (fun j => h.errorD hp hz i gd j y)) (by ugrow [hb]),
      jet_cx hw (fun j => h.proxyD_jet hp hz i j y)⟩, ?_⟩
  filter_upwards [h.upperD hp g hz i gd false, h.upperD hp g hz i gd true]
    with _ u v w y hy hu
  rw [twist_repr _ w]
  constructor
  · rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, (u y hy hu).1, (v y hy hu).1]
    rw [twist_repr _ w, Duo.cx_key, Duo.cx_key]
    rfl
  · intro hd
    rw [twist_repr _ w, twist_repr _ w, Duo.cx_key, Duo.cx_key]
    simp only [Pi.add_apply, Pi.smul_apply, (u y hy hu).2 hd, (v y hy hu).2 hd, smul_add]
    exact add_add_add_comm ..

include g hc in
lemma certificate : Helmet.Here (τ₀).ref (B).M truth force target (Aperture.view e) k
    (dome δ c a) p where
  close := h.close hp
  frame := .of_forall (by intro; rw [h.view]; rfl)
  opens := (h.fit hp).mono fun f =>
    (show Sp ≃ₜ Sp from
      ⟨⟨l(p).Z, l(p).Y, f.right, f.left⟩, f.Z_cd.continuous, (h.axle.Y_cd f).continuous⟩).isOpenMap
  timeZ := (h.licensed hp).mono fun f => f.Z_add
  timeH := (h.periodic hp hc).left
  timeξ := (h.periodic hp hc).right
  shift y := h.backward hp y k
  source := h.source_error hp hc
  patch y _ :=
    ⟨h.H_error hp hc y, h.ξ_error hp hc y, (h.pleat.web_jet hp y).of_le h.web_room⟩
  upper := h.upper hp g hc
  nil _ hz i := h.nil_data hp g hc hz i

omit hp in
lemma helmet : ∃ d, Helmet.Fit (τ₀).ref (B).M truth force target (Aperture.view e) k d 6 ∧
    d.δ = windowWidth e := by
  obtain ⟨c, a, hc⟩ := h.mark
  have g : Window e (windowWidth e) := Classical.epsilon_spec h.window
  exact ⟨dome (windowWidth e) c a, ⟨g.pos, show σ*σ ≲ |a| by ugrow [hc.sq],
    show |a| ≺ σ by ugrow [hc.lt], h.at_zero hc,
    fun _ hp => h.certificate (Loom.mem.mp hp) g hc⟩, rfl⟩

end Canvas

theorem makeUpper [Requested] [Optics.Threats] [Layout.World] [Layout.Basic]
    [Mount.API] [Spot] [Plan.API] [Album.Media] [SilverAPI] [Process.API] [Finale.API]
    [Aperture.API] [Outer.Link]
    [StateAPI] [Cal.SiteCore] [Cal.SiteData] [Stage] [Gear.Climate]
    [Wedge.StageAPI] [Wedge.RegularityAPI] [RenderBaseAPI] [StoryAPI] [LatchAPI] [PaletteAPI]
    [Layout.Wedges] : Wrap.Upper where
  helmet he := ((knot he).canvas he).helmet

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Exterior.Wrap.makeUpper

end

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

/-! ## Band estimates -/

open Filter Topology Branching.Ultra SmoothBranching.Ultra Branching.Wedge SmoothBranching.Wedge Set Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open Board Branching.EAlg SmoothBranching.EAlg Branching.Stab.Port.Control SmoothBranching.Stab.Port.Control Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray
open Aperture (Outer)
open scoped SmoothBranching.Weyl.Fast Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

attribute [local instance] makeOuter makeData

-- Elementary lemmas in the common campaign context.

set_option linter.unusedSectionVars false
variable [Keys] [Album.Base] [Base] [Layout] [Plan] [Mount]
variable [Process] [Finale] [Cusp.Engine]
variable [Layout.Suit] [Tracks] [Aperture.Data]
variable [Capsule.ForwardAPI] [Capsule.ClipAPI] [MoldAPI] [MoldStencilAPI]
variable [Cusp.EmitAPI] [Cusp.LocatorAPI]
variable {e : Cal.Env}

local notation "P" => Cue e
local notation "B" => board e
local notation "pa" => Finale.path e
local notation "m" => Finale.env e
local notation "U" => disk e
local notation "Φ" => Beam.φ (Layout.Suit.beam e)
local notation "r₀" => Process.root e
local notation "τ₀" => Base.show0 e
local notation "l(" q ")" => Scroll.l (Process.path e q)
local notation "σ" => Scale.σ pulse

namespace Canvas
open scoped SmoothBranching.Ultra.UPar

open Knot
variable (h : Canvas e) {p : Hy (Cue e)} (hp : Ev (p ∈ disk e))
variable {z : Hy Sp} (hz : Ev (z ∈ (board e).S.band))

include h hz
local notation "d" => Sector.ρ (Board.S B) (sp z)
local notation "zoomZ" => Sector.zoom (Board.S B) z
local notation "yy" => zoom e B p z
local notation "W" => weight e d

lemma band_size : Ev (0 < d ∧ d ≤ 1 ∧ 0 < W) :=
  hz.mono fun hz =>
    have t := uses_focus hz
    have hd : 0 < d := h.axle.r_pos t
    ⟨hd, h.axle.r_le t, pow_pos hd _⟩

lemma band_weight : W ≲ d^2 :=
  .of_abs_le ((h.band_size hz).mono fun ⟨hp, hu, hq⟩ => by
    rw [abs_of_pos hq, abs_of_pos (pow_pos hp _)]
    exact pow_le_pow_of_le_one hp.le hu (by upar at h.valid.tower))

lemma band_cost {b : ℝ} (hb : (B).baseDrop ≤ b) : d^b ≲ W :=
  .of_abs_le ((h.band_size hz).mono fun ⟨hp, hu, hq⟩ => by
    rw [abs_of_pos hq, abs_of_pos (Real.rpow_pos_of_pos hp _), weight, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hp hu (le_trans (by
      unfold baseDrop; upar at h.valid.tower) hb))

lemma fee_band : (B).feeBand 1 (B).baseDrop z ≲ W := by
  simpa [feeBand, fee] using h.band_cost hz le_rfl

lemma zoom_zone : Ev (∀ᶠ w in 𝓝 0, zoomZ w ∈ (B).S.domain) :=
  hz.mono fun hz => (show ContinuousAt zoomZ 0 by unfold Sector.zoom; fun_prop).eventually
    (h.axle.sector_valid.isOpen_domain.eventually_mem (by rw [Sector.zoom_zero]; exact hz.1))

include hp

lemma zoom_eq : Ev (yy =ᶠ[𝓝 0] (l(p).Y ∘ (B).cam z)) :=
  ((h.zoom_zone hz).and (h.registration hp).sector).mono fun ⟨hx, hy⟩ =>
    hx.mono fun _ hg => (hy hg).symm

lemma stripe_slow : AllJetAt .base W (((rep e p).g - under e p) ∘ yy) 0 := by
  intro k
  have j := fix_jet (h.pleat.roll.lilt.g.band p hp z hz k)
  refine (relax_jet j (by simpa only [one_mul] using h.fee_band hz)).congr ?_
  exact (h.zoom_eq hp hz).mono fun he => he.mono fun _ hg => congrArg _ hg

lemma stripe_amp (θ : Hy ℝ) : AllJetAt pulse.sub (pulse.a * W)
    (fun a => (rep e p).amp (yy a.1, a.2)) (0, θ) := by
  intro k
  have j := fix_jet (h.pleat.roll.amp.band p hp z hz θ k)
  refine ((j.mono_budget pulse.slim_le).mono
    (pulse.sub.of_bound (Bound.rfl.mul (h.fee_band hz)))).congr ?_
  exact (h.zoom_eq hp hz).mono fun he =>
    ((continuous_fst.tendsto ((0 : Sp), θ)).eventually he).mono
      fun w hg => congrArg (fun y => (rep e p).amp (y, w.2)) hg

lemma stripe_shift : AllJetAt pulse.slim pulse.a
    (((rep e p).φ ∘ X e p - Φ ∘ (B).X) ∘ zoomZ) 0 := by
  intro k
  have j := fix_jet (h.pleat.roll.phase.band p hp z hz k)
  simp [feeBand, fee] at j
  refine j.congr ?_
  exact (h.zoom_eq hp hz).mono fun he => he.mono fun w hg =>
    congrArg (fun y => (rep e p).φ y - Φ ((B).cam z w)) hg

lemma stripe_phase : AllJetAt .base 1 ((rep e p).φ ∘ yy) 0 := by
  intro k
  have j := fix_jet ((h.pleat.bright.sound P U).band p hp z hz k)
  simp [feeBand, fee] at j
  have g := (h.stripe_shift hp hz k).mono_budget pulse.slim_le
  exact (((Frail.of_jet g pulse.a_sub).base.jet).add j).congr
    (.of_forall (.of_forall fun _ => (sub_add_cancel ..).symm))

lemma stripe_eik (hr : Ev ((B).X z ∈ (B).rays 9)) (n : ℕ) :
    Tiny n (1/d) ((defect e B p).2 ∘ yy) 0 := by
  obtain ⟨a, _, ha, ink⟩ := h.ink
  have j := fix_jet (ink.eik.band p hp z hz hr n)
  simp [feeBand, fee] at j
  have hd := (h.band_size hz).left
  have he : Ev (d ^ (-1:ℝ) = d⁻¹) :=
    hd.mono fun t => by rw [Real.rpow_neg t.le, Real.rpow_one]
  exact ((Frail.of_jet j (show a * d ^ (-1:ℝ) ≺[pulse.poly] 1/d by ugrow [ha, hd, he])).congr
    ((h.zoom_eq hp hz).mono fun he => he.mono fun _ hg => congrArg (defect e B p).2 hg))

omit h hp hz in
lemma dTheta_pull {Y : Sp → Sp} {f : Pad → Ten ℝ} {x : Sp} {t : ℝ}
    (hd : DifferentiableAt ℝ f (Y x, t)) (hy : DifferentiableAt ℝ Y x) :
    WJ.dTheta f (Y x, t) = WJ.dTheta (fun a => f (Y a.1, a.2)) (x, t) :=
  have h' : DifferentiableAt ℝ (fun a : Pad => f (Y a.1, a.2)) (x, t) :=
    hd.comp (x, t) (f := fun a => (Y a.1, a.2))
      ((hy.comp (x, t) (f := Prod.fst) differentiableAt_fst).prodMk differentiableAt_snd)
  (hd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' t))).unique
    (h'.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' t)))

lemma stripe_angle (θ : Hy ℝ) (n : ℕ) : Tiny n (W/d)
    (fun a => WJ.dTheta (defect e B p).1 (yy a.1, a.2)) (0, θ) := by
  have hd : Ev (∀ y ∈ outside e B p, ∀ t, DifferentiableAt ℝ (defect e B p).1 (y, t)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hy => ev_forall.mpr fun t =>
      (h.del_joint hp hy t 1).mono fun c =>
        (c.differentiableAt (by simp)).comp (f := Prod.mk p) _
          ((differentiableAt_const _).prodMk differentiableAt_id)
  obtain ⟨a, _, ha, ink⟩ := h.ink
  have hc : a * (B).feeBand 1 (B).baseDrop z ≺[pulse.poly] W/d := by
    have g := h.band_size hz
    have ds : d ≲ 1 := .of_abs_le (g.mono fun ⟨dp, du, _⟩ => by rwa [abs_of_pos dp, abs_one])
    ugrow [ha, h.fee_band hz, g.right.right, g.left, ds]
  refine ((Frail.of_jet (fix_jet (ink.angle.band p hp z hz θ n)) hc).congr ?_)
  filter_upwards [hd, h.del_eq hp, h.fit hp, h.zoom_zone hz, h.zoom_eq hp hz, h.sector hp]
    with _ hd he hf zone eq sector
  filter_upwards [(continuous_fst.tendsto ((0 : Sp), θ)).eventually (zone.and eq)]
    with a ⟨ha, hy⟩
  have g := hd (yy a.1) (sector ha) a.2
  rw [he, hy] at g ⊢
  exact dTheta_pull (Y := l(p).Y) (x := (B).cam z a.1) g ((h.axle.Y_cd hf).differentiable (by simp) _)

omit hp in
lemma pd_stretch {f : Hy Scalar} (hc : Ev (DifferentiableAt ℝ (f ∘ zoomZ) 0)) :
    Ev (pd 1 (f ∘ zoomZ) 0 = d * pd 1 f z) := by
  filter_upwards [hc, hz] with _ hc hz
  rw [← (B).S.unzoom_self z] at hc
  have hd : DifferentiableAt ℝ f z := by
    simpa only [Function.comp_def, h.axle.sector_valid.zoom_unzoom hz] using
      hc.comp _ (((B).S.contDiff_unzoom z).differentiable (n := 1) (by simp) z)
  rw [Sector.pd_zoom 1 (by rwa [Sector.zoom_zero]),
    show (B).S.r.weight4 1 = 1 by rfl, Real.rpow_one, Sector.zoom_zero, smul_eq_mul]

lemma stripe_long (hr : Ev ((B).X z ∈ (B).rays 9)) (hs : ‖sp z‖ ≺ 1) :
    1 ≲ d * pd 1 ((rep e p).φ ∘ X e p) z := by
  let f : Hy Scalar := (rep e p).φ ∘ X e p
  let g : Scalar := Φ ∘ (B).X
  have hf : Ev (DifferentiableAt ℝ (f ∘ zoomZ) 0) :=
    (h.stripe_phase hp hz 1).cd.mono fun c => c.differentiableAt (by simp)
  have hg : Ev (DifferentiableAt ℝ (g ∘ zoomZ) 0) :=
    (h.pleat.bright.2 z hz 1).cd.mono fun c => c.differentiableAt (by simp)
  have j := ((h.stripe_shift hp hz (0+1)).mono_budget pulse.slim_le).pd (k := 0) 1
  have eq : Ev (pd 1 ((f - g) ∘ zoomZ) 0 = d * pd 1 f z - d * pd 1 g z) := by
    filter_upwards [hf, hg, h.pd_stretch hz hf, h.pd_stretch hz hg] with _ hc hd ef eg
    rw [← ef, ← eg]
    exact pd_sub hc hd
  have b : ‖pd 1 ((f - g) ∘ zoomZ) 0‖ ≺ 1 :=
    (show _ ≺[pulse.sub] 1 from fun n => pulse.a_sub (n.trans j.val)).strict
  have lo : 1 ≲ d * pd 1 g z :=
    h.silver.long z hz (hr.mono fun a => ⟨a.1, a.2.1, a.2.2.trans (by norm_num)⟩) hs
  simp only [Real.norm_eq_abs] at b
  change 1 ≲ d * pd 1 f z
  ugrow [b, eq, lo]

/-! ## A second-order bound -/

lemma wing_val :
    ‖(pa p).plus.wing (l(p).Y ((B).X z))‖ ≲ W := by
  obtain ⟨a, _, ha, hf⟩ := h.pleat.trim.wing
  have hzv : ‖(pa p).plus.wing (l(p).Y ((B).X z))‖ ≲[pulse.poly] a * (B).feeBand 1 (B).baseDrop z := by
    simpa [cam] using! (hf.band p hp z hz).val
  exact (show _ ≺[pulse.poly] W by
    change a ≺[pulse.poly] 1 at ha
    ugrow [hzv, ha, h.fee_band hz, (h.band_size hz).right.right]).strict.bound

lemma clip_val :
    ‖(B).tuckCore pulse.K (reel e) (pa p) z - (B).long (pa p) pulse.K z‖ ≲ W := by
  let t : ℝ := (B).capsule.lead + 0.1 * e.θ.α
  have hzv : ‖(B).tuckCore pulse.K (reel e) (pa p) z - (B).long (pa p) pulse.K z‖
      ≲[pulse.poly] reel e ^ (0.01 * e.θ.α) * d^t := by
    simpa using! (h.pleat.cut.trimmed.change.band p hp z hz).val
  have hα : 0 < e.θ.α := by unfold Turf.α; positivity
  have hs : reel e ^ (0.01 * e.θ.α) ≺[pulse.poly] 1 := h.pleat.gauge_tiny (by positivity)
  have ht : (B).baseDrop ≤ t := (h.pleat.lead hp).trans (le_add_of_nonneg_right (by positivity))
  exact (show _ ≺[pulse.poly] W by
    ugrow [hzv, hs, h.band_cost hz ht, (h.band_size hz).right.right]).strict.bound

lemma stripe_fast : ‖(pa p).w.fast pulse.K (X e p z)‖ ≲ W := by
  let a : Hy Pad := WJ.angle (pa p).w.φ pulse.K⁻¹ (X e p z)
  have ha : ‖(pa p).w.amp a‖ ≲[pulse.sub] pulse.a * W := by
    simpa [zoom] using! (h.stripe_amp hp hz a.2).val
  change ‖pulse.K⁻¹ • (pa p).w.amp a‖ ≲ W
  simp only [norm_smul, Real.norm_eq_abs]
  exact (show _ ≺[pulse.sub] W by
    ugrow [ha, pulse.a_sub, pulse.K_sub, (h.band_size hz).right.right]).strict.bound

omit h hp hz in
private lemma little_sum {E : Type} [NormedAddCommGroup E] {x y : Hy E} {a : Hy ℝ}
    (hx : ‖x‖ ≲ a) (hy : ‖y‖ ≲ a) : ‖x+y‖ ≲ a :=
  .trans (.of_abs_le (.of_forall (by simp; exact (norm_add_le ..).trans (le_abs_self _)))) (hx.add hy)

lemma stripe_u : ‖u e p (X e p z) - under e p (X e p z)‖ ≲ d^2 := by
  have hg : ‖l(p).g (X e p z) - under e p (X e p z)‖ ≲ W := by
    simpa [zoom] using! Budget.bound_base.mp (h.stripe_slow hp hz).val
  refine Bound.trans (Bound.of_ev_eq ?_) ((little_sum (little_sum hg (h.stripe_fast hp hz))
    (little_sum (h.wing_val hp hz) (h.clip_val hp hz))).trans (h.band_weight hz))
  filter_upwards [h.u_eq hp, (h.registration hp).sector, h.pleat.sector, h.sector hp, hp, hz]
    with _ hu he core sector hp hz
  erw [hu (sector hz.1), ← he hz.1, ← core p hp hz.1]
  simp only [Board.fresh, plain, long, tail, Parade.u, Pi.sub_apply, Pi.add_apply, Function.comp_apply]
  congr 1
  abel!

omit hz in
lemma sector_u (hz : Ev (z ∈ (B).S.domain)) :
    ‖u e p (X e p z) - under e p (X e p z)‖ ≲ d^2 := by
  by_cases hl : Ev (z ∈ (B).S.lower)
  · exact Bound.trans (.of_ev_eq ((hl.and (h.lower hp)).mono fun ⟨hz, low⟩ => by
      rw [(low z hz).2.1, sub_self, norm_zero])) Bound.zero
  exact h.stripe_u hp (hz.and (ev_not.mpr hl))

end Canvas
namespace Canvas

open Knot
variable (h : Canvas e) {p : Hy (Cue e)} (hp : Ev (p ∈ disk e))
variable {y : Hy (V 4)}
local notation "v" => Aperture.view e p

/-! ## Outflow test -/

section
variable {S : Hy (Set Sp)} {f g q : Hy (Sp → ℝ)}

/-- Reflect an open test from a closure point. -/
lemma witness (hy : Ev (y ∈ closure S)) {G : Hy (Sp → Prop)}
    (ht : Ev (∀ᶠ w in 𝓝 y, G w)) :
    ∃ w : Hy Sp, Ev (G w ∧ w ∈ S) :=
  ev_exists.mp ((hy.and ht).mono fun ⟨hy, ht⟩ => mem_closure_iff_nhds.mp hy _ ht)

lemma tiny_closure (hy : Ev (y ∈ closure S)) (hf : Ev (ContinuousAt f y))
    (h : ∀ w : Hy Sp, Ev (w ∈ S) → f w ≺ 1) : f y ≺ 1 := by
  obtain ⟨w, hw⟩ := witness hy (G := fun w => |f y| < |f w| + σ)
    ((hf.and pulse.σ_pos).mono fun ⟨hf, pos⟩ =>
      (hf.abs.add continuousAt_const).eventually (lt_mem_nhds (by simpa using pos)))
  have hb : f y ≲ |f w| + σ := .of_abs_le (hw.mono fun h => h.1.le.trans (le_abs_self _))
  ugrow [hb, h w hw.right, Loom.sigma_near]

lemma bound_closure (hy : Ev (y ∈ closure S)) (hf : Ev (ContinuousAt f y))
    (hg : Ev (ContinuousAt g y)) (hq : Ev (ContinuousAt q y)) (ht : q y ≺ 1)
    (h : ∀ w : Hy Sp, Ev (w ∈ S) → q w ≺ 1 → f w ≲ g w) : f y ≲ g y := by
  by_contra hn
  have hp : Ev (0 < |f y|) := by ugrow [hn]
  obtain ⟨w, hw⟩ := witness hy
    (G := fun w => |f y| < |f w| * 2 ∧ |g w| < |g y| + σ*|f y| ∧ |q w| < |q y| + σ) (by
      filter_upwards [hf, hg, hq, hp, pulse.σ_pos] with _ hf hg hq hp hs
      have upper : |f y| < |f y| * 2 := lt_mul_of_one_lt_right hp (by norm_num)
      exact ((hf.abs.mul continuousAt_const).eventually (lt_mem_nhds upper)).and
        ((hg.abs.eventually (gt_mem_nhds (by simpa using mul_pos hs hp))).and
         (hq.abs.eventually (gt_mem_nhds (by simpa using hs)))))
  have h₁ : f y ≲ |f w| * 2 := .of_abs_le (hw.mono fun h => h.1.1.le.trans (le_abs_self _))
  have h₂ : g w ≲ |g y| + σ*|f y| := .of_abs_le (hw.mono fun h => h.1.2.1.le.trans (le_abs_self _))
  have h₃ : q w ≲ |q y| + σ := .of_abs_le (hw.mono fun h => h.1.2.2.le.trans (le_abs_self _))
  have hh := h w hw.right (by ugrow [h₃, ht, Loom.sigma_near])
  apply hn
  ugrow [hn, hh, h₁, h₂, Loom.sigma_near]

end

lemma port {x : Hy (Ten ℝ)} (hx : ‖x‖ ≲ 1) : ∃ a, Near (𝓝 a) x := by
  obtain ⟨_, _, hb⟩ := hx
  simpa only [abs_one, abs_norm, mul_one] using exists_near_of_norm_le
    (hb.mono fun h => (le_abs_self _).trans h)

lemma smooth_decode (k : ℕ) (x : Ten ℝ) :
    ContDiffAt ℝ k Reduced.decode x := Reduced.decode_cd contDiffAt_id

lemma decode_diff {x y : Hy (Ten ℝ)} (hy : ‖y‖ ≲ 1) (hd : ‖x-y‖ ≺ 1) :
    ‖Reduced.decode x - Reduced.decode y‖ ≲ ‖x-y‖ := by
  obtain ⟨a, ha⟩ := port hy
  have hx : Near (𝓝 a) x := by
    have hz : Near (𝓝 0) (x-y) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (near_zero_iff.mpr hd)
    simpa using hz.add ha
  obtain ⟨K, t, ht, hl⟩ := (smooth_decode 1 a).exists_lipschitzOnWith
  refine ⟨K+1, by positivity, ?_⟩
  filter_upwards [hx.mem ht, ha.mem ht] with _ hx ha
  rw [abs_norm, abs_norm]
  exact (hl.norm_sub_le hx ha).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

include h hp

lemma metric_cont : Ev (Continuous (metric e p)) := by
  simp only [continuous_iff_continuousAt]
  refine ev_forall.mpr fun y => ?_
  have t := (fix_jet ((h.good.cradle.high p (Loom.mem.mpr hp)).u y)).cd
  exact t.mono fun c => (Reduced.decode_cd c).continuousAt

lemma u_periodic : Ev (Function.Periodic (u e p) (tx (B).P 0)) := by
  filter_upwards [h.good.cradle.time p (Loom.mem.mpr hp)] with _ hi y
  unfold u
  simp only [Ground.uncurry, sp_add, sp_tx, add_zero, Pi.add_apply, tx_zero]
  exact congrFun (hi.u _) _

lemma enter_D (hy : Ev (y ∈ D e B p)) : Ev (Z e p y ∈ (B).D) := by
  filter_upwards [(h.registration hp).domain (Z e p y), (h.registration hp).right, hy]
    with _ hx hr hy
  exact hx.mp (by rwa [hr])

lemma base_close (hy : Ev (y ∈ D e B p)) :
    ‖u e p y - (B).key.base y‖ ≺ 1 := by
  by_cases hc : Ev (y ∈ (B).fleet.clear)
  · have hy' : Ev (y ∈ outside e B p) := hy.and hc
    have hu := ((h.pleat.diff_small hp (h.entry hp hy')).congr_point (h.aft_p hp y)).congr
      ((h.u_joint hp hy').mono (fun hu => hu.sub (.refl _ (fun a : P × Sp => l(a.1).g a.2))))
    have hg := Frail.of_jet (h.slow_base hp hy' (k := 1) (.inr (by omega)))
      (Budget.strict_base.mpr Loom.sigma_near)
    obtain ⟨_, hs, j⟩ := (hu.add hg).smaller
    have j := Budget.bound_base.mp j.val
    simp only [Pi.add_apply, Pi.sub_apply, Function.uncurry, sub_add_sub_cancel] at j
    exact j.trans_strict hs.strict
  obtain ⟨i, h₁⟩ := ev_exists.mp ((ev_not.mpr hc).mono fun g =>
    (h.axle.fleet_core.clear_cover y).resolve_left g)
  obtain ⟨j, hj⟩ := exists_near_of_compactSpace i
  obtain ⟨k, hk⟩ := ev_exists.mp h₁
  have hz : Ev (y - (B).fleet.step k ∈ Outer.patch e j) := by
    filter_upwards [hk, hj.mem ((isOpen_discrete {j}).mem_nhds rfl)] with _ hk hi
    rwa [← show i = j from hi]
  have eq : Ev (u e p y - (B).key.base y =
      u e p (y - (B).fleet.step k) - (B).key.base (y - (B).fleet.step k)) := by
    filter_upwards [h.u_periodic hp] with _ hu
    rw [h.step_eq, (hu.zsmul _).sub_eq, (h.base_per.zsmul _).sub_eq]
  exact (Bound.of_ev_eq (eq.mono (congrArg norm))).trans_strict ((h.tie p hp).close j _ hz)

omit h hp in
variable (e) in
def West : Prop :=
  EqOn (τ₀).ref.g (Reduced.decode ∘ (B).key.base) {x | sp x ∈ Ha.ki}

lemma approximate (he : West e) (hy : Ev (y ∈ closure (D e B p))) :
    Approx (τ₀).ref (metric e p) y where
  symm := .of_forall (Reduced.decode_sym _)
  close := by
    have hw : Ev ((τ₀).ref.g y = Reduced.decode ((B).key.base y)) :=
      hy.mono fun hy => he (closure_minimal (h.cap v)
        (isClosed_le (continuous_rad.comp continuous_sp) continuous_const) hy)
    refine (Bound.of_ev_eq (hw.mono (congrArg (fun a => ‖metric e p y - a‖)))).trans_strict
      (tiny_closure (f := fun y => ‖metric e p y - Reduced.decode ((B).key.base y)‖) hy ?_ ?_)
    · exact (h.metric_cont hp).mono fun c =>
        (c.continuousAt.sub (Reduced.decode_cd (h.base_low (k := 0)
          (by omega) y)).continuousAt).norm
    · intro w hw
      have j := h.base_jet (h.enter_D hp hw) (h.back_near hp w) (k := 0) (.inr (by omega))
      exact (decode_diff (Budget.bound_base.mp j.val) (h.base_close hp hw)).trans_strict
        (h.base_close hp hw)

local notation "inp" => Capsule.Packet.i (Board.full B (pa p))

lemma aux_jet (y : Hy Sp) : AllJetAt .base 1 (inp).met y := by
  obtain ⟨a, ha⟩ := port (Budget.bound_base.mp (h.stem_jet hp y).val)
  exact fun k =>
    (JetAt.of_near (smooth_decode k a) ha).comp_centered (x := y)
      ((h.stem_jet hp y k).sub (JetAt.const (h.stem_jet hp y).val)) (.const k)

local notation "Zy(" w ")" => Board.unX B (Z e p w)

omit hp in
lemma coord_eq_z [UIdx] (w) : (v).coord w = sp (Zy(w)) := by rw [h.view, sp_unX]; rfl

lemma coord_slot (hc : ‖(v).coord y‖ ≺ 1) :
    Ev ((v).coord =ᶠ[𝓝 y] (View.slot (v).r (frame e p)).coord) := by
  obtain ⟨δ, g⟩ := h.window
  filter_upwards [h.frame_eq hp, h.fit hp, h.coord_cd hp,
    (near_zero_iff.mpr hc).mem (gt_mem_nhds g.pos)] with _ he fit c hy
  rw [he]
  filter_upwards [c.continuous.continuousAt.norm.eventually (gt_mem_nhds hy)] with w hw
  have hw' : sp (Zy(w)) ∈ (B).M.box (B).tag := by rw [← h.coord_eq_z]; exact (g.sees _ hw).1
  have eh := h.axle.Y_box fit hw'
  erw [h.axle.X_unX, fit.right] at eh
  rw [h.coord_eq_z]
  conv => rhs; arg 2; rw [eh]
  simp only [View.slot, Frame.chart, tx_zero, sp_tx]
  exact ((fit.ok _).inv_X _).symm

lemma razor (hy : Ev (y ∈ closure (D e B p))) (hc : ‖(v).coord y‖ ≺ 1) :
    ‖metric e p y - (inp).met y‖ ≲ (v).ρ y ^ 2 := by
  have cc := (h.coord_cd hp).mono fun c => c.continuous
  have cr := h.axle.sector_valid.continuous_ρ
  have eq [UIdx] : (v).ρ = (B).S.ρ ∘ (v).coord := by rw [h.view]; rfl
  refine bound_closure (f := fun w => ‖metric e p w - (inp).met w‖) (q := fun w => ‖(v).coord w‖)
    (g := fun w => (v).ρ w ^ 2) hy ?_ ?_ (cc.mono fun c => c.continuousAt.norm) hc ?_
  · exact ((h.metric_cont hp).and (h.aux_jet hp y 0).cd).mono fun ⟨c, b⟩ =>
      (c.continuousAt.sub b.continuousAt).norm
  · exact cc.mono fun c => by rw [eq]; exact (cr.comp c).continuousAt.pow _
  intro w hw hc
  have hb : ‖(B).tag.coord (Z e p w)‖ ≺ 1 :=
    (Bound.of_ev_eq (h.coord_eq hp |>.mono fun he => congrArg norm (congrFun he w).symm)).trans_strict hc
  have hs : Ev (Zy(w) ∈ (B).S.domain) := h.axle.tiny_sector (h.enter_D hp hw) hb
  have hu : ‖u e p w - (inp).u.uncurry w‖ ≲ (v).ρ w ^ 2 := by
    refine ((Bound.of_ev_eq ?_).trans (h.sector_u hp hs)).trans (Bound.of_ev_eq ?_)
    · filter_upwards [hs, (h.registration hp).sector, (h.registration hp).right]
        with _ hs he hr
      rw [← he hs, Function.comp_apply, h.axle.X_unX, hr]
      change ‖_ - ((B).full _).stem _‖ = _
      rw [full, packet_stem]; rfl
    · exact .of_forall (by intro; rw [eq, Function.comp_apply, h.coord_eq_z])
  have near : Near (𝓝 0) ((v).coord w) := near_nhds_iff.mpr (by simpa)
  have small : (v).ρ w ≺ 1 := near_zero_iff.mp (by
    simp only [eq, Function.comp_apply]
    simpa [Sector.ρ] using near.map cr.continuousAt)
  exact (decode_diff (Budget.bound_base.mp (h.stem_jet hp w).val) (by ugrow [hu, small])).trans hu

lemma honed (he : West e) (hy : Ev (y ∈ closure (D e B p))) :
    Honed (τ₀).ref v (metric e p) y where
  toApprox := h.approximate hp he hy
  aligned hc := by
    refine ⟨frame e p, (inp).met, h.close_slots hp, h.coord_slot hp hc, ?_, h.razor hp hy hc,
      fun w _ => ⟨h.aux_jet hp w _, .of_forall (Reduced.decode_sym _)⟩⟩
    filter_upwards [h.frame_eq hp, h.rates_eq hp, h.aux_field hp] with _ hf hr field
    rw [hf, hr]
    exact (field _ trivial).deriv

/-! ## Consolidation -/

omit h hp in
variable (e) in
def Indicial : Prop :=
  ∀ p : Hy P, Ev (p ∈ U) → ∀ z : Hy Sp, Ev (z ∈ (B).S.band) → ‖sp z‖ ≺ 1 →
    let d : Hy ℝ := (B).S.ρ (sp z)
    ∀ i j, AllJetAt .base ((B).S.r.scale4 d i * (B).S.r.scale4 d j / d)
      (fun w => aligned e B p ((B).S.zoom z w) i j) 0

lemma stripe (hi : Indicial e) (z : Hy Sp) (hz : Ev (z ∈ (B).S.band)) (hs : ‖sp z‖ ≺ 1) :
    Stripe e B Φ p z ((B).S.ρ (sp z)) where
  principal := hi p hp z hz hs
  slow := h.stripe_slow hp hz
  amp := h.stripe_amp hp hz
  phase := h.stripe_phase hp hz
  phase_base := slim_small (h.stripe_shift hp hz)
  angle := h.stripe_angle hp hz
  eik := h.stripe_eik hp hz
  long hr := h.stripe_long hp hz hr hs

lemma pose (he : West e) (hi : Indicial e) : Pose e B (τ₀).ref Φ p where
  reg := h.registration hp
  tends_param := h.param_tends hp
  shift := h.toKnot.shift hp
  general _ := h.general hp
  nil := h.nil_output hp
  stripe := h.stripe hp hi
  sector := h.sector hp
  lower := h.lower hp
  under_periodic := h.under_periodic hp
  wide := h.wide hp
  honed _ := h.honed hp he
  regular _ := h.regular hp

omit hp in
lemma metadata (he : West e) (hi : Indicial e) : Metadata e B (τ₀).ref Φ where
  pose _ hp := h.pose (Loom.mem.mp hp) he hi
  origin := h.origin
  align := h.align
  shadow := h.shadow

end Canvas

lemma metadata [Requested] [Optics.Threats] [Layout.World] [Layout.Basic]
    [Mount.API] [Spot] [Plan.API] [Album.Media] [SilverAPI] [Process.API] [Finale.API]
    [Aperture.API] [Outer.Link]
    [StateAPI] [Cal.SiteCore] [Cal.SiteData] [Stage] [Gear.Climate]
    [Wedge.StageAPI] [Wedge.RegularityAPI] [RenderBaseAPI] [StoryAPI] [LatchAPI] [PaletteAPI]
    [Layout.Wedges]
    (he : Requested.valid e) (hi : Knot e → Canvas.Indicial e) : Metadata e B (τ₀).ref Φ :=
  ((knot he).canvas he).metadata
    ((knot he).plan.vocal (RenderBaseAPI.rendered he)).west (hi (knot he))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Wrap
