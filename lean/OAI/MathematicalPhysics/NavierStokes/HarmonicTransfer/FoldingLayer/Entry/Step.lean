module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Entry.Band
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MovingLoop.Playback
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.DynamicsStatement

import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Entry.Stock
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Entry.CanalConstruction
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Entry.PacketCutoff
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Entry.Dye.Brush
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Coarse

/-!
# Entering folding: input samples

Paper II A4.11. Transfer a family of physical layers, presented on
the through-chart (`Band`), to registered samples on a torus for
folding (`Sample`). The meridians of this band and the incoming
torus placement are matched via an atlas (see also `MovingLoop.Threaded`).
One common reference frame handles all trials; the trials still use
their own registration.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.ConormalBounds
open OAI.Analysis.AsymptoticField.NearlyInternalMeasure
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Stress
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

open Set Filter
open scoped Topology

namespace HarmonicTransfer.FoldingLayer.Entry
open Analysis.AsymptoticField Meridian

@[expose] public section
variable [Scale] [Params] [MovingLoop] [MovingLoop.Wind]

/-- Transfer to samples in a fixed reference frame. -/
structure Decants (r : Route) (b : Band)
    (w : Lab → 𝓡) (σ : ℝ) (run : Swatch → Sample) : Prop where
  frame : Frame w (r.rate (ps 1) 0)
  min : minError ≤ σ
  small : σ < 1
  profile {s} (hs : b.OK s) :
    (run s).Profile r 0 w (r.rate (ps 1) 0) 70 1 σ
  full {s} (hs : b.OK s) : (run s).Full
  mass_le {s} (hs : b.OK s) : mass (run s).alpha ≤ quiet
  rep {s} (hs : b.OK s) {f} (h : b.Represents s f) :
    (run s).Represents r 0 f
  plot {s} (hs : ∀ z, ‖z‖ < 1 → b.OK (s z)) (hp : b.Plot s) :
    Sample.Plot fun z => run (s z)

end

/-!
## Gauge to vertical primitive

Consider $m_y-wm_x$, the transverse flux. Its vertical derivative
matches div $m$ except for the tangent broken-divergence term
$T m_x+(\partial_v w)m_x$, still cheap in the frame.
Apply the vertical primitive to that remainder (plus the error) to
obtain a single primitive. The torus mass estimate also goes through,
by sparseness of $m$.
-/

section
variable [Scale]

theorem av_spun_dirDerivWithin {g : Plane → 𝓡} (hr : Regular g) (hp : Repeats g) (v) :
    av (spun (dirDerivWithin univ v g)) = 0 := by
  have k : insert0 v 1 = 0 := by simp [insert0_apply, asymptoticUnitVec]
  have h := av_cv_zero (regular_spun hr) hp.per k
  unfold cv at h
  simp only [deriv_spun hr, out_insert] at h
  exact h

theorem Exact.spun_av {f} (he : Exact f) :
    NearlyInternal (spun f) ∧ av (spun f) = 0 := by
  obtain ⟨g, hr, hg, rfl⟩ := he
  let a x := (g x).1
  let b x := (g x).2
  have ea := av_spun_dirDerivWithin hr.fst (fun _ _ h => congrArg _ (hg.repeats _ _ h)) dx
  have eb := av_spun_dirDerivWithin hr.snd (fun _ _ h => congrArg _ (hg.repeats _ _ h)) dy
  have n := (regular_spun (hr.fst.cd uniqueDiffOn_univ dx)).ni
  have m := (regular_spun (hr.snd.cd uniqueDiffOn_univ dy)).ni
  have e : spun (div2 g) = fun x => spun (dirDerivWithin univ dx a) x +
    spun (dirDerivWithin univ dy b) x := by
    funext x; simp only [spun, div_dirDerivWithin]
    have d v := (hr.atPoint (x := out x)).cdat v
    unfold a b
    rw [(d dx).fst.eqn, (d dy).snd.eqn]
  rw [e]
  exact ⟨n.add m, funext fun _ => by rw [av_add, ea, eb, Pi.zero_apply, add_zero]⟩

/-- $L^2$ estimate via a nonnegative majorant: the squared component is controlled
by the sparsity certificate plus a small allowance `r`. The certificate integrates
to zero by exactness. -/
theorem Sparse.quiet_mass {m} (hs : Sparse m) {g : Plane → 𝓡}
    (hg : NearlyInternal (spun g)) (hb : ∀ x, ‖g x‖ ≤ 1) (hm : ∀ x, ‖g x‖ ≤ ‖m x‖) :
    mass (spun g) ≤ quiet := by
  obtain ⟨f, he, h⟩ := hs
  obtain ⟨n, z⟩ := he.spun_av
  let r := ns (-1.8)
  have rp : 0 < r := cpowN_pos _
  have sz : ‖r‖ = scalePowerNorm (-1.8) := norm_cpowN _
  have p (x) : 0 ≤ f x + r ∧ ‖r‖ ≤ ‖f x + r‖ ∧ ‖f x‖ ≤ ‖f x + r‖ := by
    rcases lt_or_ge (f x) 0 with l | l
    · have b := (h x).1 l
      refine ⟨(col_pos rp.le ?_).le, ?_, ?_⟩
      · rw [add_sub_cancel_right]; trop [sz, b]
      · trop [sz, b]
      · trop [sz, b]
    · exact ⟨add_nonneg l rp.le, norm_mono rp.le (le_add_of_nonneg_left l),
        norm_mono l (le_add_of_nonneg_right rp.le)⟩
  have test x : ‖g x ^ 2‖ ≤ 1 * ‖f x + r‖ := by
    rcases lt_or_ge (scalePowerNorm (-0.95)) ‖m x‖ with l | l
    · trop [(h x).2 l, (p x).2.2, hb x]
    · trop [(p x).2.1, l, hm x, sz]
  apply le_of_sq_le_sq _ (by trop [])
  rw [mass_sq]
  refine (torus.norm_intR_le (hg.pow _) (n.add (NearlyInternalOn.const r)) (fun _ _ => (p _).1)
    zero_le_one (fun _ _ => test _)).trans ?_
  rw [torus.intR_add, torus_const, torus_eq, z]
  rw [show (0 : 𝓡 → 𝓡) = fun _ => 0 by rfl, CMeasure.intR_const, mul_zero, zero_add]
  trop [sz]

variable [Setting] [Params] {w : Plane → 𝓡}

/-- Stock fields also quiet in mass. -/
structure Soft (w : Plane → 𝓡) (f : Plane → 𝓡) : Prop where
  stock : Stock w f 1
  quiet_mass : mass (spun f) ≤ quiet

namespace Soft
variable {f g : Plane → 𝓡}

theorem ni (hf : Soft w f) : NearlyInternal (spun f) := hf.stock.con.reg.ni

theorem small (hf : Stock w f (scalePowerNorm (-0.95))) : Soft w f :=
  ⟨hf.con.mono (by trop []), (mass_le hf.con.reg.ni hf.con.le).trans (by trop [])⟩

theorem add (hf : Soft w f) (hg : Soft w g) : Soft w (fun x => f x + g x) :=
  ⟨hf.stock.con.add_same hg.stock, (mass_add hf.ni hg.ni).trans
    (max_le hf.quiet_mass hg.quiet_mass)⟩

theorem sub (hf : Soft w f) (hg : Soft w g) : Soft w (fun x => f x - g x) :=
  ⟨hf.stock.con.sub_same hg.stock, (mass_sub hf.ni hg.ni).trans
    (max_le hf.quiet_mass hg.quiet_mass)⟩

theorem mul (hf : Stock w f 1) (hg : Soft w g) : Soft w (fun x => f x * g x) :=
  ⟨(hf.con.mul hg.stock).mono (one_mul _).le,
    (mass_mul hf.con.reg.ni hg.ni hf.con.le).trans ((one_mul _).trans_le hg.quiet_mass)⟩

theorem tangent [Tour] [FarApart] (hf : Soft w f) (hw : Wash w) :
    Soft w (cv (along w) f) where
  stock := hf.stock.along_cv hw
  quiet_mass := by
    rw [← cv_spun hf.stock.cheap.reg]
    exact (Con.mass_cv hw.frame hf.stock leaf_mem).trans hf.quiet_mass

end Soft

namespace Packet

variable (p : Packet)

def mx (x) := (p.m x).1
def my (x) := (p.m x).2

/-- Candidate. -/
def transverse (w : Plane → 𝓡) (x) :=
  p.my x - w x * p.mx x

/-- Missing from the derivative of the candidate. -/
def remFlux (w : Plane → 𝓡) (x) :=
  cv (along w) p.mx x + dirDerivWithin univ dy w x * p.mx x + p.e x

def sample (w : Plane → 𝓡) : Sample where
  eta := spun (fun x => (p.δ x).2)
  alpha x := spun (p.transverse w) x + prim (spun (p.remFlux w)) x
  a := spun p.a
  g := spun p.g

namespace Good

variable {p : Packet} (hp : p.Good w)
include hp

theorem mx_soft : Soft w p.mx :=
  ⟨hp.stock_m.fst, hp.sparse.quiet_mass hp.stock_m.fst.con.reg.ni hp.stock_m.fst.le
    (fun _ => norm_fst_le _)⟩

theorem my_soft : Soft w p.my :=
  ⟨hp.stock_m.snd, hp.sparse.quiet_mass hp.stock_m.snd.con.reg.ni hp.stock_m.snd.le
    (fun _ => norm_snd_le _)⟩

variable (hw : Wash w)
include hw

theorem tr_soft : Soft w (p.transverse w) :=
  hp.my_soft.sub (Soft.mul hw.stock hp.mx_soft)

theorem tr_signed : Signed (p.transverse w) := by
  intro d x
  rw [transverse, my, mx, hp.signed d, hw.fixed d, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, smul_eq_mul, mul_left_comm (w x), ← mul_sub]
  rfl

theorem split_flux (x) :
    dirDerivWithin univ dy (p.transverse w) x + p.remFlux w x = p.spin x := by
  have d v := (hp.cheap_m.reg.atPoint (x := x)).cdat v
  have c := (hw.cheap.reg.atPoint (x := x)).cdat dy
  unfold transverse remFlux mx my
  rw [((d dy).snd.sub (c.mul (d dy).fst)).eqn, spin, div_dirDerivWithin, cv, ← dirDerivWithin_univ,
    dirDerivWithin_split _ (along w x), (d dx).fst.eqn, (d dy).fst.eqn]
  simp only [along, smul_eq_mul]
  ring

theorem rem_eq :
    p.remFlux w = fun x => p.spin x - dirDerivWithin univ dy (p.transverse w) x :=
  funext fun x => by rw [← hp.split_flux hw, add_sub_cancel_left]

theorem rem_fixed : Fixed (p.remFlux w) := by
  rw [hp.rem_eq hw]
  have h := (hp.tr_signed hw).cd (hp.tr_soft hw).stock.cheap.reg dy
  intro d x
  dsimp only
  rw [hp.fixed_spin d, h d]

theorem rem_av : av (spun (p.remFlux w)) = 0 := by
  obtain ⟨-, b⟩ := (show Exact (div2 p.m) from ⟨_, hp.cheap_m.reg, hp.signed, rfl⟩).spun_av
  obtain ⟨-, f⟩ := hp.exact.spun_av
  have r := (hp.tr_soft hw).stock.cheap.reg
  have t := av_spun_dirDerivWithin r (hp.tr_signed hw).repeats dy
  rw [hp.rem_eq hw]
  funext θ
  change av (fun x => spun (div2 p.m) x + spun p.e x -
    spun (dirDerivWithin univ dy (p.transverse w)) x) θ = _
  rw [av_sub, av_add, b, f, t, Pi.zero_apply, add_zero, sub_zero]

variable [Tour] [FarApart]

theorem rem_soft : Soft w (p.remFlux w) :=
  ((hp.mx_soft.tangent hw).add (Soft.mul hw.vert_stock hp.mx_soft)).add
    (Soft.small hp.stock_e)

theorem alpha_con : Con (spun w) fee (p.sample w).alpha 1 :=
  (hp.tr_soft hw).stock.con.add_same (Con.prim hw.frame (hp.rem_soft hw).stock)

theorem alpha_quiet : mass (p.sample w).alpha ≤ quiet := by
  have a := hp.tr_soft hw
  have b := hp.rem_soft hw
  exact (mass_add a.ni (Con.prim hw.frame b.stock).reg.ni).trans (max_le a.quiet_mass
    ((Con.mass_prim hw.frame b.stock).trans b.quiet_mass))

theorem rem_spec : IsPrim (spun (p.remFlux w)) (prim (spun (p.remFlux w))) :=
  Coarse.spec ((hp.rem_soft hw).stock.con.coarse hw.frame)

theorem alpha_v (x) : vv (p.sample w).alpha x = p.spin (out x) := by
  have a := (hp.tr_soft hw).stock
  have b := hp.rem_spec hw
  refine (vv_add a.con.reg b.reg x).trans ?_
  rw [vv_spun a.cheap.reg, b.vv_eq, hp.rem_av hw, Pi.zero_apply, sub_zero]
  exact hp.split_flux hw _

theorem alpha_axis : Axisym (p.sample w).alpha := by
  have b := hp.rem_soft hw
  have k := (hp.rem_spec hw).axisym b.ni b.stock.con.per axis_spun
  exact fun x θ => congrArg₂ (· + ·) (axis_spun x θ) (k x θ)

theorem alpha_odd (x) : (p.sample w).alpha (blink x) = -(p.sample w).alpha x := by
  have b := hp.rem_soft hw
  have s := hp.rem_spec hw
  have k := s.ofBlink b.ni b.stock.con.per
  simp only [(hp.rem_fixed hw).even] at k
  dsimp only [sample]
  rw [(hp.tr_signed hw).odd, neg_add]
  exact congrArg _ (neg_eq_iff_eq_neg.mp (congrFun (k.unique s) x))

end Good

theorem sample_plot [Tour] [FarApart]
    (hw : Wash w) {q : 𝓡 → Packet}
    (hq : ∀ z, ‖z‖ < 1 → (q z).Good w) (hd : Plot q) :
    Sample.Plot (fun z => (q z).sample w) where
  eta _ := (hd.δ _).snd
  a _ := hd.a _
  g _ := hd.g _
  alpha x := by
    have m y : Disc fun z => (q z).mx y := (hd.m _).fst
    have t y : Disc fun z => (q z).transverse w y :=
      (hd.m _).snd.sub ((Disc.const (w y)).mul (m y))
    have f y : Disc fun z => (q z).remFlux w y := by
      have c := Disc.cd (x := y) (Eventually.of_forall m)
        (fun z hz => (hq z hz).cheap_m.reg.fst.atPoint) (along w y)
      simp only [dirDerivWithin_univ] at c
      exact (c.add ((Disc.const _).mul (m y))).add (hd.e _)
    exact (t _).add (prim_disc (fun z hz =>
      ((hq z hz).rem_soft hw).stock.con.coarse hw.frame) (fun _ => f _) x)

/-! ## Sample properties -/

variable {p : Packet}

theorem Good.eta_deriv (hp : p.Good w) :
    vv (p.sample w).eta = spun (fun y => (dirDerivWithin univ dy p.δ y).2) := by
  have r := hp.small.cheap.reg
  refine (vv_spun r.snd).trans ?_
  exact funext fun _ => (r.atPoint.cdat dy).snd.eqn

theorem sample_full (hp : p.Good w) : (p.sample w).Full :=
  fun _ => hp.full _

theorem sample_profile [Tour] [FarApart]
    (hw : Wash w) (hp : p.Good w) :
    (p.sample w).Profile route 0 (spun w) fee 70 1 σ where
  eta := by rw [mul_one]; exact hp.small.stock.snd
  eta_v := by rw [hp.eta_deriv]; exact (hp.small.stock_dirDerivWithin hw norm_dy.le).snd
  alpha := hp.alpha_con hw
  a := hp.stock_a
  g := hp.stock_g
  ax_eta := axis_spun (f := fun x => (p.δ x).2)
  ax_alpha := hp.alpha_axis hw
  ax_a := axis_spun (f := p.a)
  ax_g := axis_spun (f := p.g)
  odd_eta x := congrArg Prod.snd (hp.small.signed.odd x)
  odd_alpha := hp.alpha_odd hw
  even_a := hp.fixed_a.even
  even_g := hp.fixed_g.even
  supp_eta {x} hx := congrArg Prod.snd (hp.small.clear (x := out x) (hx.trans (by norm_num)))
  supp_alpha {x} hx :=
    (hp.alpha_v hw x).trans (hp.clear (x := out x) (hx.trans (by norm_num))).1
  supp_a {x} hx := (hp.clear (x := out x) (hx.trans (by norm_num))).2.1
  supp_g {x} hx := (hp.clear (x := out x) (hx.trans (by norm_num))).2.2

theorem Upright.det (hu : p.Upright) (hp : p.Good w) (y) :
    Meridian.jac (layer p.δ) y = 1 + (dirDerivWithin univ dy p.δ y).2 := by
  have e v : (dirDerivWithin univ v p.δ y).1 = 0 := by
    rw [← (hp.small.cheap.reg.atPoint.cdat v).fst.eqn, funext hu]
    exact (HasRegularDerivAlongAt.const _).eqn
  rw [jac_dirDerivWithin, hp.small.dirDerivWithin_layer, hp.small.dirDerivWithin_layer]
  simp [wedge, e]

omit [Params] in
theorem Upright.site (hu : p.Upright) (w) (x) :
    (p.sample w).Site route 0 x = seat p.δ (out x) (2 * cpi * x 1) := by
  have t : (slide (p.sample w).eta x) 1 = x 1 := by simp [slide, asymptoticUnitVec]
  have z : out (slide (p.sample w).eta x) = layer p.δ (out x) := by
    rw [slide, map_add, map_smul, out_ce2]
    ext <;> simp [sample, spun, layer, hu (out x)]
  rw [Sample.Site, Route.place, t, foot_eq, z]
  rfl

variable [Tour] [FarApart]

theorem sample_rep (hw : Wash w) (hp : p.Good w) (hu : p.Upright)
    {f : Raw} (hf : p.Represents f) :
    (p.sample w).Represents route 0 f := by
  have v x : (p.sample w).vort route 0 x = p.vort (out x) := by
    rw [Sample.vort, hp.alpha_v hw, hp.eta_deriv, vort, hu.det hp]; rfl
  constructor
  · intro z hz
    obtain ⟨y, hy, t, e⟩ := hf.cover z hz
    let x : Lab := ![y.1, t / (2 * cpi), y.2]
    have r : 2 * cpi * x 1 = t := mul_div_cancel₀ t (mul_ne_zero two_ne_zero cpi_ne_zero)
    refine ⟨x, hy, ?_⟩
    rw [hu.site w x, r]
    exact e
  · intro x hx; rw [v, hu.site]; exact congrArg Prod.fst (hf.photo (out x) hx _)
  · intro x hx; rw [hu.site]; exact congrArg (·.2.1) (hf.photo (out x) hx _)
  · intro x hx; rw [hu.site]; exact congrArg (·.2.2) (hf.photo (out x) hx _)

end Packet
end

/-! ## Putting together the entry step -/

section
variable [Scale] [Setting] [Params] [MovingLoop] [Canal] [Stripe]

def run (s : Swatch) := (s.cut.press slope).sample slope

variable [MovingLoop.Wind] [MovingLoop.Room] [FarApart] [Tour] [Rich] [Dug] [Striped]

open Packet in
theorem decants (hm : minError ≤ σ) : Decants route film (spun slope) σ run := by
  have g {s} (hs : film.OK s) := press_good wash hs.cut_good
  exact {
    frame := wash.frame
    min := hm
    small := Tour.σ_lt
    profile hs := sample_profile wash (g hs)
    full hs := sample_full (g hs)
    mass_le hs := (g hs).alpha_quiet wash
    rep hs _ hf := sample_rep wash (g hs) (press_upright wash hs.cut_good)
      (press_rep wash hs.cut_good (hs.cut_rep hf))
    plot hs hd := sample_plot wash (fun z hz => g (hs z hz)) (press_plot wash
      (fun z hz => (hs z hz).cut_good) (cut_plot hs hd))
  }

end

variable [Scale] [Params] [MovingLoop] [MovingLoop.Wind]

open MovingLoop.Base
variable [MovingLoop.Base]

/-- Entry in the fold chart: manufacture a single frame and vertical registrations
for a band. -/
public theorem decant [FarApart] [MovingLoop.Room] [MovingLoop.Threaded]
    {r : Route} (hr : r.Good)
    (hs : r.Starts clogN⁻¹ (atlas.place ∘ atlas.pillow.proj))
    {b : Band} (hb : b.Good) :
    ∃ w σ run, Decants r b w σ run := by
  let : Setting := ⟨b, r, max (scalePowerNorm (-0.001)) (max minError b.budget)⟩
  have : Tour :=
    ⟨hr, le_max_left .., max_lt (by trop []) (max_lt (by trop []) hb.budget.2)⟩
  have : Rich := ⟨hb, le_max_of_le_right (le_max_right ..)⟩
  have : Dig.Attached := ⟨hs⟩
  obtain ⟨_, _⟩ := Dig.exists_canal
  obtain ⟨_, _⟩ := Dye.exists_stripe
  exact ⟨_, _, _, decants (le_max_of_le_right (le_max_left ..))⟩

end HarmonicTransfer.FoldingLayer.Entry

end

end OAI.MathematicalPhysics.NavierStokes
