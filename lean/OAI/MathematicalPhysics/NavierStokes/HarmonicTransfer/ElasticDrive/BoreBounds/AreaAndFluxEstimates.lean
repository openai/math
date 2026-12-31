module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.InnerPressureAndFaces
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.VerticalOperators
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Derivative
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.VertMacro
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CylindricalReduction
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MacroBasic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tactic


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.ElasticDrive.BoreBounds

open Analysis.AsymptoticField Set Packet
open scoped FastPack
open ContinuousLinearMap renaming map_add → ladd, map_sub → lsub

variable [Scale]

abbrev u0 : Cost := .const (Real.exp (-5))
abbrev u1 (z : 𝓡) : Cost := .const (Real.exp (-5) * zGain z)

lemma u01 (z) : zGain z • u0 ≤ u1 z := by
  change Cost.const (_ * _) ≤ Cost.const _
  rw [mul_comm]

lemma u12 (z) : zGain z • u1 z ≤ u2 z := by
  change Cost.const (_ * _) ≤ Cost.const _
  rw [mul_comm, mul_assoc, sq]

lemma norm_U_le (z) : ‖U‖ ≤ zGain z :=
  le_trans (by tfast) (zGain_lower z)

/-- Global size of flux-level terms (one derivative of mass). -/
abbrev fCost := zCost.had njCost

section
variable {X Y : Type} {X₀ Y₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X]
  [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [Frame Y]
  {a : Tile X} {b : Tile Y} {f g : Packet a}

/-- Budgets for area-level terms. Upstream we track the first two
time derivatives with one and two rate gains. -/
structure Mass (w : Width) (f : Packet a) : Prop where
  good : Good w f
  bound : WOver f tWeight univ njCost
  up {z} : ZLeft ‖B‖ z → WOver f tWeight (ZPatch z) u0
  up_t {z} : ZLeft ‖B‖ z → WOver (dt f) tWeight (ZPatch z) (u1 z)
  up_tt {z} : ZLeft ‖B‖ z → WOver (dt (dt f)) tWeight (ZPatch z) (u2 z)

/-- Budgets for flux-level terms: typically derivatives of a mass term.
The axial and time derivatives give the `fCost` version; transport by the
free velocity (multiply by U), and reported angular-mean axial flux, both fit
with the tighter global bound `njCost`. -/
structure Flow (w : Width) (f : Packet a) (c : Cost) : Prop where
  good : Good w f
  bound : WOver f tWeight univ c
  up {z} : ZLeft ‖B‖ z → WOver f tWeight (ZPatch z) (u1 z)
  up_t {z} : ZLeft ‖B‖ z → WOver (dt f) tWeight (ZPatch z) (u2 z)

variable {μ : Bool} {w : Width} {c : Cost} {z : 𝓡}

lemma nj_mass {m : Mom} (hx : m.Box μ w) : Mass w m.n :=
  ⟨hx.good.n, hx.n, fun h => (hx.up _ h).n, fun h => (hx.up _ h).nt, fun h => (hx.up _ h).ntt⟩

lemma nj_flow {m : Mom} (hx : m.Box μ w) : Flow w (mean m.j) njCost :=
  ⟨hx.good.j.mean, hx.j.mean, fun h => (hx.up _ h).j, fun h => (hx.up _ h).jt⟩

namespace Mass

lemma add (hf : Mass w f) (hg : Mass w g) : Mass w (f + g) where
  good := hf.good.add hg.good
  bound := hf.bound.add_same hg.bound
  up h := (hf.up h).add_same (hg.up h)
  up_t h := by rw [ladd]; exact (hf.up_t h).add_same (hg.up_t h)
  up_tt h := by rw [ladd, ladd]; exact (hf.up_tt h).add_same (hg.up_tt h)

lemma vert [Panel a] [Panel b] (hf : Mass w f) {m : Packet a → Packet b} (hm : Vert m) :
    Mass w (m f) where
  good := hm.good hf.good
  bound := hm.wOver hf.bound
  up h := hm.wPatch (hf.up h)
  up_t h := by rw [← hm.dt]; exact hm.wPatch (hf.up_t h)
  up_tt h := by rw [← hm.dt, ← hm.dt]; exact hm.wPatch (hf.up_tt h)

lemma neg [Panel a] (hf : Mass w f) : Mass w (-f) :=
  hf.vert Vert.id.neg

lemma sub [Panel a] (hf : Mass w f) (hg : Mass w g) : Mass w (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

end Mass

namespace Flow

lemma add (hf : Flow w f c) (hg : Flow w g c) : Flow w (f + g) c where
  good := hf.good.add hg.good
  bound := hf.bound.add_same hg.bound
  up h := (hf.up h).add_same (hg.up h)
  up_t h := by rw [ladd]; exact (hf.up_t h).add_same (hg.up_t h)

lemma vert [Panel a] [Panel b] (hf : Flow w f c) {m : Packet a → Packet b} (hm : Vert m) :
    Flow w (m f) c where
  good := hm.good hf.good
  bound := hm.wOver hf.bound
  up h := hm.wPatch (hf.up h)
  up_t h := by rw [← hm.dt]; exact hm.wPatch (hf.up_t h)

lemma sub [Panel a] (hf : Flow w f c) (hg : Flow w g c) : Flow w (f - g) c := by
  rw [sub_eq_add_neg]; exact hf.add (hg.vert Vert.id.neg)

end Flow

variable [Panel a]

lemma up_dz (hz : ZLeft ‖B‖ z) (hs : Macro w f) (hf : WOver f tWeight (ZPatch z) c) :
    WOver (dz f) tWeight (ZPatch z) (zGain z • c) :=
  hf.dz_far hs hz.1 (.inr fun h => hz.2.not_gt h.2)

lemma Flow.up_z (hf : Flow w f c) (hz : ZLeft ‖B‖ z) :
    WOver (dz f) tWeight (ZPatch z) (u2 z) :=
  (up_dz hz hf.good.macro (hf.up hz)).mono (u12 _)

omit [Panel a] in
lemma Flow.mean (hf : Flow w f c) : Flow w (mean f) c where
  good := hf.good.mean
  bound := hf.bound.mean
  up h := (hf.up h).mean
  up_t h := by rw [pd_mean]; exact (hf.up_t h).mean

lemma Flow.pane (hf : Flow w f c) : Flow w (pane f) c := by
  rw [eq_sub_of_add_eq' (mean_add_pane f)]
  exact hf.sub hf.mean

lemma up_gz (hz : ZLeft ‖B‖ z) (hs : Macro w f) {r : ℝ}
    (hf : WOver f tWeight (ZPatch z) (.const r)) :
    WOver (gz f) tWeight (ZPatch z) (.const r) := by
  have h := (hf.gz hs.z).core_far hs.gz.core hz.1
  intro x hx hr
  refine (h x hx hr).mono ?_
  have hr0 := (hf x hx hr).nonneg.1
  exact ⟨show 1 * r ≤ r by rw [one_mul], hr0, hr0⟩

lemma Flow.gz (hf : Flow w f njCost) : Flow w (gz f) fCost where
  good := hf.good.gz
  bound := hf.bound.gz hf.good.macro.z
  up h := up_gz h hf.good.macro (hf.up h)
  up_t h := by rw [pd_gz]; exact up_gz h hf.good.macro.dt (hf.up_t h)

namespace Mass

lemma dt (hf : Mass w f) : Flow w (dt f) fCost where
  good := hf.good.dt
  bound := (hf.bound.dt hf.good.macro.t).mono (by cases w <;> cost_le)
  up := hf.up_t
  up_t := hf.up_tt

lemma dz (hf : Mass w f) : Flow w (dz f) fCost where
  good := hf.good.dz
  bound := hf.bound.dz hf.good.macro.z
  up h := (up_dz h hf.good.macro (hf.up h)).mono (u01 _)
  up_t h := by rw [pd_comm]; exact hf.dt.up_z h

omit [Panel a] in
lemma drift (hf : Mass w f) : Flow w (U • f) njCost where
  good := hf.good.smul U
  bound := (hf.bound.smul U).mono (by cost_le)
  up h := ((hf.up h).smul_bound (norm_U_le _)).mono (u01 _)
  up_t h := by
    rw [LinearMapClass.map_smul_of_tower]
    exact ((hf.up_t h).smul_bound (norm_U_le _)).mono (u12 _)

end Mass

omit [Panel a] in
lemma vert_drift : Vert (fun f : Packet a => U • f) :=
  Vert.id.smul (by tfast)

lemma Mass.convect (hf : Mass w f) : Flow w (Packet.dt f + U • Packet.dz f) fCost :=
  hf.dt.add (hf.dz.vert vert_drift)

private abbrev tiny := Real.exp (-90)

omit [Panel a] in
private lemma sweep_feed {f : Packet a}
    (hf : WOver f tWeight univ (.const tiny)) {z} {c}
    (hc : u2 z ≤ c) : WOver f tWeight (ZPatch z) c :=
  (hf.restrict (subset_univ _)).mono
    (le_trans (by cost_le (atoms := [zGain z]) [zGain_lower z]) hc)

lemma feed_flow_mass (hg : Good w f) (hf : WOver f tWeight univ (.const tol)) :
    Flow w f fCost ∧ Mass w f := by
  have ht := hf.dt hg.wide.macro.t
  have htt := ht.dt hg.wide.dt.macro.t
  have g := hf.le (show _ ≤ tiny by tfast)
  have t := ht.mono (show _ ≤ .const tiny by cost_le)
  have u (z) : u2 z ≤ u1 z := by cost_le (atoms := [zGain z]) [zGain_pos z, zGain_le z]
  refine ⟨⟨hg, hf.mono (by cost_le), fun _ => sweep_feed g (u _),
      fun _ => sweep_feed t le_rfl⟩,
    ⟨hg, hf.mono (by cost_le), ?_, fun _ => sweep_feed t (u _),
      fun _ => sweep_feed (htt.mono (by cost_le)) le_rfl⟩⟩
  exact fun _ => (hf.restrict (subset_univ _)).mono (by cost_le)

end

/-!
## Edge inputs and area

The moment reports and feeds give the area and flux at the bore,
also area through the cells. The low and K parts of area are
small on the scale of plate waves: both have the K gain.
Flux differentiates area and includes a direct flux sum term
(the angular mean contribution in reduced variables).
-/

structure Raw (μ : Bool) (w : Width) (s : State) : Prop where
  direct : Direct μ w
  inp : s.input.OK w
  rows : s.rows.Box μ w

variable {μ : Bool} {w : Width} {s : State}

namespace Raw
variable (h : Raw μ w s)
include h

lemma n (b) : Mass w (s.rows b).n := nj_mass (h.rows b)
lemma mean_j (b) : Flow w (mean (s.rows b).j) njCost := nj_flow (h.rows b)

lemma N : Mass w s.N :=
  ((h.n .core).vert (vert_intY _)).add ((h.n .spin).vert (vert_intY _))

lemma mean_flux : Flow w (mean s.flux) njCost := by
  rw [State.flux, ladd, ← (vert_intY _).mean, ← (vert_intY _).mean]
  exact ((h.mean_j .core).vert (vert_intY _)).add ((h.mean_j .spin).vert (vert_intY _))

lemma diY : Mass w s.diY :=
  (feed_flow_mass h.inp.feed.good.iY h.inp.feed.bounds.iY).2.sub h.N

lemma iF : Flow w s.iF fCost := by
  rw [State.iF, lsub]
  have hf := (feed_flow_mass h.inp.feed.good.iF h.inp.feed.bounds.iF).1
  exact (hf.add (h.mean_flux.sub h.N.drift.mean).gz).sub h.N.convect.pane

lemma dY (b) : Mass w (s.dY b) := by
  refine (feed_flow_mass (h.inp.feed.good.dY b) (h.inp.feed.bounds.dY b)).2.sub ?_
  cases b
  · exact (((h.n .spin).vert (vert_intY _)).vert vert_liftY).add
      ((h.n .core).vert (vert_uppY _))
  · exact (h.n .spin).vert (vert_uppY _)

end Raw

/-! ### Area bounds for the horizontal solver -/

private lemma up_slack : Real.exp (-5) ≤ Real.exp (-4.999) := by tfast

lemma up_slack2 (z) : u2 z ≤ .const (Real.exp (-4.999) * zGain z ^ 2) :=
  let h := mul_le_mul_of_nonneg_right up_slack (sq_nonneg (zGain z))
  ⟨h, h, h⟩

lemma Mass.area {f : Qpkt} (hf : Mass w f) : Ride.AreaBounds f where
  bound _ := ((hf.bound.restrict (subset_univ _)).mono (by cost_le)).toP
  out _ hz := (((hf.bound.restrict (subset_univ _)).core_sansK hf.good.macro.core hz).mono
    (by cost_le)).toP
  up _ hz := ((hf.up hz).mono ⟨up_slack, up_slack, up_slack⟩).toP
  up_tt _ hz := ((hf.dt.up_t hz).mono (up_slack2 _)).toP
  up_zt _ hz := ((hf.dt.up_z hz).mono (up_slack2 _)).toP
  up_zz _ hz := ((hf.dz.up_z hz).mono (up_slack2 _)).toP

lemma Raw.area (h : Raw μ w s) (b) : Ride.AreaBounds (liftQ (s.dY b)) :=
  ((h.dY b).vert vert_liftQ).area

end HarmonicTransfer.ElasticDrive.BoreBounds

end

end OAI.MathematicalPhysics.NavierStokes
