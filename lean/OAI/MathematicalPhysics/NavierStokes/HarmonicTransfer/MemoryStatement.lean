module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Memory.StreamPhaseMemoryChart
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.VerticalPacketOperators
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Segment
public import OAI.Analysis.AsymptoticField.Step
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MajorantIntegralBudgets
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MemoryGeometry


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer
open Analysis.AsymptoticField Set Memory Packet
open scoped FastPack

section
/-!
## Retarded operators

Switch on the forcing over a short startup interval (for agreement with
old solutions on a seam). Throughout use coefficient convention
as in `Chart`, i.e. carriers built into the coefficient. Free derivative
uses exactly the prototype speed.
-/

variable [Scale]

namespace Memory

/-- Chart time conditions, including admissibility of the ramp speed. -/
structure Chart.TimeOK (c : Chart) (w : Span) : Prop where
  good : ∀ t ∈ w.tile.dom, c.Good t
  bound : ∀ t ∈ w.tile.dom, c.S t ≤ ‖w.hi - w.lo‖

theorem Chart.TimeOK.earlier {c : Chart} {w : Span}
    (h : c.TimeOK w) {t s} (ht : t ∈ w.tile.dom)
    (hs : s ∈ uIcc w.lo t) : c.S t ≤ c.S s := by
  rcases mem_uIcc.mp hs with hs | hs
  · exact (h.good t ht).earlier hs.2
  refine (c.S_stable ?_).le
  rw [norm_sub_rev]
  exact (norm_mono (sub_nonneg.mpr hs.1) (sub_le_sub hs.2 le_rfl)).trans_lt
    ((norm_sub_rev w.lo t ▸ w.left ht (hs.1.trans hs.2)).trans_lt
      (Time.radius_lt.trans_le (c.emissionTimescale_le_S s)))

/-- Free path. -/
def ray (v : 𝓡) (x : TZ) (s : 𝓡) : TZ :=
  (s, x.2 + (s - x.1) * v)

namespace Atlas
variable (a : Atlas)

def ray (x : TZYQ) (s : 𝓡) : TZYQ :=
  ((Memory.ray (a.v x.2) x.1.1 s, x.1.2), x.2)

@[simp] theorem A_ray (x : TZYQ) (s : 𝓡) : a.A (a.ray x s) = a.A x := by
  simp only [A, ray, Memory.ray]
  ring

variable {b : Tile TZ} [CellCap b]

/-- Prototype velocity field. -/
def protoFld : TrigonometricField b.qSlab :=
  TrigonometricField.snd (TrigonometricField.of (fun q => a.v q)
    ⟨a.reg.ofReal, ‖P‖, fun q hq =>
      (((a.jet q hq).mono (max_le (by tfast) (a.speed q hq))).mono_set
        (fun _ hd => le_trans hd b.qBand.radius_lt.le)).ofReal⟩)

lemma protoFld_apply {x} (hx : x ∈ b.qSlab.dom) :
    a.protoFld (b := b) x = (a.v x.2 : 𝓒) :=
  (TrigonometricField.snd_apply _ hx).trans (TrigonometricField.of_apply _ _ hx.2)

def proto : b.Qpkt := Pack.single 0 a.protoFld

lemma star_proto : star (a.proto : b.Qpkt) = a.proto := by
  rw [proto, Pack.star_single, neg_zero]
  congr 1
  ext x hx
  rw [TrigonometricField.star_apply, protoFld_apply _ hx, star_ofReal]

/-- Free derivative. -/
def free : b.Qpkt →L[𝓒] b.Qpkt :=
  sealImpl (dt + (ContinuousLinearMap.mul 𝓒 _ a.proto).comp dz)

lemma free_eq (f : b.Qpkt) : a.free f = dt f + a.proto * dz f := by
  rw [free, sealImpl_eq]; rfl

end Atlas
end Memory

section
variable {X : Type}
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X]

namespace Frame

/-- Travel time `d` at given speed. -/
def drift (d v : 𝓡) (x : X) : X := x + d • et + (d * v) • ez
/-- Travel from `x` to given time along free line, using speed computed at `x`. -/
def path (v : X → 𝓡) (x : X) (s : 𝓡) : X := drift (s - t x) (v x) x

end Frame
end

namespace Span

variable (w : Span)

/-- Enough speed-cap room for the longest backward translation. -/
def Small [CellCap w.slab] : Prop :=
  CellCap.radius w.slab * ‖P‖ * ‖w.hi - w.lo‖ ≤ ‖K‖⁻¹

theorem width_pos : 0 < (w.hi - w.lo)/100 :=
  div_pos ((cpowN_pos _).trans_le w.length) (by norm_num)

/-- Ramp 0 through 1/100, 1 from 1/50. -/
def fade (t : 𝓡) : 𝓡 :=
  cstep ((t - w.lo) / ((w.hi - w.lo)/100) - 1)

lemma fade_zero {t} (h : t ≤ w.lo + (w.hi - w.lo)/100) : w.fade t = 0 :=
  cstep_zero_of_nonpos (sub_nonpos.mpr
    ((div_le_one w.width_pos).mpr (by rwa [sub_le_iff_le_add'])))

lemma fade_one {t} (h : w.lo + (w.hi - w.lo)/50 ≤ t) : w.fade t = 1 := by
  apply cstep_one_of_one_le
  rwa [le_sub_iff_add_le, le_div_iff₀ w.width_pos, le_sub_iff_add_le',
    show (1+1) * ((w.hi - w.lo)/100) = (w.hi - w.lo)/50 by ring]

lemma regular_fade : Regular w.fade := by
  unfold Regular fade
  simp only [div_eq_mul_inv]
  fun_prop

lemma jet_fade (t) : JetBound {d | ‖d‖ ≤ ‖w.hi - w.lo‖} w.fade t 1 := by
  let r := (w.hi - w.lo)/100
  have hr : ‖r‖ = ‖w.hi - w.lo‖ := by simp only [r, norm_div, norm_ofNat_col, div_one]
  have hd : CJetOffset {d | ‖d‖ ≤ ‖w.hi - w.lo‖} id t ‖w.hi - w.lo‖ :=
    (PositiveOrderJetBound.id (by simp) subset_rfl).toOffset (by positivity)
  exact (cjet_cstep _).comp_offset ((((hd.sub_const _).div_const r).sub_const _).mono
    (hr ▸ div_self_le_one _))

def rampFld : TrigonometricField w.slab :=
  TrigonometricField.fst (TrigonometricField.of (fun t => w.fade t)
    ⟨(w.regular_fade.mono (subset_univ _)).ofReal, 1, fun t _ =>
      ((w.jet_fade t).mono_set (fun _ hd => le_trans hd (Time.cap_le.trans
        (Time.radius_lt.le.trans w.emissionTimescale_le)))).ofReal⟩)

lemma rampFld_apply {x} (hx : x ∈ w.slab.dom) : w.rampFld x = (w.fade x.1 : 𝓒) :=
  (TrigonometricField.fst_apply _ hx).trans (TrigonometricField.of_apply _ _ hx.1)

def ramp : Packet w.slab := Pack.single 0 w.rampFld

section
open HarmonicTransfer.Frame
variable {X : Type} {X₀ : ℕ → Type}
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X]
variable [Model X X₀] {b : Tile X}

/-- Retarded integral with startup fade, under `w.SpinOK b v`. -/
def spin (w : Span) (v : X → 𝓡) : TrigonometricField b →L[𝓒] TrigonometricField b :=
  Classical.epsilon fun L => ∀ f x, x ∈ b.dom →
    L f x = intervalIntegral w.lo (t x) (fun s => w.fade s • f (path v x s))

end

def rollFld (v : 𝓡) : TrigonometricField w.slab →L[𝓒] TrigonometricField w.slab :=
  w.spin (fun _ => v)

/-- Horizontal retarded primitive: use for ‖v‖ ≤ 1. -/
def roll (v : 𝓡) : Packet w.slab →L[𝓒] Packet w.slab :=
  Pack.map (w.rollFld v)

variable [CellCap w.slab]

def rollQFld (a : Atlas) : TrigonometricField w.slab.qSlab →L[𝓒] TrigonometricField w.slab.qSlab :=
  w.spin (fun x => a.v x.2)

/-- Retarded primitive for a lane: use with `w.Small`. -/
def rollQ (a : Atlas) : w.slab.Qpkt →L[𝓒] w.slab.Qpkt :=
  Pack.map (w.rollQFld a)

end Span
end

/-! ## API -/

namespace Memory

/-- Uniform directions allowed even at hot spots, when
`r * ‖P‖ * c.S t ≤ ‖K‖⁻¹`. -/
def Chart.thin [Scale] (c : Chart) (r : ℝ) : Set TZYQ :=
  (({d | ‖d‖ ≤ ‖K‖⁻¹} ×ˢ {d | ‖d‖ ≤ ‖K‖⁻¹}) ×ˢ {d | ‖d‖ ≤ c.y})
    ×ˢ {d | ‖d‖ ≤ r}

class Differential : Prop where
  free [Scale] {c : Chart} {a : Atlas} {b : Tile TZ} [CellCap b]
      {f : b.Qpkt} {x : TZYQ} {m : ℝ} (h : Pays (c.key a x) f m) :
    Pays (c.key a x) (a.free f)
      (max (c.τ x.1.1.1) (max 1 ‖a.v x.2‖ * c.ζ x.1.1) * m)
  dt_mem [Scale] {c : Chart} {a : Atlas} {b : Tile TZ} [CellCap b]
      {f : b.Qpkt} {x : TZYQ} {m : ℝ} (h : Pays (c.key a x) f m) :
    Pays (c.key a x) (dt f) (‖K‖ * m)
  dz_mem [Scale] {c : Chart} {a : Atlas} {b : Tile TZ} [CellCap b]
      {f : b.Qpkt} {x : TZYQ} {m : ℝ} (h : Pays (c.key a x) f m) :
    Pays (c.key a x) (dz f) (‖K‖ * m)
  dz_cool [Scale] {c : Chart} {a : Atlas} {b : Tile TZ} [CellCap b]
      {f : b.Qpkt} {x : TZYQ} {m : ℝ} (h : Pays (c.key a x) f m)
      (hc : ¬ c.Hot a x) :
    Pays (c.key a x) (dz f) (max (c.ζ x.1.1) (c.B / c.width a x) * m)
  to_mem [Scale] {c : Chart} {b : Tile TZ} [CellCap b] {f : b.Qpkt} {x : TZYQ} {m : ℝ}
      (h : Pays (c.boxQ x) f m) (a : Atlas) :
    Pays (c.key a x) f m
  exterior [Scale] {c : Chart} {a : Atlas} {b : Tile TZ} [CellCap b]
      {f : b.Qpkt} {x : TZYQ} {m : ℝ} (h : Pays (c.key a x) f m)
      (he : x.2 ∈ a.stripe → ¬ c.Hot a x ∧ ‖a.μ‖ * c.S x.1.1.1 ≤ c.width a x) :
    Pays (c.boxQ x) f m
  cjet_cap [Scale] {c : Chart} {a : Atlas} {x : TZYQ} {i : Label} {f : TZYQ → 𝓒}
      {m r : ℝ}
      (h : (c.key a x).Sees ((c.key a x).dem i f) m) (hx : x.2 ∈ qBand.dom)
      (hr : 0 ≤ r) (hs : r * ‖P‖ * c.S x.1.1.1 ≤ ‖K‖⁻¹) :
    JetBound (c.thin r) f x m

class Retarded : Prop where
  rollQFld_apply [Scale] (w : Span) [CellCap w.slab] (hs : w.Small)
      (a : Atlas) (f : TrigonometricField w.slab.qSlab) {x : TZYQ} (hx : x ∈ w.slab.qSlab.dom) :
    w.rollQFld a f x = intervalIntegral w.lo x.1.1.1 (fun s => w.fade s • f (a.ray x s))
  star_rollQ [Scale] (w : Span) [CellCap w.slab] (hs : w.Small)
      (a : Atlas) (f : w.slab.Qpkt) :
    star (w.rollQ a f) = w.rollQ a (star f)
  free_rollQ [Scale] (w : Span) [CellCap w.slab] (hs : w.Small)
      (a : Atlas) (f : w.slab.Qpkt) :
    a.free (w.rollQ a f) = liftQ (liftY w.ramp) * f
  pays_rollQ [Scale] (w : Span) [CellCap w.slab] (hs : w.Small)
      {a : Atlas} {f : w.slab.Qpkt} {c : Chart} (hc : c.TimeOK w)
      {x : TZYQ} {m : 𝓡 → ℝ} {n : ℝ}
      (hf : ∀ t ∈ uIcc w.lo x.1.1.1, Pays (c.key a (a.ray x t)) f (m t))
      (hb : Budget w.lo x.1.1.1 m n) :
    Pays (c.key a x) (w.rollQ a f) n
  rollFld_apply [Scale] (w : Span) {v : 𝓡} (hv : ‖v‖ ≤ 1)
      (f : TrigonometricField w.slab) {x : TZ} (hx : x ∈ w.slab.dom) :
    w.rollFld v f x = intervalIntegral w.lo x.1 (fun s => w.fade s • f (ray v x s))
  star_roll [Scale] (w : Span) {v : 𝓡} (hv : ‖v‖ ≤ 1) (f : Packet w.slab) :
    star (w.roll v f) = w.roll v (star f)
  free_roll [Scale] (w : Span) {v : 𝓡} (hv : ‖v‖ ≤ 1) (f : Packet w.slab) :
    dt (w.roll v f) + v • dz (w.roll v f) = w.ramp * f
  pays_roll [Scale] (w : Span) {v : 𝓡} (hv : ‖v‖ ≤ 1)
      {f : Packet w.slab} {c : Chart} (hc : c.TimeOK w)
      {x : TZ} {m : 𝓡 → ℝ} {n : ℝ}
      (hf : ∀ t ∈ uIcc w.lo x.1, Pays (c.box (ray v x t)) f (m t))
      (hb : Budget w.lo x.1 m n) :
    Pays (c.box x) (w.roll v f) n

class LanePrimitive : Prop where
  intQ_budget [Scale] {b : Tile TZ} [CellCap b] {c : Chart} {a : Atlas}
      {x : TZY} {m : 𝓡 → ℝ} {f : b.Qpkt} {n : ℝ}
      (hc : c.Good x.1.1)
      (hf : ∀ p ∈ qBand.dom, Pays (c.key a (x, p)) f (m p))
      (hb : Budget qBand.lo qBand.hi m n) :
    Pays (c.boxY x) (intQ f) n
  loQ_budget [Scale] {b : Tile TZ} [CellCap b] {c : Chart} {a : Atlas}
      {x : TZY} {m : 𝓡 → ℝ} {f : b.Qpkt} {n : ℝ}
      (hc : c.Good x.1.1)
      (hf : ∀ p ∈ qBand.dom, Pays (c.key a (x, p)) f (m p))
      {q : 𝓡} (hq : q ∈ qBand.dom)
      (hb : Budget qBand.lo q m n) :
    Pays (c.key a (x, q)) (loQ f) (max n (c.B⁻¹ * m q))
  hiQ_budget [Scale] {b : Tile TZ} [CellCap b] {c : Chart} {a : Atlas}
      {x : TZY} {m : 𝓡 → ℝ} {f : b.Qpkt} {n : ℝ}
      (hc : c.Good x.1.1)
      (hf : ∀ p ∈ qBand.dom, Pays (c.key a (x, p)) f (m p))
      {q : 𝓡} (hq : q ∈ qBand.dom)
      (hb : Budget q qBand.hi m n) :
    Pays (c.key a (x, q)) (hiQ f) (max n (c.B⁻¹ * m q))

class Theory : Prop extends Differential, Retarded, LanePrimitive

end Memory

namespace Key.Sees
export Differential (cjet_cap)
end Key.Sees

namespace Packet.Pays
export Differential (free dt_mem dz_mem dz_cool to_mem exterior)
export LanePrimitive (intQ_budget loQ_budget hiQ_budget)

variable [Scale] [Differential] {c : Chart} {a : Atlas} {b : Tile TZ} [CellCap b]
  {f : b.Qpkt} {x : TZYQ} {m : ℝ}

theorem off_stripe (h : Pays (c.key a x) f m) (ho : x.2 ∉ a.stripe) : Pays (c.boxQ x) f m :=
  h.exterior (fun hs => (ho hs).elim)

/-- Beyond the fast speed travel scale, the memory estimate implies
an ordinary box estimate. -/
theorem afar (h : Pays (c.key a x) f m)
    (hz : ‖P‖ * c.S x.1.1.1 < ‖c.bar x.1.1.2‖) : Pays (c.boxQ x) f m := by
  have hw := (mul_le_mul_of_nonneg_right a.norm_μ_le (c.S_pos _).le).trans_lt hz
  exact h.exterior fun _ =>
    ⟨fun hh => hw.not_ge (hh.bar_z.trans (c.S_le_travel a _)),
     hw.le.trans ((c.afar a h.mem.2 hz).trans (le_max_right ..))⟩

end Packet.Pays

namespace Span
export Retarded (rollQFld_apply star_rollQ free_rollQ pays_rollQ
  rollFld_apply star_roll free_roll pays_roll)
end Span

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
