module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MemoryStatement
import OAI.Analysis.AsymptoticField.Ultrametric

/-!
# Transport on tiles

Integral along a family of free rays, with forcing multiplied by
`Span.fade` (the startup ramp). `SpinOK` lists conditions on tile
and speed field; then `spin` gives a field on the same tile.

We prove a probe estimate with flexible integral budget, including
an auxiliary scalar (later for demodulation in the phase calculus).
We let the integration variable move on probe. In particular,
easily preserve caps and even higher rates when the movement can
be taken to preserve durations: see `SpinOK.jet`.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer

open Analysis.AsymptoticField Set Filter Topology Memory
open scoped FastPack
variable [Scale]
variable {X : Type} {X₀ : ℕ → Type}
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X]

namespace Frame

@[simp] theorem t_drift (d v) (x : X) : t (drift d v x) = t x + d := by
  simp [drift]
@[simp] theorem t_path (v : X → 𝓡) (x : X) (s) : t (path v x s) = s := by
  simp [path]
@[simp] theorem path_here (v : X → 𝓡) (x : X) : path v x (t x) = x := by
  simp [path, drift]

theorem path_path {v : X → 𝓡} {x : X} {s} (h : v (path v x s) = v x) (r) :
    path v (path v x s) r = path v x r := by
  rw [path, h, t_path]
  simp only [path, drift, sub_mul, sub_smul]
  abel

theorem drift_base (d v) (x : TZ) : drift d v x = (x.1 + d, x.2 + d * v) := by
  ext <;> simp [drift, et_base, ez_base]

theorem drift_prod {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] (d v) (x : X × Y) :
    drift d v x = (drift d v x.1, x.2) := by
  ext <;> simp [drift, et_prod, ez_prod]

end Frame

open HarmonicTransfer.Frame

namespace Span
variable [Model X X₀]

structure SpinOK (w : Span) (b : Tile X) (v : X → 𝓡) : Prop where
  time : MapsTo t b.dom w.tile.dom
  cap : ∀ d ∈ b.cap, ‖t d‖ ≤ ‖w.hi - w.lo‖
  path_mem : ∀ {x}, x ∈ b.dom → ∀ {s}, s ∈ w.tile.dom → path v x s ∈ b.dom
  speed : ∀ {x}, x ∈ b.dom → ∀ {s}, s ∈ w.tile.dom → v (path v x s) = v x
  reg : RegularOn v b.dom
  map : ∀ d, ‖d‖ ≤ ‖w.hi - w.lo‖ → ∀ x ∈ b.dom,
    PositiveOrderJetBound b.cap (fun y => drift d (v y) y) x b.cap

variable {w : Span} {b : Tile X} {v : X → 𝓡} {x : X}
  {n : ℝ} {m : 𝓡 → ℝ} {f : TrigonometricField b}

private def shot (w : Span) (v : X → 𝓡) (f : TrigonometricField b) : X → 𝓡 → 𝓒 :=
  fun x s => w.fade s • f (path v x s)

private def pre (w : Span) (v : X → 𝓡) (f : TrigonometricField b) (x : X) : 𝓒 :=
  intervalIntegral w.lo (t x) (w.shot v f x)

namespace SpinOK

variable (h : w.SpinOK b v)
include h

private theorem shot_reg (f : TrigonometricField b) :
    RegularOn (fun p : X × 𝓡 => w.shot v f p.1 p.2) (b.dom ×ˢ w.tile.dom) := by
  let := b.model; let := b.finite
  refine (w.regular_fade.after RegularOn.id.snd).smul
    (f.reg.comp ?_ (fun _ hx => h.path_mem hx.1 hx.2))
  refine ((RegularOn.id.fst).add ((RegularOn.id.snd.sub ?_).smul (.const _))).add
    (((RegularOn.id.snd.sub ?_).mul (h.reg.comp RegularOn.id.fst (fun _ hx => hx.1))).smul (.const _))
  all_goals fun_prop

omit h [Frame X] in
private theorem ni_slice {S : Set X} {I : Set 𝓡} {F : X → 𝓡 → 𝓒}
    (h : RegularOn (fun p : X × 𝓡 => F p.1 p.2) (S ×ˢ I)) (hx : x ∈ S) : NearlyInternalOn (F x) I :=
  h.ni.comp ((NearlyInternalOn.const x).prod .id) fun _ hs => ⟨hx, hs⟩

private theorem shot_ni (f : TrigonometricField b) (hx : x ∈ b.dom) :
    NearlyInternalOn (w.shot v f x) w.tile.dom :=
  ni_slice (h.shot_reg f) hx

theorem segment (hx : x ∈ b.dom) : uIcc w.lo (t x) ⊆ w.tile.dom :=
  w.ordConnected.uIcc_subset w.lo_mem (h.time hx)

private theorem ni (f : TrigonometricField b) (hx : x ∈ b.dom) :
    NearlyInternalOn (w.shot v f x) (uIcc w.lo (t x)) :=
  (h.shot_ni f hx).mono (h.segment hx)

private theorem shift (f : TrigonometricField b) (hx : x ∈ b.dom) {l}
    (hl : l ∈ w.tile.dom) (hle : l ≤ w.lo + (w.hi - w.lo)/100) :
    w.pre v f x = intervalIntegral l (t x) (w.shot v f x) := by
  rw [pre, ← (h.shot_ni f hx).intervalIntegral_adjacent w.ordConnected w.lo_mem hl (h.time hx),
    intervalIntegral_eq_zero_of_uIcc, zero_add]
  intro s hs
  have : w.fade s = 0 := w.fade_zero (hs.2.trans (max_le
    (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr w.le) (by norm_num))) hle))
  simp [shot, this]

section
variable {E : Type} {E₀ : ℕ → Type}
  [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
  [FiniteDimensional 𝓡 E]
  {g : E → X} {u : E} {D : Set E} {k : E → 𝓒} {φ : E → 𝓡 → 𝓡}

theorem probe {F : X → 𝓒}
    (hF : ∀ y ∈ b.dom, F y = intervalIntegral w.lo (t y) (fun s => w.fade s • f (path v y s)))
    (hg : RegularAt g u) (he : g u = x) (hx : x ∈ b.dom) (hk : RegularAt k u)
    (hp : Warp φ u w.tile.dom) (ht : ∀ᶠ y in 𝓝 u, φ y (t x) = t (g y))
    (ha : ∀ s ∈ uIcc w.lo (t x), Jac φ D u s ∧
      CJetOffset D (fun y => φ y s) u ‖w.hi - w.lo‖ ∧
      JetBound D (fun y => k y * f (path v (g y) (φ y s))) u (m s))
    (hm : Budget w.lo (t x) m n) :
    JetBound D (fun y => k y * F (g y)) u n := by
  subst x
  let Q y s := k y * w.shot v f (g y) s
  have hy := hg.diff.continuousAt.eventually (eventually_mem_set.mpr (b.isOpen.mem_nhds hx))
  have hq : Across Q u w.tile.dom := by
    obtain ⟨S, ho, hu, hg⟩ := hg
    obtain ⟨T, ho', hu', hk⟩ := hk
    refine Across.of_mem (inter_mem (inter_mem (ho.mem_nhds hu) (ho'.mem_nhds hu')) hy) ?_
    have hshot := h.shot_reg f
    unfold Q
    generalize w.shot v f = F' at hshot ⊢ -- avoid costly unification
    exact (hk.comp RegularOn.id.fst (fun _ hh => hh.1.1.2)).mul
      (hshot.comp
        ((hg.comp RegularOn.id.fst (fun _ hh => hh.1.1.1)).prod RegularOn.id.snd)
        (fun _ hh => ⟨hh.1.2, hh.2⟩))
  have H := hm.warp w.ordConnected hq hp w.lo_mem (h.time hx)
    (fun s hs => (ha s hs).1) fun s hs => by
      simpa only [Q, shot, mul_smul_comm, one_mul] using
        ((w.jet_fade _).comp_offset (ha s hs).2.1).smul (ha s hs).2.2
  apply H.congr
  have hc := (hp.reg.atParam w.lo_mem).diff.continuousAt
  rw [ContinuousAt, hp.id w.lo w.lo_mem] at hc
  filter_upwards [hy, ht, hc (w.tile.isOpen.mem_nhds w.lo_mem),
    hc (ge_mem_nhds (lt_add_of_pos_right w.lo w.width_pos))] with y hy ht hl hw
  have he : F (g y) = w.pre v f (g y) := hF _ hy
  rw [he, h.shift f hy hl hw, ht]
  exact (intervalIntegral_clm ((h.shot_ni f hy).mono (w.ordConnected.uIcc_subset hl (h.time hy)))
    (ContinuousLinearMap.mul 𝓡 _ (k y))).symm

end

private theorem pre_jet {D : Set X} (hx : x ∈ b.dom) (hD : 0 ∈ D)
    (ht : ∀ d ∈ D, ‖t d‖ ≤ ‖w.hi - w.lo‖)
    (hm : Budget w.lo (t x) m n)
    (hf : ∀ s ∈ uIcc w.lo (t x), JetBound D (fun y => f (drift (s - t x) (v y) y)) x (m s)) :
    JetBound D (w.pre v f) x n := by
  let := b.model; let := b.finite
  let φ (y : X) s := s - t x + t y
  have hp : Warp φ x w.tile.dom := by
    refine ⟨⟨univ, isOpen_univ, trivial, ?_⟩, fun s _ => sub_add_cancel _ _⟩
    show RegularOn (fun p : X × 𝓡 => p.2 - t x + t p.1) _
    fun_prop
  have he : ∀ᶠ y in 𝓝 x, φ y (t x) = t y := by simp [φ]
  have H := h.probe (F := w.pre v f) (f := f) (fun _ _ => rfl) .id rfl hx (.const 1) hp he (D := D)
    (by
      intro s hs
      refine ⟨?_, ?_, ?_⟩
      · have hj : (fun y => deriv (φ y) s) = fun _ => 1 :=
          funext fun y => (((hasDerivAt_id' s).sub_const _).add_const _).deriv
        rw [Jac, hj]
        exact JetBound.const_of norm_one.le
      · exact ((((PositiveOrderJetBound.id hD subset_rfl).clm t (fun _ hd => ht _ hd)).toOffset
          (norm_nonneg _)).const_add _)
      · simpa only [path, φ, id, add_sub_cancel_right, one_mul] using hf s hs) hm
  simpa only [one_mul, id] using H

private theorem pre_bound (f : TrigonometricField b) (x) (hx : x ∈ b.dom) :
    JetBound b.cap (w.pre v f) x (‖w.hi - w.lo‖ * ‖f‖) := by
  let := b.model
  refine h.pre_jet hx (mem_of_mem_nhds b.cap_mem) h.cap
    ((Budget.const _ _ (norm_nonneg f)).mono
      (mul_le_mul_of_nonneg_right (w.norm_sub_lo (h.time hx)) (norm_nonneg _))) ?_
  intro s hs
  have hm := h.segment hx hs
  exact (f.jet (h.path_mem hx hm)).comp (f := fun y => drift _ (v y) y) (x := x)
    (h.map _ (w.norm_sub_le hm (h.time hx)) x hx)

private theorem fits (f : TrigonometricField b) : b.Fits (w.pre v f) := by
  let := b.model; let := b.finite
  exact ⟨RegularOn.ci ((h.shot_reg f).mono (fun _ hp => ⟨hp.1, h.segment hp.1 hp.2⟩)) (.const _)
    (by fun_prop) (.of_isOpen b.isOpen) b.uniqueDiffOn, _, h.pre_bound f⟩

private theorem add (f g : TrigonometricField b) (hx : x ∈ b.dom) :
    w.pre v (f + g) x = w.pre v f x + w.pre v g x := by
  unfold pre
  rw [← intervalIntegral_add (h.ni f hx) (h.ni g hx)]
  exact intervalIntegral_congr (fun s _ => by simp [shot, smul_add])

private theorem pre_map (L : 𝓒 →L[𝓡] 𝓒) {f g : TrigonometricField b} (he : ∀ y, g y = L (f y))
    (hx : x ∈ b.dom) : w.pre v g x = L (w.pre v f x) := by
  unfold pre
  rw [← intervalIntegral_clm (h.ni f hx)]
  exact intervalIntegral_congr (fun s _ => by simp [shot, he])

private def coreₗ (h : w.SpinOK b v) : TrigonometricField b →ₗ[𝓒] TrigonometricField b where
  toFun f := TrigonometricField.of _ (h.fits f)
  map_add' f g := by
    ext x hx
    simp only [TrigonometricField.add_apply, TrigonometricField.of_apply _ _ hx]
    exact h.add f g hx
  map_smul' c f := by
    ext x hx
    simp only [TrigonometricField.smul_apply, TrigonometricField.of_apply _ _ hx]
    exact h.pre_map (ContinuousLinearMap.mul 𝓡 _ c) (fun _ => rfl) hx

private theorem coreₗ_eq (f : TrigonometricField b) (hx : x ∈ b.dom) : h.coreₗ f x = w.pre v f x :=
  TrigonometricField.of_apply _ (h.fits f) hx

private def core (h : w.SpinOK b v) : TrigonometricField b →L[𝓒] TrigonometricField b :=
  h.coreₗ.mkContinuous ‖w.hi - w.lo‖ fun f => TrigonometricField.norm_le fun x hx => by
    rw [h.coreₗ_eq _ hx]
    exact (h.pre_bound f x hx).norm

theorem spin_apply (f : TrigonometricField b) (hx : x ∈ b.dom) :
    w.spin v f x = intervalIntegral w.lo (t x) (fun s => w.fade s • f (path v x s)) :=
  Classical.epsilon_spec
    (p := fun L : TrigonometricField b →L[𝓒] TrigonometricField b => ∀ f x, x ∈ b.dom →
    L f x = intervalIntegral w.lo (t x) (fun s => w.fade s • f (path v x s)))
    ⟨h.core, fun f _ hx => h.coreₗ_eq f hx⟩ f x hx

private theorem applied (f : TrigonometricField b) (hx : x ∈ b.dom) : w.spin v f x = w.pre v f x :=
  h.spin_apply _ hx

theorem star_spin (f : TrigonometricField b) : star (w.spin v f) = w.spin v (star f) := by
  ext x hx
  rw [TrigonometricField.star_apply, h.applied _ hx, h.applied _ hx]
  exact (h.pre_map (starL' 𝓡).toContinuousLinearMap (fun _ => rfl) hx).symm

theorem jet {D : Set X} (hx : x ∈ b.dom) (hD : 0 ∈ D)
    (ht : ∀ d ∈ D, ‖t d‖ ≤ ‖w.hi - w.lo‖)
    (hm : Budget w.lo (t x) m n)
    (hf : ∀ s ∈ uIcc w.lo (t x), JetBound D (fun y => f (drift (s - t x) (v y) y)) x (m s)) :
    JetBound D (w.spin v f) x n := by
  apply (h.pre_jet hx hD ht hm hf).congr
  filter_upwards [b.isOpen.mem_nhds hx] with y hy using h.applied _ hy

private theorem along (f : TrigonometricField b) (hx : x ∈ b.dom) :
    HasDerivAt (fun r => w.spin v f (path v x r)) (w.fade (t x) • f x) (t x) := by
  have hx' := h.time hx
  have hd := (hasDerivWithinAt_intervalIntegral w.ordConnected
    (h.shot_ni f hx) w.lo_mem hx').hasDerivAt
    (w.tile.isOpen.mem_nhds hx')
  have he : w.shot v f x (t x) = w.fade (t x) • f x := by simp [shot]
  rw [he] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [w.tile.isOpen.mem_nhds hx'] with r hr
  rw [h.applied _ (h.path_mem hx hr), pre, t_path]
  exact intervalIntegral_congr fun _ _ => by simp [shot, path_path (h.speed hx hr)]

theorem stream (f : TrigonometricField b) (hx : x ∈ b.dom) {s} (hs : s ∈ w.tile.dom) :
    HasDerivAt (fun r => f (path v x r))
      (TrigonometricField.dt f (path v x s) + v
        (path v x s) • TrigonometricField.dz f (path v x s)) s := by
  rw [h.speed hx hs, ← TrigonometricField.smul_apply, ← TrigonometricField.add_apply,
    ← TrigonometricField.pd_smul_dir, ← TrigonometricField.pd_add_dir]
  refine f.along ?_ (h.path_mem hx hs)
  have hr := (hasDerivAt_id' s).sub_const (t x)
  simpa only [one_smul, one_mul] using! ((hr.smul_const et).const_add x).add
    ((hr.mul_const (v x)).smul_const ez)

theorem duhamel (f : TrigonometricField b) (hx : x ∈ b.dom) :
    TrigonometricField.dt (w.spin v f) x + v x • TrigonometricField.dz
      (w.spin v f) x = w.fade (t x) • f x := by
  have k := h.stream (w.spin v f) hx (h.time hx)
  rw [path_here] at k
  exact k.unique (h.along f hx)

end SpinOK

/-- Geometry for `spin` (besides speed): can move freely along rays,
and perturb z within the cap. -/
structure SpinBase (w : Span) (b : Tile X) (r : ℝ) : Prop where
  time : MapsTo t b.dom w.tile.dom
  cap : ∀ d ∈ b.cap, ‖t d‖ ≤ ‖w.hi - w.lo‖
  mem : ∀ {x} (p : 𝓡), x ∈ b.dom → ∀ {s}, s ∈ w.tile.dom →
    drift (s - t x) p x ∈ b.dom
  axial : ∀ d ∈ b.cap, ∀ p : 𝓡, ‖p‖ ≤ r → d + p • ez ∈ b.cap

namespace SpinBase
variable {r : ℝ}

theorem prod {Y : Type} {Y₀ : ℕ → Type}
    [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    (h : w.SpinBase b r) (b' : Tile Y) : w.SpinBase (b.prod b') r where
  time _ hx := h.time hx.1
  cap _ hd := h.cap _ hd.1
  mem p hx _ hs := by rw [drift_prod]; exact ⟨h.mem p hx.1 hs, hx.2⟩
  axial d hd p hp := by
    rw [ez_prod]; exact ⟨h.axial _ hd.1 p hp, by simpa using hd.2⟩

theorem base {b : Tile TZ} (hd : b.dom = w.tile.dom ×ˢ univ)
    (hc : b.cap = {x | ‖x‖ ≤ r} ×ˢ {x | ‖x‖ ≤ r})
    (hr : r ≤ ‖w.hi - w.lo‖) : w.SpinBase b r where
  time _ hx := (hd.subset hx).1
  cap _ hx := le_trans (hc.subset hx).1 hr
  mem {x} p _ s hs := by rw [hd]; exact ⟨by simpa [drift_base, t_base], trivial⟩
  axial d hx p hp := by
    rw [hc] at hx ⊢
    rw [ez_base]
    constructor
    · simpa using hx.1
    · simpa using um_add (show ‖d.2‖ ≤ r from hx.2) hp

theorem slab (w : Span) : w.SpinBase w.slab ‖K‖⁻¹ :=
  base rfl rfl (Time.cap_le.trans (Time.radius_lt.le.trans w.emissionTimescale_le))

theorem const (h : w.SpinBase b r) (v : 𝓡) : w.SpinOK b (fun _ => v) where
  time := h.time
  cap := h.cap
  path_mem hx _ hs := h.mem _ hx hs
  speed _ _ _ := rfl
  reg := .const _
  map _ _ _ _ :=
    letI := b.model
    ((PositiveOrderJetBound.id (mem_of_mem_nhds b.cap_mem) subset_rfl).add_const _).add_const _

end SpinBase

/-- Carry a direction set along a fixed drift, with space in the axial
direction for variations of the drift length. -/
theorem drift_map [ModelVectorSpace X X₀]
    {D D' : Set X} {d : 𝓡} {r : ℝ} (hD : 0 ∈ D)
    (h : ∀ u ∈ D, ∀ p : 𝓡, ‖p‖ ≤ ‖d‖ * r → u + p • ez ∈ D')
    (hv : CJetOffset D v x r) :
    PositiveOrderJetBound D (fun y => drift d (v y) y) x D' := by
  let L := ContinuousLinearMap.toSpanSingleton 𝓡 (ez : X)
  refine ((PositiveOrderJetBound.id hD subset_rfl).add_const (d • et)).add
    ((hv.const_mul d).toMap.clm L (mapsTo_image ..)) ?_
  rintro u hu _ ⟨p, hp, rfl⟩
  exact h u hu p hp

theorem SpinBase.qSlab {r C : ℝ} (h : w.SpinBase b r)
    [CellCap b] {p : 𝓡 → 𝓡} (hr : RegularOn p qBand.dom)
    (hj : ∀ q ∈ qBand.dom, JetBound {d | ‖d‖ ≤ 1} p q C)
    (hc : CellCap.radius b * C * ‖w.hi - w.lo‖ ≤ r) :
    w.SpinOK b.qSlab (fun x => p x.2) := by
  let := b.model
  have H : w.SpinBase b.qSlab r := (h.prod _).prod _
  refine ⟨H.time, H.cap, fun {_} hx {_} hs => H.mem _ hx hs, ?_,
    hr.comp RegularOn.id.snd (fun _ hx => hx.2), ?_⟩
  · simp [path, drift_prod]
  intro d hd x hx
  have h0 := mem_of_mem_nhds b.qSlab.cap_mem
  have ha : 0 < CellCap.radius b := b.qBand.radius_pos
  have he := (hj _ hx.2).map.shrink_ball ha b.qBand.radius_lt.le
  rw [mul_one] at he
  have hnn := mul_nonneg ha.le (hj _ hx.2).nonneg
  refine drift_map h0 ?_ ((he.toOffset hnn).comp ((PositiveOrderJetBound.id h0 subset_rfl).snd))
  refine fun u hu z hz => H.axial u hu z (hz.trans (le_trans ?_ hc))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hd hnn

end Span
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
