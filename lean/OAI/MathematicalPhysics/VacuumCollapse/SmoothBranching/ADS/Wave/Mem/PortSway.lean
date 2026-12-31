module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Weft
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PortForm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.ChartAdd
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Walls

/-!
# Profile coordinate payload

Reflecting proof (ADS hcell). Reconstruct amplitudes on the candidate labels.
This works in a range of geometry meant to include solutions of the
profile equations and comparative deformations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
## Paired section algebra

Equivariance for reflection, including phase registrations and frequency test.
-/

section
open ZoomCalc

open Pack

section
variable [Zoom]

/-- Pairing symmetry: the primed section is sign times reversal. -/
def Twin (s : K) (u u' : Y → KC) : Prop :=
  ∀ y, u' (yflip y) = s • u y

namespace Twin

theorem orth : KOrth yflip := by
  intro x y
  simp only [pairZ_pi, Fin.sum_univ_two, pairZ_k, yflip, arr2_0, arr2_1, neg_mul_neg]

theorem flip_smul (a : K) (y : Y) : yflip (a • y) = a • yflip y :=
  map_smul orth.equiv a y

variable {u u' v v' : Y → KC} {s : K}

theorem add (h : Twin s u u') (g : Twin s v v') : Twin s (u+v) (u'+v') := by
  intro y
  rw [Pi.add_apply, Pi.add_apply, h, g, smul_add]

theorem sub (h : Twin s u u') (g : Twin s v v') : Twin s (u-v) (u'-v') := by
  intro y
  rw [Pi.sub_apply, Pi.sub_apply, h, g, smul_sub]

theorem rsmul (h : Twin s u u') (a : K) : Twin s (a • u) (a • u') := by
  intro y
  rw [Pi.smul_apply, Pi.smul_apply, h, smul_comm s]

theorem csmul (h : Twin s u u') (a : KC) : Twin s (a • u) (a • u') := by
  intro y
  rw [Pi.smul_apply, Pi.smul_apply, h, smul_comm s]

theorem dil (h : Twin s u u') (a : K) : Twin s (qDil a u) (qDil a u') := by
  intro y
  rw [qDil, qDil, ← flip_smul, h, smul_comm s]

theorem std (h : Twin s u u') (β f) : Twin s (qStd β f u) (qStd β f u') :=
  (h.dil _).rsmul _

theorem phys (h : Twin s u u') (β f) : Twin s (qPhys β f u) (qPhys β f u') :=
  (h.dil _).rsmul _

theorem dilation [ArcTheory] {p q} (h : Twin s u u')
    (hu : PhaseBand p q u) (hu' : PhaseBand p q u') :
    Twin s (fun y => difZ u y y) (fun y => difZ u' y y) := by
  intro y
  have a : HasDifZ yflip y y (yflip y) := HasDifZ.linear (HasDifZ.id (x := y) (v := y)) orth.equiv.toLinearMap
  have b := (a.comp ((hu'.hol _).atZ (.disc ..))).difZ
  rw [funext h] at b
  dsimp only
  rw [← b]
  exact ((hu.hol _).atZ (.disc ..)).difZ_const_smul s y

theorem kip [RibbonTheory] [LinChangeTheory] {p q}
    (h : Twin s u u') (g : Twin s v v') (hs : s^2 = 1)
    (hu : PhaseBand p q u') (hv : PhaseBand p q v') :
    kip2 u' v' = kip2 u v := by
  have a : kip2 (u' ∘ yflip) (v' ∘ yflip) = kip2 u' v' :=
    orth.integralZ_comp
      (((Web.const (p := 0) hu).bilinear (.const hv) kipLinear).integrable_slice 0)
  rw [← a, show u' ∘ yflip = s • u from funext h, show v' ∘ yflip = s • v from funext g,
    kip2_real_left, kip2_real_right, ← mul_smul, ← sq, hs, one_smul]

end Twin
end

namespace Twin

variable [Request] [Design] [Block] [RibbonTheory] [LinChangeTheory]
  {u u' v v' : Y → KC} {s : K} {p q : ℝ}

theorem alongside (h : Twin s u u') (g : Twin s v v') (hs : s^2 = 1)
    (hu : PhaseBand p q u') (hv : PhaseBand p q v') :
    Twin s (alongside u v) (alongside u' v') := by
  rw [Mem.alongside, Mem.alongside, h.kip g hs hu hv]
  exact h.csmul _

theorem across (h : Twin s u u') (g : Twin s v v') (hs : s^2 = 1)
    (hu : PhaseBand p q u') (hv : PhaseBand p q v') :
    Twin s (across u v) (across u' v') :=
  g.sub (h.alongside g hs hu hv)

theorem freq [ArcTheory] (h : Twin s u u') (hs : s^2 = 1)
    (hu : PhaseBand p q u) (hu' : PhaseBand p q u') (f) :
    Twin s (freqTest f u) (freqTest f u') := by
  let b (a : Y → KC) (y) := (2*f)⁻¹ • difZ a y y
  have g : Twin s (b u) (b u') := (h.dilation hu hu').rsmul _
  have hb' : PhaseBand p q (b u') :=
    ((Ribbon.const (2*f)⁻¹).smul_web (Web.const (p := 0) hu').dilation).band 0
  have e := h.kip g hs hu' hb'
  dsimp only [b] at e
  simp only [freqTest, e, h.kip h hs hu' hu']
  exact g.sub (h.csmul _)

end Twin
end

/-!
## The profile-coordinate skin

Reflecting proof: reconstructed amplitudes on a broad payload. Shape,
sharp frequencies, and flip symmetry.
-/

section
open ZoomCalc

open Pack

section
variable [Zoom]

theorem Ribbon.root_exact [ElemTheory] {p q : ℝ} {f : K → K} (h : Ribbon p f)
    (e : ∀ ψ, ExactPrice q (f ψ)) : Ribbon p (fun ψ => (f ψ).sqrt) where
  periodic := by intro ψ k hk; dsimp only; rw [h.periodic ψ hk]
  lifts := h.lifts.sqrt
  hol ψ _ a ha := arc_root (h.hol ψ a ha) (fun _ _ => e _)

theorem Ribbon.modulus_exact [ElemTheory] {p q : ℝ} {f : K → KC} (h : Ribbon p f)
    (e : ∀ ψ, ExactPrice q (f ψ)) : Ribbon p (fun ψ => (f ψ).abs) := by
  have g : Ribbon p (fun ψ => (f ψ).normSq) := by
    simp only [KC.normSq_apply, sq]
    exact (h.re.mul h.re).add (h.im.mul h.im)
  exact g.root_exact (fun ψ => (e ψ).normSq)

theorem qStd_zero (β f : K) : qStd β f 0 = 0 := by
  funext y
  simp [qStd, qDil]

theorem qPhys_zero (β f : K) : qPhys β f 0 = 0 := by
  funext y
  simp [qPhys, qDil]

end

variable [Request] [Design] [Block]

section
variable [RibbonTheory] {p q s : ℝ} {u v : Pattern KC}

theorem Web.alongside (h : Web p q s u) (g : Web p q s v) :
    Web p q s (fun ψ => alongside (u ψ) (v ψ)) :=
  (h.kip2 g).smul_web h

theorem Web.across (h : Web p q s u) (g : Web p q s v) :
    Web p q s (fun ψ => across (u ψ) (v ψ)) :=
  g.sub (h.alongside g)

end

variable [Loom]

theorem Menu.ampH_zero (m : Menu) {x : Vars} {w} (e : x.harm w = 0) :
    m.ampH x w = 0 := by
  funext j ψ
  rw [ampH, e, Pi.smul_apply]
  change _ • qPhys _ _ 0 = 0
  rw [qPhys_zero, smul_zero]

namespace Seat

theorem port_atZ_zero (s : Seat) : s.atZ 0 = s.base := by
  rw [atZ, add_zero]
  apply Vars.ext <;> try rfl
  funext i j ψ
  simp [across, alongside]

variable {s : Seat} {primary : Bool} {r sat p : ℝ} {z : Vars}

theorem Stop.payload (h : s.Stop primary r sat p z) :
    s.Payload primary r sat p z :=
  ⟨h.toSound, h.aperture, h.top, h.visit.toFit, h.visit.small⟩

namespace Payload

variable (h : s.Payload primary r sat p z) {i : Clr}
local notation "x" => s.atZ z
local notation "v" => s.venue r sat p
local notation "m_" => s.mold z
local notation "pc_" => Venue.pc v
local notation "ec_" => Venue.ec v

include h

theorem zeroed : s.Payload primary r sat p 0 :=
  ⟨h.toSound, h.aperture, h.top, .zero, .zero⟩

theorem base_shape : (v).Shape s.base := h.shape.mono h.aperture

theorem add_shape : (v).Shape (s.base + z) :=
  h.base_shape.add h.fit.toShape

theorem widths (w) : r ≤ (v).ew w ∧ (v).ew w ≤ (v).pw w ∧ (v).pw w ≤ auxTop := by
  unfold Venue.ew Venue.pw
  split
  · exact ⟨le_rfl, h.aperture, h.top⟩
  · exact ⟨h.sat_ge, le_max_right _ _, max_le h.top h.sat_le⟩

theorem cwidths (i) : r ≤ ec_ i ∧ ec_ i ≤ pc_ i ∧ pc_ i ≤ auxTop :=
  h.widths _

theorem small_f : High (10^8 * (auxTop-r)) z.f :=
  let ⟨_, g, w⟩ := h.small
  ⟨_, g, w.2.1⟩

theorem off_u (hi : ¬s.Active i) : (x).u i = 0 := by
  funext j ψ
  simp [atZ, h.shape.off hi, h.fit.off hi, across, alongside]

theorem off_naked (hi : ¬s.Active i) (j ψ) : s.naked x i j ψ = 0 := by
  rw [Menu.naked, h.off_u hi]
  exact qPhys_zero _ _

theorem off_tint (hi : ¬s.Active i) (j ψ) : s.tint x i j ψ = 0 := by
  simp [tint, h.off_naked hi]

theorem off_amp (hi : ¬s.Active i) : s.amp x i = 0 := by
  funext j ψ
  simp [amp, h.off_naked hi]

theorem dye_abs (i j) : (s.dye i j).abs = 1 := by
  rw [dye, KC.smul_def, KC.abs_mul, KC.abs_ofK, Menu.phase, KC.abs_phase, mul_one]
  split
  · exact abs_one
  · exact sq_eq_sq₀ (abs_nonneg _) zero_le_one |>.mp (by rw [sq_abs, h.sign_sq, one_pow])

variable [WallTheory]

theorem staves : s.Staves r sat p x :=
  WallTheory.staves h

theorem base_staves : s.Staves r sat p s.base := by
  simpa only [port_atZ_zero] using h.zeroed.staves

theorem good (hi : s.Active i) (j ψ) :
    (m_ i j ψ).Good (pc_ i-ec_ i) (ec_ i-r) := by
  have b := h.base_staves.carriers hi j
  obtain ⟨c1, c2, c3⟩ := h.cwidths i
  obtain ⟨q, hq, zq⟩ := h.small
  exact {
    j_nn := sub_nonneg.mpr c2
    d_nn := sub_nonneg.mpr c1
    beta := b.beta
    mass := pos_exact_add (h.mass hi j ψ) ((zq.1 i j ψ).high (by linarith))
    f := by
      rw [show -2 * (ec_ i-r) = 2*r-2*ec_ i by ring]
      exact b.freq ψ
    u := h.u i j ψ
    band := ⟨((h.base_shape.u i).web j).band ψ, ((h.fit.u i).web j).band ψ⟩
    unit := by
      change High 0 (kip2 (s.base.u i j ψ) (s.base.u i j ψ) - _)
      rw [h.unit hi, sub_self]
      exact .zero
    small := ((zq.2.1 i j ψ).pair (zq.2.2.1 i j ψ)).high (by linarith)
  }

theorem web_u [RibbonTheory] [ElemTheory] (i j) :
    Web (pc_ i) (pc_ i-ec_ i) (pc_ i-ec_ i) ((x).u i j) := by
  by_cases hi : s.Active i
  · have u := (h.base_shape.u i).web j
    have a : Web _ _ _ (fun ψ => (m_ i j ψ).side) :=
      u.across ((h.fit.u i).web j)
    have b := ((Ribbon.const 1).sub (a.kip2 a).re).root_exact
      (fun ψ => (h.good hi j ψ).pad_exact.2)
    exact a.add (b.smul_web u)
  · rw [h.off_u hi]
    exact .zero

variable [RibbonTheory]

omit [WallTheory] in
theorem twin_u [LinChangeTheory] (i) (j : Fin 2) (ψ) :
    Twin (s.sign i) ((x).u i j ψ) ((x).u i j.rev (ψ+K.pi)) := by
  have u : Twin (s.sign i) (s.base.u i j ψ) _ := (h.base_shape.u i).flip j ψ
  have d : Twin (s.sign i) (z.u i j ψ) _ := (h.fit.u i).flip j ψ
  have w := (h.base_shape.u i).web j.rev
  have t := (h.fit.u i).web j.rev
  have a : Twin (s.sign i) (m_ i j ψ).side (m_ i j.rev (ψ+K.pi)).side :=
    u.across d (h.sign_sq i) (w.band _) (t.band _)
  have b := (w.across t).band (ψ+K.pi)
  have e := a.kip a (h.sign_sq i) b b
  rw [← s.mold_hat, ← s.mold_hat, Mold.hat, Mold.hat, e]
  exact a.add (u.rsmul _)

variable [ElemTheory]

theorem actual_shape [LinChangeTheory] : (v).Shape x :=
  { h.add_shape with
    u i := ⟨h.web_u i, fun j ψ => h.twin_u i j ψ⟩
    off hi :=
      let ⟨a, b, _, d⟩ := h.add_shape.off hi
      ⟨a, b, h.off_u hi, d⟩ }

variable [BowlTheory]

theorem naked (hi : s.Active i) (j) :
    CutWeb (pc_ i) r (ec_ i) (s.naked x i j) :=
  BowlTheory.phys_web (h.staves.carriers hi j) (h.web_u i j)

variable [ArcTheory]

theorem tint_band (hi : s.Active i) (j) : Ribbon (pc_ i) (s.tint x i j) := by
  have base : CutWeb (pc_ i) r (ec_ i) (s.naked s.base i j) :=
    BowlTheory.phys_web (h.base_staves.carriers hi j) ((h.base_shape.u i).web j)
  have z : Ribbon (pc_ i) (fun ψ => (m_ i j ψ).hue) :=
    (h.naked hi j).kip2 base
  have e ψ := (h.good hi j ψ).hue_exact
  have d := (z.modulus_exact e).inv_of_exact (fun ψ => (e ψ).norm)
  rw [funext (s.tint_eq _ _ _)]
  exact (Ribbon.const _).mul (d.smul z)

theorem skin [LinChangeTheory] : s.Skin r sat p z where
  good := h.good
  bowl := h.staves.carriers
  bowlH := h.staves.harmonics
  shape := h.actual_shape
  u_price := by
    intro i
    by_cases hi : s.Active i
    · exact fun j ψ => (h.good hi j ψ).hat_price
    · rw [h.off_u hi]
      exact .zero
  tint := h.tint_band
  amp i j := by
    by_cases hi : s.Active i
    · have g := ((h.actual_shape.m i).ribbon j).root_exact (fun ψ => (h.good hi j ψ).mass.2)
      exact g.smul_web ((h.tint_band hi j).smul_web (h.naked hi j))
    · rw [h.off_amp hi]
      exact Web.zero
  price_amp i := by
    by_cases hi : s.Active i
    · intro j ψ
      rw [s.amp_eq]
      have g : Price 0 (s.dye i j) :=
        price_norm_iff.mp (by rw [h.dye_abs]; exact ExactPrice.one.price)
      exact (g.smul (h.good hi j ψ).shaped.price.snd.snd.snd).mono (by simp)
    · rw [h.off_amp hi]
      exact .zero
  ampH w j := by
    by_cases hw : (x).harm w = 0
    · rw [s.ampH_zero hw]
      exact Web.zero
    · obtain ⟨_, _, hp, gp⟩ := h.actual_shape.shot hw
      exact (Ribbon.const (s.phase w)).smul_web (BowlTheory.phys_web
        (h.staves.harmonics hp gp) ((h.actual_shape.harm w).web j))
  price_ampH w q hp := by
    by_cases hw : (x).harm w = 0
    · rw [s.ampH_zero hw]
      exact .zero
    · obtain ⟨_, _, hw', gw⟩ := h.actual_shape.shot hw
      have g := h.staves.harmonics hw' gw
      intro j ψ
      have e : Price 0 (s.phase w) :=
        price_norm_iff.mp (by rw [Menu.phase, KC.abs_phase]; exact ExactPrice.one.price)
      exact (e.smul (price_qPhys g.beta (g.freq ψ).1 (hp j ψ))).mono (by simp)

end Payload
end Seat
end

/-!
## Slow geometry

Amplitude reconstruction along arcs. A fixed harmonic label
can occur only if it has the correct geometry and positive
frequency. For a label that can occur these conditions persist
along the arc.
-/

section
open ZoomCalc

open Pack

section
variable [Zoom]

structure Drift (q : ℝ) (a : K → K) : Prop where
  arc : Arc a
  osc (t) : t ∈ delta → High q (a t - a 0)

variable {q : ℝ} {a b : K → K}

theorem Drift.osc2 (h : Drift q a) {t u} (ht : t ∈ delta) (hu : u ∈ delta) :
    High q (a t - a u) :=
  (h.osc _ ht).sub_trans (h.osc _ hu).sub_symm

theorem Drift.congr (h : Drift q a) (e : ∀ t ∈ delta, a t = b t) : Drift q b where
  arc := h.arc.congr (fun _ ht => e _ ht)
  osc t ht := by
    rw [← e _ ht, ← e _ zero_mem_delta]
    exact h.osc _ ht

theorem Drift.add (h : Drift q a) (g : Drift q b) : Drift q (fun t => a t+b t) where
  arc := h.arc.add g.arc
  osc _ ht := by rw [add_sub_add_comm]; exact (h.osc _ ht).add (g.osc _ ht)

theorem Drift.sum {ι : Type} [Fintype ι] {f : K → ι → K}
    (h : ∀ i, Drift q (fun t => f t i)) :
    Drift q (fun t => ∑ i, f t i) where
  arc := Arc.sum (fun i _ => (h i).arc)
  osc _ ht := by rw [← Finset.sum_sub_distrib]; exact High.sum (fun i _ => (h i).osc _ ht)

theorem Drift.scale {c} (h : Drift q a) (e : Price 0 c) :
    Drift q (fun t => c*a t) where
  arc := (Arc.const _).mul h.arc
  osc _ ht := by rw [← mul_sub]; exact (e.mul_high (h.osc _ ht)).mono (by simp)

theorem Drift.half (h : Drift q a) : Drift q (fun t => a t / 2) :=
  (h.scale (c := 1/2) (ExactPrice.one.price.of_abs_le (by norm_num))).congr fun _ _ => by ring

end

variable [Request] [Design] [Block] [Loom]

theorem drift_avg {q : ℝ} {a : K → Word} (h : ∀ i, Drift q (fun t => a t i)) (w : Word) :
    Drift q (fun t => Canopy.avg w (a t)) := by
  let d := ∑ i, |w i|
  have g (i) : Price 0 (|w i|/d) := by
    by_cases e : d = 0
    · rw [e, div_zero]; exact .zero
    · have v : |w i| ≤ d :=
        Finset.single_le_sum (f := fun j => |w j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      have n := (abs_nonneg _).trans v
      refine ExactPrice.one.price.of_abs_le ?_
      rw [abs_of_nonneg (div_nonneg (abs_nonneg _) n), abs_one]
      exact (div_le_one (lt_of_le_of_ne n (Ne.symm e))).mpr v
  refine (Drift.sum (f := fun t i => |w i|/d * a t i)
    (fun i => (h i).scale (g i))).congr fun t _ => ?_
  rw [Canopy.avg, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [div_mul_eq_mul_div]

namespace Seat

/-- Payload on an arc with slowly moving geometry. β, χ and all
frequency slots drift by less than the transverse uncertainty. -/
structure Sway (s : K → Seat) (primary : Bool) (r sat p q : ℝ)
    (z : K → Vars) : Prop where
  cost : 100*(auxTop-r) ≤ q
  payload (t) : t ∈ delta → (s t).Payload primary r sat p (z t)
  base : Arc (fun t => (s t).base)
  flag : Arc (fun t => (s t).flag)
  sign : Arc (fun t => (s t).sign)
  arcZ : Arc z
  beta (i) : Drift q (fun t => (s t).β i)
  chi (i) : Drift q (fun t => (s t).χ i)
  base_f (i j ψ) : Drift q (fun t => (s t).base.f i j ψ)
  extra_f (i j ψ) : Drift q (fun t => (z t).f i j ψ)

namespace Sway

variable {s : K → Seat} {primary : Bool} {r sat p q : ℝ} {z : K → Vars}
  (h : Sway s primary r sat p q z) {t u : K}

local notation:max "V" => venue (s 0) r sat p
local notation:max "x_" t:max => atZ (s t) (z t)
local notation:max "C_" t:max => board (s t)
local notation:max "b_" t:max => Seat.base (s t)
local notation:max "B_" t:max => Menu.bowlH (toMenu (s t)) (x_ t)
local notation:max "ml_" t:max => mold (s t) (z t)

include h

theorem nn : 0 ≤ q := by
  have a := h.payload 0 zero_mem_delta
  linarith [a.sat_ge, a.sat_le, h.cost]

theorem f (i j ψ) : Drift q (fun t => (x_ t).f i j ψ) :=
  (h.base_f ..).add (h.extra_f ..)

theorem betaH (w) : Drift q (fun t => (B_ t w).β) :=
  drift_avg (a := fun t => (s t).β) h.beta w

theorem fH_aux {w} (hw : Short w) {a : K → Vars}
    (g : ∀ i j ψ, Drift q (fun t => (a t).f i j ψ)) (ψ) :
    Drift q (fun t => ((s t).bowlH (a t) w).f ψ) := by
  let c t i := ((a t).f i 0 ψ + (a t).f i 1 ψ)/2
  refine (Drift.sum (f := fun t i => w i * c t i)
    (fun i => ((g ..).add (g ..)).half.scale (hw.price i))).congr fun t ht => ?_
  change _ = (s t).ell^2 * (∑ i, w i * (c t i / (s t).ell^2))
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    have e := (h.payload t ht).ell.ne_zero
    field_simp

theorem fH {w} (hw : Short w) (ψ) : Drift q (fun t => (B_ t w).f ψ) :=
  h.fH_aux hw h.f ψ

theorem phase [ElemTheory] {w} (hw : Price 0 w) :
    Arc (fun t => (s t).phase w) := by
  have g : Drift q (fun t => (s t).χ ⬝ᵥ w) :=
    (Drift.sum (f := fun t i => w i * (s t).χ i)
      (fun i => (h.chi i).scale (hw i))).congr (fun _ _ => dotProduct_comm ..)
  exact g.arc.phase fun _ ht => (g.osc _ ht).price.mono h.nn

variable [ArcTheory]

theorem flag_eq (ht : t ∈ delta) (hu : u ∈ delta) : (s t).flag = (s u).flag := by
  funext i
  have a : High 0 ((s t).flag i - (s u).flag i) :=
    (h.flag.apply i).high_sub (fun _ ht => (h.payload _ ht).price.fst.apply i) ht hu
  have b := a.abs_lt ExactPrice.one.low
  rw [abs_one, abs_lt] at b
  have g : IntK ((s t).flag i) := (h.payload t ht).valid.basic.flag_int i
  have k : IntK ((s u).flag i) := (h.payload u hu).valid.basic.flag_int i
  rcases lt_trichotomy ((s t).flag i) ((s u).flag i) with a|a|a
  · linarith [g.add_one_le k a]
  · exact a
  · linarith [k.add_one_le g a]

theorem active (ht : t ∈ delta) (i) : (s t).Active i ↔ (s 0).Active i := by
  rw [Menu.Active, Menu.Active, h.flag_eq ht zero_mem_delta]

variable [WallTheory]

theorem persist {w} (ht : t ∈ delta) (hu : u ∈ delta)
    (a : (C_ t).Positive w) (b : (C_ t).Pure w) :
    (C_ u).Positive w ∧ (C_ u).Pure w := by
  have e : (C_ u).flag = (C_ t).flag := h.flag_eq hu ht
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · unfold Canopy.Shot Canopy.Uses
    rw [e]
    exact a.1
  · have g := ((h.payload t ht).base_staves.harmonics a b).freq 0
    have n : 2*r-2*((s t).venue r sat p).ew w ≤ q := by
      linarith [((h.payload t ht).widths w).1, h.nn]
    have d := pos_exact_add g (((h.fH_aux a.1.1 h.base_f 0).osc2 hu ht).mono n)
    rw [add_sub_cancel] at d
    exact pos_of_mul_pos_right d.1 (sq_nonneg _)
  · unfold Canopy.Pure
    rw [e]
    exact b

omit [ArcTheory] [WallTheory] in
theorem add : Arc (fun t => b_ t + z t) :=
  Gauze.arc fun e => by simpa only [e.add] using (e.arc h.base).add (e.arc h.arcZ)

variable [ElemTheory]

theorem ampH [BowlTheory] : Arc (fun t => (s t).ampH (x_ t)) := by
  intro w j ψ
  have g := h.payload 0 zero_mem_delta
  by_cases hw : (C_ 0).Positive w ∧ (C_ 0).Pure w
  · have a := hw.1.1.1
    have b t ht : (B_ t w).Fit ((V).pw w) r ((V).ew w) :=
      let k := h.persist zero_mem_delta ht hw.1 hw.2
      (h.payload t ht).staves.harmonics k.1 k.2
    obtain ⟨c1, c2, c3⟩ := g.widths w
    have n := sub_nonneg.mpr c2
    have u : Arc (fun t => (x_ t).harm w j ψ) := h.add.2.2.2.2.2.2 w j ψ
    have a' : Arc (fun t => qPhys (B_ t w).β ((B_ t w).f ψ) ((x_ t).harm w j ψ)) :=
      (BowlTheory.arc_pair (d := (V).ew w - r) (add_nonneg n n) (fun t ht => by
        rw [show -2*((V).ew w-r) = 2*r-2*(V).ew w by ring]
        exact ⟨(b t ht).beta, ((b t ht).freq ψ).1, ((b t ht).freq ψ).2,
          (((h.payload t ht).add_shape.harm w).web j).band ψ⟩)
        (h.betaH w).arc (h.fH a ψ).arc u fun _ ht =>
          ⟨((h.betaH w).osc _ ht).mono (by linarith [h.cost]),
           ((h.fH a ψ).osc _ ht).mono (by linarith [h.cost])⟩).2
    exact fun y => (h.phase a.price).smul' (a'.apply y)
  · refine (Arc.const 0).congr fun t ht => ?_
    have e : (x_ t).harm w = 0 := not_ne_iff.mp fun hz =>
      let k := (h.payload t ht).add_shape.shot hz
      hw (h.persist ht zero_mem_delta k.2.2.1 k.2.2.2)
    dsimp only
    rw [(s t).ampH_zero e]
    rfl

omit [ArcTheory] [WallTheory] in
theorem dye (i j) : Arc (fun t => (s t).dye i j) := by
  have g : Price 0 (Stem.car i) := by
    intro k
    rw [Stem.car, Pi.single_apply]
    split
    · exact ExactPrice.one.price
    · exact .zero
  unfold Seat.dye
  by_cases e : j = 0
  · simp only [ite_eq_left e]
    exact (Arc.const _).smul (h.phase g)
  · simp only [ite_eq_right e]
    exact (h.sign.apply i).smul (h.phase g)

variable [MoldTheory]

theorem effects (i j ψ) :
    Arc (fun t => (x_ t).u i j ψ) ∧
    Arc (fun t => (s t).tint (x_ t) i j ψ) ∧
    Arc (fun t => (s t).amp (x_ t) i j ψ) := by
  by_cases hi : (s 0).Active i
  · have m : Arc (fun t => ml_ t i j ψ) :=
      ⟨(h.beta i).arc, h.add.1 i j ψ, (h.base_f i j ψ).arc, h.base.2.2.1 i j ψ,
        (h.extra_f i j ψ).arc, h.arcZ.2.2.1 i j ψ⟩
    obtain ⟨c1, c2, c3⟩ := (h.payload 0 zero_mem_delta).cwidths i
    have a := MoldTheory.arc (j := (V).pc i - (V).ec i) (d := (V).ec i - r)
      (fun t ht => (h.payload t ht).good ((h.active ht i).mpr hi) j ψ) m fun _ ht =>
        ⟨((h.beta i).osc _ ht).mono (by linarith [h.cost]),
         ((h.base_f i j ψ).osc _ ht).mono (by linarith [h.cost])⟩
    simp only [tint_eq, amp_eq]
    exact ⟨a.1, (h.dye i j).mul a.2.2.1, fun y => (h.dye i j).smul' (a.2.2.2 y)⟩
  · have f t ht : ¬(s t).Active i := mt (h.active ht i).mp hi
    exact ⟨(Arc.const 0).congr (fun t ht => by rw [(h.payload t ht).off_u (f t ht)]; rfl),
      (Arc.const 0).congr (fun t ht => ((h.payload t ht).off_tint (f t ht) j ψ).symm),
      (Arc.const 0).congr (fun t ht => by rw [(h.payload t ht).off_amp (f t ht)]; rfl)⟩

theorem actual : Arc (fun t => x_ t) :=
  ⟨h.add.1, h.add.2.1, fun i j ψ => (h.effects i j ψ).1, h.add.2.2.2⟩

end Sway

theorem payloadProvider [ArcTheory] [ElemTheory] [RibbonTheory] [LinChangeTheory]
    [BowlTheory] [MoldTheory] [WallTheory] : PayloadTheory where
  skin h := h.skin
  arc {s primary r sat p z} h a az w := by
    have hi t (ht : t ∈ delta) : High (100*(auxTop-r)) (z t).f :=
      let b := h t ht
      b.small_f.mono (by linarith [b.aperture, b.top])
    have g : Sway s primary r sat p (100*(auxTop-r)) z := {
      cost := le_rfl
      payload := h
      base := a.1
      flag := a.2.2.1
      sign := a.2.2.2.2.1
      arcZ := az
      beta i := ⟨a.2.2.2.1 i, fun _ ht => (w _ ht).snd.fst.apply i⟩
      chi i := ⟨a.2.2.2.2.2 i, fun _ ht => (w _ ht).snd.snd.apply i⟩
      base_f i j ψ :=
        ⟨a.1.2.1 i j ψ, fun _ ht => (((w _ ht).fst.apply i).apply j).apply ψ⟩
      extra_f i j ψ :=
        ⟨az.2.1 i j ψ,
          fun _ ht => ((((hi _ ht).sub (hi _ zero_mem_delta)).apply i).apply j).apply ψ⟩
    }
    exact ⟨g.actual, fun i j ψ => (g.effects i j ψ).2.1,
      fun i j ψ => (g.effects i j ψ).2.2, g.ampH⟩

end Seat
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.Seat.payloadProvider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
