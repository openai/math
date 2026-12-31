module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Envelopes
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CylindricalReduction
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldBasic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rate
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.Derivative
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.Taylor
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Macro calculus

Closure of the horizontal symbol, support, and startup conditions in
`HarmonicTransfer.Macro` under packet operations. We use a few local macros to provide
parallel APIs for individual conditions and combinations thereof.

Also proves vanishing of short carriers in the earlier era, and records
properties of the clock as a field / packet.
-/

@[expose] public noncomputable section

open OAI.Analysis.AsymptoticField
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped FastPack
open Analysis.AsymptoticField

variable [Scale] {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {b : Tile X} {w : Width}

open Set Filter Topology

namespace Packet

variable [Frame X] {f g : Packet b}

open HarmonicTransfer.Frame

theorem core_iff : Core w f ↔
    ∀ i x, x ∈ b.dom → ‖B‖ < ‖z x‖ * ‖w.κ i‖ → f i x = 0 :=
  ⟨fun h i x hx h' => by_contra fun ne => h'.not_ge (h i x hx ne),
   fun h i x hx ne => le_of_not_gt fun lt => ne (h i x hx lt)⟩

private theorem core_zeroOn_iff : Core w f ↔
    ∀ i, TrigonometricField.ZeroOn {x | ‖B‖ < ‖z x‖ * ‖w.κ i‖} (f i) :=
  core_iff

/-! ## Linear operations -/

theorem TSlow.zero : TSlow w (0 : Packet b) := fun _ => TrigonometricField.TSlow.zero
theorem ZSlow.zero : ZSlow w (0 : Packet b) := fun _ => TrigonometricField.ZSlow.zero
theorem Core.zero : Core w (0 : Packet b) := fun _ _ _ h => (h rfl).elim
theorem Silent.zero : Silent (0 : Packet b) := fun _ _ _ _ => rfl
theorem Macro.zero : Macro w (0 : Packet b) := ⟨.zero, .zero, .zero⟩
theorem Good.zero : Good w (0 : Packet b) := ⟨.zero, .zero, star_zero _⟩

theorem TSlow.add (hf : TSlow w f) (hg : TSlow w g) : TSlow w (f + g) :=
  fun i => (hf i).add (hg i)
theorem ZSlow.add (hf : ZSlow w f) (hg : ZSlow w g) : ZSlow w (f + g) :=
  fun i => (hf i).add (hg i)
theorem Core.add (hf : Core w f) (hg : Core w g) : Core w (f + g) :=
  core_zeroOn_iff.mpr fun i => (core_zeroOn_iff.mp hf i).add (core_zeroOn_iff.mp hg i)
theorem Silent.add (hf : Silent f) (hg : Silent g) : Silent (f + g) :=
  fun i => (hf i).add (hg i)
theorem Macro.add (hf : Macro w f) (hg : Macro w g) : Macro w (f + g) :=
  ⟨hf.t.add hg.t, hf.z.add hg.z, hf.core.add hg.core⟩
theorem Good.add (hf : Good w f) (hg : Good w g) : Good w (f + g) :=
  ⟨hf.macro.add hg.macro, hf.silent.add hg.silent, by rw [star_add, hf.real, hg.real]⟩

theorem TSlow.coeff (hf : TSlow w f) (h : ∀ i, ∃ c : 𝓒, g i = c • f i) : TSlow w g := by
  intro i; obtain ⟨c, hc⟩ := h i; rw [hc]; exact (hf i).smul _
theorem ZSlow.coeff (hf : ZSlow w f) (h : ∀ i, ∃ c : 𝓒, g i = c • f i) : ZSlow w g := by
  intro i; obtain ⟨c, hc⟩ := h i; rw [hc]; exact (hf i).smul _
theorem Core.coeff (hf : Core w f) (h : ∀ i, ∃ c : 𝓒, g i = c • f i) : Core w g := by
  intro i x hx hg
  obtain ⟨c, hc⟩ := h i
  exact hf i x hx fun he => hg (by rw [hc, TrigonometricField.smul_apply, he, smul_zero])

theorem Silent.coeff (hf : Silent f) (h : ∀ i, ∃ c : 𝓒, g i = c • f i) : Silent g := by
  intro i; obtain ⟨c, hc⟩ := h i; rw [hc]; exact (hf i).smul _
theorem Macro.coeff (hf : Macro w f) (h : ∀ i, ∃ c : 𝓒, g i = c • f i) : Macro w g :=
  ⟨hf.t.coeff h, hf.z.coeff h, hf.core.coeff h⟩

-- Specializations of `.coeff` with uniform names
-- For all the local macros we want direct capture: they refer to the
-- namespaces and section variables in scope here.
set_option hygiene false in
local macro "derive_coeff " ns:ident P:term : command =>
  `(namespace $ns
    theorem csmul (hf : $P f) (c : 𝓒) : $P (c • f) := hf.coeff fun _ => ⟨_, rfl⟩

    theorem smul (hf : $P f) (c : 𝓡) : $P (c • f) :=
      algebraMap_smul 𝓒 c f ▸ hf.csmul (algebraMap 𝓡 𝓒 c)

    theorem scale (hf : $P f) {a : Label → 𝓒} {r : ℝ} (ha : ∀ i, ‖a i‖ ≤ r) :
        $P (Pack.scale a ha f) := hf.coeff fun _ => ⟨_, rfl⟩

    theorem da (hf : $P f) : $P (da f) := hf.scale _
    theorem boost (hf : $P f) : $P (boost f) := hf.scale _
    theorem relax (hf : $P f) : $P (relax f) := hf.scale _

    theorem part (hf : $P f) (p : Label → Prop) : $P (f.part p) :=
      hf.coeff (part_coeff p f)

    theorem mean (hf : $P f) : $P (mean f) := hf.part _
    theorem pane (hf : $P f) : $P (pane f) := hf.part _
    theorem kp (hf : $P f) : $P (kp f) := hf.part _
  end $ns)

derive_coeff TSlow (TSlow w)
derive_coeff ZSlow (ZSlow w)
derive_coeff Core (Core w)
derive_coeff Silent Silent
derive_coeff Macro (Macro w)

theorem Good.smul (hf : Good w f) (c : 𝓡) : Good w (c • f) :=
  ⟨hf.macro.smul _, hf.silent.smul _, by rw [star_smul, hf.real, star_trivial]⟩

theorem Good.scale (hf : Good w f) {a : Label → 𝓒} {r : ℝ} (ha : ∀ i, ‖a i‖ ≤ r)
    (hs : ∀ i, a (-i) = star (a i)) : Good w (Pack.scale a ha f) :=
  ⟨hf.macro.scale _, hf.silent.scale _, by rw [star_scale _ _ hs, hf.real]⟩

theorem Good.part (hf : Good w f) {p : Label → Prop} (hs : ∀ i, p (-i) ↔ p i) :
    Good w (f.part p) :=
  ⟨hf.macro.part _, hf.silent.part _, by rw [star_part _ hs, hf.real]⟩

theorem Good.da (hf : Good w f) : Good w (da f) :=
  ⟨hf.macro.da, hf.silent.da, by rw [← da_star, hf.real]⟩
theorem Good.boost (hf : Good w f) : Good w (boost f) :=
  ⟨hf.macro.boost, hf.silent.boost, by rw [← boost_star, hf.real]⟩
theorem Good.relax (hf : Good w f) : Good w (relax f) :=
  ⟨hf.macro.relax, hf.silent.relax, by rw [← relax_star, hf.real]⟩
theorem Good.mean (hf : Good w f) : Good w (mean f) :=
  ⟨hf.macro.mean, hf.silent.mean, by rw [← mean_star, hf.real]⟩
theorem Good.pane (hf : Good w f) : Good w (pane f) :=
  ⟨hf.macro.pane, hf.silent.pane, by rw [← pane_star, hf.real]⟩
theorem Good.kp (hf : Good w f) : Good w (kp f) :=
  ⟨hf.macro.kp, hf.silent.kp, by rw [← kp_star, hf.real]⟩

set_option hygiene false in
local macro "derive_add_ops " ns:ident P:term : command =>
  `(namespace $ns
    theorem neg (hf : $P f) : $P (-f) := neg_one_smul 𝓡 f ▸ hf.smul (-1)
    theorem sub (hf : $P f) (hg : $P g) : $P (f - g) := by
      rw [sub_eq_add_neg]; exact hf.add hg.neg

    theorem sum {ι : Type*} {f : ι → Packet b} {s : Finset ι} (hf : ∀ i ∈ s, $P (f i)) :
        $P (∑ i ∈ s, f i) :=
      Finset.sum_induction _ _ (fun _ _ hf => hf.add) .zero hf
  end $ns)

derive_add_ops TSlow (TSlow w)
derive_add_ops ZSlow (ZSlow w)
derive_add_ops Core (Core w)
derive_add_ops Silent Silent
derive_add_ops Macro (Macro w)
derive_add_ops Good (Good w)

/-! ## Support and single carriers -/

variable {x : X} {i : Label}

theorem Core.eq_zero (hf : Core w f) (hx : x ∈ b.dom)
    (h : ‖B‖ < ‖z x‖ * ‖w.κ i‖) : f i x = 0 :=
  core_iff.mp hf i _ hx h

theorem Core.κ_far (hc : Core w f) (hx : x ∈ b.dom) (h : ‖B‖ < ‖z x‖) (he : f i x ≠ 0) :
    w.κ i = 0 :=
  by_contra fun hn => he (hc.eq_zero hx (h.trans_le
    (le_mul_of_one_le_right (norm_nonneg _) (Width.one_le_norm_κ hn))))

theorem Core.low_far (hc : Core w f) (hx : x ∈ b.dom) (h : ‖B‖ < ‖z x‖) (he : f i x ≠ 0) :
    i.low := by
  by_contra hn
  have big := w.one_lt_norm_κ hn
  exact big.not_ge (by rw [hc.κ_far hx h he, norm_zero]; exact zero_le_one)

theorem Core.outer (hf : Core .narrow f) (hi : i ≠ 0) (hx : x ∈ b.dom)
    (h : ‖B‖ < ‖z x‖) : f i x = 0 :=
  by_contra fun he => hi (Label.k_eq_zero.mp (hf.κ_far hx h he))

theorem Core.short (hf : Core w f) (hi : Label.isK i) (hx : x ∈ b.dom)
    (h : ‖B‖ / ‖K‖ < ‖z x‖) : f i x = 0 := by
  apply hf.eq_zero hx
  rw [w.norm_κ_eq hi.not_low, hi.norm_k]
  exact (div_lt_iff₀ (Zone.rp.trans Zone.rho_lt_K)).mp h

variable {u : TrigonometricField b}

theorem TSlow.single (hu : TrigonometricField.TSlow w i u) : TSlow w (Pack.single i u) :=
  Pack.single_coeff (TrigonometricField.TSlow w) (fun _ => .zero) hu

theorem ZSlow.single (hu : TrigonometricField.ZSlow w i u) : ZSlow w (Pack.single i u) :=
  Pack.single_coeff (TrigonometricField.ZSlow w) (fun _ => .zero) hu

theorem Core.single
    (hu : ∀ x ∈ b.dom, u x ≠ 0 → ‖z x‖ * ‖w.κ i‖ ≤ ‖B‖) :
    Core w (Pack.single i u) :=
  Pack.single_coeff
    (fun i (u : TrigonometricField b) => ∀ x ∈ b.dom, u x ≠ 0 → ‖z x‖ * ‖w.κ i‖ ≤ ‖B‖)
    Core.zero hu

theorem Core.single_zero : Core w (Pack.single 0 u) :=
  single fun _ _ _ => by simpa using norm_nonneg B

theorem Silent.single (hu : TrigonometricField.Silent u) : Silent (Pack.single i u) :=
  Pack.single_coeff (fun _ => TrigonometricField.Silent) (fun _ => .zero) hu

theorem Macro.single (ht : TrigonometricField.TSlow w i u) (hz : TrigonometricField.ZSlow w i u)
    (hc : ∀ x ∈ b.dom, u x ≠ 0 → ‖Frame.z x‖ * ‖w.κ i‖ ≤ ‖B‖) :
    Macro w (Pack.single i u) :=
  ⟨.single ht, .single hz, .single hc⟩

theorem Macro.single_zero (ht : u.Rate et (fun _ => w.tRate))
    (hz : u.Rate ez (fun x => eRate w (Frame.t x) (Frame.z x))) : Macro w (Pack.single 0 u) :=
  ⟨.single (TrigonometricField.tSlow_zero.mpr ht), .single
    (TrigonometricField.zSlow_zero.mpr hz), .single_zero⟩

theorem Good.single_zero (ht : u.Rate et (fun _ => w.tRate))
    (hz : u.Rate ez (fun x => eRate w (Frame.t x) (Frame.z x)))
    (he : TrigonometricField.Silent u) (hr : star u = u) :
    Good w (Pack.single 0 u) :=
  ⟨.single_zero ht hz, .single he, Pack.real_single hr⟩

theorem TSlow.one : TSlow w (1 : Packet b) := single TrigonometricField.TSlow.one
theorem ZSlow.one : ZSlow w (1 : Packet b) := single TrigonometricField.ZSlow.one
theorem Core.one : Core w (1 : Packet b) := single_zero
theorem Macro.one : Macro w (1 : Packet b) := ⟨.one, .one, .one⟩

/-! ## Only label zero at large axial distances -/

namespace Core

theorem ev_far (hc : Core .narrow f) {x} (hx : x ∈ b.dom) (hz : ‖B‖ < ‖Frame.z x‖) :
    ev x f = Pack.single 0 (f 0 x) := by
  apply Pack.ext
  intro i
  obtain rfl | hi := eq_or_ne i 0
  · exact (Pack.single_self ..).symm
  · exact (hc.outer hi hx hz).trans (Pack.single_of_ne hi _).symm

theorem zero_far (hc : Core .narrow f) (h : Packet.mean f = 0)
    {x} (hx : x ∈ b.dom) (hz : ‖B‖ < ‖Frame.z x‖) : ev x f = 0 := by
  have e : f 0 = 0 :=
    ((mean_apply f 0).trans (ite_eq_left (map_zero _))).symm.trans
      (congrArg (fun p : Packet b => p 0) h)
  simp only [hc.ev_far hx hz, e, TrigonometricField.zero_apply, Pack.single_zero]

theorem da_far (hc : Core .narrow f)
    {x} (hx : x ∈ b.dom) (hz : ‖B‖ < ‖Frame.z x‖) : ev x (Packet.da f) = 0 :=
  hc.da.zero_far (mean_da _) hx hz

end Core

/-! ## Closedness -/

theorem isClosed_core : IsClosed {f : Packet b | Core w f} := by
  simp_rw [core_zeroOn_iff]
  exact Pack.isClosed_coeff _ (fun _ => TrigonometricField.isClosed_zeroOn _)

theorem isClosed_silent : IsClosed {f : Packet b | Silent f} :=
  Pack.isClosed_coeff (fun _ => TrigonometricField.Silent)
    (fun _ => TrigonometricField.isClosed_silent)

theorem macro_iff : Macro w f ↔ TSlow w f ∧ ZSlow w f ∧ Core w f :=
  ⟨fun h => ⟨h.t, h.z, h.core⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

theorem good_iff : Good w f ↔ Macro w f ∧ Silent f ∧ star f = f :=
  ⟨fun h => ⟨h.macro, h.silent, h.real⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

section
variable [Panel b]

theorem isClosed_tSlow : IsClosed {f : Packet b | TSlow w f} :=
  Pack.isClosed_coeff _ (TrigonometricField.isClosed_tSlow w)

theorem isClosed_zSlow : IsClosed {f : Packet b | ZSlow w f} :=
  Pack.isClosed_coeff _ (TrigonometricField.isClosed_zSlow w)

theorem isClosed_macro : IsClosed {f : Packet b | Macro w f} := by
  simp_rw [macro_iff]
  exact isClosed_tSlow.inter (isClosed_zSlow.inter isClosed_core)

theorem isClosed_good : IsClosed {f : Packet b | Good w f} := by
  simp_rw [good_iff]
  exact isClosed_macro.inter (isClosed_silent.inter (isClosed_eq continuous_star continuous_id))
end

section
variable {ι : Type*} {f : ι → Packet b}
theorem TSlow.tsum [Panel b] (hf : ∀ i, TSlow w (f i)) : TSlow w (∑' i, f i) :=
  tsum_induction .zero (fun _ _ h => h.add) isClosed_tSlow hf
theorem ZSlow.tsum [Panel b] (hf : ∀ i, ZSlow w (f i)) : ZSlow w (∑' i, f i) :=
  tsum_induction .zero (fun _ _ h => h.add) isClosed_zSlow hf
theorem Core.tsum (hf : ∀ i, Core w (f i)) : Core w (∑' i, f i) :=
  tsum_induction .zero (fun _ _ h => h.add) isClosed_core hf
theorem Silent.tsum (hf : ∀ i, Silent (f i)) : Silent (∑' i, f i) :=
  tsum_induction .zero (fun _ _ h => h.add) isClosed_silent hf
theorem Macro.tsum [Panel b] (hf : ∀ i, Macro w (f i)) : Macro w (∑' i, f i) :=
  tsum_induction .zero (fun _ _ h => h.add) isClosed_macro hf
theorem Good.tsum [Panel b] (hf : ∀ i, Good w (f i)) : Good w (∑' i, f i) :=
  tsum_induction .zero (fun _ _ h => h.add) isClosed_good hf
end

/-! ## Algebra operations -/

theorem Core.star (hf : Core w f) : Core w (star f) := by
  intro i x hx h
  rw [Pack.star_apply, TrigonometricField.star_apply] at h
  simpa only [map_neg, norm_neg] using hf (-i) x hx (fun he => h (by rw [he, star_zero]))

theorem Core.mul (hf : Core w f) (hg : Core w g) : Core w (f * g) := by
  apply core_iff.mpr
  intro i x hx h
  apply mul_at_zero
  rintro j l rfl
  by_contra h'
  obtain ⟨hu, hv⟩ := mul_ne_zero_iff.mp h'
  rw [map_add] at h
  refine h.not_ge ((mul_le_mul_of_nonneg_left
    (IsUltrametricDist.norm_add_le_max ..) (norm_nonneg _)).trans ?_)
  rw [mul_max_of_nonneg _ _ (norm_nonneg _)]
  exact max_le (hf _ _ hx hu) (hg _ _ hx hv)

theorem Silent.star (hf : Silent f) : Silent (star f) :=
  fun i => (hf (-i)).star

theorem Silent.mul_right (hf : Silent f) (g : Packet b) : Silent (f * g) := by
  intro i x hx he
  exact mul_at_zero fun _ _ _ => by rw [hf _ _ hx he, zero_mul]

theorem Silent.mul_left (hf : Silent f) (g : Packet b) : Silent (g * f) :=
  mul_comm f g ▸ hf.mul_right g

theorem Silent.mul (hf : Silent f) (_hg : Silent g) : Silent (f * g) := hf.mul_right g

theorem Good.star (hf : Good w f) : Good w (star f) := hf.real.symm ▸ hf

section
variable [Panel b]

theorem TSlow.star (hf : TSlow w f) : TSlow w (star f) :=
  fun i => by simpa only [Pack.star_apply, neg_neg] using (hf (-i)).star

theorem TSlow.mul (hf : TSlow w f) (hg : TSlow w g) : TSlow w (f * g) := by
  intro i
  refine Pack.mul_apply_mem .zero (fun _ _ h => h.add) (TrigonometricField.isClosed_tSlow w i) ?_
  rintro j k rfl; exact (hf j).mul (hg k)

theorem ZSlow.star (hf : ZSlow w f) : ZSlow w (star f) :=
  fun i => by simpa only [Pack.star_apply, neg_neg] using (hf (-i)).star

theorem ZSlow.mul (hf : ZSlow w f) (hg : ZSlow w g) : ZSlow w (f * g) := by
  intro i
  refine Pack.mul_apply_mem .zero (fun _ _ h => h.add) (TrigonometricField.isClosed_zSlow w i) ?_
  rintro j k rfl; exact (hf j).mul (hg k)

theorem Macro.star (hf : Macro w f) : Macro w (star f) :=
  ⟨hf.t.star, hf.z.star, hf.core.star⟩

theorem Macro.mul (hf : Macro w f) (hg : Macro w g) : Macro w (f * g) :=
  ⟨hf.t.mul hg.t, hf.z.mul hg.z, hf.core.mul hg.core⟩

theorem Good.mul_right (hf : Good w f) (hg : Macro w g) (hr : Star.star g = g) : Good w (f * g) :=
  ⟨hf.macro.mul hg, hf.silent.mul_right g, by rw [star_mul', hf.real, hr]⟩

theorem Good.mul_left (hf : Good w f) (hg : Macro w g) (hr : Star.star g = g) : Good w (g * f) :=
  mul_comm f g ▸ hf.mul_right hg hr

theorem Good.mul (hf : Good w f) (hg : Good w g) : Good w (f * g) := hf.mul_right hg.macro hg.real
end

theorem Macro.pow [Panel b] (hf : Macro w f) (n : ℕ) : Macro w (f^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul hf

theorem Silent.pow (hf : Silent f) {n : ℕ} (h : n ≠ 0) : Silent (f^n) := by
  cases n with
  | zero => contradiction
  | succ n => rw [pow_succ]; exact hf.mul_left _

theorem Good.pow [Panel b] (hf : Good w f) {n : ℕ} (h : n ≠ 0) : Good w (f^n) :=
  ⟨hf.macro.pow n, hf.silent.pow h, by rw [star_pow, hf.real]⟩

/-! ## Derivatives and reductions -/

theorem Core.pd (hf : Core w f) (v : X) : Core w (pd v f) :=
  core_zeroOn_iff.mpr fun i => (core_zeroOn_iff.mp hf i).pd
    (isOpen_lt continuous_const (z.continuous.norm.mul continuous_const)) _

theorem Silent.pd (hf : Silent f) (v : X) : Silent (pd v f) :=
  fun i => (hf i).pd v

set_option hygiene false in
local macro "derive_pd " ns:ident P:term : command =>
  `(namespace $ns
    theorem dt (hf : $P f) : $P (dt f) := hf.pd _
    theorem dz (hf : $P f) : $P (dz f) := hf.pd _

    theorem red (hf : $P f) : $P (red f) := by
      rw [red_eq]; exact hf.mean.dz.relax.add hf.pane

    theorem gz (hf : $P f) : $P (gz f) := by
      rw [gz_eq]; exact hf.mean.boost.add hf.pane.dz
  end $ns)

derive_pd Core (Core w)
derive_pd Silent Silent

variable [Panel b]

theorem TSlow.pd (hf : TSlow w f) (v : X) : TSlow w (pd v f) := fun i => (hf i).pd v
theorem ZSlow.pd (hf : ZSlow w f) (v : X) : ZSlow w (pd v f) := fun i => (hf i).pd v

theorem Macro.pd (hf : Macro w f) (v : X) : Macro w (pd v f) :=
  ⟨hf.t.pd v, hf.z.pd v, hf.core.pd v⟩

theorem Good.pd (hf : Good w f) (v : X) : Good w (pd v f) :=
  ⟨hf.macro.pd v, hf.silent.pd v, by rw [← pd_star, hf.real]⟩

derive_pd TSlow (TSlow w)
derive_pd ZSlow (ZSlow w)
derive_pd Macro (Macro w)
derive_pd Good (Good w)

theorem Macro.inverse (hf : Macro w f) (h : ‖f - 1‖ < 1) :
    Macro w (Ring.inverse f) := by
  rw [norm_sub_rev] at h
  have he := (hasSum_geom_series_inverse (1 - f) h).tsum_eq
  rw [sub_sub_cancel] at he
  rw [← he]
  exact tsum fun n => (one.sub hf).pow n

/-! ## Changing width -/

omit [Panel b] in
theorem TSlow.widen (hf : TSlow .narrow f) : TSlow w f :=
  fun i => (hf i).widen

omit [Panel b] in
theorem Core.widen (hf : Core .narrow f) : Core w f :=
  fun i x hx ne => (mul_le_mul_of_nonneg_left (w.norm_κ_le_k i) (norm_nonneg _)).trans
    (hf i x hx ne)

theorem ZSlow.widen (hf : ZSlow .narrow f) (hc : Core .narrow f) : ZSlow w f :=
  fun i => (hf i).widen (fun hi _ => hc.outer hi)

theorem Macro.widen (hf : Macro .narrow f) : Macro w f :=
  ⟨hf.t.widen, hf.z.widen hf.core, hf.core.widen⟩

theorem Good.widen (hf : Good .narrow f) : Good w f :=
  ⟨hf.macro.widen, hf.silent, hf.real⟩

theorem Macro.wide (hf : Macro w f) : Macro .wide f := by
  cases w
  · exact hf.widen
  · exact hf

theorem Good.wide (hf : Good w f) : Good .wide f :=
  ⟨hf.macro.wide, hf.silent, hf.real⟩

end Packet

/-! ## Vanishing in the earlier era -/

namespace TrigonometricField

/-- Vanishing propagates to displacements smaller than the symbol radius. -/
theorem zero_near {f : TrigonometricField b} {x v : X} {s r : 𝓡} {A : ℝ}
    (hx : f =ᶠ[𝓝 x] fun _ => 0)
    (hseg : ∀ t : 𝓡, x + t • v ∈ b.dom)
    (h : ∀ t : 𝓡, TrigonometricField.RateAt v ‖r‖ f (x + t • v) A)
    (hr : r ≠ 0) (hs : ‖s‖ * ‖r‖ < 1) : f (x + s • v) = 0 := by
  have := b.model
  rw [show s • v = (s * r) • r⁻¹ • v by rw [smul_smul, mul_inv_cancel_right₀ hr]]
  rw [← norm_mul] at hs
  refine f.reg.zero_taylor_open b.isOpen hs
    (fun _ _ => by rw [smul_smul]; exact hseg _) (A := A) ?_ (fun _ => cds_zero_near hx _)
  intro t _ n
  rw [smul_smul, ← TrigonometricField.pdn_apply _ _ _ (hseg _)]
  simpa only [norm_inv, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hr), one_pow, mul_one] using
    (h (t * r⁻¹)).smul_dir r⁻¹ n

open HarmonicTransfer.Frame

/-- An envelope supported in the short core vanishes during the earlier era. -/
theorem ZSlow.zero_short_era [Frame X] [Panel b] {f : TrigonometricField b} {i : Label}
    (hf : TrigonometricField.ZSlow .narrow i f)
    (h : ∀ x ∈ b.dom, ‖B‖ / ‖K‖ < ‖z x‖ → f x = 0)
    {x : X} (hx : x ∈ b.dom) (ht : Era (t x)) : f x = 0 := by
  rcases lt_or_ge (‖B‖ / ‖K‖) ‖z x‖ with he | he
  · exact h _ hx he
  let g := TrigonometricField.zenv .narrow i f
  rw [← norm_eq_zero, ← TrigonometricField.norm_zenv_apply .narrow i, norm_eq_zero]
  -- Start in the open region where the envelope vanishes; propagate back to x.
  let y := setZ x K
  have hy : y ∈ b.dom := Panel.setZ_dom hx
  have far : ‖B‖ / ‖K‖ < ‖K‖ := by tfast
  have hg : g =ᶠ[𝓝 y] fun _ => 0 := by
    have hop : IsOpen {x : X | ‖B‖ / ‖K‖ < ‖z x‖} :=
      isOpen_lt continuous_const z.continuous.norm
    have hy' : ‖B‖ / ‖K‖ < ‖z y‖ := by rwa [z_setZ]
    filter_upwards [hop.mem_nhds hy', b.isOpen.mem_nhds hy] with y hy' hy
    rw [TrigonometricField.zenv_apply _ _ _ hy, h y hy hy', mul_zero]
  let s := z x - K
  have hs : ‖s‖ ≤ ‖K‖ := um_sub (he.trans far.le) le_rfl
  have hseg (u : 𝓡) := Panel.step_ez_mem hy u
  have hyx : y + s • ez = x := by simp [y, s, setZ, add_assoc, ← add_smul]
  rw [← hyx]
  obtain ⟨A, hA⟩ := hf.era
  refine zero_near (A := A) (r := eraR) hg hseg ?_ (by tfast)
    ((mul_le_mul_of_nonneg_right hs (norm_nonneg _)).trans_lt (by tfast))
  intro u
  simpa only [map_add, map_smul, t_ez, smul_zero, add_zero, show t y = t x from t_setZ ..,
    ht.rate] using hA _ (hseg u)

end TrigonometricField

open HarmonicTransfer.Frame

theorem Packet.Macro.zero_k_era [Frame X] [Panel b] {f : Packet b} {i : Label}
    (hf : Macro .narrow f) (hi : i.isK) {x : X}
    (hx : x ∈ b.dom) (ht : Era (Frame.t x)) : f i x = 0 :=
  TrigonometricField.ZSlow.zero_short_era (hf.z i) (fun _ => hf.core.short hi) hx ht

/-! ## The clock -/

namespace PacketClock

variable [Frame X]

/-- The time coordinate as a field. -/
def clock (b : Tile X) := TrigonometricField.build b fun x => Frame.t x

variable [Panel b]

theorem clock_apply {x} (hx : x ∈ b.dom) : clock b x = Frame.t x :=
  TrigonometricField.build_apply
    (Tile.fits_linear ⟨‖emissionTimescale‖, fun _ hy => Time.norm_le (Panel.t_dom hy)⟩) hx

variable (b)

theorem norm_clock : ‖clock b‖ ≤ ‖emissionTimescale‖ :=
  TrigonometricField.norm_le fun _ hx => by
    rw [clock_apply hx, norm_algebraMap']
    exact Time.norm_le (Panel.t_dom hx)

theorem pd_clock (v) : TrigonometricField.pd v (clock b) = TrigonometricField.const (Frame.t v) :=
  TrigonometricField.pd_linear _ _ (fun _ => clock_apply) v

theorem clock_t : TrigonometricField.Rate Frame.et (fun _ => ‖sig‖) (clock b) := by
  apply TrigonometricField.Rate.of_pd (a := ‖sig‖) (by tfast) (fun _ _ => le_rfl)
  rw [pd_clock]
  exact .const (fun _ _ => norm_nonneg _) _

theorem pd_zero {v} (hv : Frame.t v = 0) : TrigonometricField.pd v (clock b) = 0 := by
  rw [pd_clock, hv, map_zero]
  rfl

theorem star_clock : star (clock b) = clock b :=
  TrigonometricField.ext fun _ hx => by simp [clock_apply hx]

theorem clock_macro (w) : Packet.Macro w (Pack.single 0 (clock b)) := by
  apply Packet.Macro.widen
  exact .single_zero (clock_t b)
    (.of_pd_eq_zero (fun _ _ => (eRate_pos ..).le) (pd_zero b Frame.t_ez))

end PacketClock

end OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
