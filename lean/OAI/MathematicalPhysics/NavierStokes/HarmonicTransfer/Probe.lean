module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MemoryGeometry
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MemoryStatement
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CarrierEstimatesAndLabelSeparation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Working with memory probes

Convenience lemmas for probe calculations. A probe hits the right point and
meets the geometric allowance, i.e. can be used to test the packets.

For time/axial derivatives (and especially for the derivative along the
prototype), perturb each test probe at the target point in that direction.
On the free path both phase coordinates and the demodulation factor are
constant. This keeps free derivatives inexpensive even under full heating.

The resulting estimates include a cap check for transferring between tiles
at seams.
-/

open OAI.Analysis AsymptoticField
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Memory
open AsymptoticField Filter Set Topology
open scoped FastPack

variable [Scale] {c : Chart} {a : Atlas}
variable {E : Type} {E₀ : ℕ → Type}
  [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {x : TZYQ} {D : Set E} {u : E} {g : E → TZYQ}

namespace Chart

/-- Plain probe. -/
structure Path (c : Chart) (x : TZYQ) (D : Set E) (g : E → TZYQ) (u : E) : Prop where
  hit : g u = x
  map : PositiveOrderJetBound D g u (c.dirQ x)

/-- Memory probe. -/
structure Probe (c : Chart) (a : Atlas) (x : TZYQ)
    (D : Set E) (g : E → TZYQ) (u : E) : Prop extends Path c x D g u, Allowed c a x D g u

namespace Path
variable (h : c.Path x D g u)
include h

lemma reg : RegularAt g u := h.map.reg

lemma tendsto : Tendsto g (𝓝 u) (𝓝 x) := h.hit ▸ h.reg.diff.continuousAt

lemma t : CJetOffset D (fun e => (g e).1.1.1) u (c.τ x.1.1.1)⁻¹ :=
  h.map.fst.fst.fst.toOffset (inv_nonneg.mpr (c.τ_pos _).le)

lemma z : CJetOffset D (fun e => (g e).1.1.2) u (c.ζ x.1.1)⁻¹ :=
  h.map.fst.fst.snd.toOffset (inv_nonneg.mpr (c.ζ_pos _).le)

lemma y : CJetOffset D (fun e => (g e).1.2) u c.y :=
  h.map.fst.snd.toOffset c.y_pos.le

lemma q : CJetOffset D (fun e => (g e).2) u c.B⁻¹ :=
  h.map.snd.toOffset (inv_nonneg.mpr c.B_pos.le)

lemma jet_t : JetBound D (fun e => (g e).1.1.1) u (c.S x.1.1.1) :=
  (h.t.mono (c.inv_τ_le _)).cjet
    (by rw [h.hit]; exact c.norm_le_S _)

lemma norm_q (hx : x.2 ∈ qBand.dom) : ‖(g u).2‖ = 1 :=
  h.hit ▸ norm_of_mem_qBand hx

lemma jet_q (hx : x.2 ∈ qBand.dom) :
    JetBound D (fun e => (g e).2) u 1 :=
  (h.q.mono c.inv_B_le).cjet (h.norm_q hx).le

lemma inv_q (hx : x.2 ∈ qBand.dom) :
    JetBound D (fun e => (g e).2⁻¹) u 1 := by
  have h0 : (g u).2 ≠ 0 := norm_pos_iff.mp (by rw [h.norm_q hx]; norm_num)
  simpa only [h.norm_q hx, inv_one] using (h.jet_q hx).inv h0 (h.norm_q hx).ge

omit h in
lemma v_gain (a : Atlas) {p : E → 𝓡} {r : ℝ} (hp : CJetOffset D p u r)
    (hu : p u ∈ qBand.dom) (hr : 0 < r) (hr' : r ≤ 1) :
    CJetOffset D (fun e => a.v (p e)) u (r * max 1 ‖a.v (p u)‖) := by
  have hv := (a.jet _ hu).map.shrink_ball hr hr'
  rw [mul_one] at hv
  exact (hv.toOffset (by positivity)).comp_ball hp

lemma v (a : Atlas) (hx : x.2 ∈ qBand.dom) :
    CJetOffset D (fun e => a.v (g e).2) u (c.B⁻¹ * max 1 ‖a.v x.2‖) := by
  simpa only [h.hit] using v_gain a h.q (h.hit ▸ hx)
    (inv_pos.mpr c.B_pos) c.inv_B_le

lemma jet_v (a : Atlas) (hx : x.2 ∈ qBand.dom) :
    JetBound D (fun e => a.v (g e).2) u (max 1 ‖a.v x.2‖) :=
  ((h.v a hx).mono (mul_le_of_le_one_left (by positivity)
    c.inv_B_le)).cjet (h.hit ▸ le_max_right ..)

end Path

variable {F : Type} {F₀ : ℕ → Type}
  [Model F F₀] [NormedAddCommGroup F] [NormedSpace 𝓡 F]
  {D' : Set F} {w : F → E} {v : F}

lemma Path.comp [ModelVectorSpace E E₀] (h : c.Path x D g (w v))
    (hw : PositiveOrderJetBound D' w v D) :
    c.Path x D' (fun y => g (w y)) v where
  hit := h.hit
  map := ((((h.t.comp hw).toMap.prod (h.z.comp hw).toMap).prod
    (h.y.comp hw).toMap).prod (h.q.comp hw).toMap)

namespace Probe

lemma of_allow (he : g u = x) (h : c.Allowed a x D g u) :
    c.Probe a x D g u := ⟨⟨he, h.map⟩, h.cool, h.hot⟩

lemma comp [ModelVectorSpace E E₀] (h : c.Probe a x D g (w v)) (hw : PositiveOrderJetBound D' w v D) :
    c.Probe a x D' (fun y => g (w y)) v where
  toPath := h.toPath.comp hw
  cool hs hc := (h.cool hs hc).comp hw
  hot hh := (h.hot hh).comp hw

lemma const : c.Probe a x D (fun _ => x) u where
  hit := rfl
  map := .const _ (c.dirQ_zero x)
  cool _ _ := (CJetOffset.const _).mono (div_nonneg (c.width_pos _ _).le c.B_pos.le)
  hot _ := (CJetOffset.const _).mono (inv_nonneg.mpr (norm_nonneg _))

end Probe

end Chart
end HarmonicTransfer.Memory

namespace HarmonicTransfer.Key.Sees

open AsymptoticField Memory

variable [Scale] {c : Chart} {a : Atlas} {x : TZYQ}
  {F : Type} {F₀ : ℕ → Type}
  [Model F F₀] [NormedAddCommGroup F] [NormedSpace 𝓡 F]
  {f : TZYQ → F} {m : ℝ}

lemma probe {E : Type} {E₀ : ℕ → Type}
    [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
    [FiniteDimensional 𝓡 E] {D : Set E} {g : E → TZYQ} {u : E}
    (hf : (c.key a x).Sees f m) (hD : 0 ∈ D) (hg : c.Probe a x D g u) :
    JetBound D (fun e => f (g e)) u m :=
  hf.jet hD hg.reg hg.hit hg.toAllowed

lemma of_probe (hr : RegularAt f x)
    (h : ∀ {E : Type} {E₀ : ℕ → Type}
      [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
      [FiniteDimensional 𝓡 E] {D : Set E} {g : E → TZYQ} {u : E},
      0 ∈ D → c.Probe a x D g u → JetBound D (fun e => f (g e)) u m) :
    (c.key a x).Sees f m where
  reg := hr
  norm := (h (u := (0:𝓡)) (Set.mem_univ _) .const).norm
  jet hD _ he ha := h hD (.of_allow he ha)

end HarmonicTransfer.Key.Sees

namespace HarmonicTransfer.Asymptotic
open Filter Set Topology

variable [Scale] {E : Type} {E₀ : ℕ → Type}
    [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]

/-- Vanishing directional jets are preserved by an arbitrary regular
multiplier (no jet-growth requirement). -/
lemma CJet.mul_left_flat {f g : E → 𝓒} {u : E} {D : Set E}
    (hf : JetBound D f u 0) (hg : RegularAt g u) :
    JetBound D (fun e => g e * f e) u 0 := by
  refine ⟨hg.mul hf.reg, fun vs hv => ?_⟩
  rw [norm_le_zero_iff]
  induction vs using List.reverseRecOn generalizing g f with
  | nil =>
    have hf0 : f u = 0 := norm_le_zero_iff.mp hf.norm
    rw [cds_nil, hf0, mul_zero]
  | append_singleton vs v ih =>
    have hv' := hf.cd (hv v (by simp))
    rw [cds_append, cds_singleton]
    have he : AsymptoticField.dirDerivWithin univ v (fun e => g e * f e) =ᶠ[𝓝 u]
        (fun e => AsymptoticField.dirDerivWithin univ v g e * f e +
          g e * AsymptoticField.dirDerivWithin univ v f e) := by
      filter_upwards [hg.eventually, hf.reg.eventually] with e he he' using
        he.cdr.dirDerivWithin_mul he'.cdr v
    have hvs : ∀ d ∈ vs, d ∈ D := fun d hd => hv d (List.mem_append_left _ hd)
    rw [cds_congr_nhds he,
      ((hg.cd v).mul hf.reg).cdr.cds_add (hg.mul hv'.reg).cdr,
      ih hf (hg.cd v) hvs, ih hv' hg hvs, add_zero]

end HarmonicTransfer.Asymptotic

namespace HarmonicTransfer.Memory
open AsymptoticField Filter Set Topology
open scoped FastPack

variable [Scale] {c : Chart} {a : Atlas}
variable {E : Type} {E₀ : ℕ → Type}
  [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {x : TZYQ} {D : Set E} {u : E} {g : E → TZYQ}

namespace Chart

variable {L R H : ℝ}

namespace Path

/-- A direct (non-tangential) test on a stripe. -/
lemma jet_A (h : c.Path x D g u) (hs : x.2 ∈ a.stripe)
    (ht : CJetOffset D (fun e => (g e).1.1.1) u L)
    (hz : CJetOffset D (fun e => (g e).1.1.2) u H)
    (hq : CJetOffset D (fun e => (g e).2) u R) (hR : R ≤ 1)
    (ht' : L * ‖a.μ‖ ≤ H)
    (hq' : c.S x.1.1.1 * (R * ‖a.μ‖) ≤ H) :
    CJetOffset D (a.A ∘ g) u H := by
  have hv : CJetOffset D (fun e => a.v (g e).2) u (R * ‖a.μ‖) := by
    rw [mul_comm]
    exact ((hq.const_mul _).add_const _).congr
      ((a.affine _ hs).comp_tendsto (continuous_snd.continuousAt.tendsto.comp h.tendsto))
  refine (hz.sub (ht.mul hv)).mono (max_le le_rfl (max_le ?_ ?_))
  · rw [h.hit]
    refine le_trans (mul_le_mul_of_nonneg_left
      (max_le (mul_le_of_le_one_left (norm_nonneg _) hR) (a.v_stripe hs)) ht.nonneg) ht'
  · rw [h.hit]
    exact le_trans (mul_le_mul_of_nonneg_right (c.norm_le_S _) hv.nonneg) hq'

lemma jet_branch (h : c.Path x D g u) (hx : x.2 ∈ qBand.dom)
    (hA : CJetOffset D (a.A ∘ g) u H)
    (hq : CJetOffset D (fun e => (g e).2) u R) (hR : R ≤ 1)
    (hb : ‖c.bar (a.A x)‖ * R ≤ H) :
    CJetOffset D (c.branch a x ∘ g) u H := by
  have hp : (g u).2 ≠ 0 := norm_pos_iff.mp (by rw [h.norm_q hx]; norm_num)
  refine ((hA.add_const _).div hq hp (by rwa [h.norm_q hx])).mono ?_
  simpa only [norm_of_mem_qBand hx, inv_one, Function.comp_apply, h.hit, add_sub_cancel,
    one_mul, mul_one] using max_le (le_refl H) hb

/-- Outside the active region, plain probes suffice. -/
lemma exterior (h : c.Path x D g u)
    (he : x.2 ∈ a.stripe → ¬ c.Hot a x ∧ ‖a.μ‖ * c.S x.1.1.1 ≤ c.width a x) :
    c.Probe a x D g u where
  toPath := h
  hot hh := ((he hh.stripe).1 hh).elim
  cool hs _ := by
    obtain ⟨_, ht⟩ := he hs
    have hz := (width_Z hs).trans (max_le ht le_rfl)
    refine h.jet_A hs h.t (h.z.mono ?_) h.q c.inv_B_le ?_ ?_
    · rw [c.inv_ζ]; gcongr; exact c.B_pos.le
    · rw [c.inv_τ, div_mul_eq_mul_div, mul_comm _ ‖a.μ‖]; gcongr; exact c.B_pos.le
    · rw [mul_comm _ ‖a.μ‖, ← mul_assoc, ← div_eq_mul_inv,
        mul_comm (c.S _)]
      gcongr; exact c.B_pos.le

end Path

private lemma partial_jet [ModelVectorSpace E E₀] {f : TZYQ → 𝓒} {m : ℝ}
    (hf : RegularAt f (g u)) (hg : RegularAt g u)
    (hD : 0 ∈ D) (hR : 0 < R) {w : E → 𝓒} {v : E → TZYQ}
    (hj : JetBound (D ×ˢ {d | ‖d‖ ≤ R⁻¹})
      (fun ys : E × 𝓡 => w ys.1 * f (g ys.1 + ys.2 • v ys.1)) (u, 0) m) :
    JetBound D (fun y => w y * dirDerivWithin univ (v y) f (g y)) u (R * m) := by
  have hm : PositiveOrderJetBound D (fun y => (y, (0:𝓡))) u (D ×ˢ {d | ‖d‖ ≤ R⁻¹}) :=
    (PositiveOrderJetBound.id hD subset_rfl).prod (.const _ (by simp [hR.le]))
  rw [mul_comm R]
  refine ((hj.dirDerivWithin_of_cost (0, 1) hR (fun c hc => ⟨by simpa, by simp [hc]⟩)).comp
    (f := fun y => (y, 0)) hm).congr ?_
  filter_upwards [hm.reg.diff.continuousAt.eventually hj.reg.eventually,
    hg.diff.continuousAt.eventually hf.eventually] with y hy hf'
  exact ((hasDerivAt_dirDerivWithin_line hf'.diff (v y)).const_mul (w y)).unique
    (hasDerivAt_dirDerivWithin_right hy.diff)

/-- Differentiate a tested coefficient. Hypothesis: each probe can itself be
perturbed along the differentiation direction by a probe of size
inverse cost, with the weighted demodulation argument moving at unit rate.
For seeing a derivative of the demodulated coefficient one can use this
without any phase (`i=0`). -/
lemma sees_dir {f f' : TZYQ → 𝓒} (i : Label) {m : ℝ}
    (hf : (c.key a x).Sees ((c.key a x).dem i f) m)
    (v : TZYQ → TZYQ)
    (hr : RegularAt f x) (hr' : RegularAt f' x)
    (hd : f' =ᶠ[𝓝 x] (fun y => dirDerivWithin univ (v y) f y))
    (hR : 0 < R)
    (hs : ∀ {E : Type} {E₀ : ℕ → Type}
      [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
      {D : Set E} {g : E → TZYQ} {u : E} {t : E → 𝓡},
      c.Probe a x D g u → t u = 0 → JetBound D t u R⁻¹ →
      let g' y := g y + t y • v (g y)
      c.Probe a x D g' u ∧
      CJetOffset D (fun y => Label.ω i *
        ((c.key a x).phase (g' y) - (c.key a x).phase (g y))) u 1) :
    (c.key a x).Sees ((c.key a x).dem i f') (R * m) := by
  refine .of_probe (((c.key a x).reg_demFactor i).mul hr') ?_
  intro G _ _ _ _ _ _ D g u hD hg
  have hid := PositiveOrderJetBound.id (x := (u, (0:𝓡)))
    (P' := D ×ˢ {d | ‖d‖ ≤ R⁻¹})
    ⟨hD, by simp [hR.le]⟩ subset_rfl
  obtain ⟨hp, hph⟩ := hs (hg.comp (w := Prod.fst) hid.fst) (t := Prod.snd) rfl
    (hid.snd.cjet (by simp [hR.le]))
  have hj := (hph.wave le_rfl).mul (hf.probe ⟨hD, by simp [hR.le]⟩ hp)
  rw [one_mul] at hj
  unfold Key.dem
  refine (partial_jet (hg.hit ▸ hr) hg.reg hD hR
    (v := fun y => v (g y))
    (w := fun y => wave (-(Label.ω i * (c.key a x).phase (g y)))) ?_).congr
      (EventuallyEq.rfl.mul (hd.comp_tendsto hg.tendsto))
  refine hj.congr (Eventually.of_forall fun ys => ?_)
  beta_reduce
  rw [Key.dem, ← mul_assoc, ← wave_add, mul_sub, sub_add_eq_add_sub,
    add_neg_cancel, zero_sub]

end Chart
end HarmonicTransfer.Memory

end

/-! ## Differential rules -/

noncomputable section

namespace HarmonicTransfer.Memory
open AsymptoticField Filter Set Topology Packet
open scoped FastPack

namespace Chart

variable [Scale] {c : Chart} {a : Atlas} {x : TZYQ}

section
variable {E : Type} {E₀ : ℕ → Type}
  [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {D : Set E} {u : E} {g : E → TZYQ}

structure StepsOK (c : Chart) (a : Atlas) (x : TZYQ) (D : Set E) (g : E → TZYQ)
    (u : E) (dt dz : E → 𝓡) : Prop where
  time : JetBound D dt u (c.τ x.1.1.1)⁻¹
  axial : JetBound D dz u (c.ζ x.1.1)⁻¹
  cool : x.2 ∈ a.stripe → ¬ c.Hot a x →
    JetBound D (fun e => dz e - dt e * a.v (g e).2) u (c.width a x / c.B)
  hot : c.Hot a x →
    JetBound D (fun e => dz e - dt e * a.v (g e).2) u ‖K‖⁻¹

lemma mod_small {f : E → 𝓡} (hf : CJetOffset D f u ‖K‖⁻¹) (i : Label) :
    CJetOffset D (fun e => Label.ω i * f e) u 1 :=
  (hf.const_mul _).mono (by
    rw [← div_eq_mul_inv]
    exact (div_le_one (by tfast)).mpr (Label.norm_ω_le _))

lemma shiftOK {dt dz : E → 𝓡} (hg : c.Probe a x D g u)
    (ht : dt u = 0) (hz : dz u = 0)
    (h : c.StepsOK a x D g u dt dz) (i : Label) :
    let g' e : TZYQ := ((((g e).1.1.1 + dt e, (g e).1.1.2 + dz e), (g e).1.2), (g e).2)
    c.Probe a x D g' u ∧
    CJetOffset D (fun e => Label.ω i *
      ((c.key a x).phase (g' e) - (c.key a x).phase (g e))) u 1 := by
  intro g'
  let V e := dz e - dt e * a.v (g e).2
  have he (e) : a.A (g' e) = a.A (g e) + V e := by
    simp only [g', Atlas.A, V]
    ring
  have hb (e) : c.branch a x (g' e) = c.branch a x (g e) + V e * (g e).2⁻¹ := by
    rw [branch, branch, he, add_right_comm, add_div, div_eq_mul_inv (V e)]
  have hj (hh : c.Hot a x) :
      CJetOffset D (fun e => V e * (g e).2⁻¹) u ‖K‖⁻¹ :=
    (((h.hot hh).mul (hg.inv_q hh.dom)).mono (mul_one _).le).toOffset
  constructor
  · refine { hit := by simp [g', ht, hz, hg.hit]
             map := ?_
             cool := ?_
             hot := ?_ }
    · have ht' := (hg.t.add h.time.toOffset).mono (max_le le_rfl le_rfl)
      have hz' := (hg.z.add h.axial.toOffset).mono (max_le le_rfl le_rfl)
      exact ((ht'.toMap.prod hz'.toMap).prod hg.map.fst.snd).prod hg.map.snd
    · exact fun hs hc =>
        (((hg.cool hs hc).add (h.cool hs hc).toOffset).mono (max_le le_rfl le_rfl)).congr
          (Eventually.of_forall he)
    · exact fun hh =>
        (((hg.hot hh).add (hj hh)).mono (max_le le_rfl (by tfast))).congr
          (Eventually.of_forall hb)
  · by_cases hh : c.Hot a x
    · simp only [c.phase_hot _ hh, hb, add_sub_cancel_left]
      exact mod_small (hj hh) i
    · simp only [c.phase_cool _ hh]
      exact (CJetOffset.const _).mono zero_le_one

end

section
variable {b : Tile TZ} [CellCap b] {f f' : b.Qpkt} {m R : ℝ}

lemma horizontal (h : Pays (c.key a x) f m)
    (t z : TZYQ → 𝓡)
    (hd : ∀ i y, y ∈ b.qSlab.dom →
      f' i y = dirDerivWithin univ (((t y, z y), 0), 0) (f i) y)
    (hR : 0 < R)
    (hs : ∀ {E : Type} {E₀ : ℕ → Type}
      [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
      {D : Set E} {g : E → TZYQ} {u : E} {d : E → 𝓡},
      c.Probe a x D g u → JetBound D d u R⁻¹ →
      c.StepsOK a x D g u (fun e => d e * t (g e)) (fun e => d e * z (g e))) :
    Pays (c.key a x) f' (R * m) := by
  have hx : x ∈ b.qSlab.dom := h.mem
  refine ⟨h.mem, fun i => ?_⟩
  rw [mul_assoc]
  refine sees_dir i (h.sees i) (fun y => (((t y, z y), 0), 0))
    ((f i).jet hx).reg ((f' i).jet hx).reg ?_ hR ?_
  · exact eventually_nhds_iff.mpr ⟨_, hd i, b.qSlab.isOpen, hx⟩
  · intro E _ _ _ _ D g u d hg hdu hj
    have H := shiftOK hg (by simp [hdu]) (by simp [hdu]) (hs hg hj) i
    have eq (y : E) :
        g y + d y • (((t (g y), z (g y)), (0:𝓡)), (0:𝓡)) =
        ((((g y).1.1.1 + d y * t (g y), (g y).1.1.2 + d y * z (g y)), (g y).1.2), (g y).2) := by
      ext <;> simp
    simpa only [eq] using H

lemma B_le_width : ‖a.μ‖ * c.B ≤ c.width a x :=
  (mul_le_mul_of_nonneg_left (c.B_le.trans (by tfast : ‖Bc‖ ≤ ‖emissionTimescale‖))
    a.norm_μ_pos.le).trans (c.le_width _ _)

lemma B_le_width' : c.B ≤ c.width a x :=
  (le_mul_of_one_le_left c.B_pos.le a.one_le_norm_μ).trans B_le_width

lemma K_step : ‖K‖⁻¹ * ‖a.μ‖ ≤ c.width a x / c.B :=
  (mul_le_of_le_one_left (norm_nonneg _) (by tfast)).trans
    ((le_div_iff₀ c.B_pos).mpr B_le_width)

lemma dt_bound (h : Pays (c.key a x) f m) :
    Pays (c.key a x) (dt f) (‖K‖ * m) := by
  have ht : c.τ x.1.1.1 ≤ ‖K‖ := (c.τ_lt_one _).le.trans (by tfast)
  have hp := (c.τ_pos _).trans_le ht
  refine horizontal h (fun _ => 1) (fun _ => 0)
    (fun i y hy => TrigonometricField.pd_apply _ _ hy) hp ?_
  intro E _ _ _ _ D g u d hg hd
  simp only [mul_one, mul_zero]
  refine ⟨hd.mono (inv_anti₀ (c.τ_pos _) ht), JetBound.zero
    (inv_nonneg.mpr (c.ζ_pos _).le), ?_, ?_⟩
  · intro hs _
    simp only [zero_sub]
    exact (hd.mul ((hg.jet_v _ (a.stripe_dom hs)).mono
      (max_le a.one_le_norm_μ (a.v_stripe hs)))).neg.mono K_step
  · intro hh
    simp only [zero_sub]
    exact (hd.mul_one_right ((hg.jet_v _ hh.dom).mono (max_le le_rfl hh.speed))).neg

lemma dz_bound (h : Pays (c.key a x) f m)
    (hz : c.ζ x.1.1 ≤ R) (hw : c.B / c.width a x ≤ R)
    (hk : c.Hot a x → ‖K‖ ≤ R) :
    Pays (c.key a x) (dz f) (R * m) := by
  have hp := (c.ζ_pos _).trans_le hz
  refine horizontal h (fun _ => 0) (fun _ => 1)
    (fun i y hy => TrigonometricField.pd_apply _ _ hy) hp ?_
  intro E _ _ _ _ D g u d hg hd
  simp only [mul_one, mul_zero]
  refine ⟨JetBound.zero (inv_nonneg.mpr (c.τ_pos _).le), hd.mono (inv_anti₀ (c.ζ_pos _) hz), ?_, ?_⟩
  · intro _ _
    simp only [zero_mul, sub_zero]
    refine hd.mono ?_
    simpa only [inv_div] using inv_anti₀ (div_pos c.B_pos (c.width_pos _ _)) hw
  · intro hh
    simp only [zero_mul, sub_zero]
    exact hd.mono (inv_anti₀ (by tfast) (hk hh))

public lemma free_dirDerivWithin (f : b.Qpkt) (i : Label) {y} (hy : y ∈ b.qSlab.dom) :
    a.free f i y = dirDerivWithin univ (((1, a.v y.2), 0), 0) (f i) y := by
  rw [a.free_eq f, Atlas.proto, Pack.add_apply, Pack.single_mul_apply, sub_zero,
    TrigonometricField.add_apply, TrigonometricField.mul_apply,
      Atlas.protoFld_apply _ hy, dt, dz, pd_apply, pd_apply,
    TrigonometricField.pd_apply _ _ hy, TrigonometricField.pd_apply _ _ hy]
  have he : (((1, a.v y.2), 0), 0) = (Frame.et + a.v y.2 • Frame.ez : TZYQ) := by
    ext <;> simp [Frame.et_base, Frame.ez_base, Frame.et_prod, Frame.ez_prod]
  unfold dirDerivWithin
  rw [he, map_add, map_smul, Algebra.smul_def]

lemma free_bound (h : Pays (c.key a x) f m)
    (ht : c.τ x.1.1.1 ≤ R) (hz : max 1 ‖a.v x.2‖ * c.ζ x.1.1 ≤ R) :
    Pays (c.key a x) (a.free f) (R * m) := by
  have hp := (c.τ_pos _).trans_le ht
  refine horizontal h (fun _ => 1) (fun y => a.v y.2) (fun i _ => free_dirDerivWithin f i) hp ?_
  intro E _ _ _ _ D g u d hg hd
  simp only [mul_one]
  refine ⟨hd.mono (inv_anti₀ (c.τ_pos _) ht),
    (hd.mul (hg.jet_v _ h.mem.2)).mono ?_, ?_, ?_⟩
  · rwa [inv_mul_le_iff₀ hp, ← div_eq_mul_inv, le_div_iff₀ (c.ζ_pos _)]
  · intro _ _
    simp only [sub_self]
    exact JetBound.zero (div_nonneg (c.width_pos _ _).le c.B_pos.le)
  · intro _
    simp only [sub_self]
    exact JetBound.zero (by tfast)

open Classical in
lemma tomem (h : Pays (c.boxQ x) f m) (a : Atlas) :
    Pays (c.key a x) f m := by
  refine ⟨h.mem, fun i => ?_⟩
  have fjet := h.cjet (c.dirQ_zero x) i
  split at fjet
  · rename_i hi
    rw [Key.dem_low hi, c.weight_low a x i hi, mul_one]
    exact .of_probe fjet.reg fun _ hg => JetBound.comp (by rw [hg.hit]; exact fjet) hg.map
  · have h0 := Asymptotic.CJet.mul_left_flat fjet ((c.key a x).reg_demFactor i)
    exact (Key.Sees.of_probe h0.reg
      (fun _ hg => JetBound.comp (by rw [hg.hit]; exact h0) hg.map)).mono
      (mul_nonneg h.nonneg ((c.key a x).weight.nonneg i))

lemma from_mem (h : Pays (c.key a x) f m)
    (he : x.2 ∈ a.stripe → ¬ c.Hot a x ∧ ‖a.μ‖ * c.S x.1.1.1 ≤ c.width a x) :
    Pays (c.boxQ x) f m := by
  have hx := c.dirQ_zero x
  have hid : c.Path x (c.dirQ x) (fun y => y) x := ⟨rfl, .id hx subset_rfl⟩
  refine ⟨h.mem, fun i => ?_⟩
  rw [Key.dem_box]
  have hj := (h.sees i).probe hx (hid.exterior he)
  have hc : ¬ c.Hot a x := fun hh => (he hh.stripe).1 hh
  rw [c.dem_cool _ hc, c.weight_cool _ hc] at hj
  exact .box hj

end

lemma cjet_cap {i : Label} {f : TZYQ → 𝓒} {m r : ℝ}
    (h : (c.key a x).Sees ((c.key a x).dem i f) m)
    (hr : 0 ≤ r) (hs : r * ‖P‖ * c.S x.1.1.1 ≤ ‖K‖⁻¹) :
    JetBound (c.thin r) f x m := by
  have hb : r ≤ c.B⁻¹ := by
    rw [← one_div, le_div_iff₀ c.B_pos]
    refine le_trans ?_ (hs.trans (by tfast))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (c.B_le.trans ((show ‖Bc‖ ≤ ‖P‖ * ‖emissionTimescale‖ by tfast).trans
        (mul_le_mul_of_nonneg_left (c.emissionTimescale_le_S _) (norm_nonneg _)))) hr
  have hr1 := hb.trans c.inv_B_le
  have hx : 0 ∈ c.thin r := by simp [thin, c.y_pos.le, hr, Real.exp_nonneg]
  have hid := PositiveOrderJetBound.id (x := x) hx subset_rfl
  have hp : c.Path x (c.thin r) (fun y => y) x := by
    have hK : ‖K‖⁻¹ ≤ 1 := by tfast
    refine ⟨rfl, hid.mono (fun d hd => ⟨⟨⟨?_, ?_⟩, hd.1.2⟩, le_trans hd.2 hb⟩)⟩
    · exact le_trans hd.1.1.1 (hK.trans
        ((one_le_inv₀ (c.τ_pos _)).mpr (c.τ_lt_one _).le))
    · exact le_trans hd.1.1.2 (hK.trans
        ((one_le_inv₀ (c.ζ_pos _)).mpr (c.ζ_lt_one _).le))
  have hq := hid.snd.toOffset hr
  have hA (hx : x.2 ∈ a.stripe) :
      CJetOffset (c.thin r) a.A x (‖K‖⁻¹ * ‖a.μ‖) := by
    have ht := hid.fst.fst.fst.toOffset (by tfast)
    have hz := hid.fst.fst.snd.toOffset (by tfast)
    have hm := le_mul_of_one_le_right (by tfast : 0 ≤ ‖K‖⁻¹) a.one_le_norm_μ
    refine hp.jet_A hx ht (hz.mono hm) hq hr1 le_rfl (le_trans ?_ (hs.trans hm))
    rw [mul_comm (c.S _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a.norm_μ_le hr)
      (c.S_pos _).le
  have hoth (hh : c.Hot a x) :
      CJetOffset (c.thin r) (c.branch a x) x ‖K‖⁻¹ := by
    have ha := hA hh.stripe
    rw [hh.μ, norm_one, mul_one] at ha
    refine hp.jet_branch hh.dom ha hq hr1 (le_trans ?_ hs)
    rw [mul_comm _ r]
    exact mul_le_mul (le_mul_of_one_le_right hr (by tfast))
      (hh.bar_A.trans (c.emissionTimescale_le_S _)) (norm_nonneg _) (by positivity)
  have prob : c.Probe a x (c.thin r) (fun y => y) x :=
    ⟨hp, (fun hx _ => (hA hx).mono K_step), fun hh => (hoth hh).mono (by tfast)⟩
  have ph : CJetOffset (c.thin r) (c.key a x).phase x ‖K‖⁻¹ := by
    by_cases hh : c.Hot a x
    · rw [c.phase_hot _ hh]; exact hoth hh
    · rw [c.phase_cool _ hh]; exact (CJetOffset.const _).mono (by tfast)
  have hj := ((mod_small ph i).wave le_rfl).mul (h.probe hx prob)
  rw [one_mul] at hj
  exact hj.congr (Eventually.of_forall fun y => by simp [Key.dem, ← mul_assoc, ← wave_add])

end Chart

end HarmonicTransfer.Memory
end

public section
namespace HarmonicTransfer.Memory

theorem differential : Differential where
  free h := Chart.free_bound h (le_max_left ..) (le_max_right ..)
  dt_mem h := Chart.dt_bound h
  dz_mem := by
    intro _ c a _ _ _ _ _ h
    exact Chart.dz_bound h ((c.ζ_lt_one _).le.trans (by tfast))
      ((div_le_one_of_le₀ Chart.B_le_width' (c.width_pos _ _).le).trans (by tfast))
      (fun _ => le_rfl)
  dz_cool h hc := Chart.dz_bound h (le_max_left ..) (le_max_right ..)
    (fun hh => (hc hh).elim)
  to_mem h := Chart.tomem h
  exterior h := Chart.from_mem h
  cjet_cap h _ := Chart.cjet_cap h

end HarmonicTransfer.Memory

end

end OAI.MathematicalPhysics.NavierStokes
