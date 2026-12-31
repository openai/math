module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.RadarGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Radar
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Change of representation

Local estimate lemmas to prove that fiberwise encoding preserves
the required matches (PRS III.E to III.G). Taylor-linearize in the
fluctuations **at the slow state**; now quadratic errors are already
acceptable, and even parts pass separately through the linearized
encoding. For the leading odd harmonic we can replace this linear
map by the one at zero state.

We also set up a general radar tuning construction for any pair
of phases satisfying simple conormal estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Munx

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix RealLinear Ultra.Grow Ultra.JGrow

open WJ Ultra EAlg Stab.Laser.Focus
open Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

section

/-! ## Taylor estimate at a point -/

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {β : Budget} {A : Hy ℝ} {x : Hy E} {f g : Hy (E → F)} {h : Hy (F → G)}

theorem sj_comp_sub [CompleteSpace G]
    (hf : SmoothJetAt β 1 f x) (hg : SmoothJetAt β 1 g x)
    (hd : SmoothJetAt β A (fun y => f y - g y) x)
    (hh : ∀ z : Hy F, Ev (z ∈ segment ℝ (f x) (g x)) → SmoothJetAt β 1 h z) :
    SmoothJetAt β A (fun y => h (f y) - h (g y)) x := by
  refine ⟨?_, ((hf.comp_left (hh _ (.of_forall (left_mem_segment ..)))).sub
    (hg.comp_left (hh _ (.of_forall (right_mem_segment ..))))).sm_if⟩
  simpa only [one_mul] using hd.jet.comp_sub hf.jet hg.jet (fun _ hz => (hh _ hz).jet)

theorem sj_taylor [CompleteSpace G]
    (hf : SmoothJetAt β 1 f x) (hg : SmoothJetAt β 1 g x)
    (hd : SmoothJetAt β A (fun y => f y - g y) x)
    (hh : ∀ z : Hy F, Ev (z ∈ segment ℝ (f x) (g x)) → SmoothJetAt β 1 h z) :
    SmoothJetAt β (A ^ 2)
      (fun y => h (f y) - h (g y) - fderiv ℝ h (g y) (f y - g y)) x := by
  have cd : Ev (∀ z ∈ segment ℝ (f x) (g x), ContDiffAt ℝ ∞ h z) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hz => (hh _ hz).sm
  have der : SmoothJetAt β A (fun y => chord h (f y, g y) - chord h (g y, g y)) x := by
    refine sj_comp_sub (hf.prodMk hg) (hg.prodMk hg) ?_ ?_
    · simpa only [Prod.mk_sub_mk, sub_self] using hd.prodMk (JAt.zero (F := F))
    · intro p hp
      have seg : Ev (segment ℝ p.1 p.2 ⊆ segment ℝ (f x) (g x)) := by
        filter_upwards [hp] with i hi
        rcases hi with ⟨a, b, ha, hb, hab, he⟩
        rw [← he]
        apply (convex_segment ..).segment_subset
        · exact ⟨a, b, ha, hb, hab, rfl⟩
        · change a • g x + b • g x ∈ _
          rw [← add_smul, hab, one_smul]
          exact right_mem_segment ..
      refine ⟨.chord (fun _ hz => (hh _ ?_).jet), fun _ => ?_⟩
      · filter_upwards [hz, seg] with i hz he using he hz
      · filter_upwards [cd, seg] with i hc he
        exact contDiffAt_chord (fun _ hz => hc _ (he hz)) (by decide)
  simp only [pow_two]
  refine (der.clm_apply hd).congr ?_
  filter_upwards [cd, (hf.prodMk hg).sm] with i hc he
  filter_upwards [he.continuousAt.eventually
    (eventually_chord_apply_sub fun _ hz => (hc _ hz).of_le (by decide))] with y hy
  rw [sub_apply, hy, chord_diag]

end

/-! ## Encoding at the slow state -/

variable (l : Loc) (b : Bool) (P : Hy Pattern) (i : Hy UnitID)

local notation "M" => Ten ℝ
local notation "Λ" => Budget.level 1
local notation "β" => l.scale.sub
local notation "K" => l.scale.K
local notation "a" => l.scale.a
local notation "W" => l.site.way
local notation "B₀" => l.site.way.base b
local notation "F" => l.site.mint.frame b
local notation "Q" => P.toCanon l.site b

namespace Encoding
local notation "enc" => Function.uncurry Bank.encode

def L (f : Bank.Frame) (m : M) : M →L[ℝ] M :=
  (fderiv ℝ enc (f, m)).comp (ContinuousLinearMap.inr ℝ _ _)

theorem L_zero {f : Bank.Frame} (hf : DifferentiableAt ℝ (enc) (f, 0)) (v : M) :
    Bank.link f 0 *ᵥ v = L f 0 v := by
  unfold Bank.link
  rw [samples_mulVec]
  · have h : HasFDerivAt (Bank.encode f) (L f 0) 0 :=
      hf.hasFDerivAt.comp 0 ((hasFDerivAt_const f _).prodMk (hasFDerivAt_id _))
    rw [h.fderiv]
  · exact map_add _
  · exact map_smul _

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {B : Hy ℝ}

/-- Ready to encode, in a local chart parametrized by `E`. -/
structure Ready (σ : Hy (E → X)) (x : Hy E) : Prop where
  frame : SmoothJetAt β 1 (F ∘ σ) x
  encodes {v : Hy M} (hv : ‖v‖ ≺[β] 1) : SmoothJetAt β 1 enc (F (σ x), v)

structure ReadMean (σ : Hy (E → X)) (x : Hy E) : Prop extends Ready l b σ x where
  mean : SmoothJetAt β (a ^ 2) (P.V ∘ σ) x

theorem split_half (α : Budget) {x : Hy E} {u v : Hy (E → M)}
    (hp : SmoothJetAt α B (fun z => u z + v z) x)
    (hm : SmoothJetAt α B (fun z => u z - v z) x) :
    SmoothJetAt α B v x ∧ SmoothJetAt α B u x := by
  have c : SmoothJetAt α 1 (fun _ => (2 : ℝ)⁻¹) x := .const (by ugrow [])
  constructor
  · refine ((c.smul (hp.sub hm)).mono (by ugrow [])).congr (.of_forall (.of_forall fun z => ?_))
    dsimp only
    rw [show u z + v z - (u z - v z) = v z + v z by abel, ← two_smul ℝ, inv_smul_smul₀]
    exact two_ne_zero
  · refine ((c.smul (hp.add hm)).mono (by ugrow [])).congr (.of_forall (.of_forall fun z => ?_))
    dsimp only
    rw [show u z + v z + (u z - v z) = u z + u z by abel, ← two_smul ℝ, inv_smul_smul₀]
    exact two_ne_zero

theorem parity_plus (T : Pattern) (y : X) (θ : ℝ) :
    T.U (y, θ) - T.V y = T.evenFluc y θ + T.oddFluc y θ := by
  unfold Pattern.evenFluc Pattern.oddFluc
  module

theorem parity_minus (T : Pattern) (y : X) (θ : ℝ) :
    T.U (y, θ + Real.pi) - T.V y = T.evenFluc y θ - T.oddFluc y θ := by
  unfold Pattern.evenFluc Pattern.oddFluc
  module

variable {l b P}
section
variable {σ : Hy (E → X)} {x : Hy E}
variable {u v : Hy M}

theorem Ready.zero (h : Ready l b σ x) :
    SmoothJetAt β 1 enc (F (σ x), 0) := h.encodes (by simp only [norm_zero]; ugrow [])

theorem Ready.segment (h : Ready l b σ x) (hu : ‖u‖ ≺[β] 1) (hv : ‖v‖ ≺[β] 1)
    (y : Hy (Bank.Frame × M))
    (hy : Ev (y ∈ segment ℝ (F (σ x), u) (F (σ x), v))) :
    SmoothJetAt β 1 enc y := by
  refine (h.encodes (v := y.2) ?_).congr_point ?_
  · have : Ev (‖y.2‖ ≤ ‖u‖ + ‖v‖) := by
      filter_upwards [hy] with i hi
      rcases hi with ⟨c, d, hc, hd, hcd, e⟩
      rw [← e]
      change ‖c • u + d • v‖ ≤ _
      rw [← dist_zero_right, ← Metric.mem_closedBall]
      exact convex_closedBall 0 _ (by simp) (by simp) hc hd hcd
    ugrow [this, hu, hv]
  · filter_upwards [hy] with i hi
    rcases hi with ⟨c, d, -, -, hcd, e⟩
    refine Prod.ext ?_ rfl
    rw [← e]
    change F (σ x) = c • F (σ x) + d • F (σ x)
    rw [← add_smul, hcd, one_smul]

theorem sj_L (y : Hy (Bank.Frame × M)) (hy : SmoothJetAt β 1 enc y) :
    SmoothJetAt β 1 (Function.uncurry L) y :=
  hy.fderiv.map ((ContinuousLinearMap.compL ℝ M (Bank.Frame × M) M).flip
    (ContinuousLinearMap.inr ℝ _ _))

local notation "L₀" => (fun z => L (F (σ z)) 0)
local notation "Lv" => (fun z => L (F (σ z)) (P.V (σ z)))

theorem Ready.lead (h : Ready l b σ x) : SmoothJetAt β 1 L₀ x :=
  (h.frame.prodMk .zero).comp_left (sj_L _ h.zero)

theorem Ready.germ (h : Ready l b σ x) :
    Ev (∀ᶠ z in 𝓝 x, ∀ v : M, Bank.link (F (σ z)) 0 *ᵥ v = L₀ z v) := by
  filter_upwards [h.zero.sm, h.frame.sm] with i hi hf
  have hp : ContinuousAt (fun z => (F (σ z), (0 : M))) x :=
    hf.continuousAt.prodMk continuousAt_const
  filter_upwards [hp.eventually ((hi.of_le (m := 1) (by decide)).eventually (by decide))]
    with z hz using L_zero (hz.differentiableAt one_ne_zero)

theorem Ready.move {A : Hy (E → M × M)}
    (h : Ready l b σ x) (ha : SmoothJetAt β B A x) :
    SmoothJetAt β B (fun y => Pattern.move l.site b (σ y) (A y)) x := by
  refine (show SmoothJetAt β B
      (fun z => (L₀ z (A z).1, L₀ z (A z).2)) x from by jgrow [h.lead, ha]).congr ?_
  filter_upwards [h.germ] with i he
  filter_upwards [he] with z hz
  simp only [Pattern.move, hz]

namespace ReadMean
variable (h : ReadMean l b P σ x)
include h

theorem small : ‖P.V (σ x)‖ ≺[β] 1 := by
  have := h.mean.val
  simp only [Function.comp_apply] at this
  ugrow [this, l.scale.a_sub]

theorem center : SmoothJetAt β 1 (fun z => (F (σ z), P.V (σ z))) x :=
  h.frame.prodMk (h.mean.mono (by ugrow [l.scale.a_sub]))

theorem delta :
    SmoothJetAt β (a ^ 2)
      (fun z => (F (σ z), P.V (σ z)) - (F (σ z), (0 : M))) x := by
  simp only [Prod.mk_sub_mk, sub_self, sub_zero]
  exact JAt.zero.prodMk h.mean

theorem linear : SmoothJetAt β 1 Lv x :=
  h.center.comp_left (sj_L _ (h.encodes h.small))

theorem vary : SmoothJetAt β (a ^ 2) (fun z => Lv z - L₀ z) x := by
  simpa only [Function.uncurry, Function.comp_apply] using
    sj_comp_sub (h := Function.uncurry L) h.center (h.frame.prodMk .zero) h.delta
        (fun _ hz => sj_L _ (h.segment h.small (by simp only [norm_zero]; ugrow []) _ hz))

theorem shift :
    SmoothJetAt β (a ^ 2) (fun z => (Q).V (σ z) - Bank.encode (F (σ z)) 0) x := by
  simpa only [Function.uncurry, Function.comp_apply, Pattern.toCanon] using
    sj_comp_sub h.center (h.frame.prodMk .zero) h.delta
      (h.segment h.small (by simp only [norm_zero]; ugrow []))

theorem fluct (hb : B ≺[β] 1) {u : Hy (E → M)}
    (hu : SmoothJetAt β B (fun z => u z - P.V (σ z)) x) :
    SmoothJetAt β (B ^ 2)
      (fun z => Bank.encode (F (σ z)) (u z) - (Q).V (σ z) - Lv z (u z - P.V (σ z))) x := by
  have hu' : SmoothJetAt β 1 u x := by
    simpa only [sub_add_cancel] using (hu.mono hb.bound).add h.center.snd
  have hsmall : ‖u x‖ ≺[β] 1 := by
    ugrow [hu.val, hb,
      show Ev (‖u x‖ ≤ ‖u x - P.V (σ x)‖ + ‖P.V (σ x)‖)
         from .of_forall (norm_le_norm_sub_add _ _), h.small]
  have diff : SmoothJetAt β B
      (fun z => ((F ∘ σ) z, u z) - (F (σ z), P.V (σ z))) x := by
    simp only [Function.comp_apply, Prod.mk_sub_mk, sub_self]
    exact JAt.zero.prodMk hu
  simpa only [Pattern.toCanon, Function.uncurry, Function.comp_apply, Prod.mk_sub_mk, sub_self]
    using! sj_taylor (h.frame.prodMk hu') h.center diff (h.segment hsmall h.small)

variable (s : Hy (E → ℝ))

local notation "plus" P':max => (fun z => Pattern.U P' (σ z, s z))
local notation "minus" P':max => (fun z => Pattern.U P' (σ z, s z + Real.pi))
local notation "odd" P':max => (fun z => Pattern.oddFluc P' (σ z) (s z))
local notation "even" P':max => (fun z => Pattern.evenFluc P' (σ z) (s z))

/-- Linearize both parities at once, keeping control of quadratic remainders. -/
theorem parity (hb : B ≺[β] 1)
    (ho : SmoothJetAt β B (odd P) x) (he : SmoothJetAt β B (even P) x) :
    SmoothJetAt β (B ^ 2) (fun z => (odd Q) z - Lv z ((odd P) z)) x ∧
    SmoothJetAt β (B ^ 2) (fun z => (even Q) z - Lv z ((even P) z)) x := by
  have hp : SmoothJetAt β B (fun z => (plus P) z - P.V (σ z)) x := by
    simpa only [parity_plus] using he.add ho
  have hm : SmoothJetAt β B (fun z => (minus P) z - P.V (σ z)) x := by
    simpa only [parity_minus] using he.sub ho
  have ep : SmoothJetAt β (B ^ 2)
      (fun z => (plus Q) z - (Q).V (σ z) - Lv z ((plus P) z - P.V (σ z))) x := by
    simpa only [Pattern.toCanon] using h.fluct hb hp
  have em : SmoothJetAt β (B ^ 2)
      (fun z => (minus Q) z - (Q).V (σ z) - Lv z ((minus P) z - P.V (σ z))) x := by
    simpa only [Pattern.toCanon] using h.fluct hb hm
  apply split_half
  · simpa only [parity_plus, map_add, add_sub_add_comm] using ep
  · simpa only [parity_minus, map_sub, sub_sub_sub_comm] using em

/-- Transfer the leading harmonic, here called `w` (also serves in
the degenerate application with `w = 0`). The relevant weight is `a * c`,
the odd error needs `a * d`, and the even bound `a ^ 2 * d`. -/
theorem leading {c d : Hy ℝ}
    (hc : c ≲[β] 1) (hd : d ≲[β] c)
    (sq : c ^ 2 ≲[β] d) (lin : a ^ 2 * c ≲[β] d)
    (w : Hy (E → M)) (hw : SmoothJetAt β (a * c) w x)
    (ho : SmoothJetAt β (a * d) (fun z => (odd P) z - w z) x)
    (he : SmoothJetAt β (a ^ 2 * d) (even P) x) :
    SmoothJetAt β (a * d) (fun z => (odd Q) z - L₀ z (w z)) x ∧
    SmoothJetAt β (a ^ 2 * d) (even Q) x := by
  have ha := l.scale.a_sub
  have hao : SmoothJetAt β (a * c) (odd P) x := by
    simpa only [sub_add_cancel] using (ho.mono (B := a * c) (by ugrow [hd])).add hw
  obtain ⟨po, pe⟩ := h.parity s (by ugrow [ha, hc]) hao (he.mono (by ugrow [ha, hd]))
  have s₁ : (a * c) ^ 2 ≲[β] a ^ 2 * d := by ugrow [sq]
  constructor
  · have po' := po.mono (B := a * d) (by ugrow [s₁, ha])
    have pv := po'.add ((h.linear.clm_apply ho).mono (by ugrow []))
    refine (pv.add ((h.vary.clm_apply hw).mono (by ugrow [lin]))).congr ?_
    exact .of_forall (.of_forall fun _ => by simp only [sub_apply, map_sub]; abel)
  · simpa only [sub_add_cancel] using
      (pe.mono s₁).add ((h.linear.clm_apply he).mono (by ugrow []))

end ReadMean
end

/-! ## In a chart and angle -/

theorem offset (α : Budget) (x : Hy E) :
    SmoothJetAt α 1 (fun z => z - x) x := by
  have h : SmoothJetAt α 1 (fun z => z) (-x + x) :=
    .id (by simp only [neg_add_cancel, norm_zero]; ugrow [])
  simpa only [neg_add_eq_sub] using h.comp_add_left (x := x) (-x)

theorem fst_sj {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {α : Budget} {f : Hy (E → H)} {x : Hy E} (hf : SmoothJetAt α B f x) (θ : Hy ℝ) :
    SmoothJetAt α B (fun z : E × ℝ => f z.1) (x, θ) :=
  hf.comp_centered (f := Prod.fst) (offset α (x, θ)).fst

variable {σ : Hy (X → X)} {x : Hy X} {c d : Hy ℝ}

theorem ReadMean.fst (h : ReadMean l b P σ x) (θ : Hy ℝ) :
    ReadMean l b P (fun z : X × ℝ => σ z.1) (x, θ) where
  frame := fst_sj h.frame θ
  encodes := h.encodes
  mean := fst_sj h.mean θ

theorem carrier (hb : B / K ≲[β] c) (ha : SmoothJetAt β B (P.A ∘ σ) x)
    (θ : Hy ℝ) :
    SmoothJetAt β (a * c)
      (fun z : X × ℝ => (a / K) • wavelet (P.A (σ z.1)) z.2) (x, θ) := by
  have h := sj_wavelet (θ := Prod.snd) (fst_sj ha θ) (offset β (x, θ)).snd
  refine ((JAt.const' _).smul h).mono ?_
  ugrow [hb]

theorem dim_of_match (hd : d ≲[β] c) (hb : B / K ≲[β] c)
    (ha : SmoothJetAt β B (P.A ∘ σ) x) (hm : Pattern.Match l P σ x d) :
    Pattern.Dim l P σ x c P.Φ where
  odd θ := by
    simpa only [sub_add_cancel] using
      ((hm.odd θ).mono (by ugrow [hd])).add (carrier hb ha θ)
  even θ := (hm.even θ).mono (by ugrow [hd])

theorem ReadMean.transfer (h : ReadMean l b P σ x)
    (hc : c ≲[β] 1) (hd : d ≲[β] c)
    (sq : c ^ 2 ≲[β] d) (lin : a ^ 2 * c ≲[β] d)
    (hb : B / K ≲[β] c) (ha : SmoothJetAt β B (P.A ∘ σ) x)
    (hm : Pattern.Match l P σ x d) :
    Pattern.Match l Q σ x d := by
  have t (θ : Hy ℝ) :=
    (h.fst θ).leading (fun z => z.2 - K * P.Φ (σ z.1)) hc hd sq lin _
      (carrier hb ha θ) (hm.odd θ) (hm.even θ)
  refine ⟨fun θ => (t θ).1.congr ?_, fun θ => (t θ).2⟩
  filter_upwards [(h.fst θ).germ] with i hi
  filter_upwards [hi] with z hz
  simp only [Pattern.toCanon, Pattern.move, hz, map_smul]
  rw [wavelet_map]

variable {s : Hy (X → ℝ)}

theorem ReadMean.dim (h : ReadMean l b P σ x) (hd : d ≲[β] 1)
    (hm : Pattern.Dim l P σ x d s) :
    Pattern.Dim l Q σ x d s := by
  have t (θ : Hy ℝ) :=
    (h.fst θ).leading (fun z => z.2 - K * s (σ z.1)) (d := d) hd (.refl _) (by ugrow [hd])
      (by ugrow [l.scale.a_sub]) _ .zero (by simpa only [sub_zero] using hm.odd θ) (hm.even θ)
  exact ⟨fun θ => by simpa only [map_zero, sub_zero] using (t θ).1, fun θ => (t θ).2⟩

theorem subdued (hm : Pattern.Dim l P σ x d s) (θ : Hy ℝ) :
    ‖P.U (σ x, θ) - P.V (σ x)‖ ≲[β] a * d := by
  let t : Hy ℝ := θ + K * s (σ x)
  have he := (hm.even t).mono (B := a * d) (by ugrow [l.scale.a_sub])
  simpa only [t, add_sub_cancel_right, ← parity_plus] using
    (he.add (hm.odd t)).val

end Encoding

/-! ## Background and chart conditions -/

/-- The chart at a vertex is controlled and stays in the field.
No bound required on its absolute time. -/
structure Anchored : Prop where
  field (z : Hy X) : Ev (‖z‖ ≤ 0.2) → Ev ((W).chart i z ∈ Way.field)
  chart (z : Hy X) : Ev (‖z‖ ≤ 0.2) →
    SmoothJetAt Λ 1 (fun v => (W).chart i v - (W).chart i z) z

/-- Can encode from bank to canonical representation; also the
background principal matrix is controlled. -/
structure Foundry : Prop where
  zero : Ev (∀ x ∈ Way.field, Bank.encode (F x) 0 = B₀ x)
  echo : Ev (∀ x ∈ Way.field, F (x + tx l.site.period 0) = F x)
  clear (x : Hy X) : Ev (x ∈ Way.field) → Encoding.Ready l b id x
  base (x : Hy X) : Ev (x ∈ Way.field) → SmoothJetAt Λ 1 B₀ x
  psym (x : Hy X) : Ev (x ∈ Way.field) →
    ∀ u : Hy (Ten ℝ), ‖u - B₀ x‖ ≺[Λ] 1 → SmoothJetAt Λ 1 Reduced.psym u
  rawDet (x : Hy X) : Ev (x ∈ Way.field) →
    Ev ((rawG W b x).IsSymm ∧ (rawG W b x).det < 0) ∧ 1 ≲[Λ] (rawG W b x).det
  anchored (i : Hy UnitID) : Ev (l.site.has i ∧ b = i.origin) → Anchored l i
  separate (i : Hy UnitID) (z : Hy X) :
    Ev (l.site.has i ∧ b = i.origin ∧ ‖z‖ ≤ 0.2 ∧ Way.L < ‖z‖) →
    Ev (¬ThinBox l.site b ((W).chart i z))

variable {l b P i} {x z : Hy X}
local notation "G₀" => Pattern.g (P.toCanon l.site b)
local notation "r" => radius z
local notation "R" => rr l.scale.K z
local notation "p" => (l.scale.K * rr l.scale.K z)⁻¹
local notation "χ" => lens l.site i z

theorem far_length (h : Ev (Far K z)) :
    Ev (R = r ∧ 0 < r) := by
  have d : Ev (2 * K⁻¹ ≤ r) := by
    unfold Far at h
    ugrow [l.scale.huge.log.one_strict, l.scale.K_pos, h]
  filter_upwards [l.scale.K_pos, d] with _ k hz
  exact ⟨rr_large k hz, lt_of_lt_of_le (by positivity) hz⟩

theorem width_bound (l : Loc) (z : Hy X) :
    (l.scale.K * rr l.scale.K z)⁻¹ ≲ 1 := by
  ugrow [rr_size l.scale z, l.scale.K_pos]

theorem enlarge (hz : Ev (‖z‖ ≤ Way.L)) : Ev (‖z‖ ≤ 0.2) :=
  hz.mono fun h => h.trans (by norm_num [Way.L])

theorem lens_zero (s : Site) (j : UnitID) (y : X) :
    lens s j y 0 = s.way.chart j y := by simp [lens]

/-- Chart with controlled derivatives mapping to the field. -/
structure Approach (q : Loc) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : Hy (E → X)) (y : Hy E) : Prop where
  field : Ev (σ y ∈ Way.field)
  centered : SmoothJetAt q.scale.sub 1 (fun v => σ v - σ y) y

theorem approach_id (l : Loc) (h : Ev (x ∈ Way.field)) : Approach l id x :=
  ⟨h, Encoding.offset _ x⟩

theorem Anchored.path (h : Anchored l i) (hz : Ev (‖z‖ ≤ 0.2)) :
    Approach l ((W).chart i) z :=
  ⟨h.field z hz, (h.chart z hz).mono_budget l.level_le_sub⟩

theorem Anchored.eye (h : Anchored l i) (hz : Ev (‖z‖ ≤ 0.2)) :
    Approach l χ 0 := by
  constructor <;> simp only [lens_zero]
  · exact h.field _ hz
  have : R ≲[β] 1 := by ugrow [rr_size l.scale z, radius_le z, hz, l.scale.K_sub]
  exact Magnify.of_sj (h.path hz).centered (.refl _) this

namespace Foundry
open Encoding

variable (S : Foundry l b)
include S

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {σ : Hy (E → X)} {y : Hy E}

theorem ready (h : Approach l σ y) : Ready l b σ y :=
  let u := S.clear _ h.field
  ⟨u.frame.comp_centered h.centered, u.encodes⟩

theorem read (h : Approach l σ y)
    (m : SmoothJetAt β (a ^ 2) (fun v => P.V (σ v) - 0) y) :
    ReadMean l b P σ y :=
  ⟨S.ready h, by simpa only [Function.comp_def, sub_zero] using m⟩

theorem mean (h : Approach l σ y) (hm : ReadMean l b P σ y) :
    SmoothJetAt β (a ^ 2) (fun v => (Q).V (σ v) - B₀ (σ v)) y := by
  refine hm.shift.congr ?_
  filter_upwards [S.zero, h.field, h.centered.sm] with _ e hy hc
  have c : ContinuousAt σ y := by
    simpa only [sub_add_cancel] using hc.continuousAt.fun_add (continuousAt_const (y := σ y))
  have o : IsOpen Way.field := isOpen_lt continuous_radius continuous_const
  filter_upwards [c.eventually (o.mem_nhds hy)] with v hv
  rw [e _ hv]
end

omit S in
theorem quiet (h : Ev (P.A =ᶠ[𝓝 x] 0)) : Ev ((Q).A =ᶠ[𝓝 x] 0) := by
  filter_upwards [h] with _ e
  filter_upwards [e] with y hy
  simp [Pattern.toCanon, Pattern.move, hy]

/-! ## Exterior -/

theorem outer (hx : Ev (x ∈ Way.field)) (u : Pattern.Outer l b 0 G₀ P x) :
    Pattern.Outer l b B₀ G₀ Q x := by
  have d := approach_id l hx
  have read := S.read d u.mean
  refine ⟨S.mean d read, fun h => ?_, fun h => ?_⟩
  · have e := u.quiet h
    refine (quiet (e.mono fun v => v.1)).and ?_
    filter_upwards [e] with _ v
    filter_upwards [v.2] with y ey θ
    simp only [Pattern.toCanon, ey]
  · have v := u.regular h
    refine ⟨v.phase, v.eik, read.move v.amp,
      read.transfer (c := K⁻¹) ?_ ?_ ?_ ?_ ?_ v.amp v.leading⟩
    · ugrow [l.scale.K_sub]
    · ugrow [l.scale.a_sub]
    · ugrow [l.scale.a_pow, l.scale.a_sub]
    · ugrow []
    · ugrow []

/-! ## Trace -/

section
variable (h : Anchored l i) (c : Pattern.Core l b 0 (Pattern.g (P.toCanon l.site b)) P i)
include h c

theorem trace (t : Hy ℝ) (n : Hy (V 3)) (ht : Ev (|t| ≤ Way.L ∧ rad n = 1)) :
    SmoothJetAt β 1 ((Q).trace i) (t, n) := by
  have he : Ev (‖tx t (0 : V 3)‖ ≤ Way.L) := by
    simpa only [norm_tx, norm_zero, max_eq_left (norm_nonneg _)] using! ht.mono fun u => u.1
  have d := h.path (enlarge he)
  have d' : Approach l (fun v : ℝ × V 3 => (W).chart i (tx v.1 0)) (t, n) := by
    refine ⟨d.field, d.centered.comp_centered (x := (t, n)) (f := fun v : ℝ × V 3 => tx v.1 0) ?_⟩
    simp only [← tx_sub, sub_self]
    exact sj_tx (offset β (t, n)).fst .zero
  exact (S.ready d').move (c.trace _ _ ht)
end

def pair (l : Loc) (b : Bool) : Hy (X → ((M × M) →L[ℝ] M × M)) :=
  fun y =>
    let A := L (l.site.mint.frame b y) 0
    A.prodMap A

theorem pair_moves (hx : Ev (x ∈ Way.field)) :
    Ev (∀ v, Pattern.move l.site b x v = pair l b x v) := by
  filter_upwards [(S.clear _ hx).germ] with _ e v
  exact Prod.ext (e.self_of_nhds _) (e.self_of_nhds _)

local notation "ctr" => tx (z 0) (0 : V 3)
local notation "point" => l.site.way.chart i z
local notation "foot" => l.site.way.chart i (tx (z 0) (0 : V 3))
local notation "D" => pair l b

theorem pair_sj (h : Anchored l i) (hz : Ev (‖z‖ ≤ 0.2)) :
    SmoothJetAt β 1 (fun v => D ((W).chart i v)) z :=
  let u := (S.ready (h.path hz)).lead
  (u.prodMk u).map (ContinuousLinearMap.prodMapL ℝ M M M M)

omit S in
theorem ctr_mem (hz : Ev (‖z‖ ≤ 0.2)) : Ev (‖ctr‖ ≤ 0.2) := by
  simp only [norm_tx, norm_zero, max_eq_left (norm_nonneg _)]
  exact hz.mono fun u => (norm_le_pi_norm z 0).trans u

theorem pair_vary (h : Anchored l i) (hz : Ev (‖z‖ ≤ 0.2)) :
    ‖D point - D foot‖ ≲[β] r := by
  refine (variation (f := fun v => D ((W).chart i v))
    (fun w seg => (S.pair_sj h (z := w) ?_).jet)).trans ?_
  · filter_upwards [hz, ctr_mem hz, seg] with _ u v e
    simpa using (convex_closedBall (0 : X) 0.2).segment_subset
      (by simpa using u) (by simpa using v) e
  · have d : Ev (‖z - ctr‖ = ‖sp z‖) := by
      apply Ev.of_forall
      intro
      nth_rw 1 [← tx_sp z]
      rw [← tx_sub, norm_tx]
      simp
    ugrow [d, size_radius z]

local notation "branch" T:max j:max => Pattern.branch T l.site b j (l.site.way.chart i z)
local notation "trace'" T:max j:max => Pattern.tr T i j (z 0) (dir (sp z))

theorem axis (h : Anchored l i) (hz : Ev (‖z‖ ≤ 0.2))
    (g : Pattern.Glow l b G₀ P i z) (j : Bool) :
    ‖r • branch Q j - trace' Q j‖ ≲[β] r + a ^ 2 := by
  have u : ‖r • branch P j‖ ≲[β] 1 := by
    have d : Ev (‖r • branch P j‖ ≤ ‖r‖ * ‖P.A point‖) := by
      apply Ev.of_forall
      intro
      rw [norm_smul]
      gcongr
      unfold Pattern.branch
      split
      · exact le_rfl
      · simp
    have v := g.amp.val
    simp only [Function.comp_apply, lens_zero] at v
    ugrow [d, v]
  have eq : Ev (branch Q j = D point (branch P j) ∧ trace' Q j = D foot (trace' P j)) := by
    filter_upwards [S.pair_moves (h.field _ hz), S.pair_moves (h.field _ (ctr_mem hz))]
      with _ e e'
    simp only [Pattern.branch, Pattern.tr, Pattern.toCanon, e, e', map_smul]
    split <;> simp
  have bd : Ev (‖r • branch Q j - trace' Q j‖ ≤
      ‖D point - D foot‖ * ‖r • branch P j‖ +
      ‖D foot‖ * ‖r • branch P j - trace' P j‖) := by
    filter_upwards [eq] with _ e
    rw [e.1, e.2, ← map_smul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (D foot (r • branch P j)) _).trans ?_
    rw [← sub_apply, ← map_sub]
    exact add_le_add (ContinuousLinearMap.le_opNorm ..) (ContinuousLinearMap.le_opNorm ..)
  have hr : Ev (0 ≤ r) := .of_forall (radius_nonneg _)
  ugrow [bd, u, g.axis j, S.pair_vary h hz, (S.pair_sj h (ctr_mem hz)).val, hr]

/-! ## Core -/

theorem eye (h : Anchored l i) (hz : Ev (‖z‖ ≤ 0.2)) (c : Pattern.At l b 0 G₀ P i z) :
    Pattern.At l b B₀ G₀ Q i z := by
  have d := h.eye hz
  have m := S.read d c.mean
  refine ⟨S.mean d m, fun n => m.dim (.refl _) (c.core n), fun f => ?_⟩
  have g := c.far f
  have hp : p ≲[β] 1 := (β).of_bound (width_bound l z)
  have hp' : Ev (0 < p) := by ugrow [l.scale.K_pos, rr_size l.scale z]
  refine ⟨g.phase, g.eik, g.branch, m.move g.amp, fun n => quiet (g.quiet n),
    S.axis h hz g, fun n => m.transfer hp ?_ ?_ ?_ ?_ g.amp (g.leading n), fun n => ?_⟩
  · ugrow [hp, l.scale.a_sub]
  · ugrow [hp']
  · ugrow [hp']
  · ugrow [far_length f]
  · obtain ⟨t, ht, ht'⟩ := g.tail n
    exact ⟨t, ht, fun j => m.dim (by simpa only [one_pow] using hp.pow j) (ht' j)⟩

end Foundry

/-! ## Overall size in zero-base case -/

namespace Encoding

variable {G : Hy (X → Mat 4 4)}

theorem value_dim {σ : Hy (X → X)} {t : Hy (X → ℝ)} {c : Hy ℝ}
    (hv : ‖P.V (σ x) - 0‖ ≲[β] a ^ 2)
    (hc : c ≲[β] 1) (d : Pattern.Dim l P σ x c t) (θ : Hy ℝ) :
    ‖P.U (σ x, θ)‖ ≲[β] a := by
  simp only [sub_zero] at hv
  have h : Ev (‖P.U (σ x, θ)‖ ≤ ‖P.U (σ x, θ) - P.V (σ x)‖ + ‖P.V (σ x)‖) :=
    .of_forall (norm_le_norm_sub_add ..)
  ugrow [h, hc, hv, subdued d θ, l.scale.a_sub]

theorem size_outer (o : Pattern.Outer l b 0 G P x) (θ : Hy ℝ) :
    ‖P.U (x, θ)‖ ≲[β] a := by
  by_cases h : Ev (Active l.site b x)
  · have u := o.regular (h.mono fun e => e.aperture)
    refine value_dim (σ := id) o.mean.val (.refl _) (dim_of_match ?_ ?_ u.amp u.leading) θ
    · ugrow [l.scale.K_sub, l.scale.a_sub]
    · ugrow [l.scale.K_sub]
  · have e : Ev (‖P.U (x, θ)‖ = ‖P.V x - (0 : X → M) x‖) := by
      filter_upwards [o.quiet (ev_not.mpr h)] with _ g
      simp [g.2.self_of_nhds θ]
    ugrow [e, o.mean.val, l.scale.a_sub]

theorem size_eye (c : Pattern.At l b 0 G P i z) (θ : Hy ℝ) :
    ‖P.U (χ 0, θ)‖ ≲[β] a := by
  by_cases f : Ev (Far K z)
  · have u := c.far f
    by_cases h : Ev (Aperture l.site b ((W).chart i z))
    · refine value_dim c.mean.val (.refl _) (dim_of_match ?_ ?_ u.amp (u.leading h)) θ
      · ugrow [width_bound l z, l.scale.a_sub]
      · ugrow [far_length f, width_bound l z]
    · obtain ⟨t, -, d⟩ := u.tail (ev_not.mpr h)
      exact value_dim c.mean.val (by ugrow []) (d 0) θ
  · exact value_dim c.mean.val (.refl _) (c.core (ev_not.mpr f)) θ

theorem size (v : Pattern.Good l b 0 G P) (hx : Ev (x ∈ Way.field)) (θ : Hy ℝ) :
    ‖P.U (x, θ)‖ ≲[β] a := by
  by_cases h : Ev (ThinBox l.site b x)
  · obtain ⟨j, hj⟩ := ev_exists.mp h
    obtain ⟨y, hy⟩ := ev_exists.mp hj
    have c := v.core j (hy.mono fun e => ⟨e.1, e.2.1⟩)
    have u := size_eye (c.at_z y (hy.mono fun e =>
      e.2.2.1.le.trans (by norm_num [Way.L]))) θ
    refine Budget.Bound.trans (.of_abs_le ?_) u
    filter_upwards [hy] with _ e
    simp [lens_zero, e.2.2.2]
  · exact size_outer ((v.edge x hx).outer (ev_not.mpr h)) θ

end Encoding

/-! ## Global statements -/

namespace Foundry

variable (S : Foundry l b)
include S

theorem canon (v : Pattern.Bank l b P) : Pattern.Canon l b Q where
  core j hj :=
    let h := S.anchored j hj
    let c := v.core j hj
    ⟨S.trace h c, fun y hy => S.eye h (enlarge hy) (c.at_z y hy)⟩
  edge y hy := by
    have u := v.edge y hy
    have d := S.clear y hy
    refine ⟨ev_forall.mpr fun θ => ?_, ?_, fun h => S.outer hy (u.outer h)⟩
    · have small : ‖P.U (y, θ)‖ ≺[β] 1 := by ugrow [Encoding.size v hy θ, l.scale.a_sub]
      filter_upwards [(d.encodes small).sm, d.frame.sm, u.smooth] with _ e f c
      have g := e.comp (y, θ) ((f.comp (y, θ) contDiffAt_fst).prodMk (c θ))
      simpa only [Pattern.toCanon] using! g
    · filter_upwards [u.periodic] with _ e θ
      simp only [Pattern.toCanon, e]
  echo := by
    filter_upwards [S.echo, v.echo] with _ e d y hy
    simp only [Pattern.toCanon, e _ hy, d _ hy]
  echo_phase := v.echo_phase

theorem raw (hx : Ev (x ∈ Way.field)) :
    SmoothJetAt Λ 1 (rawG W b) x :=
  (S.base _ hx).comp_left (S.psym _ hx _ (by simp only [sub_self, norm_zero]; ugrow []))

theorem principal {σ : Hy (X → X)} (h : Approach l σ x)
    (m : SmoothJetAt β (a ^ 2) (fun v => P.V (σ v) - B₀ (σ v)) x) :
    SmoothJetAt β (a ^ 2) (fun v => P.g (σ v) - rawG W b (σ v)) x := by
  have base := ((S.base _ h.field).mono_budget l.level_le_sub).comp_centered h.centered
  unfold Pattern.g rawG
  refine sj_comp_sub ?_ base m (fun u hu => (S.psym _ h.field u ?_).mono_budget l.level_le_sub)
  · simpa only [sub_add_cancel] using (m.mono (by ugrow [l.scale.a_sub])).add base
  · have d : Ev (‖u - B₀ (σ x)‖ ≤ ‖P.V (σ x) - B₀ (σ x)‖) := by
      filter_upwards [hu] with _ e
      rw [← dist_eq_norm, ← Metric.mem_closedBall]
      exact (convex_closedBall ..).segment_subset (by simp [dist_eq_norm]) (by simp) e
    ugrow [d, m.val, l.scale.a_sub, l.level_le_sub]

theorem core_mean (v : Pattern.Canon l b P) (hi : Ev (l.site.has i ∧ b = i.origin))
    (hz : Ev (‖z‖ ≤ 0.2)) :
    SmoothJetAt β (a ^ 2) (fun t => P.V (χ t) - B₀ (χ t)) 0 := by
  by_cases g : Ev (‖z‖ ≤ Way.L)
  · exact ((v.core i hi).at_z z g).mean
  · have d := (S.anchored _ hi).eye hz
    refine ((v.edge _ d.field).outer ?_).mean.comp_centered d.centered
    simp only [lens_zero]
    apply S.separate
    filter_upwards [hi, hz, ev_not.mpr g] with _ hj e k using
      ⟨hj.1, hj.2, e, lt_of_not_ge k⟩

theorem bounds (v : Pattern.Canon l b P) : Pattern.Bounds l b P where
  raw _ hx := S.raw hx
  rawDet := S.rawDet
  outer y hy :=
    let h := hy.mono fun e => e.1
    S.principal (approach_id l h) ((v.edge y h).outer (hy.mono fun e => e.2)).mean
  core j y h := by
    simp only [ev_and] at h
    have hj := h.1.and h.2.1
    exact S.principal ((S.anchored j hj).eye h.2.2) (S.core_mean v hj h.2.2)

end Foundry

end

/-!
# Routing through the diffraction core

Tune a radar by straightening both phases away from the core.
Compare `Focus.Radar` ([V] L4.1), now working through fixed ranges
in a normalized chart. The forward change of variables is explicit.
With cutoff to our zone of work, the change is a global small
perturbation of the identity.
-/

open Stab.Laser

/-! ## Distortion and magnification -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {k : Scale} {f g : Hy (X → X)} {x y : Hy X}
variable {b : Budget} {A : Hy ℝ} {u : Hy (X → E)}

local notation "Λ" => Budget.base

section
local notation "R" => rr k.K y

theorem radius_cap (z : X) : radius z ≤ 2 * ‖z‖ := by
  refine (rad_le _).trans (mul_le_mul ?_ (norm_sp_le _) (norm_nonneg _) (by norm_num))
  rw [Real.sqrt_le_iff]
  norm_num

theorem close_norm {g : X → X} (h : Radar.Close g) (z : X) :
    ‖g z‖ ≤ 1.01 * ‖z‖ := by
  refine (norm_le_norm_sub_add (g z) z).trans ?_
  rlinear [h.near z, radius_cap z, norm_nonneg z]

theorem length_bound (k : Scale) (hy : ‖y‖ ≲ 1) : rr k.K y ≲ 1 := by
  ugrow [rr_size k y, radius_le y, hy, k.K_sub]

theorem length_same (k : Scale) (h : radius x ≐ radius y) :
    rr k.K x ≐ rr k.K y := by
  ugrow [rr_size k x, rr_size k y, h, k.K_pos]

theorem clear_id (k : Scale) (hy : ‖y‖ ≲ 1) : Clear k y 1 (fun z => z) :=
  Magnify.of_sj (.id (by ugrow [hy])) (.refl _) (Budget.of_bound _ (length_bound k hy))

/-- A tuned front or back map. -/
structure Warp (k : Scale) (f : Hy (X → X)) : Prop extends Radar.Straight k f where
  close : Ev (Radar.Close f)

variable {d : Hy Radar}

theorem warp_back (h : Radar.Tuning k d) : Warp k d.back :=
  ⟨h.back, h.pair.mono fun v => v.back⟩

theorem warp_front (h : Radar.Tuning k d) : Warp k d.front :=
  ⟨h.front, h.pair.mono fun v => v.front⟩

namespace Warp

variable (h : Warp k f)
include h

theorem norm (v : Hy X) : Ev (‖f v‖ ≤ 1.01 * ‖v‖) :=
  h.close.mono fun e => close_norm e _

theorem radius' (v : Hy X) : radius (f v) ≐ radius v := by
  have hv : Ev (0 ≤ radius v) := .of_forall (radius_nonneg _)
  ugrow [hv, h.close.mono fun e => e.ratio v]

theorem width (v : Hy X) : rr k.K (f v) ≐ rr k.K v :=
  length_same k (h.radius' v)

theorem delta (v : Hy X) : Clear k v (rr k.K v) (fun z => f z - z) := by
  obtain ⟨_, tiny, a⟩ := h.near v
  exact a.mono (by ugrow [tiny])

theorem clear (hy : ‖y‖ ≲ 1) : Clear k y 1 f := by
  have d := (h.delta y).mono (B := 1) (by ugrow [length_bound k hy])
  simpa only [Clear, Lens, Magnify, sub_add_cancel] using d.add (clear_id k hy)

theorem space : Clear k y R (fun z => sp (f z)) := by
  have d : Clear k y R (fun z => sp (f z) - sp z) := sj_sp (h.delta y)
  simpa only [Clear, Lens, Magnify, sub_add_cancel] using d.add (Lens.spatial k y)

/-- Under magnification, the change still has bounded jets. -/
theorem align (hy : ‖y‖ ≲ 1) :
    Clear k y 1 (fun z => unzoom 1 (rr k.K (f y)) (f y) (f z)) := by
  apply sj_tx
  · have d : Clear k y 1 (fun z => f z 0) := (h.clear hy).apply 0
    have v : ‖f y 0‖ ≲[Λ] 1 := Magnify.value (u := fun z => f z 0) d
    jgrow [d, v]
  · have v := Magnify.value (u := fun z => sp (f z)) (h.space (y := y))
    jgrow [h.space (y := y), v, h.width y]

theorem pull (hy : ‖y‖ ≲ 1) (hu : Lens k b (f y) A u) :
    Lens k b y A (fun z => u (f z)) :=
  hu.via_unzoom hz_one (rr_ne k _) (.of_forall (by simp))
    ((h.align hy).mono_budget (Budget.base_le _))

end Warp

/-! ## Global inverse -/

open scoped NNReal

theorem perturb {f : X → X} (h : Differentiable ℝ (fun z => f z - z))
    (d : ∀ z, ‖fderiv ℝ (fun z => f z - z) z‖ ≤ 1 / 2) :
    Function.Bijective f := by
  have l : LipschitzWith (1 / 2) (fun z => f z - z) := by
    apply lipschitzWith_of_nnnorm_fderiv_le h
    intro z
    rw [← NNReal.coe_le_coe]
    simpa using d z
  have a : ApproximatesLinearOn f
      (ContinuousLinearEquiv.refl ℝ X).toContinuousLinearMap Set.univ (1 / 2) := by
    intro z _ w _
    change ‖f z - f w - (z - w)‖ ≤ _
    rw [sub_sub_sub_comm]
    exact l.norm_sub_le ..
  exact (a.toHomeomorph f (.inr (by norm_num))).bijective

/-- Small through global magnification, with tight polar bounds. -/
structure Minor (k : Scale) (f : Hy (X → X)) : Prop where
  near (z : Hy X) : ∃ e : Hy ℝ, e ≺ 1 ∧
    Clear k z e (fun v => f v - v) ∧
    Clear k z (e * rr k.K z) (fun v => f v - v)
  rate (z : Hy X) :
    Soft k z (rr k.K z * (rr k.K z + k.a ^ 2)) (fun v => f v - v)
  polar (z : Hy X) : Ev (
    dir (sp (f z)) = dir (sp z) ∧
    ‖f z - z‖ ≤ 0.0001 * radius z ∧
    |radius (f z) - radius z| ≤ 0.0001 * radius z)

theorem diff (h : Radar.Straight k f) : Ev (ContDiff ℝ ∞ (fun z => f z - z)) := by
  simp only [contDiff_iff_contDiffAt, ev_forall]
  exact fun v => (h.rate v).cd hz_one (rr_ne k v)

theorem smooth (h : Radar.Straight k f) : Ev (ContDiff ℝ ∞ f) := by
  filter_upwards [diff h] with _ d
  have d' : ContDiff ℝ ∞ (fun z => f z - z + z) := d.add contDiff_id
  simpa only [sub_add_cancel] using d'

namespace Minor

variable (h : Minor k f)
include h

theorem straight : Radar.Straight k f :=
  ⟨fun v => let ⟨_, t, _, d⟩ := h.near v; ⟨_, t, d⟩, h.rate⟩

theorem deriv (v : Hy X) : ‖fderiv ℝ (fun z => f z - z) v‖ ≺ 1 := by
  obtain ⟨e, tiny, flat, width⟩ := h.near v
  have nn := rr_ne k v
  have g : Clear k v e (grad (fun z => f z - z)) := by
    apply JAt.pi
    intro i
    cases i using Fin.cases with
    | zero => exact (flat.dt hz_one nn).mono (by ugrow [])
    | succ j => exact (width.dx hz_one nn j).mono (by ugrow [])
  have d (p : X → X) (z : X) : ‖fderiv ℝ p z‖ ≤ 4 * ‖grad p z‖ := by
    apply (norm_fderiv_le_sum_pd ..).trans
    simpa using! Finset.sum_le_sum (s := Finset.univ) (fun i _ => norm_le_pi_norm (grad p z) i)
  have bound : Ev (‖fderiv ℝ (fun z => f z - z) v‖ ≤ 4 * _) := .of_forall (d ..)
  ugrow [g.value, bound, tiny]

theorem bijective : Ev (Function.Bijective f) := by
  have e : Ev (∀ z, ‖fderiv ℝ (fun w => f w - w) z‖ ≤ 1 / 2) :=
    ev_forall.mpr fun z => by ugrow [h.deriv z]
  filter_upwards [diff h.straight, e] with _ c d using perturb (c.differentiable (by decide)) d

section
variable (inv : Ev (Function.LeftInverse g f ∧ Function.RightInverse g f))
include inv
local notation "z" => g y
local notation "S" => rr k.K (g y)

theorem cmp : S ≐ R := by
  have d : Ev (|radius y - radius z| ≤ 0.0001 * radius z) := by
    filter_upwards [inv, h.polar z] with _ e p
    simpa only [e.2 y] using p.2.2
  have n : Ev (0 ≤ radius z) := .of_forall (radius_nonneg _)
  have both : Ev (radius z ≤ 2 * radius y ∧ radius y ≤ 2 * radius z) := by
    filter_upwards [d, n] with _ p q
    rlinear [p, q]
  exact length_same k (by ugrow [both, n])

/-- Invert under magnification. Compare `Rig.back_scaled` in `Focus.Radar`. -/
theorem scaled : SmoothJetAt Λ 1
    (fun v => unzoom 1 S z (g (zoom 1 S y v))) 0 := by
  obtain ⟨a, tiny, t, w⟩ := h.near z
  let d : Hy (X → X) := fun p => f p - p
  let e : Hy (X → X) := fun v => unzoom 1 S (d z) (d (zoom 1 S z v))
  change Clear k z a d at t
  change Clear k z (a * S) d at w
  have he : SmoothJetAt Λ a e 0 := by
    apply sj_tx
    · fjgrow [t, Magnify.value (u := d) t]
    · fjgrow [w, Magnify.value (u := d) w, rr_ne k z]
  refine sj_small_inverse he (.of_forall (by simp [e])) tiny ?_
  filter_upwards [inv, rr_ne k z] with _ p s
  apply Eventually.of_forall
  intro v
  have heq : zoom 1 S y (v + e v) = f (zoom 1 S z v) := by
    ext j
    simp only [zoom_apply, Pi.add_apply, e, unzoom_apply]
    rw [mul_add, mul_div_cancel₀ _ (factor_ne one_ne_zero s _)]
    simp only [d, Pi.sub_apply, p.2 y, zoom_apply]
    abel
  rw [heq, p.1, unzoom_zoom one_ne_zero s]

theorem recoil (d : Lens k b z A (fun v => f v - v)) :
    Lens k b y A (fun v => g v - v) := by
  have v : Magnify b 1 S y A (fun v => f (g v) - g v) :=
    d.via_unzoom hz_one (rr_ne k _) (.of_forall (by simp))
      ((h.scaled inv).mono_budget (Budget.base_le _))
  have q := v.shrink hz_one (rr_ne k _) (.refl _) (b.of_bound (h.cmp inv).2)
  refine q.neg.congr ?_
  exact inv.mono fun p => .of_forall fun _ => by dsimp only; rw [p.2, neg_sub]

theorem recoil_straight : Radar.Straight k g where
  near v := by
    obtain ⟨a, tiny, -, w⟩ := h.near (g v)
    exact ⟨a, tiny, (h.recoil inv w).mono (by ugrow [h.cmp inv (y := v)])⟩
  rate v := (h.recoil inv (h.rate (g v))).mono
    (by ugrow [h.cmp inv (y := v), rr_size k v])

end
end Minor

def tuner (f : X → X) : Radar := ⟨f, Function.invFun f⟩

theorem Minor.tuning (h : Minor k f) : Radar.Tuning k (tuner f) := by
  have p : Ev (∀ z, dir (sp (f z)) = dir (sp z) ∧ ‖f z - z‖ ≤ 0.0001 * radius z ∧
      |radius (f z) - radius z| ≤ 0.0001 * radius z) :=
    ev_forall.mpr h.polar
  have inv := h.bijective.mono fun e =>
    And.intro (Function.leftInverse_invFun e.injective)
      (Function.rightInverse_invFun e.surjective)
  have hs := h.recoil_straight inv
  refine ⟨?_, h.straight, hs⟩
  filter_upwards [inv, p, smooth h.straight, smooth hs] with _ e u v w
  change Radar.Pair ⟨f, Function.invFun f⟩
  refine ⟨e.1, e.2, ?_, ?_⟩
  · change Radar.Close f
    refine ⟨v, fun z => (u z).1, fun z => ?_, fun z => ?_⟩
    · rlinear [(u z).2.1, radius_nonneg z]
    · rlinear [(u z).2.2, radius_nonneg z]
  · change Radar.Close (Function.invFun f)
    refine ⟨w, fun z => ?_, fun z => ?_, fun z => ?_⟩ <;>
      have d := u (Function.invFun f z) <;> rw [e.2] at d
    · exact d.1.symm
    · rw [norm_sub_rev]
      rlinear [d.2.1, d.2.2, radius_nonneg z]
    · rlinear [d.2.2, radius_nonneg z]

end

/-! ## Calibration -/

namespace Route
open SmoothBranching.Extensions

local notation "D" => Way.L

def cap (z : X) : ℝ :=
  Real.smoothTransition (2 - 2 * ((z ⬝ᵥ z) / D ^ 2))

theorem cdCap : ContDiff ℝ ∞ cap :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul ((contDiff_id.dotProduct contDiff_id).div_const _)))

theorem len_pos : (0 : ℝ) < D := by norm_num [Way.L]

theorem cap_one {z : X} (h : ‖z‖ ≤ D / 3) : cap z = 1 := by
  have r : rad z ≤ 2 * (D / 3) := by
    refine (rad_le z).trans ?_
    exact mul_le_mul (Real.sqrt_le_iff.mpr (by norm_num)) h (norm_nonneg _) (by norm_num)
  have sq : (z ⬝ᵥ z) / D ^ 2 ≤ 1 / 2 := by
    rw [← rad_sq, div_le_iff₀ (pow_pos len_pos _)]
    exact (pow_le_pow_left₀ (rad_nonneg _) r 2).trans (by norm_num [Way.L])
  exact Real.smoothTransition.one_of_one_le (by rlinear [sq])

theorem cap_zero {z : X} (h : D ≤ ‖z‖) : cap z = 0 := by
  have sq : 1 ≤ (z ⬝ᵥ z) / D ^ 2 := by
    rw [← rad_sq, one_le_div (pow_pos len_pos _)]
    exact pow_le_pow_left₀ len_pos.le (h.trans (norm_le_rad z)) 2
  exact Real.smoothTransition.zero_of_nonpos (by rlinear [sq])

def pit (k : ℝ) := Real.log k ^ 2 / k

def gate (k : ℝ) (z : X) := cap z * shell (pit k) z

abbrev Phases := Bool → X → ℝ

def excess (p : Phases) (j : Bool) (z : X) : ℝ :=
  p j z - cone j z

def time (k : ℝ) (p : Phases) (z : X) :=
  gate k z * ((excess p true z + excess p false z) / 2)

def shift (k : ℝ) (p : Phases) (z : X) :=
  gate k z * ((excess p true z - excess p false z) / 2)

def front (k : ℝ) (p : Phases) (z : X) :=
  z + tx (time k p z) (shift k p z • dir (sp z))

def radar (k : ℝ) (p : Phases) : Radar := tuner (front k p)

def On (k : ℝ) (z : X) : Prop := ‖z‖ ≤ D ∧ Far k z

theorem gate_off {k : ℝ} (hk : 0 < k) (hp : 0 < pit k) {z : X} (hz : ¬On k z) :
    gate k =ᶠ[𝓝 z] 0 := by
  by_cases h : ‖z‖ ≤ D
  · have u : radius z < pit k := (lt_div_iff₀' hk).mpr
      (lt_of_not_ge fun v => hz ⟨h, v⟩)
    filter_upwards [(continuous_radius.tendsto z).eventually (gt_mem_nhds u)] with v hv
    exact mul_eq_zero_of_right _ (shell_zero hp (le_of_lt hv))
  · filter_upwards [(continuous_norm.tendsto z).eventually (lt_mem_nhds (lt_of_not_ge h))]
      with v hv using mul_eq_zero_of_left (cap_zero (le_of_lt hv)) _

theorem inert {k : ℝ} (hk : 0 < k) (hp : 0 < pit k) {z : X} (hz : ¬On k z)
    (p : Phases) :
    ∀ᶠ v in 𝓝 z, front k p v = v ∧ shift k p v = 0 := by
  filter_upwards [gate_off hk hp hz] with v hv
  simp [front, shift, time, hv]

theorem echo {k : ℝ} (hk : 0 < k) (hp : 0 < pit k) {p q : Phases}
    (h : ∀ z, On k z → ∀ j, p j z = q j z) :
    radar k p = radar k q := by
  apply congrArg tuner
  funext z
  by_cases hz : On k z
  · simp only [front, time, shift, excess, h z hz]
  · rw [(inert hk hp hz p).self_of_nhds.1, (inert hk hp hz q).self_of_nhds.1]

theorem polar {k : ℝ} {p : Phases} {z : X}
    (h : |shift k p z| ≤ 0.0001 * radius z) :
    dir (sp (front k p z)) = dir (sp z) ∧
    radius (front k p z) = radius z + shift k p z := by
  have d : sp (front k p z) = sp z + shift k p z • dir (sp z) := by
    ext
    simp [sp, front]
  change _ ∧ rad _ = _
  rw [d]
  rcases (radius_nonneg z).eq_or_lt with n | n
  · have e : shift k p z = 0 := by rlinear [h, n]
    rw [e, zero_smul, add_zero, add_zero]
    exact ⟨rfl, rfl⟩
  · have a : 0 < radius z + shift k p z := by rlinear [h, n]
    have e : sp z + shift k p z • dir (sp z) = (radius z + shift k p z) • dir (sp z) := by
      rw [add_smul, radius, rad_smul_dir]
    rw [e, rad_smul, abs_of_pos a, rad_dir (radius_pos.mp n), mul_one, dir_smul a, dir_dir]
    exact ⟨rfl, rfl⟩

theorem calibrate {k : ℝ} {p : Phases} {z : X}
    (h : |shift k p z| ≤ 0.0001 * radius z)
    (e : gate k z = 1) (j : Bool) :
    p j z = cone j (front k p z) := by
  rw [cone, (polar h).2, front, Pi.add_apply, tx_zero]
  cases j <;> simp [time, shift, e, excess, cone, sign, Bool.false_eq_true] <;> ring

/-! ## Estimates -/

variable (l : Loc) (p : Hy Phases) (z : Hy X)

local notation "K" => l.scale.K
local notation "a" => l.scale.a

/-- Excess of each phase over the respective flat cone, with a
smallness estimate as well as an order estimate for the core. -/
structure Charges : Prop where
  tiny (z : Hy X) : Ev (On K z) →
    ∃ e : Hy ℝ, e ≺ 1 ∧ ∀ j, Clear l.scale z (e * rr K z) (excess p j)
  rate (z : Hy X) : Ev (On K z) → ∀ j,
    Soft l.scale z (rr K z * (rr K z + a ^ 2)) (excess p j)

theorem pit_pos : Ev (0 < pit K) := by
  unfold pit
  ugrow [l.scale.log_pos, l.scale.K_pos]

variable {l p z}

theorem through (hz : Ev (On K z)) (d : ∀ j, Lens l.scale b z A (excess p j)) :
    Lens l.scale b z A (shift K p) ∧
    Lens l.scale b z A (fun v => front K p v - v) := by
  have m := hz.mono fun e => e.1
  have w := far_length (hz.mono fun e => e.2)
  have c : Clear l.scale z 1 cap :=
    Magnify.of_sj (.of_compact (isCompact_closedBall 0 D) (fun _ _ => cdCap.contDiffAt)
      (by simpa using m)) (.refl _)
      ((Λ).of_bound (length_bound _ (by ugrow [m])))
  have s : Clear l.scale z 1 (shell (pit K)) :=
    mag_shell 1 (pit_pos l) (by ugrow [pit_pos l, w])
  have g : Clear l.scale z 1 (gate K) := (c.mul s).mono (by ugrow [])
  have n : Clear l.scale z 1 (fun v => dir (sp v)) :=
    mag_dir 1 (w.mono fun e => e.2) (by ugrow [w])
  have u : Lens l.scale b z A (shift K p) := by
    unfold shift
    jgrow [g, d true, d false]
  refine ⟨u, ?_⟩
  simp only [front, add_sub_cancel_left]
  refine sj_tx ?_ ?_
  · unfold time
    jgrow [g, d true, d false]
  · jgrow [u, n]

theorem asleep (hz : Ev (¬On K z)) :
    Lens l.scale b z A (fun v => front K p v - v) := by
  refine Magnify.local_eq (u := fun _ => 0) JAt.zero ?_
  filter_upwards [l.scale.K_pos, pit_pos l, hz] with _ k pit' h
  filter_upwards [inert k pit' h p] with v e using sub_eq_zero.mpr e.1

namespace Charges

variable (h : Charges l p)
include h

theorem small :
    Ev (|shift K p z| ≤ 0.0001 * radius z ∧ ‖front K p z - z‖ ≤ 0.0001 * radius z) := by
  by_cases u : Ev (On K z)
  · obtain ⟨_, t, d⟩ := h.tiny _ u
    have v := through u d
    have w := far_length (u.mono fun e => e.2)
    exact Ev.and (by ugrow [v.1.value, t, w]) (by ugrow [v.2.value, t, w])
  · filter_upwards [l.scale.K_pos, pit_pos l, ev_not.mpr u] with _ k pit' v
    obtain ⟨e, s⟩ := (inert k pit' v p).self_of_nhds
    rw [e, s, sub_self, norm_zero, abs_zero, and_self]
    exact mul_nonneg (by norm_num) (radius_nonneg _)

theorem minor : Minor l.scale (front K p) where
  near v := by
    by_cases u : Ev (On K v)
    · obtain ⟨_, t, d⟩ := h.tiny _ u
      have w := (through u d).2
      have r := length_bound l.scale (y := v) (by ugrow [u.mono fun e => e.1])
      exact ⟨_, t, w.mono (by ugrow [r]), w⟩
    · exact ⟨0, by ugrow [], asleep (ev_not.mpr u), asleep (ev_not.mpr u)⟩
  rate v := by
    by_cases u : Ev (On K v)
    · exact (through u (h.rate _ u)).2
    · exact asleep (ev_not.mpr u)
  polar v := by
    filter_upwards [h.small (z := v)] with _ e
    refine ⟨(polar e.1).1, e.2, ?_⟩
    simpa only [(polar e.1).2, add_sub_cancel_left] using e.1

theorem tuning : Radar.Tuning l.scale (radar K p) := h.minor.tuning

end Charges

theorem pull_zone (u : Warp l.scale f) (h : Ev (‖y‖ ≤ D / 4 ∧ FarY K y)) :
    Ev (‖f y‖ < D / 3 ∧ 2 * pit K < radius (f y) ∧ Far K (f y)) := by
  have d : Ev (2 * pit K < radius (f y)) := by
    unfold pit
    unfold FarY at h
    ugrow [h, u.radius' y, show Ev (0 ≤ radius (f y)) from .of_forall (radius_nonneg _),
      l.scale.K_pos, l.scale.log_pos, l.scale.huge.log.one_strict]
  filter_upwards [d, h, u.norm y, l.scale.K_pos, pit_pos l] with _ t w n k e
  exact ⟨by rlinear [w.1, n, len_pos], t, (div_le_iff₀' k).mp
    ((show pit K ≤ 2 * pit K by rlinear [e]).trans t.le)⟩

local notation "B" => Radar.back (radar l.scale.K p)

theorem Charges.calibration (h : Charges l p) (hy : Ev (‖y‖ ≤ D / 4 ∧ FarY K y))
    (j : Bool) :
    Ev (p j ∘ B =ᶠ[𝓝 y] cone j) := by
  have u := pull_zone (warp_back h.tuning) hy
  have d : Ev (∀ v, |shift K p v| ≤ 0.0001 * radius v) :=
    ev_forall.mpr fun v => (h.small (z := v)).mono fun e => e.1
  filter_upwards [u, d, pit_pos l, h.tuning.pair] with _ w e pit' v
  have t := v.back.cd.continuous.tendsto y
  filter_upwards [t.norm.eventually (gt_mem_nhds w.1),
    ((continuous_radius.tendsto _).comp t).eventually (lt_mem_nhds w.2.1)] with x n r
  have one : gate K (B x) = 1 := by
    rw [gate, cap_one (le_of_lt n), shell_one pit' (le_of_lt r), one_mul]
  exact (calibrate (e _) one j).trans (congrArg _ (v.right_inv x))

end Route

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Munx
