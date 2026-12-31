module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.AwakeAPI
public import OAI.Analysis.AsymptoticField.MovingDomain.RegularizedNewtonPotential
import OAI.Analysis.AsymptoticField.SpacetimeFrames
import OAI.Analysis.AsymptoticField.MovingDomain.CompositionBounds
import OAI.Analysis.AsymptoticField.BoundsOnDiscs
import OAI.Analysis.AsymptoticField.Chain
import OAI.Analysis.AsymptoticField.Arctan
import OAI.LinearAlgebra.CrossProduct.Adjugate
import OAI.Analysis.AsymptoticField.MVT
import OAI.Analysis.AsymptoticField.Ultrametric

/-!
# Propagating colors: filing across breaks; awake metric and emissions

Proofs `epochProof`, `awakeProof` of the `EpochAPI`, `AwakeAPI`.

## Ledgers and colors

Filing through a cap jump; and stability under spatial derivatives
and small shifts.

**Jump.** Work backwards first, integrating from `b`, where we
have the strongest spatial directions of the ledger. Then the primitive
is automatically Filed. If the integrand is Lit, so is the primitive:
on each color interval it's the integral from the color's gate
plus a static field with full wide control.

Filing and Lit implies **improved** spatial filing at launch. Indeed,
Lit gives bounded discs in axial directions there. For at least one color,
these combine with the directions already present by Filing to
give the wide cap there too. So to integrate from launch subtract the
launch value of the backward primitive: still Filed and Lit.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open SpatialIntegral OAI.Analysis.PotentialTheory.BiotSavart
open OAI.LinearAlgebra.CrossProduct
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.MovingDomain

open Set Analysis.AsymptoticField
open scoped FastCol

section
variable [Scale]

namespace Epoch

variable {X : Type} {X₀} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
    [FiniteDimensional 𝓡 X]
  {Y : Type} {Y₀} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
    [FiniteDimensional 𝓡 Y]

variable {L : MovingDomain.Ledger X} {a b stars} (h : Epoch L a b stars)
  {t u : 𝓡} {s : Sky X} {f : 𝓡 × X → Y}

include h

omit [FiniteDimensional 𝓡 X] in
theorem compare (ht : t ∈ L.clock.dom) (hu : u ∈ L.clock.dom)
    (le : (Ledger.pet L) t ⊆ (Ledger.pet L) u) : (L.slice t).Sub (L.slice u) :=
  ⟨(h.slice_dom ht).le.trans (h.slice_dom hu).ge, fun _ => le⟩

omit [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X] in
theorem staticWide {g : X → Y} (hg : MovingDomain.HasLineExtensionBound (L.slice b) g) :
    MovingDomain.HasLineExtensionBound L.sheet (fun p => g p.2) ∧
      ∀ s ∈ stars, Lit s (fun p => g p.2) := by
  obtain ⟨A, hg⟩ := hg
  constructor
  · refine (MovingDomain.LineExtensionBound.of_days h.ok hg.nonneg ?_ fun t ht =>
      (hg.restrict (h.compare ht h.stop (h.widest ht))).from_slice h.ok ht).filed
    exact hg.ni.comp NearlyInternalOn.id.snd
      fun _ hp => (h.slice_dom h.stop).ge (h.mk_mem.mp hp).2
  · refine fun s hs => .static fun x hx d hd => ?_
    rw [h.dom hs, ← h.slice_dom h.stop] at hx
    have dsc := (hg.fare ((h.ok.slice h.stop).ray hx (h.width hs d hd))).bdisc
    simp only [smul_smul] at dsc
    exact ⟨_, dsc⟩

theorem improve (hf : MovingDomain.HasLineExtensionBound L f) (hl : ∀ s ∈ stars, Lit s f) :
    MovingDomain.HasLineExtensionBound (L.slice b) (fun x => f (a, x)) := by
  obtain ⟨A, P⟩ := hf.slice h.ok h.start
  rcases h.jump with e | ⟨s, hs, hj⟩
  · exact (P.restrict (h.compare h.stop h.start e.ge)).filed
  let Q := {v : X | ∃ d : 𝓡, ‖d‖ < s.color.width ∧ v = d • s.axis}
  let R := Ledger.pet L b
  have eq : L.slice b = MovingDomain.plate (L.slice a).dom R := by rw [← h.slice_dom h.stop]; rfl
  rw [eq]
  have ok := h.ok.slice h.stop
  rw [eq] at ok
  refine (MovingDomain.LineExtensionBound.plate_jump
    (P := Ledger.pet L a) (Q := Q) P (h.ok.slice h.start)
    ok (MovingDomain.cap_dilates (h.ok.linear h.stop)) ?_ ?_ ?_).filed
  · rintro x hx _ ⟨d, hd, rfl⟩ u hu
    exact (ok.move hx (h.width hs d hd) u hu).1
  · intro v hv
    obtain ⟨d, hd, e⟩ := hj v hv
    exact ⟨_, ⟨d, hd, rfl⟩, e⟩
  · rintro x hx _ ⟨d, hd, rfl⟩
    -- Slightly bigger disc to get Fare.
    obtain ⟨c, hc, hd'⟩ := MovingDomain.exists_dilator hd
    rw [← norm_mul] at hd'
    have hx' := (h.dom hs).ge hx
    obtain ⟨_, dsc⟩ := (hl s hs).ends hx' hd' (t := a) (by rw [h.launch hs]; exact .inl rfl)
    have bd : BDisc (fun z => f (a, x + (z * (c * d)) • s.axis)) A := by
      refine ⟨dsc.tate, fun hz => P.bound ((h.dom hs).le (h.stable hs hx' ?_))⟩
      exact (norm_mul_le ..).trans_lt
        ((mul_le_of_le_one_left (norm_nonneg _) hz.le).trans_lt hd')
    have ne : c ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hc)
    refine (BDisc.fare bd (r := c⁻¹) (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hc)).congr
      fun t _ => ?_
    dsimp only
    rw [mul_comm c⁻¹, mul_assoc, inv_mul_cancel_left₀ ne, smul_smul]

def fromTime (c : 𝓡) (f : 𝓡 × X → Y) (p : 𝓡 × X) :=
  intervalIntegral c p.1 fun t => f (t, p.2)

omit [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]
  [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 Y] in
theorem column {A} (hf : MovingDomain.LineExtensionBound L f A) {x} (hx : x ∈ (L.slice a).dom) :
    MovingDomain.LineExtensionBound L.clock.sheet (fun t => f (t, x)) A :=
  MovingDomain.LineExtensionBound.of_clock h.ok.clock hf.nonneg
    (hf.ni.comp (NearlyInternalOn.id.prod
      (NearlyInternalOn.const _)) fun _ ht => h.mk_mem.mpr ⟨ht, hx⟩)
    (fun _ ht => hf.timely h.ok (_, x) (h.mk_mem.mpr ⟨ht, hx⟩))

omit [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X] [FiniteDimensional 𝓡 Y] in
theorem identity (hf : MovingDomain.HasLineExtensionBound L f) (ht : t ∈ L.clock.dom)
    {p} (hp : p ∈ L.dom) :
    fromTime t f p + fromTime b f (t, p.2) = fromTime b f p :=
  have n := (h.column hf.loan (h.mk_mem.mp hp).2).ni
  (add_comm ..).trans (n.intervalIntegral_adjacent h.connected h.stop ht (h.ok.time hp))

theorem reverseFiled (hf : MovingDomain.HasLineExtensionBound L f) :
    MovingDomain.HasLineExtensionBound L.sheet (fromTime b f) := by
  obtain ⟨A, hf⟩ := hf
  obtain ⟨R, hR⟩ := h.ok.clock.bounded
  have dist (t) (ht : t ∈ L.clock.dom) : ‖t - b‖ ≤ R :=
    um_sub (hR _ ht) (hR _ h.stop)
  refine ⟨R * A, MovingDomain.LineExtensionBound.of_slice h.ok
    (mul_nonneg ((norm_nonneg _).trans (hR b h.stop)) hf.nonneg)
    ?_ ?_ ?_⟩
  · exact NearlyInternalOn.ci
      (hf.ni.comp (NearlyInternalOn.id.snd.prod NearlyInternalOn.id.fst.snd) fun _ hp =>
      h.mk_mem.mpr ⟨h.connected.uIcc_subset h.stop (h.ok.time hp.1) hp.2,
        (h.mk_mem.mp hp.1).2⟩) (.const _) NearlyInternalOn.id.fst
  · intro t ht
    have sub := h.connected.uIcc_subset h.stop ht
    refine (MovingDomain.LineExtensionBound.ci (A := A)
      (hf.ni.comp (NearlyInternalOn.id.snd.prod NearlyInternalOn.id.fst) fun _ hp =>
        h.mk_mem.mpr ⟨sub hp.2, (h.slice_dom ht).le hp.1⟩) ?_).filed
    intro u hu
    refine (hf.slice h.ok (sub hu)).restrict (h.compare ht (sub hu) ?_)
    rcases mem_uIcc.mp hu with h' | h'
    · exact (h.widest ht).trans (h.mono h.stop (sub hu) h'.1)
    · exact h.mono ht (sub hu) h'.1
  · intro p hp w hw
    exact ((h.column hf (h.mk_mem.mp hp).2).intervalIntegral_clock
      h.ok.clock h.connected h.stop dist).clock_fare
      h.ok.clock (h.ok.time hp) hw

theorem reverseLit (hf : MovingDomain.HasLineExtensionBound L f) (hs : s ∈ stars) (hl : Lit s f) :
    Lit s (fromTime b f) := by
  have hg := h.gate_mem hs
  have atGate := ((h.reverseFiled hf).slice h.ok hg).restrict
    (h.compare h.stop hg (h.wide hs).ge)
  exact (hl.back.add ((h.staticWide atGate).2 s hs)).congr (h.stable hs)
    fun _ hp => (h.identity hf hg ((h.fit hs).sub hp)).symm

theorem integrate (hf : MovingDomain.HasLineExtensionBound L f) (hl : ∀ s ∈ stars, Lit s f)
    {c} (hc : c ∈ L.clock.dom) (hc' : c = a ∨ ∀ s ∈ stars, s.color.gate ≤ c) :
    MovingDomain.HasLineExtensionBound L.sheet
      (fromTime c f) ∧ ∀ s ∈ stars, Lit s (fromTime c f) := by
  have p := h.reverseFiled hf
  have l := fun s hs => h.reverseLit hf hs (hl s hs)
  have wide : MovingDomain.HasLineExtensionBound (L.slice b) (fun x => fromTime b f (c, x)) := by
    rcases hc' with e | hc'
    · rw [e]
      exact h.improve p l
    refine (p.slice h.ok hc).restrict (h.compare h.stop hc ?_)
    rcases h.jump with e | ⟨s, hs, _⟩
    · exact e.ge.trans (h.narrowest hc)
    · exact (h.wide hs).ge.trans (h.mono (h.gate_mem hs) hc (hc' s hs))
  obtain ⟨d, k⟩ := h.staticWide wide
  have e := fun {q} (hp : q ∈ L.dom) => eq_sub_of_add_eq (h.identity hf hc hp)
  exact ⟨(p.loan.sub d.loan).filed.congr (@e),
    fun s hs => ((l s hs).sub (k s hs)).congr (h.stable hs)
      fun _ hp => e ((h.fit hs).sub hp)⟩

end Epoch

/-! ### Spatial Taylor expansion -/

open Filter Topology

namespace Sky.Fit
variable {X : Type} {X₀} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
    [FiniteDimensional 𝓡 X]
  {Y : Type} {Y₀} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
    [FiniteDimensional 𝓡 Y]

variable {L : MovingDomain.Ledger X} {s : Sky X} {f : 𝓡 × X → Y} (hs : s.Fit L)

theorem taylor {A} (hf : MovingDomain.LineExtensionBound L f A) (h : L.OK)
    (n : ℕ) {p : 𝓡 × X} (hp : p ∈ L.dom) {v r} (hv : ‖L.cap p.1 v‖ ≤ r)
    {t : 𝓡} (ht : ‖t‖ * r < 1) :
    ‖f (p.1, p.2 + t • v) - ∑ k ∈ Finset.range n,
      (t ^ k / k.factorial) • cds univ (List.replicate k (0, v)) f p‖ ≤
      ‖t‖ ^ n * (r ^ n * A) := by
  have bound (n : ℕ) : MovingDomain.LineExtensionBound (L.day p.1)
    (cds univ (List.replicate n (0, v)) f) (r ^ n * A) := by
    induction n with
    | zero => rw [pow_zero, one_mul]; exact hf.day _
    | succ n ih =>
      rw [List.replicate_succ, cds_cons]
      apply (ih.dirDerivWithin_space_day h (h.time hp) v).mono
      rw [pow_succ', mul_assoc r, mul_comm r]
      exact mul_le_mul_of_nonneg_left hv ih.nonneg
  have e (u : 𝓡) : p + u • ((0 : 𝓡), v) = (p.1, p.2 + u • v) := by simp [Prod.ext_iff]
  have seg (u) (hu : u ∈ uIcc 0 t) : p + u • ((0 : 𝓡), v) ∈ (L.day p.1).dom := by
    rw [e]
    refine ⟨h.add_mem hp ?_, (h.refl hp).1⟩
    rw [(h.linear (h.time hp)).map_smul, norm_smul]
    exact (mul_le_mul (dc_norm_step hu) hv (norm_nonneg _) (norm_nonneg _)).trans_lt ht
  rw [← e]
  exact (hf.reg h.sheet).taylor_le_open h.sheet.open_dom n
    (fun _ hu => (seg _ hu).1) fun _ hu => (bound n).bound (seg _ hu)

include hs

/-- Approximate a spatial derivative by difference quotients uniformly
on the sky. The second conclusion is used for the two-point metric. -/
theorem slope (hf : MovingDomain.HasLineExtensionBound L f) (v : X) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t : 𝓡 in 𝓝[≠] 0,
      (∀ p ∈ s.box, ‖dirDerivWithin univ (0, v) f p -
        t⁻¹ • (f (p.1, p.2 + t • v) - f p)‖ ≤ ε) ∧
      (∀ x ∈ s.dom, x + t • v ∈ s.dom) := by
  obtain ⟨A, hf⟩ := hf
  obtain ⟨C, hC⟩ := hs.ok.upper
  obtain ⟨δ, hδ, thick⟩ := hs.thick
  let r := C * ‖v‖
  have tiny (B) {d : ℝ} (hd : 0 < d) : ∀ᶠ t : 𝓡 in 𝓝[≠] 0, ‖t‖ * B < d :=
    (tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_norm.mul continuous_const).tendsto _)).eventually
        (gt_mem_nhds (by simpa using hd))
  filter_upwards [self_mem_nhdsWithin, tiny r zero_lt_one, tiny (r ^ 2 * A) he,
    tiny ‖v‖ hδ] with t ne ht he' hδ'
  change t ≠ 0 at ne
  constructor
  · intro p hp
    have tay := taylor hf hs.ok 2 (hs.sub hp) (hC _ (hs.ok.time (hs.sub hp)) v) ht
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, pow_zero, pow_one,
      one_smul, zero_add, List.replicate_zero, List.replicate_one, cds_nil, cds_cons] at tay
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr ne)
    rw [norm_sub_rev, ← norm_smul, smul_sub, smul_inv_smul₀ ne, sub_sub]
    refine tay.trans ?_
    rw [sq ‖t‖, mul_assoc]
    exact mul_le_mul_of_nonneg_left he'.le (norm_nonneg _)
  · intro x hx
    apply thick x hx
    rwa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]

theorem derivLit (hf : MovingDomain.HasLineExtensionBound L f) (hl : Lit s f) (v : X) :
    Lit s (dirDerivWithin univ (0, v) f) := by
  refine Lit.approx hs.stable fun _ he => ?_
  obtain ⟨t, h, m⟩ := (hs.slope hf v he).exists
  refine ⟨_, (Lit.const _).smul_base (Lit.sub ?_ hl), h⟩
  intro x hx d hd
  exact (hl (m x hx) hd).congr fun _ _ => by
    simp only [Sky.line]
    rw [add_right_comm]

theorem sliceLit (hf : MovingDomain.HasLineExtensionBound L f) (hl : Lit s f) (v : X) :
    Lit s (fun p => dirDerivWithin univ v (fun x => f (p.1, x)) p.2) :=
  (hs.derivLit hf hl v).congr hs.stable
    fun _ hp => (hf.loan.cjet_ledger hs.ok (hs.sub hp)).reg.dirDerivWithin_right _

variable {g : 𝓡 × X → X}

-- Along a variable direction: the iterated derivative is polynomial in this
-- direction. Expand the outer occurrence, then commute it to the inside.
theorem termLit (hf : MovingDomain.HasLineExtensionBound L f) (hl : Lit s f) (hg : Lit s g) (n : ℕ) :
    Lit s (fun p => cds univ (List.replicate n (0, g p)) f p) := by
  induction n generalizing f with
  | zero => exact hl
  | succ n ih =>
    let c := Module.finBasis 𝓡 X
    refine (Lit.sum (s := Finset.univ) (fun i _ => (hg.linear (c.coord i)).smul_base
      (ih (hf.cd hs.ok.sheet (0, c i)) (hs.derivLit hf hl (c i))))).congr hs.stable ?_
    intro p hp
    dsimp only
    rw [List.replicate_succ, cds_cons]
    let l := List.replicate n ((0 : 𝓡), g p)
    have ha := (hf.loan.cjet_ledger hs.ok (hs.sub hp)).reg
    have e : ((0 : 𝓡), g p) = ∑ i, c.repr (g p) i • ((0 : 𝓡), c i) := by
      have e := congrArg (LinearMap.inr 𝓡 𝓡 X) (c.sum_repr (g p)).symm
      simp only [map_sum, map_smul] at e
      exact e
    change dirDerivWithin univ (0, g p) (cds univ l f) p = _
    conv_lhs => rw [dirDerivWithin_univ, e, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have perm : ((0, c i) :: l).Perm (l ++ [(0, c i)]) :=
      List.perm_append_comm (l₁ := [(0, c i)]) (l₂ := l)
    rw [map_smul, ← dirDerivWithin_univ, ← cds_cons, ha.cds_perm perm, cds_append]
    rfl

theorem shiftLit (hf : MovingDomain.HasLineExtensionBound L f) (hl : Lit s f) (hg : Lit s g)
    (small : ∃ r : ℝ, r < 1 ∧ ∀ p ∈ s.box, ‖L.cap p.1 (g p)‖ ≤ r) :
    Lit s (fun p => f (p.1, p.2 + g p)) := by
  obtain ⟨r, lt, h⟩ := small
  obtain ⟨A, hf⟩ := hf
  refine Lit.approx hs.stable fun ε he => ?_
  have lt' := max_lt lt zero_lt_one
  obtain ⟨n, _, hn⟩ := MovingDomain.exists_power_small (le_max_right _ _) lt' A he
  refine ⟨_, Lit.sum (s := Finset.range n) (fun k _ =>
    (Lit.const ((1 : 𝓡) ^ k / k.factorial)).smul_base (hs.termLit hf.filed hl hg k)),
    fun p hp => ?_⟩
  refine le_trans ?_ hn
  simpa only [one_smul, norm_one, one_pow, one_mul] using
    taylor hf hs.ok n (hs.sub hp) ((h p hp).trans (le_max_left _ 0))
      (t := 1) (by rwa [norm_one, one_mul])

end Sky.Fit

end

public theorem epochProof : EpochAPI where
  tools := by
    intros
    exact {
      dirDerivWithin_space hl hs hf := hs.derivLit hf hl
      dirDerivWithin_slice hl hs hf := hs.sliceLit hf hl
      shift hl hs hf := hs.shiftLit hf hl
      at_start := Epoch.improve
      static := Epoch.staticWide
      prim := Epoch.integrate
    }

/-!
## Metric from awake placements

Inverse length of each fixed direction under frame transport passes the
color tests. We recover it by a sufficiently small difference quotient,
already tested by Awakeness (with a much smaller regularizer); frame
directions are bounded away from zero so we just use the relative
expansion.

Then the same holds with frame replaced by cofactor, by an integral formula
for the inverse area.
-/

section
variable [Scale]

open scoped Matrix Matrix.Norms.Elementwise

namespace Glow

variable {a b : 𝓡} {H : Hue a b} {F : 𝓡 × 𝓡 → AsymptoticMatrix3}

/-- Frame uniformly bounded below. -/
private theorem lower (h : Glow H F) (det : ∀ p ∈ hueBox a b, (F p).det = 1) :
    ∃ c, 0 < c ∧ ∀ p ∈ hueBox a b, ∀ v, c * ‖v‖ ≤ ‖F p *ᵥ v‖ := by
  obtain ⟨A, hA⟩ := h.adjugate.bounded
  have pos : 0 < max A 1 := lt_max_of_lt_right zero_lt_one
  refine ⟨_, inv_pos.mpr pos, fun p hp v => (inv_mul_le_iff₀ pos).mpr ?_⟩
  have t := norm_mulVec_le (F p).adjugate (F p *ᵥ v)
  rw [adj_mulVec_cancel (det p hp)] at t
  exact t.trans (mul_le_mul_of_nonneg_right ((hA p hp).trans (le_max_left ..)) (norm_nonneg _))

end Glow

namespace Awake

open Filter IsUltrametricDist

variable [EpochAPI] {s : Sky AsymptoticVector3} {L : MovingDomain.Ledger AsymptoticVector3}
  {Y : 𝓡 × AsymptoticVector3 → AsymptoticVector3}

private theorem lit_frame (h : Awake s Y) (hs : s.Fit L)
    (hf : MovingDomain.HasLineExtensionBound L Y) :
    Lit s (MovingDomain.frame Y) :=
  Lit.of_entry fun i j => (h.lit.dirDerivWithin_slice hs hf (asymptoticUnitVec j)).apply i

theorem metric (h : Awake s Y) (hs : s.Fit L)
    (hf : MovingDomain.HasLineExtensionBound L Y)
      (det : ∀ p ∈ s.box, (MovingDomain.frame Y p).det = 1) (n : AsymptoticVector3) :
    Lit s (fun p => (clen (MovingDomain.frame Y p *ᵥ n))⁻¹) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Matrix.mulVec_zero]
    exact Lit.const _
  intro x hx d hd
  have g := h.lit_frame hs hf hx hd
  have map := hs.stable.maps hx hd
  obtain ⟨c, hc, low⟩ := g.lower (fun _ hp => det _ (map hp))

  -- Short chord, then even shorter regularizer.
  let ε := (1 / 2) * (c * ‖n‖)
  have he : 0 < ε := mul_pos (by norm_num) (mul_pos hc (norm_pos_iff.mpr hn))
  obtain ⟨t, ne, approx, move⟩ := ((eventually_mem_nhdsWithin).and (hs.slope hf n he)).exists
  have nt : 0 < ‖t‖ := norm_pos_iff.mpr ne
  obtain ⟨r, hr, dist⟩ := h.dist
  obtain ⟨δ, nδ, hδ⟩ := NormedField.exists_norm_lt 𝓡 (lt_min hr (mul_pos nt he))
  obtain ⟨lt, small⟩ := lt_min_iff.mp hδ

  let v p := MovingDomain.frame Y (s.line x d p) *ᵥ n
  let u p := Y (s.line (x + t • n) d p) - Y (s.line x d p)
  let H := s.color.hue hd
  have i : Glow H (fun p => (clen (Matrix.vecCons δ (u p)))⁻¹) := by
    simp only [clen_cons]
    exact dist δ (norm_pos_iff.mp nδ) lt _ (move x hx) x hx d hd

  have gv : Glow H (fun p => Matrix.vecCons 0 (t • v p)) :=
    (Glow.const _).vecCons ((Glow.const _).smul_base (g.mulVec (.const _)))
  suffices k : Glow H (fun p => (clen (Matrix.vecCons 0 (t • v p)))⁻¹) by
    simp only [clen_cons_zero, clen_smul] at k
    exact ((Glow.const |t|).mul k).congr (fun p _ =>
      show (clen (v p))⁻¹ = |t| * (|t| * clen (v p))⁻¹ from by
        rw [mul_inv, mul_inv_cancel_left₀ (abs_ne_zero.mpr ne)])

  refine gv.length_perturb i (by norm_num : (1 : ℝ) / 2 < 1) fun p hp => ?_
  have bound : ‖t • v p - u p‖ ≤ ‖t‖ * ε := by
    rw [← smul_inv_smul₀ ne (u p), ← smul_sub, norm_smul]
    refine mul_le_mul_of_nonneg_left ?_ nt.le
    have e : s.line (x + t • n) d p = ((s.line x d p).1, (s.line x d p).2 + t • n) := by
      simp only [Sky.line]
      rw [add_right_comm]
    unfold v u
    rw [e, MovingDomain.frame_mulVec
      ((hf.reg hs.ok.sheet).regAt (hs.ok.open_dom.mem_nhds (hs.sub (map hp))))]
    exact approx _ (map hp)

  have hi : ‖t‖ * ε ≤ (1 / 2) * ‖t • v p‖ := by
    unfold ε
    rw [norm_smul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (low p hp n) nt.le) (by norm_num)
  have le : ‖t • v p‖ ≤ ‖u p‖ :=
    (um_eq_rel (by norm_num) (um_symm (bound.trans hi))).ge
  rw [Matrix.cons_sub_cons, norm_cons, norm_cons, zero_sub, norm_neg]
  exact (max_le small.le bound).trans (hi.trans
    (mul_le_mul_of_nonneg_left (le.trans (le_max_right ..)) (by norm_num)))

end Awake

private theorem cross_surj (n : AsymptoticVector3) : ∃ x y, n = x ⨯₃ y := by
  obtain ⟨v, vn, orth⟩ : ∃ v, v ≠ 0 ∧ n ⬝ᵥ v = 0 := by
    by_cases h : n 0 = 0
    · exact ⟨![1, 0, 0], fun e => one_ne_zero (congrFun e 0),
        by simp [dotProduct, Fin.sum_univ_three, h]⟩
    · exact ⟨![-n 1, n 0, 0], fun e => h (congrFun e 1),
        by simp [dotProduct, Fin.sum_univ_three, mul_comm]⟩
  refine ⟨v, (v ⬝ᵥ v)⁻¹ • (n ⨯₃ v), ?_⟩
  rw [map_smul, cross_cross_eq_smul_sub_smul', orth, zero_smul, sub_zero,
    inv_smul_smul₀ (asymptoticVector_dot_self_pos vn).ne']

namespace Glow

variable {a b : 𝓡} {H : Hue a b} {F : 𝓡 × 𝓡 → AsymptoticMatrix3}

open Perimeter

private theorem edge_light (h : Glow H F) (det : ∀ p ∈ hueBox a b, (F p).det = 1)
    (dir : ∀ n, Glow H (fun p => (clen (F p *ᵥ n))⁻¹)) {x y : AsymptoticVector3} (ne : x ⨯₃ y ≠ 0) :
    Glow H (fun p => edge (F p *ᵥ x) (F p *ᵥ y)) := by
  obtain ⟨c, hc, low⟩ := h.lower det
  have yp : 0 < ‖y‖ := norm_pos_iff.mpr (by rintro rfl; exact ne (by simp))
  let m := c * (‖x ⨯₃ y‖ / ‖y‖)
  have mp : 0 < m := mul_pos hc (div_pos (norm_pos_iff.mpr ne) yp)
  have bd {p} (hp : p ∈ hueBox a b) (t : 𝓡) : m ≤ ‖F p *ᵥ (x + t • y)‖ := by
    refine le_trans (mul_le_mul_of_nonneg_left ((div_le_iff₀ yp).mpr ?_) hc.le)
      (low _ hp _)
    simpa using norm_crossProduct_le (x + t • y) y
  unfold edge
  simp only [← Matrix.mulVec_smul, ← Matrix.mulVec_add, ← sq_clen, ← inv_pow]
  refine paramCI (fun t _ => (dir _).pow 2) ?_ (A := m⁻¹ ^ 2) ?_
  · intro z hz
    refine (((((h.ni hz).comp NearlyInternalOn.id.snd (fun _ hp => hp.2)).mulVec
      ((NearlyInternalOn.const _).add (NearlyInternalOn.id.fst.smul (.const _)))).clen).inv ?_).pow _
    exact fun p hp => clen_eq_zero.not.mpr (norm_pos_iff.mp
      (mp.trans_le (bd (p := (p.2, z)) ⟨hp.2, hz⟩ p.1)))
  · intro t _ p hp
    rw [norm_pow, norm_inv, norm_clen]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ mp (bd hp t)) _

theorem cofactor (h : Glow H F) (det : ∀ p ∈ hueBox a b, (F p).det = 1)
    (dir : ∀ n, Glow H (fun p => (clen (F p *ᵥ n))⁻¹)) (n) :
    Glow H (fun p => (clen ((F p).adjugateᵀ *ᵥ n))⁻¹) := by
  rcases eq_or_ne n 0 with rfl | ne
  · simp only [Matrix.mulVec_zero]
    exact const _
  obtain ⟨x, y, rfl⟩ := cross_surj n
  have ne' : y ⨯₃ x ≠ 0 := by rwa [← cross_anticomm, neg_ne_zero]
  refine (((h.edge_light det dir ne).add (h.edge_light det dir ne')).mul (const cpi⁻¹)).congr
    fun p hp => ?_
  dsimp only
  rw [Matrix.adjugate_transpose, ← CrossMatrix.cross_mulVec]
  refine area_inverse_eq ?_
  intro e
  have k := congrArg ((F p)ᵀ *ᵥ ·) e
  rw [transpose_cross_pair, det p hp] at k
  exact ne (by simpa using k)

end Glow

theorem Awake.dualMetric [EpochAPI] {s : Sky AsymptoticVector3} {L Y} (h : Awake s Y)
    (hs : s.Fit L) (hf : MovingDomain.HasLineExtensionBound L Y)
      (det : ∀ p ∈ s.box, (MovingDomain.frame Y p).det = 1) (n : AsymptoticVector3) :
    Lit s (fun p => (clen ((MovingDomain.frame Y p).adjugateᵀ *ᵥ n))⁻¹) :=
  fun _ hx _ hd => (h.lit_frame hs hf hx hd).cofactor
    (fun _ hp => det _ (hs.stable.maps hx hd hp))
    (fun m => h.metric hs hf det m hx hd) n

end

/-!
## Emission from awake placements

The regularized operation can be tested by integrating at constant
*label* offset from the observer label (just translate the integration
variable). Thus all the distance tests are on simultaneous shifts,
exactly what's guaranteed by Awakeness.

The offset-integrand is itself a Lading over observer labels; thus
we need no explicit estimates for passing Glow through the integral.
And we use Door convergence uniformly over the whole compact time
interval; no other estimates needed here.
-/

open Filter

section
variable [Scale]

theorem Glow.cube {a b r : 𝓡} {H : Hue a b} {n : ℕ}
    {f : (𝓡 × 𝓡) → AsymptoticVector n → AsymptoticVector3} {B}
    (hb : hueBox a b ⊆ B) (k : KSet B)
    (g : ∀ y, Glow H (fun p => f p y))
    (h : NearlyInternalOn (fun q => f q.1 q.2) (B ×ˢ univ)) :
    Glow H (fun p => cubeIntegral r (f p)) := by
  induction n with
  | zero => exact g 0
  | succ n ih =>
    let I := uIcc (-r) r
    have ni : NearlyInternalOn (fun q => cubeIntegral r (fun x => f q.2 (Fin.cons q.1 x))) (I ×ˢ B) :=
      NearlyInternalOn.cubeIntegral <| h.comp
        (NearlyInternalOn.id.fst.snd.prod
          (NearlyInternalOn.fin_cons NearlyInternalOn.id.fst.fst NearlyInternalOn.id.snd))
        (fun _ hp => ⟨hp.1.2, trivial⟩)
    obtain ⟨A, -, bd⟩ := (kSet_uIcc.prod k).exists_bound ni
    unfold cubeIntegral
    refine paramCI (A := A) (fun y _ => ih (fun _ => g _)
      (h.comp (NearlyInternalOn.id.fst.prod
        (NearlyInternalOn.fin_cons (NearlyInternalOn.const y) NearlyInternalOn.id.snd))
        (fun _ hp => ⟨hp.1, trivial⟩))) ?_ ?_
    · exact fun z hz => ni.comp
        (NearlyInternalOn.id.fst.prod (NearlyInternalOn.id.snd.prod (.const z)))
        (fun _ hp => ⟨hp.1, hb ⟨hp.2, hz⟩⟩)
    · exact fun y hy p hp => bd (y, p) ⟨hy, hb hp⟩

variable {s : Sky AsymptoticVector3} {S : Set (𝓡 × AsymptoticVector3)}

theorem Lading.lit {f : (𝓡 × AsymptoticVector3) × AsymptoticVector3 → AsymptoticVector3}
    (h : MovingDomain.Lading S (S ×ˢ univ) f) (hs : s.Stable) (sub : s.box ⊆ S)
    (g : ∀ y, Lit s (fun p => f (p, y))) :
    Lit s (fun p => spaceIntegral (MovingDomain.freeze f p)) := by
  intro x hx d hd
  let B := s.color.period ×ˢ Icc (-1) (1 : 𝓡)
  let l := s.line x d
  have ni : NearlyInternalOn l B := NearlyInternalOn.id.fst.prod
    ((NearlyInternalOn.const _).add ((NearlyInternalOn.id.snd.mul (.const _)).smul (.const _)))
  have k : KSet B := kSet_Icc.prod kSet_Icc
  have hb : hueBox s.color.launch s.color.gate ⊆ B := by
    refine fun p hp => ⟨hp.1, abs_le.mp (le_of_not_gt fun t => ?_)⟩
    exact not_le.mpr (show ‖p.2‖ < 1 from hp.2)
      (by simpa [norm_abs_eq_norm] using norm_mono zero_le_one t.le)
  have m : MapsTo l B S := by
    intro p hp
    refine sub ⟨hp.1, hs hx ?_⟩
    rw [norm_mul]
    have : ‖p.2‖ ≤ 1 := by
      simpa [norm_abs_eq_norm] using norm_mono (abs_nonneg _) (abs_le.mpr hp.2)
    exact (mul_le_of_le_one_left (norm_nonneg _) this).trans_lt hd
  obtain ⟨R, supp⟩ := h.uniform (k.image ni) m.image_subset
  obtain ⟨r, hr⟩ := NormedField.exists_lt_norm 𝓡 R
  refine (Glow.cube (r := |r|) (f := fun p => MovingDomain.freeze f (l p))
    hb k (fun y => g y hx hd)
    (h.reg.ni.comp ((ni.comp NearlyInternalOn.id.fst (fun _ hp => hp.1)).prod NearlyInternalOn.id.snd)
      (fun _ hp => ⟨m hp.1, trivial⟩))).congr ?_
  intro p hp
  rw [← norm_abs_eq_norm] at hr
  exact spaceIntegral_eq (h.regFreeze (m (hb hp))).ni (abs_nonneg _)
    (fun _ hy => supp _ (mem_image_of_mem _ (hb hp)) _ (hr.trans_le hy))

namespace Awake.Port

variable {op : (AsymptoticVector3 → AsymptoticVector3) → AsymptoticVector3 → AsymptoticVector3}
  {K : 𝓡 → AsymptoticVector3 → AsymptoticVector3 → AsymptoticVector3} {m : ℕ}
variable {U : Set 𝓡} {Y : 𝓡 × AsymptoticVector3 → AsymptoticVector3}
  {f : 𝓡 × AsymptoticVector3 → AsymptoticVector3}

/-- Inside the pullback integral at observer `q.1`, source `q.2`. -/
private def beam (K : 𝓡 → AsymptoticVector3 → AsymptoticVector3 → AsymptoticVector3)
    (δ : 𝓡) (S : Set (𝓡 × AsymptoticVector3))
    (Y : 𝓡 × AsymptoticVector3 → AsymptoticVector3) (f : 𝓡 × AsymptoticVector3 → AsymptoticVector3)
      (q : (𝓡 × AsymptoticVector3) × AsymptoticVector3) :=
  (MovingDomain.fibre S q.1.1).indicator
    (fun y => K δ (Y q.1 - Y (q.1.1, y)) (f (q.1.1, y))) q.2

private theorem beam_lading (d : MovingDomain.Door m op K) {δ : 𝓡} (hd : 0 < δ)
    (hy : MovingDomain.Travel S Y) (l : MovingDomain.Lading U S f) :
    MovingDomain.Lading S (S ×ˢ univ) (beam K δ S Y f) := by
  let D := S ×ˢ univ ∩ MovingDomain.feed Prod.fst ⁻¹' S
  have r : MovingDomain.Lading S D (fun q => f (q.1.1, q.2)) :=
    l.base hy.op RegularOn.id.fst (fun _ hp => (l.world hp).1)
  obtain ⟨_, k, i⟩ := r.compact
  have v : MovingDomain.Lading S D (fun q => K δ (Y q.1 - Y (q.1.1, q.2)) (f (q.1.1, q.2))) :=
    k.lading ((d.reg hd).after
      (((hy.reg.comp RegularOn.id.fst (fun _ hp => hp.1.1)).sub
        (hy.reg.comp (RegularOn.id.fst.fst.prod RegularOn.id.snd) (fun _ hp => hp.2))).prod r.reg))
      (i.of_imp (fun q _ hq => by
        rw [hq]
        exact (d.linear hd _).map_zero))
  refine v.indicator.congr fun q hq => ?_
  unfold beam
  by_cases hs : q.2 ∈ MovingDomain.fibre S q.1.1
  · rw [indicator_of_mem hs, indicator_of_mem (show q ∈ D from ⟨hq, hs⟩)]
  · rw [indicator_of_notMem hs, indicator_of_notMem (show q ∉ D from fun m => hs m.2)]

variable {C : Set (𝓡 × AsymptoticVector3)} (h : Awake.Port s S C Y)

include h

private theorem liftDoor (d : MovingDomain.Door m op K)
    (reg : RegularOn f S) (sup : MovingDomain.Inside S C f) (lit : Lit s f)
    (algebra : ∀ (δ a b : 𝓡) (H : Hue a b)
      (x : 𝓡 × 𝓡 → AsymptoticVector3) (v : 𝓡 × 𝓡 → AsymptoticVector3),
      Glow H x → Glow H v → Glow H (fun p => MovingDomain.Plummer.rad δ (x p)) →
      Glow H (fun p => K δ (x p) (v p))) :
    Lit s (MovingDomain.pullOp op S Y f) := by
  have sub : s.box ⊆ S := fun _ hp => (h.domain _ hp.1).ge hp.2
  obtain ⟨U, i, k⟩ := h.support
  have l := i.lading reg sup

  -- Door convergence.
  obtain ⟨r, hr, dst⟩ := h.awake.dist
  have c := d.tends_emitRaw h.travel l kSet_Icc k
  refine Lit.approx h.stable (fun ε he => ?_)
  have event := Metric.tendstoUniformlyOn_iff.mp c ε he
  obtain ⟨δ, err, hd, lt⟩ := (event.and ((eventually_mem_nhdsWithin).and
    (nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : 𝓡) hr)))).exists
  change 0 < δ at hd
  have small : ‖δ‖ < r := by simpa [Metric.mem_ball] using lt
  refine ⟨MovingDomain.pullRaw K δ S Y f, ?_, fun p hp =>
    (dist_eq_norm ..).ge.trans (err (MovingDomain.along Y p) ⟨hp.1, trivial⟩).le⟩

  -- Integral on offset labels.
  have b := beam_lading d hd h.travel l
  have v := b.translate RegularOn.id.snd (fun _ hp => ⟨hp.1, trivial⟩) (fun _ hp => ⟨hp.1, trivial⟩)
  refine (Lading.lit v h.stable sub ?_).congr h.stable
    (fun p hp => (spaceIntegral_translate
      ⟨(b.regFreeze (sub hp)).ni, b.bounded (sub hp)⟩ p.2).symm)
  intro y x hx c hc
  dsimp only [beam]
  have eq (p) : (s.line x c p).2 + y = (s.line (x + y) c p).2 := add_right_comm ..
  simp only [eq]

  -- Test a synchronized pair.
  by_cases hy : x + y ∈ s.dom
  · refine (algebra δ _ _ _ _ _
      ((h.awake.lit hx hc).sub (h.awake.lit hy hc)) (lit hy hc)
      (dst δ hd.ne' small x hx (x + y) hy c hc)).congr ?_
    exact fun _ hp => indicator_of_mem
      (show _ ∈ MovingDomain.fibre S _ from sub (h.stable.maps hy hc hp)) _
  · refine (Glow.const 0).congr fun p hp => indicator_of_notMem (fun m => ?_) _
    exact (h.stable.maps_not hy hc hp).2 ((h.domain _ hp.1).le m)

end Awake.Port
end

public theorem awakeProof [EpochAPI] [NearlyInternal.ColKernelTheory] : AwakeAPI where
  inv_len_frame := Awake.metric
  inv_len_cofactor := Awake.dualMetric
  pullLeray h _ reg sup lit := by
    refine h.liftDoor MovingDomain.door_cLeray reg sup lit ?_
    intros
    unfold MovingDomain.Plummer.leray MovingDomain.Plummer.gradDiv MovingDomain.Plummer.second
    jets

end PressureFeedback.MovingDomain

end

end OAI.MathematicalPhysics.NavierStokes
