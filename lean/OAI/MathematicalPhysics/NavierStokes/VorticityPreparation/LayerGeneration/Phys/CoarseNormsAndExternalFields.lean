module

public import OAI.Analysis.IncompressibleFlow.Vorticity.Equations
public import OAI.Analysis.Calculus.JetBounds.VectorCalculus
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Lights
public import OAI.Analysis.Calculus.JetBounds.Taylor

/-!
# Coarse norms and external fields

Bundle the regularity and unit jet of a history. Exploit that
the period itself is an intermediate large constant.
Here also the chamber input/output shortcut and estimates for
external velocities used in this implementation of the physical
step of Paper I.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Filter
open scoped ContDiff FastVector FastVorticity

namespace VorticityPreparation.LayerGeneration.Phys

/-- Cast differentiability order goals to ℕ. -/
scoped macro &"ordfee" : tactic => `(tactic| (norm_cast <;> omega))

/-- Differentiability budget in successive estimates. -/
abbrev tier (k i : ℕ) := i * (k + 100)

/-- Differentiability order goals, possibly involving `high` or a tier. -/
scoped macro &"tierfee" : tactic => `(tactic|
  first
  | simp only [high, tier] <;> first | omega | ordfee
  | omega
  | ordfee)

section
/-! ## Coarse bounds -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Keeping order and elliptic estimate costs under the length budget `L`. -/
structure Clip (L : ℝ) (k : ℕ) : Prop where
  order : k + 16 ≤ L
  bs : chamberBSC ≤ L

/-- A field priced at `A`. First slot says if continuous also promised. -/
structure Band (c : Bool) (L : ℝ) (I : Set ℝ) (k : ℕ)
    (f : ℝ → R3 → E) (A : ℝ) : Prop where
  clip : Clip L k
  reg : CxRPer k L f I
  cx : c = true → CxPer k L f I
  jet {t} : t ∈ I → JetBoundOn k 1 1 (f t) univ A

variable {c : Bool} {L A B : ℝ} {I J : Set ℝ} {k n : ℕ}

lemma Clip.pos (h : Clip L k) : 0 < L := by linarith [h.order]

lemma Clip.down (h : Clip L k) (hn : n ≤ k) : Clip L n :=
  ⟨le_trans (by gcongr) h.order, h.bs⟩

namespace Band

variable {f g : ℝ → R3 → E} (h : Band c L I k f A)
include h

lemma pos : 0 < L := h.clip.pos

omit h in
lemma cont (h : Band true L I k f A) : CxPer k L f I := h.cx rfl

lemma rough : Band false L I k f A := ⟨h.clip, h.reg, by simp, h.jet⟩

lemma slice {t} (ht : t ∈ I) : SpatiallyPeriodic k L (f t) := h.reg.slice t ht

lemma atX {t} (ht : t ∈ I) (x) : JetBoundAt k 1 1 (f t) x A := h.jet ht x trivial

lemma sup {t} (ht : t ∈ I) (x) : ‖f t x‖ ≤ A := (h.atX ht x).norm_le

lemma nn {t} (ht : t ∈ I) : 0 ≤ A := (norm_nonneg _).trans (h.sup ht 0)

lemma mono (hJ : J ⊆ I) : Band c L J k f A :=
  ⟨h.clip, h.reg.mono hJ, fun e => (h.cx e).mono hJ, fun ht => h.jet (hJ ht)⟩

lemma congr (he : EqOn g f I) : Band c L I k g A :=
  ⟨h.clip, h.reg.congr he, fun e => (h.cx e).congr he,
    fun ht => by rw [he ht]; exact h.jet ht⟩

lemma down (n) (hn : n ≤ k := by tierfee) : Band c L I n f A :=
  ⟨h.clip.down hn, h.reg.of_le (by exact_mod_cast hn),
    fun e => (h.cx e).of_le (by exact_mod_cast hn), fun ht => (h.jet ht).order hn⟩

lemma weaken (hle : A ≤ B) : Band c L I k f B :=
  ⟨h.clip, h.reg, h.cx, fun ht => (h.jet ht).weaken hle⟩

lemma trim (hle : A ≤ B) (hn : n ≤ k := by tierfee) : Band c L I n f B :=
  (h.down n hn).weaken hle

lemma bc {t} (ht : t ∈ I) : bcNorm k (f t) ≤ A :=
  (h.jet ht).sup_le univ_nonempty

omit h

lemma still (hc : Clip L k) {f : R3 → E} (hp : IsPer L f) (hj : JetBoundOn k 1 1 f univ A) :
    Band c L I k (fun _ => f) A := by
  have h : SpatiallyPeriodic k L f := ⟨hj.contDiff, hp⟩
  exact ⟨hc, h.cxRPer, fun _ => h.cxPer, fun _ => hj⟩

lemma zero (hc : Clip L k) : Band c L I k (0 : ℝ → R3 → E) 0 :=
  still hc (.const _) (fun _ _ => JetBoundAt.zero)

lemma ofBc (hc : Clip L k) (hi : IsCompact I)
    (hf : CxPer k L f I) (hb : ∀ t ∈ I, bcNorm k (f t) ≤ A) :
    Band true L I k f A :=
  ⟨hc, hf.cxRPer hc.pos hi, fun _ => hf, fun ht =>
    ((hf.slice _ ht).bc hc.pos).bound.weaken (hb _ ht)⟩

include h

lemma freeze {t} (ht : t ∈ I) : Band true L J k (fun _ => f t) A :=
  still h.clip (h.slice ht).per (h.jet ht)

lemma add (hg : Band c L I n g B) : Band c L I (min k n) (f + g) (A + B) :=
  have l := h.down (min k n)
  have r := hg.down (min k n)
  ⟨l.clip, l.reg.add r.reg h.pos, fun e => (l.cx e).add (r.cx e),
    fun ht => (l.jet ht).add (r.jet ht)⟩

lemma sub (hg : Band c L I n g B) : Band c L I (min k n) (f - g) (A + B) :=
  have l := h.down (min k n)
  have r := hg.down (min k n)
  ⟨l.clip, l.reg.sub r.reg h.pos, fun e => (l.cx e).sub (r.cx e),
    fun ht => (l.jet ht).sub (r.jet ht)⟩

variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma mapOne (T : E →L[ℝ] F) (hT : ‖T‖ ≤ 1) :
    Band c L I k (fun t x => T (f t x)) A :=
  ⟨h.clip, h.reg.lin0 h.pos (.map T), fun e => (h.cx e).lin0 h.pos (.map T),
    fun ht x hx => (h.jet ht x hx).map_of_le_one T hT⟩

lemma bilOne {g : ℝ → R3 → F} (hg : Band c L I n g B)
    (T : E →L[ℝ] F →L[ℝ] G) (hT : ‖T‖ ≤ 1) :
    Band c L I (min k n) (fun t x => T (f t x) (g t x)) (A * B) :=
  have l := h.down (min k n)
  have r := hg.down (min k n)
  ⟨l.clip, l.reg.bil0 r.reg h.pos (.bilin T),
    fun e => (l.cx e).bil0 (r.cx e) h.pos (.bilin T),
    fun ht x hx => (l.jet ht x hx).bilin_one T hT (r.jet ht x hx)⟩

variable {K : Type} [RCLike K]

lemma viaLin [NormedSpace K E] [NormedSpace K F]
    {D : (R3 → E) → R3 → F} {i : ℕ} (hD : BUCLin K i D) (hi : n + i ≤ k)
    (hb : ∀ t ∈ I, JetBoundOn n 1 1 (D (f t)) univ B) :
    Band c L I n (fun t => D (f t)) B :=
  have hlo : (n : ℕ∞ω) + i ≤ k := by exact_mod_cast hi
  ⟨h.clip.down (by omega), h.reg.lin h.pos hD hlo, fun e => (h.cx e).lin h.pos hD hlo,
    fun ht => hb _ ht⟩

omit h

lemma smul [NormedSpace K E] {u : ℝ → R3 → K}
    (hu : Band c L I k u A) (hf : Band c L I n f B) :
    Band c L I (min k n) (u • f) (A * B) :=
  hu.bilOne hf (ContinuousLinearMap.lsmul ℝ K) ContinuousLinearMap.opNorm_lsmul_le

lemma scale [NormedSpace K E] (h : Band c L I k f A) (z : K) :
    Band c L I k (z • f) (‖z‖ * A) := by
  have hc : Band c L I k (fun _ _ => z) ‖z‖ :=
    still h.clip (.const _) fun _ _ => JetBoundAt.const _
  exact (hc.smul h).down k

lemma complex (K : Type) [RCLike K] {f : ℝ → R3 → R3}
    (h : Band c L I k f A) :
    Band c L I k (fun t => ofRealVec K ∘ f t) A :=
  h.mapOne _ norm_ofRealVec_le_one

variable {a : ℝ → R3 → K} {v w : ℝ → R3 → V 3 K}

lemma dot (h : Band c L I k v A) (hw : Band c L I n w B) :
    Band c L I (min k n) (fun t x => dot (v t x) (w t x)) (A * B) :=
  h.bilOne hw ((dotCLM K).bilinearRestrictScalars ℝ)
    (by rw [ContinuousLinearMap.norm_bilinearRestrictScalars]; exact norm_dotCLM_le)

lemma cross (h : Band c L I k v A) (hw : Band c L I n w B) :
    Band c L I (min k n) (fun t x => cross (v t x) (w t x)) (A * B) :=
  h.bilOne hw ((crossCLM K).bilinearRestrictScalars ℝ)
    (by rw [ContinuousLinearMap.norm_bilinearRestrictScalars]; exact norm_crossCLM_le)

lemma grad (h : Band c L I k a A) (hk : 1 ≤ k := by tierfee) :
    Band c L I (k - 1) (fun t => grad (a t)) (L ^ 2 * A) := by
  refine h.viaLin .grad (by omega) fun t ht => ?_
  let h' := h.down (k - 1 + 1)
  apply ((h'.jet ht).grad one_pos).weaken
  rw [pdCost_unit, Nat.cast_ofNat]
  pay [h.nn ht, (h.down (k - 1)).clip.order]

lemma curl (h : Band c L I k v A) (hk : 1 ≤ k := by tierfee) :
    Band c L I (k - 1) (fun t => curl (v t)) (L ^ 2 * A) := by
  refine h.viaLin .curl (by omega) fun t ht => ?_
  let h' := h.down (k - 1 + 1)
  apply ((h'.jet ht).curl one_pos).weaken
  rw [pdCost_unit]
  pay [h.nn ht, (h.down (k - 1)).clip.order]

lemma bs [KernelTheory] (h : Band c L I k v A) :
    Band c L I k (fun t => biotSavart L (v t)) (L ^ 2 * A) := by
  refine h.viaLin (.biotSavart h.pos) (by omega) fun t ht => ?_
  have hr := (h.slice ht).biotSavart h.pos
  apply (hr.bc h.pos).bound.weaken
  apply ((h.slice ht).bcNorm_biotSavart_le h.pos).trans
  pay [h.bc ht, h.pos, h.nn ht, h.clip.bs, chamberBSC_pos]

end Band

end

open Chamber

/-! ## Differentiability budgets -/

lemma rung (p : TierBudgets) (i j : ℕ)
    (h : i < j := by omega) : p.tierBudget i ^ (1e30 : ℝ) ≤ p.tierBudget j :=
  p.guaranty.steep h

section
/-- Differential costs, cheap at fixed finite order. -/
structure Weight (p : TierBudgets) (n : ℕ) : Prop extends Clip (p.tierBudget 0) n where
  lift (i j : ℕ) : i < j → p.tierBudget i ^ n ≤ p.tierBudget j

variable {p : TierBudgets} {n : ℕ} {d : Rigging}

lemma Weight.eventually (n : ℕ) : ∀ᶠ p in funded, Weight p n := by
  filter_upwards [pennies (n + 16), pennies chamberBSC, steep n] with p ho hb hw
  exact ⟨⟨ho, hb⟩, by simpa using hw⟩

lemma Weight.down (h : Weight p n) (k) (hk : k ≤ n := by tierfee) : Weight p k where
  toClip := h.toClip.down hk
  lift i j hi := (pow_le_pow_right₀ (by pay []) hk).trans (h.lift i j hi)

lemma Weight.clip (h : Weight d.p n) (hd : d.OK) : Clip d.L n :=
  have le : d.p.tierBudget 0 ≤ d.L := (cashMono d.p (by decide)).trans hd.length_lower
  ⟨h.order.trans le, h.bs.trans le⟩

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {r s A : ℝ} {f : E → F}

/-- Unit-jet conversion (even after scale loss). -/
lemma Weight.unitAt (h : Weight p n) {x}
    (hf : JetBoundAt n 2 r f x A) (i j : ℕ) (hs : s ≤ p.tierBudget i * r) (hr : 0 ≤ r)
    (hle : i + 1 < j := by omega) :
    JetBoundAt n 1 s f x (p.tierBudget j * A) :=
  (((hf.lower 1).scale (show 1 ≤ p.tierBudget (i + 1) by pay [])).shrink
    (by pay [hs, hr, h.order, cashMono p (Nat.zero_le i), rung p i (i + 1)])).weaken
    (mul_le_mul_of_nonneg_right (h.lift _ _ hle) hf.nonneg)

lemma Weight.unit (h : Weight p n) {S}
    (hf : JetBoundOn n 2 r f S A) (i j : ℕ) (hs : s ≤ p.tierBudget i * r) (hr : 0 ≤ r)
    (hle : i + 1 < j := by omega) :
    JetBoundOn n 1 s f S (p.tierBudget j * A) :=
  fun x hx => h.unitAt (hf x hx) i j hs hr hle

variable {K : Type} [RCLike K]

lemma Weight.H (h : Weight d.p n) (hd : d.OK) (I : Set ℝ) (hi : IsCompact I) :
    Band true d.L I n d.H (d.p.tierBudget 111000) :=
  have hc := (hd.cx_H I).of_le (show (n : ℕ∞ω) ≤ ∞ by per_order)
  ⟨h.clip hd, hc.cxRPer hd.length_pos hi, fun _ => hc, fun {t} _ =>
    (h.unit (hd.jet_H n t) 101000 102000 (by payfund []) (by pay [])).weaken (by payfund [])⟩

/-! ## External fields -/

lemma fee_cold {t} (ht : t ≤ d.g) : d.plan.incUnit d.p t = d.p.V⁻¹ * d.p.T⁻¹ :=
  ite_eq_left ht

lemma fee_warm {t} (ht : d.g < t) : d.plan.incUnit d.p t = d.R t ^ (-1.3 : ℝ) :=
  ite_eq_right ht.not_ge

lemma fee_slow (hd : d.OK) {t} (ht : d.g ≤ t) :
    d.plan.incUnit d.p t ≤ d.R t ^ (-1.3 : ℝ) := by
  rcases ht.eq_or_lt with rfl | hn
  · rw [fee_cold le_rfl]; payfund [hd.r_at_g]
  · exact (fee_warm hn).le

lemma fee_range (hd : d.OK) {t} (ht : t ≤ d.f) :
    0 < d.plan.incUnit d.p t ∧ d.plan.incUnit d.p t ≤ (d.p.tierBudget 179000)⁻¹ := by
  rcases le_or_gt t d.g with h | h
  · rw [fee_cold h]; constructor <;> payfund []
  · rw [fee_warm h]; constructor <;> payfund [hd.r_slow ⟨h.le, ht⟩]

/-- An affordable ambient perturbation.

When there are enormous durations and stretchings, even a tiny power loss
could be significant. We track a time-dependent fee for such error terms. -/
structure Draft (d : Rigging) (I : Set ℝ) (n : ℕ) (f : VF K) (A : ℝ) : Prop where
  ok : d.OK
  order : 1 ≤ n
  clip : Clip d.L n
  time : ∀ t ∈ I, t ≤ d.f
  reg : CxRPer n d.L f I
  div : ∀ t ∈ I, coordDivergence (f t) = 0
  jet : ∀ t ∈ I, JetBoundOn n 1 1 (f t) univ (A * d.plan.incUnit d.p t)

namespace Draft

variable {I J : Set ℝ} {f g : VF K} {t A B : ℝ}
  (h : Draft d I n f A)
include h

lemma mono (hj : J ⊆ I) : Draft d J n f A :=
  { h with time := fun _ ht => h.time _ (hj ht), reg := h.reg.mono hj
           div := fun _ ht => h.div _ (hj ht), jet := fun _ ht => h.jet _ (hj ht) }

lemma weaken (ha : A ≤ B) : Draft d I n f B :=
  { h with jet := fun t ht => (h.jet t ht).weaken (mul_le_mul_of_nonneg_right ha
      (fee_range h.ok (h.time t ht)).1.le) }

lemma diff (ht : t ∈ I) : Differentiable ℝ (f t) :=
  ((h.reg.slice t ht).smooth.of_le (show (1 : ℕ∞ω) ≤ n by exact_mod_cast h.order)).differentiable
    one_ne_zero

lemma add (hg : Draft d I n g B) : Draft d I n (f + g) (A + B) :=
  { h with
    reg := h.reg.add hg.reg h.clip.pos
    div := fun t ht => funext fun x => (coordDivergence_op.add (h.diff ht x) (hg.diff ht x)).trans
      (by rw [h.div t ht, hg.div t ht]; simp)
    jet := fun t ht => by rw [add_mul]; exact (h.jet t ht).add (hg.jet t ht) }

lemma scale (z : K) : Draft d I n (z • f) (‖z‖ * A) :=
  { h with
    reg := h.reg.lin0 h.clip.pos (.map (z • ContinuousLinearMap.id K _))
    div := fun t ht => funext fun x => (coordDivergence_op.const_smul z (f t) x).trans
      (by rw [h.div t ht]; simp)
    jet := fun t ht => by rw [mul_assoc]; exact (h.jet t ht).const_smul z }

omit h in
lemma complex (K : Type) [RCLike K] {f : VF ℝ} (h : Draft d I n f A) :
    Draft d I n (fun t => ofRealVec K ∘ f t) A :=
  { h with
    reg := h.reg.lin0 h.clip.pos (.map (ofRealVec K))
    div := fun t ht => funext fun x => (coordDivergence_ofRealVec K _ _).trans
      (by rw [h.div t ht]; simp)
    jet := fun t ht x hx => (h.jet t ht x hx).map_of_le_one _ norm_ofRealVec_le_one }

lemma band (ha : A ≤ d.p.tierBudget 171000) : Band false d.L I n f 1 :=
  ⟨h.clip, h.reg, by simp, fun {t} ht => ((h.weaken ha).jet t ht).weaken
    (by payfund [fee_range h.ok (h.time t ht)])⟩

end Draft

/-- Full ambient. -/
def wind (d : Rigging) (f : VF K) : VF K :=
  (fun t => ofRealVec K ∘ d.H t) + f

lemma Draft.wind {I : Set ℝ} {f : VF K} (h : Draft d I n f A)
    (ha : A ≤ d.p.tierBudget 171000) (w : Weight d.p n) (hi : IsCompact I) :
    Band false d.L I n (wind d f) (d.p.tierBudget 112000) ∧
      ∀ t ∈ I, coordDivergence (wind d f t) = 0 :=
  have b := ((w.H h.ok I hi).complex K).rough
  ⟨(b.add (h.band ha)).trim (by payfund []),
    fun t ht => funext fun x =>
      (coordDivergence_op.add
        ((((b.down 1 h.order).slice ht).smooth.of_le (show (1 : ℕ∞ω) ≤ _ by ordfee)).differentiable
          one_ne_zero x)
        (h.diff ht x)).trans (by
          simp only [Function.comp_def]
          rw [coordDivergence_ofRealVec, h.ok.div_H, h.div t ht]; simp)⟩

lemma Draft.data {I : Set ℝ} {f : VF K} (hd : d.OK) (w : Weight d.p n) (hn : 1 ≤ n)
    (ti : ∀ t ∈ I, t ≤ d.f) (reg : CxRPer n d.L f I)
    (dv : ∀ t ∈ I, coordDivergence (f t) = 0)
    (jet : ∀ t ∈ I, JetBoundOn n 2 d.p.geom⁻¹ (f t) univ (d.p.P * d.plan.incUnit d.p t)) :
    Draft d I n f (d.p.tierBudget 170100) :=
  ⟨hd, hn, w.clip hd, ti, reg, dv, fun t ht =>
    (w.unit (jet t ht) 111000 112000 (by payfund []) (by pay [])).weaken
      (by payfund [fee_range hd (ti t ht)])⟩

end

/-! ## Reference geometry -/

section

open LP

/-- Post-release segment with the reference-frame geometry. -/
structure Runway (d : Rigging) (s : Segment) : Prop where
  ok : d.OK
  start : release ≤ s.a
  le : s.a ≤ s.b
  last : s.b ≤ d.f

variable {d : Rigging} {s s' : Segment}

lemma Runway.good (r : Runway d s) : s.Good :=
  ⟨le_trans (by norm_num [release]) r.start, r.le,
    r.last.trans (r.ok.plan.timeline.2.2.2.trans (by norm_num))⟩

lemma Runway.mono (r : Runway d s) (hab : s'.a ≤ s'.b) (hs : s'.I ⊆ s.I) : Runway d s' :=
  ⟨r.ok, r.start.trans (hs ⟨le_rfl, hab⟩).1, hab, (hs ⟨hab, le_rfl⟩).2.trans r.last⟩

lemma Runway.ground (r : Runway d s) : Ground d.p (arena d) s d.Θ :=
  restingGround r.ok.coarse r.start r.last

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : LP.Field E}
  {I : Set ℝ} {c : Bool}
  {p : TierBudgets} {L : ℝ} {k : ℕ} {A : ℝ}

lemma Band.one (h : Band c L I k f A) (hk : 1 ≤ k := by tierfee) : CxRPer 1 L f I :=
  h.reg.of_le (by ordfee)

lemma Band.two (h : Band true L I k f A) (hk : 2 ≤ k := by tierfee) : CxPer 2 L f I :=
  h.cont.of_le (by ordfee)

lemma Band.small (h : Band c L s.I k f A) (hb : A ≤ p.bond 155000) (hk : 1 ≤ k := by tierfee) :
    Small p s f :=
  fun _ ht => ((h.down 1).bc ht).trans hb

end

/-! ## Chamber shortcut -/

/-- Input at start time `a`: seed impulse, background velocity,
kinematic viscosity. -/
structure Feed (K : Type) (L a : ℝ) where
  seed : R3 → V 3 K
  q : VF K
  ν : K

namespace Feed

variable {K : Type} [RCLike K] {L a : ℝ} (s : Feed K L a)

abbrev νt : ℝ → K := fun _ => s.ν
/-- Chamber vorticity. -/
def w : VF K := chamber L s.νt s.q 0 a (curl s.seed)
/-- Chamber velocity. -/
def v : VF K := induced L s.q s.w
/-- Solvability through `b`. -/
abbrev Runs (n : ℕ) (b : ℝ) :=
  Regular n L s.νt s.q 0 a (curl s.seed) b

lemma init : s.w a = curl s.seed := chamber_initial

end Feed

end VorticityPreparation.LayerGeneration.Phys

end

end OAI.MathematicalPhysics.NavierStokes
