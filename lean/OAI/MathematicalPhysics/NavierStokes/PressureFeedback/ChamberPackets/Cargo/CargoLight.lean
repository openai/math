module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Cargo.Manifest
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Cargo.UnpricedRegularity
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VR.Track


open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.ChamberPackets.Cargo

open Analysis.AsymptoticField Set Filter
open Relay hiding Ang probe
open scoped FastCol Matrix Matrix.Norms.Elementwise

namespace Fit

/-! ## Hop geometry and jet transfer -/

section

variable [Scale]
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]

/-- Transfer jets using equality only on the hops. -/
lemma transfer [Params] {f : XA → E} {g : Pt → E}
    {x : XA} {y : Pt} (D : XA →ₗ[𝓡] Pt) {Q : Set Pt} {C : ℝ}
    (hm : MapsTo D hops Q)
    (hh : ∀ h ∈ hops, f (x + h) = g (y + D h) ∧ RegularAt f (x + h) ∧ RegularAt g (y + D h))
    (hg : JetBound Q g y C) :
    JetBound hops f x C := by
  have eq (vs) (hv : ∀ v ∈ vs, v ∈ hops) (h : XA) (hh' : h ∈ hops) :
      cds univ vs f (x + h) = cds univ (vs.map D) g (y + D h) := by
    induction vs generalizing h with
    | nil => exact (hh h hh').1
    | cons v vs ih =>
      rw [List.forall_mem_cons] at hv
      obtain ⟨-, rf, rg⟩ := hh h hh'
      apply (hasDerivAt_dirDerivWithin_line (rf.cds vs).diff v).unique
      apply (hasDerivAt_dirDerivWithin_line (rg.cds (vs.map D)).diff (D v)).congr_of_eventuallyEq
      filter_upwards [Metric.closedBall_mem_nhds (0 : 𝓡) zero_lt_one] with t ht
      rw [Metric.mem_closedBall, dist_zero_right] at ht
      simpa only [add_assoc, map_add, map_smul] using
        ih hv.2 _ (hops_add hh' (hops_smul hv.1 ht))
  refine ⟨by simpa using (hh 0 hops_zero).2.1, ?_⟩
  intro vs hv
  have e := eq vs hv 0 hops_zero
  rw [add_zero, map_zero, add_zero] at e
  rw [e]
  exact hg.bound _ (List.forall_mem_map.mpr fun v hw => hm (hv v hw))

/-- Use the offset at this lane linearly, regardless of what actual phase
is doing. -/
def step (v : VR.Screen) (x : AsymptoticVector3) : XA →ₗ[𝓡] Pt where
  toFun d := (0, d.1, d.2 - v.phase x d.1)
  map_add' d e := by
    rw [Prod.fst_add, Prod.snd_add]
    simp only [VR.phase_eq, map_add, Prod.mk_add_mk, add_zero, add_sub_add_comm]
  map_smul' a d := by
    simp [VR.phase_eq, smul_sub]

lemma step_eq (v : VR.Screen) (x : AsymptoticVector3) (d) :
    step v x d = (0, d.1, d.2 - v.phase x d.1) := rfl

end

variable [p : Params]

variable [Scale] {s : Scene} {v : VR.Screen} {x : AsymptoticVector3} {d : XA}

/-- Horizontal compensated steps meet both the resolution rate and the
test rate for small placement changes. At probe: unit motions suffice
even though the narrow resolution cone has a much harsher probe rate. -/
lemma fits [Separated p] (hd : d ∈ hops) :
    (∀ r, step v x d ∈ VR.sunny (VR.cap v r VR.rough x)) ∧
      VR.Footage.Change v x (step v x d) := by
  have angle (i) (hi : i ≠ VR.probe) :
      ‖d.2 i‖ ≤ (VR.angular i)⁻¹ ∧ ‖d.2 i‖ ≤ (VR.Footage.changeRate i)⁻¹ := by
    have bound := hd.2.2 i
    rw [Deck.angleRate] at bound
    rw [VR.angular, ite_eq_right hi, VR.Footage.changeRate]
    split
    · subst i
      rw [ite_eq_right (by decide)] at bound
      exact ⟨bound.trans (by trop []), bound.trans (by trop [])⟩
    · rename_i last
      rw [ite_eq_left ((show ∀ i : VR.Index, i ≠ VR.probe → i ≠ VR.last → i.val < 17
        from by decide) _ hi last)] at bound
      exact ⟨bound.trans (by trop []), bound.trans (by trop [])⟩
  have hor := (norm_hor_le _).trans hd.2.1
  rw [step_eq]
  constructor
  · intro r
    refine VR.in_sunny ⟨norm_zero.trans_le (Real.exp_pos _).le,
      hor.trans (by trop []), ?_⟩ fun i => ?_
    · simpa [hd.1] using (inv_nonneg.mpr (Real.exp_pos _).le : 0 ≤ VR.rough⁻¹)
    · simp only [Pi.sub_apply, sub_add_cancel]
      split
      · subst i
        have bound := hd.2.2 VR.probe
        rw [Deck.angleRate, ite_eq_right (by decide)] at bound
        exact bound.trans (by trop [])
      · rename_i hi
        exact (angle i hi).1
  · exact ⟨rfl, hor.trans (by trop []), hd.1,
      fun _ i hi => by simpa using (angle i hi).2⟩

/-! ## One generic placement field -/

abbrev deck (s : Scene) (w : Watch) : Deck := { s.g with toWatch := w }

/-- Offset readout on placement calendar. -/
def offset (s : Scene) (z : Pt) : Pt :=
  (z.1, z.2.1, z.2.2 - s.g.phase z.2.1)

/-- Geometry available during one season. The small sea collar at
precision `b` sits inside the footage's domain `I`. -/
structure Season (s : Scene) (v : VR.Screen) (I : Set 𝓡) (Ω : Set AsymptoticVector3)
    (w : Watch) (b : ℝ) : Prop extends Stagecraft s where
  marked : ∃ y l, Marked s v y l
  patch : VR.Patch v Ω
  openI : IsOpen I
  subI : w.sea b ⊆ I
  long : w.start < w.stop

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]

/-- Field in angle and offset representation, through the collar. In practice:
placement map, section derivative or label vorticity. -/
structure Sheet (s : Scene) (v : VR.Screen) (I : Set 𝓡) (Ω : Set AsymptoticVector3)
    (w : Watch) (b : ℝ) (f K : Pt → E) : Prop extends Season s v I Ω w b,
    VR.Resolve v I Ω K where
  sect {t x} : t ∈ w.sea b → x ∈ s.g.W → ∀ β,
    f (t, x, s.g.phase x + β) = K (t, x, β)

variable {I : Set 𝓡} {Ω : Set AsymptoticVector3} {w : Watch} {b : ℝ} {t : 𝓡}

namespace Season

variable (h : Season s v I Ω w b)
include h

lemma subΩ : s.g.W ⊆ Ω := by
  obtain ⟨_, _, hm⟩ := h.marked
  exact fun _ hx => h.patch.on ((hm.work hx).trans (by norm_num))

lemma hop (hx : x ∈ s.g.W) (hd : d ∈ hops) : x + d.1 ∈ s.g.W :=
  h.room.2 x hx d.1 (hops_fst hd)

lemma in_scope (ht : t ∈ w.sea b) (hx : x ∈ s.g.W) (α) :
    (t, x, α) ∈ VR.scope I Ω :=
  ⟨h.subI ht, h.subΩ hx, trivial⟩

lemma open_labels : IsOpen ((deck s w).labels b) :=
  (w.isOpen_sea b).prod (h.room.1.prod isOpen_univ)

lemma open_scope : IsOpen (VR.scope I Ω) :=
  h.openI.prod (h.patch.isOpen.prod isOpen_univ)

lemma modest : Modest (offset s) ((deck s w).labels b) := by
  obtain ⟨r, hr, C, H⟩ := h.phaseJet
  rw [cdome_ball] at H
  have mild : Mild s.g.phase s.g.W := ⟨h.phase, C, r, hr, H⟩
  have m : Modest (fun z => z) ((deck s w).labels b) := .id
  exact m.fst.prod (m.snd.fst.prod
    (m.snd.snd.sub (mild.modest.comp m.snd.fst (fun _ hz => hz.2.1))))

end Season

lemma floor_cap [Separated p] (h : v.Ok) (r : ℝ) :
    ∃ a, 0 < a ∧ ∀ x, cdome a ⊆ VR.sunny (VR.cap v r VR.rough x) := by
  obtain ⟨a, ha, H⟩ := h.cap_floor r (v := VR.rough) (Real.exp_pos _)
  exact ⟨a, ha, fun x _ hd => ⟨_, H x hd, 0, by simp, (VR.cycle_zero _).symm⟩⟩

namespace Sheet

variable {f K : Pt → E} (h : Sheet s v I Ω w b f K)
include h

lemma eq (ht : t ∈ w.sea b) (hx : x ∈ s.g.W) (θ) :
    f (t, x, θ) = K (t, x, θ - s.g.phase x) := by
  simpa using h.sect ht hx (θ - s.g.phase x)

lemma blank (ht : t ∈ w.sea b) (hx : x ∈ s.g.W)
    (ha : 0.4 < v.A x) (θ θ') :
    f (t, x, θ) = f (t, x, θ') := by
  rw [h.eq ht hx, h.eq ht hx]
  exact h.quiet (h.subI ht) (h.subΩ hx) (lt_trans (by norm_num) ha) _ _

/-- Isotropic some-width jets, straightforward phase translation. -/
lemma mild [Separated p] [ModelVectorSpace E E₀] : Mild f ((deck s w).labels b) := by
  obtain ⟨r, A, H⟩ := h.wide
  obtain ⟨a, ha, ha'⟩ := floor_cap h.patch.screen r
  have m : Mild K (VR.scope I Ω) :=
    ⟨h.reg, A, a, ha, fun z hz => (H z hz).mono_set (ha' _)⟩
  exact (m.comp h.modest (fun _ hz => h.in_scope hz.1 hz.2.1 _)).congr h.open_labels
    (fun _ hz => h.eq hz.1 hz.2.1 _)

/-- Even from an unmarked center we may use the present lane's slope.
If the endpoint is marked we can compute phase backwards; otherwise the
angle is immaterial there. -/
lemma hop_eq (ht : t ∈ w.sea b) (hx : x ∈ s.g.W) (θ) (hd : d ∈ hops) :
    f (t, (x, θ) + d) = K ((t, x, θ - s.g.phase x) + step v x d) := by
  have hx' := h.hop hx hd
  change f (t, x + d.1, θ + d.2) = _
  rw [h.eq ht hx', step_eq]
  simp only [Prod.mk_add_mk, add_zero]
  rcases lt_or_ge 0.4 (v.A (x + d.1)) with ha | ha
  · exact h.quiet (h.subI ht) (h.subΩ hx') (lt_trans (by norm_num) ha) _ _
  obtain ⟨_, _, hm⟩ := h.marked
  have hd' := hops_smul hd (r := -1) (by simp)
  rw [neg_one_smul] at hd'
  have slope := hm.phase ha (-d.1) (hops_fst hd')
  have hz : (x + d.1) 2 = x 2 := by simp [hd.1]
  rw [add_neg_cancel_right, VR.phase_eq, hz, map_neg, ← VR.phase_eq] at slope
  rw [show θ + d.2 - s.g.phase (x + d.1) =
      θ - s.g.phase x + (d.2 - v.phase x d.1) by
        rw [sub_eq_add_neg d.2, ← slope]; abel]

/-- Symbol estimate through collar. Key point: after shifting offsets per
the lane at the center we identify the two fields exactly as we step. Hence
wide jets on the horizontal-angle slice by direct differentiation. -/
lemma symbol [Separated p] [ModelVectorSpace E E₀] : ∀ᶠ c in atTop, (deck s w).Symbol c c f := by
  refine Shawl.symbol ?_ ⟨h.long, h.margin⟩
  refine ⟨⟨b, h.mild⟩, ?_, ?_, ?_⟩
  · obtain ⟨r, A, H⟩ := h.wide
    refine ⟨A, fun t ht x hx θ => ?_⟩
    have ht' := w.span_subset_sea b ht
    refine transfer (g := K) (y := (t, x, θ - s.g.phase x)) (step v x)
      (fun _ hd => (fits hd).1 r) ?_
      (H (t, x, θ - s.g.phase x) (h.in_scope ht' hx (θ - s.g.phase x)))
    intro d hd
    have hx' := h.hop hx hd
    refine ⟨h.hop_eq ht' hx θ hd, ?_, ?_⟩
    · exact RegularAt.comp (f := fun z => (t, z)) (g := f)
        (h.mild.reg.regAt (h.open_labels.mem_nhds ⟨ht', hx', trivial⟩))
        ((RegularAt.const t).prod RegularAt.id)
    · apply h.reg.regAt
      apply h.open_scope.mem_nhds
      rw [step_eq, Prod.mk_add_mk, Prod.mk_add_mk, add_zero]
      exact h.in_scope ht' hx' _
  · intro t ht x hx θ i
    have ht' := w.span_subset_sea b ht
    rw [h.eq ht' hx, h.eq ht' hx, add_sub_right_comm]
    simpa using h.period _ (h.in_scope ht' hx (θ - s.g.phase x)) i
  · intro t ht x hx
    obtain ⟨_, _, hm⟩ := h.marked
    exact h.blank (w.span_subset_sea b ht) hx.1
      (lt_of_not_ge (fun ha => hx.2 (hm.lanes ha)))

lemma cycle (ht : t ∈ w.sea b) (hx : x ∈ s.g.W) (θ) :
    Deck.cycle f (t, x, θ) = (fun ξ => K (VR.cycle (t, x, θ - s.g.phase x) ξ)) := by
  funext ξ
  unfold Deck.cycle VR.cycle
  dsimp only
  rw [h.eq ht hx, add_sub_right_comm]

/-- Probe mean displacement, also read by the placement. -/
lemma close (ht : t ∈ w.sea b) (hx : x ∈ s.g.W) (θ) :
    ‖intervalIntegral 0 1 (Deck.cycle f (t, x, θ)) - f (t, x, θ)‖ ≤ ripple := by
  have val : VR.tol = ripple := by
    simp only [VR.tol, ripple, Real.exp_sub, Real.exp_half, fee]
  rw [h.cycle ht hx, h.eq ht hx, ← val]
  exact h.near _ (h.in_scope ht hx _)

lemma mean (ht : t ∈ w.sea b) (hx : x ∈ s.g.W) (β) :
    intervalIntegral 0 1 (Deck.cycle f (t, x, s.g.phase x + β)) = VR.mean K (t, x, β) := by
  rw [h.cycle ht hx, add_sub_cancel_left]
  rfl

end Sheet

/-! ## All fields; actual/virtual common input -/

/-- One season (actual or virtual): geometry plus a placement, matching
a footage through the collar. -/
structure Book (s : Scene) (v : VR.Screen) (I : Set 𝓡) (Ω : Set AsymptoticVector3)
    (w : Watch) (b : ℝ) (R : 𝓡 → ℝ) (m : Placement) (y : VR.Footage) (l : VR.Stage) :
    Prop extends Season s v I Ω w b where
  look : VR.Look v I Ω R y
  clear : VR.Clear v I Ω y
  band : VR.Band v l.η
  placed : ∀ t ∈ w.sea b, ∀ x ∈ s.g.W, ∀ β,
    s.g.sect β m.Y (t, x) = y.Y (t, x, β) ∧ s.g.sect β m.F (t, x) = y.F (t, x, β)
  curl : ∀ x ∈ s.g.W, ∀ β, m.η (x, s.g.phase x + β) = l.η (x, β)

variable {R : 𝓡 → ℝ} {m : Placement} {y : VR.Footage} {l : VR.Stage}

/-- Jacobian on sections transfers at all interior labels. Used on either
calendar, also after muting. -/
lemma Season.frame (h : Season s v I Ω w b) (y : VR.Footage) (hx : x ∈ s.g.W) {β}
    (pl : ∀ q ∈ s.g.W, s.g.sect β m.Y (t, q) = y.Y (t, q, β) ∧
      s.g.sect β m.F (t, q) = y.F (t, q, β)) :
    MovingDomain.frame (s.g.sect β m.Y) (t, x) = s.g.sect β m.F (t, x) := by
  rw [(pl x hx).2]
  change jacobianWithin univ (MovingDomain.freeze _ t) x =
    jacobianWithin univ (fun q => y.Y (t, q, β)) x
  exact jacobianWithin_congr (eventually_of_mem (h.room.1.mem_nhds hx) (fun _ hq => (pl _ hq).1))

namespace Book

variable (h : Book s v I Ω w b R m y l)
include h

lemma Y : Sheet s v I Ω w b m.Y y.Y :=
  ⟨h.toSeason, h.clear.image, fun ht hx β => (h.placed _ ht _ hx β).1⟩

lemma F : Sheet s v I Ω w b m.F y.F :=
  ⟨h.toSeason, h.clear.jacobian, fun ht hx β => (h.placed _ ht _ hx β).2⟩

lemma η : Sheet s v I Ω w b (VR.still m.η) (VR.still l.η) :=
  ⟨h.toSeason, h.band.resolve.shrink (subset_univ _) (subset_univ _), fun _ hx => h.curl _ hx⟩

/-- Position movement along horizontal-angle steps. -/
lemma steps [Separated p] : Steps m w.span s.g.W := by
  intro t ht x hx θ d hd
  have ht' := w.span_subset_sea b ht
  rw [h.Y.hop_eq ht' hx θ hd, h.Y.eq ht' hx]
  exact ((h.look.movement _ (h.in_scope ht' hx _)).small (fits hd).2).trans
    (inv_anti₀ (Real.exp_pos _) (by trop []))

lemma supported (hx : x ∈ s.g.W \ s.active) (θ) : m.η (x, θ) = 0 := by
  obtain ⟨_, _, hm⟩ := h.marked
  have e := h.curl _ hx.1 (θ - s.g.phase x)
  rw [add_sub_cancel] at e
  rw [e]
  by_contra he
  apply hx.2
  rcases h.band.live _ he with ha | hb
  · exact hm.a (ha.trans (by norm_num))
  · exact hm.b (hb.trans (by norm_num))

/-- Common result on both calendars. As one would expect, also the
frame/Jacobian, injectivity and size/support information transfers. -/
lemma play [Separated p] : ∀ᶠ c in atTop, Play (deck s w) s.active m c c ∧
    ∀ z ∈ (deck s w).labels c, (m.F z).det = 1 := by
  filter_upwards [eventually_ge_atTop b, h.Y.symbol, h.F.symbol, h.η.symbol] with c hc hY hF hη
  have dt (z) (hz : z ∈ (deck s w).labels c) : (m.F z).det = 1 := by
    obtain ⟨t, x, θ⟩ := z
    have ht := w.sea_anti hc hz.1
    rw [h.F.eq ht hz.2.1]
    exact (h.look.cost _ (h.in_scope ht hz.2.1 _)).jac
  refine ⟨⟨hY, hF, hη, fun _ => h.supported, ?_, ?_, ?_, ?_⟩, dt⟩
  · intro β t ht x hx
    exact h.frame y hx fun q hq => h.placed t (w.sea_anti hc ht) q hq β
  · intro z hz
    simp [dt z hz]
  · intro β t ht x hx q hq he
    have ht' := w.sea_anti hc ht
    apply h.look.inj (h.subI ht') β (h.subΩ hx) (h.subΩ hq)
    exact (h.placed _ ht' _ hx β).1.symm.trans (he.trans (h.placed _ ht' _ hq β).1)
  · intro t ht x hx θ
    have ht' := w.span_subset_sea b ht
    change _ ∧ ‖VR.still m.η (t, x, θ)‖ ≤ _
    rw [h.F.eq ht' hx, h.η.eq ht' hx]
    exact ⟨(h.look.cost _ (h.in_scope ht' hx _)).F.trans (by trop []),
      (h.band.size _).trans (by trop [])⟩

/-- Angular independence (hence independence of phase behavior). -/
lemma gap (ht : t ∈ w.sea b) (hx : x ∈ s.g.W) (g : VR.Gap s.active y t x) :
    ∀ᶠ q in nhds x, q ∉ s.active ∧ ∀ θ θ', m.Y (t, q, θ) = m.Y (t, q, θ') := by
  filter_upwards [g, h.room.1.mem_nhds hx] with q hg hq
  refine ⟨hg.1, fun _ _ => ?_⟩
  rw [h.Y.eq ht hq, h.Y.eq ht hq]
  exact hg.2 _ _

end Book

/-! ## Per-placement extras -/

/-- On actual: depth, muting costs, frame even in muted placement,
and angular independence off active set. -/
lemma Book.comfort (h : Book s v I Ω s.showtime.toWatch b R s.actual y l)
    (gear : Gear s v y l) : Comfort s := by
  refine ⟨gear.toDepthFees, ?_, ?_, ?_⟩
  · intro t x ht hx θ
    have ht' := s.showtime.span_subset_sea b ht
    exact ⟨h.Y.close ht' hx θ, h.F.close ht' hx θ, h.η.close ht' hx θ⟩
  · filter_upwards [eventually_ge_atTop b] with c hc
    intro β t ht x hx
    have ht' := s.showtime.sea_anti hc ht
    apply h.frame y.mute hx
    intro q hq
    rw [h.clear.mean _ (h.in_scope ht' hq _)]
    exact ⟨h.Y.mean ht' hq β, h.F.mean ht' hq β⟩
  · intro t ht x hx θ α
    have ht' := s.showtime.span_subset_sea b ht
    have ha : 0.4 < v.A x := lt_of_not_ge (fun ha => hx.2 (gear.a ha))
    exact ⟨h.Y.blank ht' hx.1 ha _ _, h.F.blank ht' hx.1 ha _ _⟩

/-- On virtual: probe spectrum (standard frequencies only) and small wiggle. -/
lemma Book.visor [Separated p] (h : Book s v I Ω s.g.toWatch b R s.virtual y l) :
    ∀ᶠ c in atTop, Visor s c := by
  filter_upwards [eventually_ge_atTop b] with c hc
  have yEq : s.g.leaf = s.virtual.Y := rfl
  have fEq : s.g.F = s.virtual.F := rfl
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨t, x, θ⟩ hz i
    have ht := s.g.sea_anti hc hz.1
    rw [yEq, h.Y.cycle ht hz.2.1]
    exact (h.look.decay _ (h.in_scope ht hz.2.1 (θ - s.g.phase x)) i).band
  · rintro ⟨t, x, θ⟩ hz i j
    have ht := s.g.sea_anti hc hz.1
    rw [fEq, h.F.cycle ht hz.2.1]
    exact h.clear.frame _ (h.in_scope ht hz.2.1 (θ - s.g.phase x)) i j
  · intro t ht x hx θ ξ
    have ht' := s.g.span_subset_sea b ht
    rw [yEq, Deck.cycle, h.Y.eq ht' hx, h.Y.eq ht' hx]
    refine ((h.look.cost _ (h.in_scope ht' hx (θ - s.g.phase x))).angle _).trans ?_
    exact inv_anti₀ (Real.exp_pos _) ((show fee 705 ≤ fee 823.1 by trop []).trans
      (le_mul_of_one_le_right (Real.exp_pos _).le (h.look.depth _ (h.subI ht')).1))

/-! ## Overlap and assembly -/

section

variable {I' : Set 𝓡} {b' : ℝ} {R' : 𝓡 → ℝ} {j : VR.Footage}
  (a : Book s v I Ω s.showtime.toWatch b R s.actual y l)
  (k : Book s v I' Ω s.g.toWatch b' R' s.virtual j l)
  (seam : ∀ t ∈ s.tailTime, VR.Seam s.active Ω j y t)
include a k seam

/-- Passive seam: in case of secondary match at x', it stays in
the workspace. We can offset the matched pair and nearby points
differently, so read the comparison in angle zero. -/
lemma joins [Separated p] : Joins s := by
  intro t ht x hx
  have ta := s.showtime.span_subset_sea b (show t ∈ _ from ⟨a.enter.trans ht.1, ht.2⟩)
  have tk := s.g.span_subset_sea b' (show t ∈ _ from ⟨a.start.trans ht.1, ht.2⟩)
  rcases seam t ht x (a.subΩ hx) with eq | ⟨g, x', _, near, g', h⟩
  · left
    filter_upwards [eq, a.room.1.mem_nhds hx] with q he hq
    intro θ
    rw [a.Y.eq ta hq, k.Y.eq tk hq]
    exact he _
  right
  have hx' : x' ∈ s.g.W := a.rim _ hx (by rwa [Metric.mem_ball, dist_eq_norm])
  obtain ⟨he, h⟩ := h (0 - s.g.phase x) (0 - s.g.phase x')
  refine ⟨k.gap tk hx g, x', hx', a.gap ta hx' g', ?_, ?_⟩
  · rw [k.Y.eq tk hx, a.Y.eq ta hx', he]
  · rw [a.F.eq ta hx']
    intro _ d hd
    have xd := a.room.2 _ hx d hd
    have xd' := a.room.2 _ hx' d hd
    rw [k.Y.eq tk xd, a.Y.eq ta xd', a.F.eq ta xd']
    obtain ⟨h₁, h₂⟩ := h d hd.1 (hd.2.1.trans (by trop []))
      (0 - s.g.phase (x + d)) (0 - s.g.phase (x' + d))
    refine ⟨h₁.trans ?_, h₂⟩
    trop []

lemma house [Separated p] (gear : Gear s v y l) : House s := by
  refine ⟨a.toStagecraft, a.comfort gear, ?_, ?_, ?_, k.steps, joins a k seam⟩
  · obtain ⟨c, play, dt⟩ := a.play.exists
    exact ⟨c, c, play, dt⟩
  · obtain ⟨c, ⟨play, dt⟩, visor⟩ := (k.play.and k.visor).exists
    exact ⟨c, c, play, visor, dt⟩
  · exact fun t ht x hx => a.steps t ⟨ht.1, ht.2.trans a.stop⟩ x (a.inner hx)

end

lemma install [Separated p] (hs : Installed s) : House s := by
  obtain ⟨v, y, j, Ω, l, d, g, ⟨⟨I, R, ready, sub⟩, I', R', look, ho, sub'⟩, seam⟩ := hs
  -- Common to both books.
  have marked : ∃ y l, Marked s v y l := ⟨y, l, g.toMarked⟩
  have band := VR.Stage.Launch.band ready.patch.screen ready.launch
  have len := d.meet.trans_le d.stop
  have book (m) (w : Watch) {I R y} (long : w.start < w.stop)
      (sub : ∃ b, w.sea b ⊆ I) (ho : IsOpen I) (look : VR.Look v I Ω R y)
      (pl : Places (deck s w) m y) (he : m.η = s.actual.η) :
      ∃ b, Book s v I Ω w b R m y l := by
    obtain ⟨b, hb⟩ := sub
    obtain ⟨c, hc⟩ := pl
    refine ⟨max b c,
      ⟨d.toStagecraft, marked, ready.patch, ho, (w.sea_anti (le_max_left ..)).trans hb, long⟩,
      look, look.clear ready.patch (VR.scope_open ho ready.patch.isOpen), band,
      fun _ ht => hc _ (w.sea_anti (le_max_right ..) ht), ?_⟩
    rw [he]; exact g.curl
  obtain ⟨_, a⟩ := book s.actual s.showtime.toWatch (d.enter.trans_lt len) sub ready.isOpen
    ready.look g.placed rfl
  obtain ⟨_, k⟩ := book s.virtual s.g.toWatch (d.start.trans_lt len) sub' ho look d.placed rfl
  exact house a k seam g

end Fit

/-- Transfer the installed geometry certificates to a `House`.
The house estimates are prerequisites of piloting the Euler return,
both for pricing the Picard solve and for predictions. -/
public theorem light :
    WStep (Equipped) (: Houselit) := by
  filter_upwards [eventually_isSeparated] with p hr
  intros
  exact ⟨Fit.install Equipped.installed⟩

end PressureFeedback.ChamberPackets.Cargo

end

end OAI.MathematicalPhysics.NavierStokes
