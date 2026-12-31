module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WindingPlacement.Gears
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ReachKernelSynthesis
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Pull

/-!
# The regular passes

Patching the bounds from gates and short plays.
Only two sets are needed to prove global regularity per path.
The numerical prices are local.

First: generic estimate on a shelf.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.Harmonic.SolidHarmonic
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.WindingPlacement
open Analysis.AsymptoticField Asymptotic.Wind LaunchLabels LaunchLabels.Address Cadence
open BufferedCylinder LaunchDepth Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

section

/-!
## Starting positions for pure-motion estimates

* Shelf is an abstraction of what the winding geometry gives on
  the disk (or a lane) at the start of a short play.
* Moves the pane and carries forward the cost estimates for the depth
  of that winding geometry. No estimation by length of the play!
  In particular the paired jet bound is exact after narrowing.
* Sharp bound also: after essentially one pulse.

-/

open Metric Filter
open scoped Topology

variable {P : Play} {W ε T L : ℝ} {p q x y : AsymptoticVector3}

theorem backward (h : P.Good W ε T L univ) (t) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖x - y‖ * L ≤ ‖P.f t x - P.f t y‖ :=
  (h.atAll t).backward h.time_pos.le h.space_pos hx hy

/-! ## Narrowing widths -/

abbrev glass (T H V : ℝ) := {x : 𝓡 | ‖x‖ ≤ T} ×ˢ window H V

section
variable {T' H H' V V' A R : ℝ}

theorem glass_mono (t : T' ≤ T) (h : H' ≤ H) (v : V' ≤ V) :
    glass T' H' V' ⊆ glass T H V :=
  prod_mono (fun _ hu => le_trans hu t) (window_mono h v)

private theorem narrow {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    {f : X → AsymptoticVector3} {P Q} {x}
    (j : JetBound P f x A) (hR : 0 < R) (hR' : R ≤ 1)
    (h : ∀ c : 𝓡, ‖c‖ ≤ R⁻¹ → ∀ y ∈ Q, c • y ∈ P) :
    CJetOffset Q f x (A * R) := by
  obtain ⟨c, e⟩ := exists_norm_col_eq (inv_pos.mpr hR)
  have hc : c ≠ 0 := norm_pos_iff.mp (by rw [e]; exact inv_pos.mpr hR)
  have h1 : ‖(1 : 𝓡)‖ ≤ R⁻¹ := by rw [norm_one]; exact (one_le_inv₀ hR).mpr hR'
  rw [← div_inv_eq_mul, ← e]
  exact j.toOffset.shrink hc (fun y hy => one_smul 𝓡 y ▸ h 1 h1 y hy) (h c e.le)

private theorem narrow_rate (hR : 0 < R) {c : 𝓡} (hc : ‖c‖ ≤ R⁻¹)
    {B : Type} [SeminormedAddGroup B] {x : B} (h : ‖x‖ ≤ A * R) : ‖c‖ * (A * R) ≤ A :=
  (mul_le_mul_of_nonneg_right hc ((norm_nonneg _).trans h)).trans
    ((inv_mul_le_iff₀ hR).mpr (mul_comm ..).le)

private theorem narrow_window (hR : 0 < R) {c : 𝓡} (hc : ‖c‖ ≤ R⁻¹)
    (h : x ∈ window (H * R) (V * R)) : c • x ∈ window H V :=
  window_smul h (narrow_rate hR hc h.1) (narrow_rate hR hc h.2)

private theorem narrow_glass (hR : 0 < R) (c : 𝓡) (hc : ‖c‖ ≤ R⁻¹) (z)
    (h : z ∈ glass (T * R) (H * R) (V * R)) : c • z ∈ glass T H V :=
  ⟨(norm_smul_le_of_le le_rfl h.1).trans (narrow_rate hR hc h.1), narrow_window hR hc h.2⟩

end

/-! ## Pair test domain -/

variable [w : Params]
variable {Ω Γ : Set AsymptoticVector3} {d : ℝ}

def shifts (d : ℝ) : Set AsymptoticVector3 :=
  {δ | ‖δ‖ ≤ buffer ∧ d ^ 2 * ‖δ 2‖ < 1}

theorem shifts_zero : 0 ∈ shifts d :=
  ⟨by rw [norm_zero]; exact (Real.exp_pos _).le,
    by rw [Pi.zero_apply, norm_zero, mul_zero]; exact zero_lt_one⟩

theorem shifts_open : IsOpen (shifts d) :=
  (um_box_isOpen (Real.exp_pos _)).inter
    (isOpen_lt (continuous_const.mul (continuous_apply _).norm) continuous_const)

theorem shifts_thick {H V : ℝ} (hd : 0 < d)
    (h : H ≤ buffer) (v : V ≤ buffer) (k : V ≤ vertical d) :
    JetThick (univ ×ˢ shifts d) (glass T H V) := by
  intro z hz y hy a ha
  have hb := (norm_asymptoticVector3 y.2).trans_le (max_le (hy.2.1.trans h) (hy.2.2.trans v))
  refine ⟨mem_univ _, um_add hz.2.1 (um_smul_left ha.le hb), ?_⟩
  rw [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply]
  have hd₂ := pow_pos hd 2
  refine (mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_add_le_max ..) hd₂.le).trans_lt ?_
  rw [mul_max_of_nonneg _ _ hd₂.le, norm_smul]
  refine max_lt hz.2.2 ?_
  calc
    _ ≤ d ^ 2 * (‖a‖ * vertical d) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hy.2.2.trans k) (norm_nonneg _)) hd₂.le
    _ < 1 := by rw [mul_left_comm, vertical, mul_inv_cancel₀ hd₂.ne', mul_one]; exact ha

/-! ## Shelf -/

/-- Starting geometry. In particular if simultaneous shifts don't
increase separation, that's enough to propagate the paired jet
estimate to positive times of an ensuing short play. -/
structure Shelf (Ω : Set AsymptoticVector3) (d : ℝ)
    (F : AsymptoticVector3 → AsymptoticVector3) : Prop where
  op : IsOpen Ω
  depth : 1 ≤ d
  margin : Margin Ω d
  reg : RegularOn F Ω
  inj : InjOn F Ω
  det {p : AsymptoticVector3} : p ∈ Ω → (jacobianWithin univ F p).det = 1
  jet {p : AsymptoticVector3} : p ∈ Ω → JetBound (window d (vertical d)) F p 1
  contact {p q δ : AsymptoticVector3} : p ∈ Ω → q ∈ Ω → δ ∈ shifts d →
    ‖F (p + δ) - F (q + δ)‖ ≤ ‖F p - F q‖

theorem Stamp.shelf {r u f k a θ} (s : Stamp Ω d r u f k a θ) (m : Margin Ω d) :
    Shelf Ω d (pose r u) where
  op := s.op
  depth := s.depth
  margin := m
  reg := s.pose_reg
  inj := s.pose_inj
  det := s.pose_det
  jet := s.pose_jet
  contact hp hq hδ := s.pose_contact m hp hq hδ.1 hδ.2

variable {F G : AsymptoticVector3 → AsymptoticVector3}

/-- Trajectory on labels. -/
def follow (P : Play) (F : AsymptoticVector3 → AsymptoticVector3) (t) := P.f t ∘ F

namespace Shelf

variable (s : Shelf Ω d F)
include s

theorem pos : 0 < d := one_pos.trans_le s.depth

theorem vp : 0 < vertical d := inv_pos.mpr (pow_pos s.pos 2)

theorem unit (hp : p ∈ Ω) : ‖F p‖ ≤ 1 := (s.jet hp).norm

theorem plus {δ} (hp : p ∈ Ω) (hδ : δ ∈ shifts d) :
    p + δ ∈ Ω := s.margin hp hδ.1 hδ.2

theorem congr (eq : EqOn G F Ω) : Shelf Ω d G where
  op := s.op
  depth := s.depth
  margin := s.margin
  reg := s.reg.congr eq
  inj _ hp _ hq e := s.inj hp hq ((eq hp).symm.trans (e.trans (eq hq)))
  det hp := by rw [jacobianWithin_congr (eventually_of_mem (s.op.mem_nhds hp) eq), s.det hp]
  jet hp := (s.jet hp).congr (eventually_of_mem (s.op.mem_nhds hp) eq)
  contact hp hq hd := by
    rw [eq hp, eq hq, eq (s.plus hp hd), eq (s.plus hq hd)]
    exact s.contact hp hq hd

theorem follow_inj (h : P.Good W ε T L univ) (t) :
    InjOn (follow P F t) Ω :=
  fun _ hp _ hq e => s.inj hp hq ((h.atAll t).left.injective e)

section
variable (h : P.Good W ε T L univ)
include h

theorem follow_reg :
    RegularOn (Function.uncurry (follow P F)) (univ ×ˢ Ω) :=
  h.regular_f.after (RegularOn.id.fst.prod (s.reg.comp RegularOn.id.snd (fun _ hx => hx.2)))

theorem follow_det (t) (hp : p ∈ Ω) :
    (jacobianWithin univ (follow P F t) p).det = 1 :=
  det_jacobianWithin_comp_one ((h.atAll t).det _) (s.det hp)

theorem follow_jet (t) (hp : p ∈ Ω) :
    JetBound (glass T (d * L) (vertical d * L)) (Function.uncurry (follow P F)) (t, p) 1 := by
  have j := (narrow (Q := window (d * L) (vertical d * L)) (s.jet hp) h.space_pos h.space_le
    (fun _ hc _ hy => narrow_window h.space_pos hc hy))
  rw [one_mul] at j
  refine JetBound.comp (x := (t, p)) (f := fun z : 𝓡 × AsymptoticVector3 => (z.1, F z.2))
    (h.control_f.jet t (s.unit hp)) ?_
  apply PositiveOrderJetBound.prod
  · exact positiveOrderJetBound_fst (mem_closedBall_self h.time_pos.le)
      (fun _ hy => mem_closedBall_zero_iff.mpr hy.1)
  · exact (j.toMap.mono (fun _ => mem_closedBall_zero_iff.mpr)).comp_snd fun _ hy => hy.2

private theorem follow_reg_shift (hp : p ∈ Ω) :
    RegularOn (fun z => follow P F z.1 (p + z.2)) (univ ×ˢ shifts d) :=
  (s.follow_reg h).comp (RegularOn.id.fst.prod ((RegularOn.const _).add RegularOn.id.snd))
    (fun _ hz => ⟨mem_univ _, s.plus hp hz.2⟩)

private theorem follow_jet_shift (hp : p ∈ Ω)
    {z : 𝓡 × AsymptoticVector3} (hz : z.2 ∈ shifts d) :
    JetBound (glass T (d * L) (vertical d * L))
      (fun x => follow P F x.1 (p + x.2)) z 1 := by
  have j : JetBound (glass T (d * L) (vertical d * L))
    (Function.uncurry (follow P F)) ((0, p) + z) 1 :=
    s.follow_jet h (0 + z.1) (s.plus hp hz)
  have g := JetBound.comp_affine (x := z) (0, p) (.id ..) j (mapsTo_id _)
  simpa only [Function.uncurry, ContinuousLinearMap.id_apply, Prod.fst_add,
    Prod.snd_add, zero_add] using g

/-- Either the same shelf, or two restrictions to separated rooms. -/
theorem follow_pair (t) (s' : Shelf Γ d F)
    (hp : p ∈ Ω) (hq : q ∈ Γ) (sep : Ω = Γ ∨ 1 ≤ ‖F p - F q‖)
    {H V : ℝ} (hh : H ≤ d * L) (hv : V ≤ vertical d * L)
    (bh : H ≤ buffer) (bv : V ≤ buffer) :
    JetBound (glass (T * L ^ 2) (H * L ^ 2) (V * L ^ 2))
      (fun z => follow P F z.1 (p + z.2) - follow P F z.1 (q + z.2))
      (t, 0) ‖follow P F t p - follow P F t q‖ := by
  -- Starting separation controls even at shifted labels.
  have stable {δ : AsymptoticVector3} (hx : δ ∈ shifts d) :
    ‖F (p + δ) - F (q + δ)‖ ≤ ‖F p - F q‖ := by
    rcases sep with rfl | b
    · exact s.contact hp hq hx
    exact (um_sub (s.unit (s.plus hp hx)) (s'.unit (s'.plus hq hx))).trans b

  -- Thus, by interpolation, it controls jets through this play
  -- (paying one Lipschitz cost).
  have mid : JetBound (glass T H V)
      (fun z => follow P F z.1 (p + z.2) - follow P F z.1 (q + z.2))
      (t, 0) (‖F p - F q‖ * L⁻¹) := by
    have next := hv.trans (mul_le_of_le_one_right s.vp.le h.space_le)
    refine ((s.follow_reg_shift h hp).sub (s'.follow_reg_shift h hq)).interp
      (isOpen_univ.prod shifts_open) Subset.rfl (shifts_thick s.pos bh bv next).step
      (B := max 1 1) ?_ ?_ (t, 0) ⟨mem_univ _, shifts_zero⟩
    · exact fun _ hz => ((s.follow_jet_shift h hp hz.2).sub
        (s'.follow_jet_shift h hq hz.2)).mono_set (glass_mono le_rfl hh hv)
    · intro z hz
      have a := (h.atAll z.1).forward h.time_pos.le h.space_pos
        (s.unit (s.plus hp hz.2)) (s'.unit (s'.plus hq hz.2))
      rw [div_eq_mul_inv] at a
      exact a.trans
        (mul_le_mul_of_nonneg_right (stable hz.2) (inv_pos.mpr h.space_pos).le)

  -- To trade back to the *current* separation, pay one more
  -- Lipschitz cost; absorb both by narrowing.
  have pL := pow_pos h.space_pos 2
  have j := narrow mid pL (pow_le_one₀ h.space_pos.le h.space_le) (narrow_glass pL)
  have e : ‖F p - F q‖ * L⁻¹ * L ^ 2 ≤ ‖follow P F t p - follow P F t q‖ := by
    rw [sq, mul_assoc, inv_mul_cancel_left₀ h.space_pos.ne']
    exact backward h t (s.unit hp) (s'.unit hq)
  exact (j.mono e).cjet (by simp only [add_zero, le_refl])

end

/-- Another pulse endpoint can also serve as the starting position. -/
theorem post (h : P.Good W ε T 1 univ) (t) : Shelf Ω d (follow P F t) where
  op := s.op
  depth := s.depth
  margin := s.margin
  reg := (s.follow_reg h).comp ((RegularOn.const _).prod RegularOn.id)
    (fun _ hx => ⟨mem_univ _, hx⟩)
  inj := s.follow_inj h t
  det := s.follow_det h t
  jet hp := by
    have j := s.follow_jet h t hp
    rw [mul_one, mul_one] at j
    exact j.right fun _ hx => ⟨norm_zero.trans_le h.time_pos.le, hx⟩
  contact hp hq hδ := by
    have m {x y} (hx : x ∈ Ω) (hy : y ∈ Ω) : ‖follow P F t x - follow P F t y‖ = ‖F x - F y‖ :=
      (h.atAll t).core_metric h.time_pos.le (s.unit hx) (s.unit hy)
    rw [m (s.plus hp hδ) (s.plus hq hδ), m hp hq]
    exact s.contact hp hq hδ

end Shelf

/-! ## Standard pane -/

-- Minimal time/space widths asked of the short play.
abbrev paneT := Real.exp (-w.S 212)
abbrev paneL := Real.exp (-w.S 230)

section
variable [Address] [Separated w]

theorem Shelf.pane (s : Shelf disk d F) (hg : P.Good W ε T L univ)
    (ht : paneT ≤ T) (hl : paneL ≤ L) :
    Pane (fun _ => d) univ (follow P F) P.cmd where
  reg := s.follow_reg hg
  ode {t p} _ hp := (hg.atAll t).ode ((s.unit hp).trans hg.workspace)
  at' {t} _ := by
    have h := hg.widths (Real.exp_pos _) ht (Real.exp_pos _) hl
    refine {
      depth := s.depth
      det := s.follow_det h t
      inj := s.follow_inj h t
      size := fun hp => (h.atAll t).core (s.unit hp)
      jet := ?_
      pair := ?_
    }
    · have a : spaceW ≤ paneL := by tfast
      intro p hp
      exact (s.follow_jet h t hp).mono_set (glass_mono (by tfast)
        (mul_le_mul_of_nonneg_left a s.pos.le) (mul_le_mul_of_nonneg_left a s.vp.le))
    · intro p q hp hq
      have a : buffer ≤ paneL := by tfast
      have b : pairW ≤ buffer * paneL ^ 2 := by tfast
      have vh : vertical d ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ s.depth)
      refine (s.follow_pair h t s hp hq (Or.inl rfl)
        (a.trans (le_mul_of_one_le_left h.space_pos.le s.depth))
        (mul_le_mul_of_nonneg_left a s.vp.le) le_rfl
        (mul_le_of_le_one_left (Real.exp_pos _).le vh)).mono_set
          (glass_mono (by tfast) b ?_)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left b s.vp.le

end

variable [Separated w]

theorem gap_after (h : P.Good W ε T L univ) (hl : paneL ≤ L)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (sep : 1 ≤ ‖x - y‖) (t) :
    gapW ≤ ‖P.f t x - P.f t y‖ :=
  calc
    _ ≤ paneL := by tfast
    _ ≤ ‖x - y‖ * L := hl.trans (le_mul_of_one_le_left h.space_pos.le sep)
    _ ≤ _ := backward h t hx hy

end

/-! ## Patching -/

open Filter
open scoped Topology

variable {F G : 𝓡 → AsymptoticVector3 → AsymptoticVector3}
  {t : 𝓡} {p q : AsymptoticVector3} {Ω : Set AsymptoticVector3}

theorem germ_eq (e : ∀ᶠ s in 𝓝 t, EqOn (F s) (G s) Ω) (hp : Ω ∈ 𝓝 p) :
    Function.uncurry F =ᶠ[𝓝 (t, p)] Function.uncurry G := by
  filter_upwards [continuousAt_fst.eventually e, continuousAt_snd.preimage_mem_nhds hp] with x a b
  exact a b

theorem germ_pair (e : ∀ᶠ s in 𝓝 t, EqOn (F s) (G s) Ω)
    (hp : Ω ∈ 𝓝 p) (hq : Ω ∈ 𝓝 q) :
    (fun x => F x.1 (p + x.2) - F x.1 (q + x.2)) =ᶠ[𝓝 (t, (0 : AsymptoticVector3))]
      (fun x => G x.1 (p + x.2) - G x.1 (q + x.2)) := by
  have h {v : AsymptoticVector3} (hv : Ω ∈ 𝓝 v) :
    ∀ᶠ x in 𝓝 (t, (0 : AsymptoticVector3)), v + x.2 ∈ Ω :=
    (continuousAt_snd.const_add v).preimage_mem_nhds (by simpa)
  filter_upwards [continuousAt_fst.eventually e, h hp, h hq] with x a b c
  rw [a b, a c]

variable [w : Params] [Address] {d : ℝ}

theorem clarity_congr (op : IsOpen disk) (e : ∀ᶠ s in 𝓝 t, EqOn (F s) (G s) disk)
    (c : Clarity d G t) : Clarity d F t where
  depth := c.depth
  size hp := by rw [e.self_of_nhds hp]; exact c.size hp
  inj := c.inj.congr e.self_of_nhds.symm
  det hp := by rw [jacobianWithin_congr (eventually_of_mem (op.mem_nhds hp) e.self_of_nhds), c.det hp]
  jet hp := (c.jet hp).congr (germ_eq e (op.mem_nhds hp))
  pair hp hq := by
    rw [e.self_of_nhds hp, e.self_of_nhds hq]
    exact (c.pair hp hq).congr (germ_pair e (op.mem_nhds hp) (op.mem_nhds hq))

theorem pane_congr {c c' : 𝓡 → Col (VJet 2)} {J : Set 𝓡}
    (op : IsOpen disk) (o : IsOpen J)
    (eq : ∀ ⦃s⦄, s ∈ J → EqOn (F s) (G s) disk)
    (ec : EqOn c c' J)
    (g : Pane (fun _ => d) univ G c') :
    Pane (fun _ => d) J F c where
  reg := (g.reg.mono (prod_mono (subset_univ _) Subset.rfl)).congr (fun _ h => eq h.1 h.2)
  at' ht := clarity_congr op (eventually_of_mem (o.mem_nhds ht) eq) (g.at' (mem_univ _))
  ode ht hp := by
    rw [eq ht hp, ec ht]
    exact (g.ode (mem_univ _) hp).congr_of_eventuallyEq
      (eventually_of_mem (o.mem_nhds ht) (fun _ h => eq h hp))

/-- Attachment of a gate table to a track. -/
structure Mount (c : LaunchDepth.Track) (W ε : ℝ) (R : ℕ → ℝ)
    (g : ℕ → AsymptoticVector3 → AsymptoticVector3) : Prop where
  clock : Timed c W ε
  path : (Track.Routing c) W ε
  shelf (i) : Shelf disk (R i) (g i)
  anchor (i) : EqOn (c.anchor i ∘ g c.m) (g i) disk
  op : OpenRep disk

def ride (c : LaunchDepth.Track) (g : ℕ → AsymptoticVector3 → AsymptoticVector3)
    (i) := follow (Track.play c i) (g c.m)

namespace Mount

variable {c : LaunchDepth.Track} {W ε : ℝ} {R : ℕ → ℝ}
  {g : ℕ → AsymptoticVector3 → AsymptoticVector3} {i j : ℕ} {P : Play}
variable (m : Mount c W ε R g)
include m

theorem eq (e : (Track.play c i).Same (P.pre (c.anchor j) (c.inv j)) t) :
    EqOn (ride c g i t) (follow P (g j) t) disk := by
  intro p hp
  rw [ride, follow, e.f, Function.comp_apply, Play.pre]
  exact congrArg (P.f t) (m.anchor j hp)

theorem short (hi : i ≤ c.m) (ht : t ∈ (Track.shortBand c) i) :
    (Track.play c i).Same ((c.short i).pre (c.anchor i) (c.inv i)) t :=
  m.path.play_initial hi (((m.path.short hi).subset ht).2)

variable [Separated w]

theorem time : paneT ≤ c.width := le_trans (by tfast) m.clock.wide.le

theorem pause : Cadence.collar ≤ c.pause :=
  le_trans (by tfast) (m.time.trans m.clock.laws.width_le)

theorem space : paneL ≤ (c.L.turns ^ 3)⁻¹ := by
  have h := one_pos.trans m.clock.laws.loom.turns_lt
  exact le_trans (by tfast)
    (inv_anti₀ (pow_pos h 3) (pow_le_pow_left₀ h.le m.clock.mesh 3))

theorem join (h : i ≤ j) (hj : j < c.m) (ht : t ∈ (Track.joinBand c) j) :
    (Track.play c i).Same ((c.join j).pre (c.anchor (j + 1)) (c.inv (j + 1))) t :=
  (m.path.play_suffix (h.trans hj.le) (m.path.suffix_anti h hj.le
    (((m.path.join hj).subset ht).1))).trans
    (m.clock.laws.same_join hj (thicken_radius_mono m.pause ht))

theorem pane {J : Set 𝓡} (o : IsOpen J)
    (e : ∀ ⦃t⦄, t ∈ J → (Track.play c i).Same (P.pre (c.anchor j) (c.inv j)) t)
    (h : P.Good W ε c.width (c.L.turns ^ 3)⁻¹ univ) :
    Pane (fun _ => R j) J (ride c g i) (Track.play c i).cmd :=
  pane_congr m.op.isOpen o (fun _ ht => m.eq (e ht))
    (fun _ ht => (e ht).cmd) ((m.shelf j).pane h m.time m.space)

theorem shortPane (hi : i ≤ c.m) :
    Pane (fun _ => R i) (Track.shortBand c i)
      (ride c g i) (Track.play c i).cmd :=
  m.pane isOpen_thicken (fun _ => m.short hi) (m.clock.laws.short hi)

theorem somePane (hi : i ≤ c.m)
    (ht : t ∈ (Track.path c) i ∩ (Track.early c)) :
    ∃ J, t ∈ J ∧ Pane (fun _ => R (Track.site c i t)) J
      (ride c g i) (Track.play c i).cmd := by
  rcases m.path.classify hi ht with ⟨hs, e⟩ | ⟨j, h, hj, ht', e⟩
  · rw [e]; exact ⟨_, hs, m.shortPane hi⟩
  · rw [e]
    exact ⟨_, ht', m.pane isOpen_thicken (fun _ => m.join h hj) (m.clock.laws.join hj)⟩

theorem pathPane (hi : i ≤ c.m) :
    Pane (R ∘ (Track.site c) i) (Track.path c i ∩
      (Track.early c)) (ride c g i) (Track.play c i).cmd where
  reg := by
    apply RegularOn.mono _ (prod_mono inter_subset_left Subset.rfl)
    rw [m.path.path hi, union_prod]
    refine (m.shortPane hi).reg.union ?_ ((Track.open_shortBand c i).prod m.op)
      ((Track.open_suffixBand c i).prod m.op)
    apply (((m.shelf _).follow_reg m.clock.laws.whole).mono
      (prod_mono (subset_univ _) Subset.rfl)).congr
    intro x hx
    exact congrFun (m.path.play_suffix hi hx.1).f (g c.m x.2)
  at' ht := let ⟨_, h, u⟩ := m.somePane hi ht; u.at' h
  ode ht := let ⟨_, h, u⟩ := m.somePane hi ht; u.ode h

theorem route : Route c R g (ride c g) where
  anchor _ := m.anchor _
  step {i} hi _ hp := by
    rw [Function.comp_apply, ← m.anchor (i + 1) hp, ← m.anchor i hp, m.clock.laws.anchor_step hi]
    rfl
  before {i t} hi ht := by
    have e := m.eq (m.short hi ⟨_, left_mem_Icc.mpr (m.clock.laws.start_lt hi).le, ht⟩)
    rwa [follow, (m.clock.laws.short_before hi
      ⟨_, le_refl _, ht.trans_le m.pause⟩).f, Function.id_comp] at e
  at_gate {i j t} h hj ht := by
    have hs := m.path.suffix_anti h hj (((m.path.gate_overlap _ _).mpr ht).2)
    rw [ride, follow, (m.path.play_suffix (h.trans hj) hs).f,
      (m.clock.laws.at_gate hj (ht.trans_le m.pause)).f]
    exact m.anchor j
  short hi ht := m.eq (m.short hi ht)
  pair hi ht := m.eq (m.path.pair_play hi ht)
  join h hj ht := m.eq (m.join h hj ht)
  shortPane := m.shortPane
  pairPane hi := m.pane isOpen_thicken (fun _ => m.path.pair_play hi) (m.path.pair_good hi)
  pathPane := m.pathPane

end Mount

open scoped Built
variable [Day] [Hall] [Act] [Encore] [LaunchDepth.Cabinet] [s : Built]
include s

theorem mount₁ : Mount t1 aperture scoreErr R₁ gate₁ :=
  ⟨GridOK.timed₁, Routes.routes₁, fun i => (stamp₁ i).shelf disk_margin,
    anchor₁, AddressOK.region⟩

theorem mount₂ : Mount t2 encoreW 1 R₂ gate₂ :=
  ⟨GridOK.timed₂, Routes.routes₂, fun i => (stamp₂ i).shelf disk_margin,
    anchor₂, AddressOK.region⟩

variable {n : Hyper ℕ}

theorem dayShelf (hn : Day.deck.s.fits n) : Shelf disk (dayD n) (dayX n) :=
  (dayStamp hn).shelf disk_margin

theorem encoreShelf (hn : Encore.deck.s.fits n) : Shelf disk (encoreD n) (encoreX n) :=
  ((encoreStamp hn).shelf disk_margin).congr (encoreEq hn)

theorem ready₁ : Ready₁ where
  route := mount₁.route
  print _ := (stamp₁ _).print
  strip _ := image₁ _
  U₁_root := U₁_root
  U₁_succ h _ := U₁_succ h _
  root := root₁

theorem ready₂ : Ready₂ where
  route := mount₂.route
  print _ := (stamp₂ _).print
  theta_regular := thetaReg
  theta_jet := thetaJet
  theta_left := thetaLeft
  rooms _ b := rooms₂ _ b
  to_right _ := right₂ _
  split_print := splitStamp.print
  split_pos := splitPos
  split_det := splitDet
  split_rooms b := splitRooms b
  split_to_right := splitToRight
  split_heart := splitHeart
  root hp := park hp

end PressureFeedback.WindingPlacement

end

end OAI.MathematicalPhysics.NavierStokes
