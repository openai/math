module

public import OAI.Analysis.AsymptoticField.Offset
public import OAI.Analysis.AsymptoticField.DirectionalJets
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
public import OAI.Analysis.AsymptoticField.MixedJet
public import OAI.Analysis.AsymptoticField.JetScale
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.AlgebraAndCalculusOfFatProfiles
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HorizontalRegularityOfLowPackets

/-!
# Geometry and jets in the fixed-phase chart
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-!
## Coordinates for paths at one phase

We work a little beyond the time slab to allow smooth path expressions
without stopping. Time is extended toward earlier times; speeds stay
in the usual band.
-/

namespace HarmonicTransfer.Wake
open Analysis.AsymptoticField Set Filter Topology
open scoped FastPack

variable [Scale]

namespace Axis

/-- A phase-lifted point, coordinates `(t, z, y, q, φ)`. -/
abbrev Site := Fat.Pt

/-- Lifted path parameters: site and delay, as in `BroadInversion.Ray.Pt`. -/
abbrev Pt := Site × 𝓡

/-- A site in the phase lift. -/
abbrev here (t z y q φ : 𝓡) : Site := ((((t, z), y), q), φ)

section
open ContinuousLinearMap

def surf : Site →L[𝓡] (𝓡 × 𝓡) × 𝓡 := (fst ..).comp (fst ..)
def t : Site →L[𝓡] 𝓡 := Frame.t
def z : Site →L[𝓡] 𝓡 := Frame.z
def y : Site →L[𝓡] 𝓡 := (snd ..).comp surf
def q : Site →L[𝓡] 𝓡 := (snd ..).comp (fst ..)
def φ : Site →L[𝓡] 𝓡 := snd ..

@[simp] lemma t_here (a b c d e) : t (here a b c d e) = a := rfl
@[simp] lemma z_here (a b c d e) : z (here a b c d e) = b := rfl
@[simp] lemma y_here (a b c d e) : y (here a b c d e) = c := rfl
@[simp] lemma q_here (a b c d e) : q (here a b c d e) = d := rfl
@[simp] lemma φ_here (a b c d e) : φ (here a b c d e) = e := rfl

/-! ### Time and delay ranges -/

/-- Time domain. -/
def prior : Set 𝓡 := {a | ∃ s ∈ timeTile.dom, a ≤ s}

variable {a b : 𝓡}

lemma earlier (ha : a ∈ prior) (h : b ≤ a) : b ∈ prior :=
  let ⟨s, hs, h'⟩ := ha; ⟨s, hs, h.trans h'⟩

lemma timeMem (ha : a ∈ timeTile.dom) : a ∈ prior := ⟨a, ha, le_rfl⟩

lemma in_time (ha : a ∈ prior) (h : Time.start ≤ a) : a ∈ timeTile.dom :=
  let ⟨_, hs, h'⟩ := ha; Time.ordConnected.out Time.start_mem hs ⟨h, h'⟩

lemma prior_add (ha : a ∈ prior) (hb : ‖b‖ ≤ 1) : a + b ∈ prior := by
  obtain ⟨s, hs, h⟩ := ha
  refine ⟨s + b, Time.shift hs ?_, add_le_add h le_rfl⟩
  simpa using hb.trans (by tfast : (1 : ℝ) ≤ Time.radius)

/-- Allow also a short negative delay. -/
def delays : Set 𝓡 := {d | ‖d‖ ≤ ‖emissionTimescale‖ ∧ ∃ r : 𝓡, ‖r‖ ≤ 1 ∧ r ≤ d}

lemma short (ha : ‖a‖ ≤ 1) : a ∈ delays :=
  ⟨ha.trans (by tfast), a, ha, le_rfl⟩

lemma zeroMem : (0 : 𝓡) ∈ delays := short (by simp)

lemma delay_add (ha : a ∈ delays) (hb : ‖b‖ ≤ 1) : a + b ∈ delays := by
  obtain ⟨h, r, hr, e⟩ := ha
  exact ⟨by trop [h, hb], r + b, by trop [hr, hb], add_le_add e le_rfl⟩

lemma delay_short (ha : a ∈ delays) (h : a ≤ 0) : ‖a‖ ≤ 1 := by
  obtain ⟨_, r, hr, e⟩ := ha
  exact (dc_norm_step (mem_uIcc.mpr (.inr ⟨e, h⟩))).trans hr

lemma shorter (ha : a ∈ delays) (hb : b ∈ uIcc 0 a) : b ∈ delays := by
  obtain ⟨h, r, hr, e⟩ := ha
  refine ⟨(dc_norm_step hb).trans h, ?_⟩
  rcases mem_uIcc.mp hb with h | h
  · exact ⟨0, by simp, h.1⟩
  · exact ⟨r, hr, e.trans h.1⟩

lemma prior_delay (ha : a ∈ prior) {d c} (hd : d ∈ delays) (hc : 0 ≤ c) (hc' : ‖c‖ ≤ 1) :
    a - d * c ∈ prior := by
  rcases le_total 0 d with h | h
  · exact earlier ha (sub_le_self _ (mul_nonneg h hc))
  · exact prior_add ha (by trop [delay_short hd h, hc'])

/-! ### Chart and basic jet width -/

structure At (x : Site) : Prop where
  time : t x ∈ prior
  layer : y x ∈ yBand.dom
  speed : q x ∈ qBand.dom

def chart : Set Site := {x | At x}

def domain : Set Pt := chart ×ˢ delays

variable {x : Site} {p : Pt}

lemma At.norm (hx : At x) : ‖q x‖ = 1 := norm_of_mem_qBand hx.speed
lemma At.ne (hx : At x) : q x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx.norm]; exact one_ne_zero)

abbrev ξ := ‖emissionTimescale‖ / Real.exp 5e-9
abbrev E := Real.exp (-0.289)

def ball (r : ℝ) : Set 𝓡 := {v | ‖v‖ ≤ r}

def box (time axial layer speed phase : ℝ) : Set Site :=
  (((ball time ×ˢ ball axial) ×ˢ ball layer) ×ˢ ball speed) ×ˢ ball phase

abbrev cap := box ξ 1 1 ‖B‖⁻¹ 1
abbrev cones := cap ×ˢ ball 1

lemma box_mono {a b c d e a' b' c' d' e' : ℝ} (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c')
    (hd : d ≤ d') (he : e ≤ e') : box a b c d e ⊆ box a' b' c' d' e' :=
  fun _ ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ =>
    ⟨⟨⟨⟨ha.trans' h1, hb.trans' h2⟩, hc.trans' h3⟩, hd.trans' h4⟩, he.trans' h5⟩

/-! ### Paths as jet limits

Use thinner cones for the step condition (speed band not stable under whole cap).
-/

private def priorTile : Tile 𝓡 where
  dom := prior
  cap := ball 1
  cap_mem := um_box_mem_nhds one_pos
  nonempty := ⟨_, timeMem Time.zero_mem⟩
  step _ v hx hv _ hr := prior_add hx (um_mul_left hr (show ‖v‖ ≤ 1 from hv))

private def thin : Tile Site :=
  let a := Tile.full 1 one_pos
  (((priorTile.prod a).prod yBand.tile).prod qBand.tile).prod a

private lemma chart_eq : chart = thin.dom := by
  ext x
  exact ⟨fun h => ⟨⟨⟨⟨h.time, trivial⟩, h.layer⟩, h.speed⟩, trivial⟩,
    fun h => ⟨h.1.1.1.1, h.1.1.2, h.1.2⟩⟩

lemma openChart : IsOpen chart := chart_eq.symm ▸ thin.isOpen

private def delayTile : Tile 𝓡 where
  dom := delays
  cap := ball 1
  cap_mem := um_box_mem_nhds one_pos
  nonempty := ⟨_, zeroMem⟩
  step _ v hx hv _ hr := delay_add hx (um_mul_left hr (show ‖v‖ ≤ 1 from hv))

lemma openDelay : IsOpen delays := delayTile.isOpen

lemma openDomain : IsOpen domain := openChart.prod delayTile.isOpen

lemma limit {F : ℕ → Pt → 𝓡 × 𝓡} {G : Pt → 𝓡 × 𝓡}
    (hr : ∀ n, RegularOn (F n) domain)
    (hj : ∀ n, ∀ p ∈ domain, JetBound cones (F n) p E)
    (h : TendstoUniformlyOn F G atTop domain) :
    RegularOn G domain ∧ ∀ p ∈ domain, JetBound cones G p E := by
  let b := thin.prod delayTile
  have sub : thin.cap ⊆ cap := by
    apply box_mono <;> tfast
  have hs : b.cap ⊆ cones := fun _ hv => ⟨sub hv.1, hv.2⟩
  have step : JetStep domain b.cap := by
    rw [domain, chart_eq]
    exact b.jetStep
  obtain ⟨hr, _, hc⟩ := regularOn_limit_cjet openDomain b.cap_mem step hr
    (fun n p hp => (hj n p hp).mono_set hs) h
  exact ⟨hr, fun p hp => ⟨hr.regAt (openDomain.mem_nhds hp), fun vs hv =>
    le_of_tendsto ((hc vs).tendsto_at hp).norm
      (Eventually.of_forall fun n => (hj n p hp).bound vs hv)⟩⟩

/-! ### Rectangular caps -/

lemma zero_ball {r} (hr : 0 ≤ r) : 0 ∈ ball r := by simpa [ball]

lemma zero_box {a b c d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) : 0 ∈ box a b c d e :=
  ⟨⟨⟨⟨zero_ball ha, zero_ball hb⟩, zero_ball hc⟩, zero_ball hd⟩, zero_ball he⟩

lemma zero_cap : 0 ∈ cap := by apply zero_box <;> tfast

lemma offsetD (p : Pt) (P : Set Site) {r} (hr : 0 ≤ r) :
    CJetOffset (P ×ˢ ball r) Prod.snd p r := by
  change CJetOffset _ (snd 𝓡 Site 𝓡) _ _
  exact CJetOffset.of_clm _ hr (fun _ h => h.2)

lemma offsetQ (p : Pt) :
    CJetOffset cones (fun p => q p.1) p ‖B‖⁻¹ := by
  change CJetOffset _ (q.comp (fst 𝓡 Site 𝓡)) _ _
  exact CJetOffset.of_clm _ (by tfast) (fun _ h => h.1.1.2)

/-- Capped multiples of a fixed direction. -/
def multiples {X : Type} [SMul 𝓡 X] (v : X) (R : ℝ) : Set X :=
  {w | ∃ c : 𝓡, ‖c‖ ≤ R ∧ w = c • v}

/-! ### Boxes adapted to axial upgrade -/

/-- Dimensions for an anisotropic box. Its mixed jets (`mixed`) allow lateral
directions freely but count the number of axial derivatives; similarly with the
delay parameter (`phaseMixed`). This geometry will be used twice: for path
dependence at long axial scales, and in a retarded transport solve. -/
structure Belt where
  (time axial layer speed phase : ℝ)
  axial_pos : 0 < axial
  speed_pos : 0 < speed
  broad : axial ≤ time
  layer_nn : 0 ≤ layer
  phase_nn : 0 ≤ phase

abbrev et := here 1 0 0 0 0
abbrev ez := here 0 1 0 0 0
abbrev eQ := here 0 0 0 1 0

namespace Belt
variable (r : Belt)

abbrev full := box r.time r.axial r.layer r.speed r.phase
abbrev side := box r.time 0 r.layer r.speed r.phase
abbrev cross := multiples ez r.axial
abbrev path := r.full ×ˢ ball r.time
abbrev lateral := r.side ×ˢ ball r.time
abbrev normal : Set Pt := multiples (ez, 0) r.axial

omit [Scale] in
lemma time_pos : 0 < r.time := r.axial_pos.trans_le r.broad

lemma side_sub : r.side ⊆ r.full :=
  box_mono le_rfl r.axial_pos.le le_rfl le_rfl le_rfl

lemma zero_side : (0 : Site) ∈ r.side :=
  zero_box r.time_pos.le le_rfl r.layer_nn r.speed_pos.le r.phase_nn

lemma cross_sub : r.cross ⊆ r.full := by
  rintro _ ⟨c, hc, rfl⟩
  simp [full, box, ball, ez, here, hc, r.time_pos.le, r.layer_nn, r.phase_nn, r.speed_pos.le]

lemma alongT : multiples et r.time ⊆ r.side := by
  rintro _ ⟨c, hc, rfl⟩
  simp [side, box, ball, et, here, hc, r.layer_nn, r.phase_nn, r.speed_pos.le]

lemma alongQ : multiples eQ r.speed ⊆ r.side := by
  rintro _ ⟨c, hc, rfl⟩
  simp [side, box, ball, eQ, here, hc, r.layer_nn, r.phase_nn, r.time_pos.le]

lemma split (v) (hv : v ∈ r.full) : ∃ a ∈ r.side, ∃ b ∈ r.cross, v = a + b := by
  rcases v with ⟨⟨⟨⟨i, j⟩, k⟩, l⟩, m⟩
  rcases hv with ⟨⟨⟨⟨hi, hj⟩, hk⟩, hl⟩, hm⟩
  exact ⟨here i 0 k l m, ⟨⟨⟨⟨hi, zero_ball le_rfl⟩, hk⟩, hl⟩, hm⟩, j • ez, ⟨_, hj, rfl⟩,
    by simp [ez, here]⟩

lemma laneT : multiples et r.axial ⊆ r.side :=
  fun _ ⟨c, hc, e⟩ => r.alongT ⟨c, hc.trans r.broad, e⟩

end Belt

/-- Region where we will use exact dynamics. -/
def Hot (x : Site) : Prop := Bs / 3 < z x

/-! ## A model drift vector -/

abbrev ed : Pt := (0, 1)

/-- Speeds outside a slightly enlarged central range. -/
def Outer (a : 𝓡) : Prop := a < 2 / 3 ∨ 3 < a

/-- The transport field on site space. Besides the `b` and `w` fields here, a
full physical field could have angular velocity — but this has been absorbed
in the phase, engineered to be stationary along paths where necessary. -/
structure Wind where
  /-- axial velocity error -/
  b : Site → 𝓡
  /-- speed drift -/
  w : Site → 𝓡
  regB : RegularOn b chart
  regW : RegularOn w chart
  jetB : ∀ x ∈ chart, JetBound cap b x E
  jetW : ∀ x ∈ chart, JetBound cap w x (E / zSpan (z x))
  support : ∀ x ∈ chart, Outer (q x) → w x = 0

namespace Wind

variable (w : Wind)

def u (x) := q x + w.b x
def i (x) := (w.u x)⁻¹
def j (x) := -(w.w x * w.i x)

/-- Direction field with the axis as independent variable. -/
def V (x) := here (w.i x) 1 0 (-w.j x) 0

end Wind

end

/-!
## Upgrading axial jets via the transport equation

Solve for the axial derivative in terms of tangential derivatives
and a controlled source. The mixed jet calculus supplies a safe
induction: unlimited tangential derivatives, add one more axial derivative.
-/

variable {K : Type} [RCLike K]

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {x : X} {P Q : Set X} {f : X → Col K} {n : ℕ} {A R : ℝ}

lemma mixed_next {v : X}
    (hf : MixedJet P (multiples v R) n f x A)
    (hd : MixedJet P (multiples v R) n (dirDerivWithin univ v f) x (A / R)) :
    MixedJet P (multiples v R) (n + 1) f x A := by
  refine MixedJet.succ hf.cjet ?_
  rintro _ ⟨c, hc, rfl⟩
  refine (((MixedJet.const c).smul hd).mono ?_).congr
    (Eventually.of_forall fun _ => dirDerivWithin_smul_dir ..)
  trop [hc, hf.nonneg]

variable [ModelVectorSpace X X₀]

lemma tangential (hf : MixedJet P Q n f x A) (hr : 0 < R) {v : X}
    (hv : multiples v R ⊆ P) : MixedJet P Q n (dirDerivWithin univ v f) x (A / R) := by
  obtain ⟨c, hc⟩ := exists_norm_col_eq hr
  rw [div_eq_inv_mul]
  exact hf.charge (inv_pos.mpr hr) le_rfl
    ⟨c, by rwa [inv_inv], .inl (hv ⟨c, hc.le, rfl⟩)⟩

/-- Normal upgrade when an affordable drift controls the normal derivative. -/
private lemma transverse {V : X → X} {v d t q : X} {i j : X → 𝓡}
    (hr : 0 < R) (hV : ∀ y, V y = v + d + i y • t - j y • q)
    {S} (hs : 0 < S)
    (hi : MixedJet P (multiples v R) n i x 1)
    (hj : MixedJet P (multiples v R) n j x (S / R))
    (hd : multiples d R ⊆ P)
    (ht : multiples t R ⊆ P)
    (hq : multiples q S ⊆ P)
    (hf : MixedJet P (multiples v R) n f x A)
    (h : MixedJet P (multiples v R) n (fun y => dirDerivWithin univ (V y) f y) x (A / R)) :
    MixedJet P (multiples v R) (n + 1) f x A := by
  apply mixed_next hf
  have h' := ((h.add (hj.smul (tangential hf hs hq))).sub
    (hi.smul (tangential hf hr ht))).sub (tangential hf hr hd)
  refine (h'.mono (by trop [hr, hs, hf.nonneg])).congr (Eventually.of_forall fun y => ?_)
  beta_reduce
  rw [← dirDerivWithin_smul_dir, ← dirDerivWithin_add_dir, hV, sub_add_cancel,
    dirDerivWithin_add_dir, dirDerivWithin_smul_dir,
      add_sub_cancel_right, dirDerivWithin_add_dir, add_sub_cancel_right]

end

lemma Wind.vector (w : Wind) (x : Site) :
    w.V x = ez + w.i x • et - w.j x • eQ := by
  simp [Wind.V, ez, et, eQ, here]

namespace Belt
variable (r : Belt)

abbrev mixed (n) (f : Site → Col K) := MixedJet r.side r.cross n f
abbrev phaseMixed (n) (f : Pt → Col K) := MixedJet r.lateral r.normal n f

variable {n : ℕ} {A : ℝ} {x : Site} {p : Pt}

lemma of_jet {f : Site → Col K} (hf : JetBound r.full f x A) : r.mixed n f x A :=
  MixedJet.of_cjet hf r.side_sub r.cross_sub

lemma site_upgrade (w : Wind) {f : Site → Col K}
    (hi : r.mixed n w.i x 1) (hj : r.mixed n w.j x (r.speed / r.axial))
    (hf : r.mixed n f x A)
    (h : r.mixed n (fun x => dirDerivWithin univ (w.V x) f x) x (A / r.axial)) :
    r.mixed (n + 1) f x A :=
  transverse (d := 0) r.axial_pos (fun x => by rw [w.vector, add_zero]) r.speed_pos hi hj
    (fun _ ⟨_, _, e⟩ => by rw [e, smul_zero]; exact r.zero_side)
    r.laneT r.alongQ hf h

/-- Recover full axial jets from tangential jets and a transport equation,
even for a source computed from the field itself. -/
lemma recover (w : Wind) {f : Site → Col K}
    (hi : JetBound r.full w.i x 1) (hj : JetBound r.full w.j x (r.speed / r.axial))
    (hf : JetBound r.side f x A)
    (h : ∀ n, r.mixed n f x A →
      r.mixed n (fun x => dirDerivWithin univ (w.V x) f x) x (A / r.axial)) :
    JetBound r.full f x A := by
  refine MixedJet.finish r.split ?_
  intro k
  induction k with
  | zero => exact MixedJet.zero_iff.mpr hf
  | succ n ih => exact r.site_upgrade w (r.of_jet hi) (r.of_jet hj) ih (h n ih)

/-! ### With delay variable -/

lemma normalFst {v} (hv : v ∈ r.normal) : v.1 ∈ r.cross := by
  obtain ⟨c, hc, rfl⟩ := hv
  exact ⟨c, hc, rfl⟩

lemma pairNormal {v} (hv : v ∈ r.cross) : (v, 0) ∈ r.normal := by
  obtain ⟨c, hc, rfl⟩ := hv
  exact ⟨c, hc, by simp⟩

lemma splitPath (v) (hv : v ∈ r.path) :
    ∃ a ∈ r.lateral, ∃ b ∈ r.normal, v = a + b := by
  obtain ⟨a, ha, b, hb, e⟩ := r.split _ hv.1
  exact ⟨(a, v.2), ⟨ha, hv.2⟩, (b, 0), r.pairNormal hb, Prod.ext e (add_zero _).symm⟩

lemma first {f : Site → Col K} (hf : r.mixed n f p.1 A) :
    r.phaseMixed n (fun p => f p.1) p A :=
  hf.comp_linear (ContinuousLinearMap.fst ..)
    (fun _ h => h.1) (fun _ h => r.normalFst h)

lemma fixed {f : Pt → Col K} (hf : r.phaseMixed n f (x, 0) A) :
    r.mixed n (fun x => f (x, 0)) x A :=
  MixedJet.comp_linear (y := x) (X := Pt) ((ContinuousLinearMap.id _ _).prod 0) hf
    (fun _ h => ⟨h, zero_ball r.time_pos.le⟩) (fun _ h => r.pairNormal h)

lemma path_upgrade (w : Wind) {f : Pt → Col K}
    (hi : r.mixed n w.i p.1 1) (hj : r.mixed n w.j p.1 (r.speed / r.axial))
    (hf : r.phaseMixed n f p A)
    (h : r.phaseMixed n (fun p => dirDerivWithin univ (w.V p.1, 1) f p) p (A / r.axial)) :
    r.phaseMixed (n + 1) f p A := by
  refine transverse (d := ed) (t := (et, 0)) (q := (eQ, 0)) r.axial_pos ?_ r.speed_pos
    (r.first hi) (r.first hj) ?_ ?_ ?_ hf h
  · intro p; simp [w.vector, ed]
  · rintro _ ⟨c, hc, rfl⟩
    simpa [ed] using And.intro r.zero_side
      (show c ∈ ball r.time from hc.trans r.broad)
  · rintro _ ⟨c, hc, rfl⟩
    exact ⟨r.laneT ⟨_, hc, rfl⟩, by simpa using zero_ball r.time_pos.le⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact ⟨r.alongQ ⟨_, hc, rfl⟩, by simpa using zero_ball r.time_pos.le⟩

end Belt
end Axis

/-!
## Jet shape for both atom solves

The same broad rates work for both fat profiles and unchirped ordinary
symbols, when supported in the late wake.
-/

open Wake.Axis

namespace Late
variable {a b : 𝓡}

lemma hot {x} (hx : Late (z x)) : Hot x := by
  refine lt_of_not_ge (fun h => ?_)
  exact (norm_mono hx.1.2.le h).not_gt ((by tfast : ‖Bs / 3‖ < ‖Bc‖).trans hx.1.1)

lemma forward {d} (hd : 0 ≤ d) (hm : ‖d‖ ≤ ‖emissionTimescale‖)
    (h : Late (a - d)) : Late a ∧ ‖d‖ ≤ zSpan a ∧ zSpan (a - d) ≤ zSpan a := by
  have ha : Late a := ⟨h.1.of_le (sub_le_self _ hd),
    by rw [← sub_add_cancel a d]; trop [h.2, hm]⟩
  rw [ha.span, h.span]
  exact ⟨ha, norm_mono hd (sub_nonneg.mp h.1.2.le), h.1.norm_le (sub_le_self _ hd)⟩

end Late

namespace Axis.Replay

open Fat (Sector Tube Broad)

variable {S : Sector} {x : Site}

lemma outside (x : Site) (hx : ¬ Tube S x.1) : ∀ᶠ x in 𝓝 x, ¬ Tube S x.1 :=
  (continuous_fst.tendsto x).eventually (Tube.outside hx)

/-- Belt for solving transport in the late wake. -/
def broad (x : Site) : Belt where
  time := ‖Om‖⁻¹
  axial := 1
  layer := yBand.margin
  speed := (zSpan (z x))⁻¹
  phase := ‖fatK‖⁻¹
  axial_pos := one_pos
  speed_pos := inv_pos.mpr (zSpan_pos _)
  broad := by tfast
  layer_nn := by tfast
  phase_nn := by tfast

lemma broad_cap (hx : Late (z x)) : (broad x).full ⊆ cap :=
  box_mono (by tfast) le_rfl (by tfast) (by
    change (zSpan (z x))⁻¹ ≤ _
    rw [hx.span]
    exact inv_anti₀ (by tfast) hx.big.le) (by tfast)

lemma tile_cap (x : Site) : fatTile.cap ⊆ (broad x).full := by
  change box _ _ _ _ _ ⊆ _
  exact box_mono (by tfast) (by tfast) le_rfl
    (by change Real.exp (-1e26) ≤ (zSpan (z x))⁻¹; trop [zSpan_pos (z x), zSpan_le (z x)]) le_rfl

variable {F : Fat.Field}

/-- Promote the rate conditions to a full jet. -/
lemma jet_broad (h : Broad S F) (hx : x ∈ fatTile.dom) :
    JetBound (broad x).full F x ‖F‖ := by
  by_cases he : Tube S x.1
  swap
  · exact (JetBound.zero (norm_nonneg _)).congr (h.support.out hx he)
  let U := {a | a ∈ fatTile.dom ∧ ZNear .wide (z x) (z a)}
  have hu : U ⊆ fatTile.dom := fun _ h => h.1
  apply TrigonometricField.SafeDir.jet (S := U) _
    (fun a _ => TrigonometricField.norm_apply_le _ a) hx ⟨hx, ZNear.refl ..⟩
  rintro ⟨⟨⟨⟨i, j⟩, k⟩, l⟩, m⟩ ⟨⟨⟨⟨hi, hj⟩, hk⟩, hl⟩, hm⟩
  rw [show ((((i, j), k), l), m) = i • et + j • ez + l • eQ + here 0 0 k 0 m by
    simp [et, ez, eQ, here]]
  refine .add (.add (.add ?_ ?_) ?_) ?_
  · have ht : fatTile.RateOK et (fun _ => ‖Om‖) := Panel.rate_tRate .wide
    refine .rate ht h.time hu (fun _ _ => hi) (fun a ha s _ g => ⟨g, ?_⟩)
    simpa [et] using ha.2
  · have hz : fatTile.RateOK ez (fun _ => 1) := Panel.rate_z one_pos
    refine .rate hz h.axial hu (fun _ _ => by rw [inv_one]; exact hj) (fun a ha s hs g =>
      ⟨g, ha.2.trans (.of_one (by simpa [ez] using hs.le))⟩)
  · have hq : fatTile.RateOK eQ _ := Fat.okSpeed
    refine .rate hq h.speed hu (fun a ha => ?_) (fun a ha s _ g => ⟨g, ?_⟩)
    · change ‖l‖ ≤ (zSpan (z a))⁻¹
      rw [ha.2.zSpan (by simpa using (show Late (z x) from he.late).unit)]
      exact hl
    · simpa [eQ] using ha.2
  · have hv := mem_of_mem_nhds fatTile.cap_mem
    refine .cap hu ⟨⟨⟨hv.1.1.1, hk⟩, hv.1.2⟩, hm⟩ (fun a ha s _ g => ⟨g, ?_⟩)
    simpa using ha.2

lemma broad_of_jet {A : ℝ} (hj : ∀ x ∈ fatTile.dom, JetBound (broad x).full F x A)
    (hs : Fat.Supported S F) : Broad S F where
  support := hs
  time := ⟨A, fun x hx => TrigonometricField.rateAt_of_jet hx (by tfast) (hj _ hx) (fun s h =>
    (broad x).side_sub ((broad x).alongT ⟨s, h, rfl⟩))⟩
  axial := ⟨A, fun x hx => TrigonometricField.rateAt_of_jet hx one_pos (hj _ hx) (fun s h =>
    (broad x).cross_sub ⟨s, (by rw [inv_one] at h; exact h), rfl⟩)⟩
  speed := ⟨A, fun x hx => TrigonometricField.rateAt_of_jet hx (zSpan_pos _) (hj _ hx) (fun s h =>
    (broad x).side_sub ((broad x).alongQ ⟨s, h, rfl⟩))⟩

end Axis.Replay
end HarmonicTransfer.Wake

end

end OAI.MathematicalPhysics.NavierStokes
