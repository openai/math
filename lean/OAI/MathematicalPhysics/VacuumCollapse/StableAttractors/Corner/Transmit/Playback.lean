module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Transmit.Linear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Coil.Builder
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Series
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Harmonic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorMore

/-!
# Estimates for the mean, metric and leading profile

Part of [V] K8 (`Corner.Eval`).

The fields of `Cable`:

* The mean differs from the base by O(a²) (`mean_diff`).
* On substituting the angle get coarse estimates for the whole metric (`crude`).
* For a specified starting node, `leading` reads off the plane-wave profile
  of that metric (or its variation).
* Auxiliary `phase_low` compares each of the two phase corrections to
  its formal constant term (also used for the Lens estimates).

We use the expansions from `Linear`, also with a restriction (`gate`) to primal fields.
Keep low terms and estimate the rest of a sufficiently long truncation mode by mode
(`Model.extract`). To bound such a mode of a front field, recall each power of a in its
formal order buys just a fractional gain (`a^{1/4}`); but we can get sharper prices
(`sharp_tag`) when terms vanish in its expansion towards the opposite face.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Transmit

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology

open Corner.Dilation

open scoped Dominance Price
open scoped Accelerate
open Focus Focus.Rows Gauge
variable {K : Scale}
local notation "k" => (K.val)
local notation "a" => (step K.val)

open Coil ER Veil

variable {h : Hub} {x : ℋ Pt} {c : ℋ Coil} {f : Face}
local notation "m" => (cn k x)

section

/-! ## Estimates with a possible restriction to primal fields -/

section Restrictions
open StableAttractors.Extensions

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m₀ : ℋ (Fin 4 → ℝ)} {r s : ℋ ℝ}

theorem at_zero {u : ℋ (Y → F)}
    (h : Rate K (0, x) (ym m₀ r) s u) :
    Rate K x m₀ s (fun y => u (0, y)) :=
  h.curryRight (fun _ _ => trivial)

theorem on_Y {u : ℋ (Pt → F)}
    (h : Rate K x m₀ s u) :
    Rate K (0, x) (ym m₀ r) s (fun z : Y => u z.2) :=
  pull (f := fun z : Y => z.2) fit_snd h

theorem freeze {u : ℋ (Q → F)} {θ : ℋ ℝ}
    (h : Rate K ((0, x), θ) (qm m₀ r) s u) :
    Rate K (0, x) (ym m₀ r) s (fun z => u (z, θ)) :=
  h.curryLeft (fun _ _ => trivial)

theorem section_diff {u : ℋ (Y → F)} (hu : Rate K (0, x) (ym m₀ r) s u) :
    Ev (∀ᶠ y in 𝓝 x, HasDerivAt (fun t => u (t, y)) (pd (.inl ()) u (0, y)) 0) := by
  evt [rate_diff hu] with hh
  have ct : ContinuousAt (fun y => ((0:ℝ), y)) x := continuousAt_const.prodMk continuousAt_id
  filter_upwards [ct.eventually hh] with y hy
  exact hy.along_left

/-- Read the y derivative (by the same formula as in the variation). -/
theorem vary {u : ℋ (Y → F)} (hu : Rate K (0, x) (ym m₀ r) s u) :
    Rate K x m₀ (s*r) (fun y => deriv (fun t => u (t, y)) 0) :=
  (at_zero (hu.pd (.inl ()) le_top)).congr
    ((section_diff hu).mono (fun hh => hh.mono (fun _ hy => hy.deriv)))

/-- When extracting only the primal contribution (`false`), we restrict to
parameter 0 for free; no assumption on variation modes needed. -/
def gate : Bool → Y → Y
  | false, z => (0, z.2)
  | true, z => z

def gateQ (δ : Bool) (q : Q) : Q := (gate δ q.1, q.2)

@[simp] theorem snd_gate (δ : Bool) (z : Y) : (gate δ z).2 = z.2 := by cases δ <;> rfl
@[simp] theorem gate_zero (δ : Bool) (x : Pt) : gate δ (0, x) = (0, x) := by cases δ <;> rfl

theorem fit_gate (δ : Bool) : Fit K (0, x) (ym m₀ r) (ym m₀ r) (gate δ) := by
  cases δ
  · exact Fits.prodMk (Fits.const _) fit_snd
  · exact Fits.id

theorem restrict_Q {u : ℋ (Q → F)} {θ : ℋ ℝ}
    (h : Rate K ((0, x), θ) (qm m₀ r) s u) (δ : Bool) :
    Rate K ((0, x), θ) (qm m₀ r) s (u ∘ gateQ δ) := by
  apply pull (f := gateQ δ) (n := qm m₀ r)
  · exact Fits.prodMk (Fits.comp (f := Prod.fst) (g := gate δ) (d := ym m₀ r)
      (x := ((0, x), θ)) (fit_gate δ) fit_fst) fit_snd
  · simpa [gateQ] using h

end Restrictions

variable {s : ℋ ℝ} {costY : ℕ → ℋ ℝ} {U : ℋ Sheet} {u : ℋ (Q → ℝ)}

/-- Estimate the error on keeping just a specified finite set of modes,
with optional primal restriction. -/
theorem thin {d θ : ℋ ℝ} {Z : ℋ (Tone → W)} {P : ℋ FilterKey} {N : ℕ}
    {v : ℋ (Q → ℂ)} (δ : Bool) (keep : Finset Tone) (sub : keep ⊆ below N)
    (hy : K.g.Dom (1 : ℋ ℝ) d)
    (other : ∀ i : Tone, i.δ ≤ δ → Ev (P i.k) → i ∉ keep → Rate K x m s (Z i))
    (err : Rate K ((0, x), θ) (qm m d) s (v - ∑ i ∈ below N, muted P i (Z i))) :
    Rate K ((0, x), θ) (qm m d) s ((v - ∑ i ∈ keep, muted P i (Z i)) ∘ gateQ δ) := by
  have rest : Rate K ((0, x), θ) (qm m d) s (fun q =>
      ∑ i ∈ below N \ keep, muted P i (Z i) (gateQ δ q)) := by
    apply Sym.sum
    intro i hi
    by_cases e : i.δ ≤ δ
    · exact restrict_Q (raise (muted_rate (i := i)
        (fun h => other i e h (Finset.mem_sdiff.mp hi).2) (by dominance only []) θ) hy) δ
    · have : δ = false ∧ i.δ = true := by revert e; cases δ <;> cases i.δ <;> decide
      apply via Sym.zero
      intro _ q
      simp [muted, ite_apply, mode, gateQ, this, gate]
  apply via ((restrict_Q err δ).add rest)
  intro _ q
  simp [Finset.sum_sdiff_eq_sub sub]

theorem Model.extract (hu : Model K f x costY U u) (δ : Bool) (keep : Finset Tone)
    (N : ℕ) (sub : keep ⊆ below N) (hy : K.g.Dom (1 : ℋ ℝ) (costY N))
    (hs : K.g.Dom (gain k N) s)
    (other : ∀ i : Tone, i.δ ≤ δ → i ∉ keep →
      Rate K x m s (charged k i U ∘ face f k))
    (θ : ℋ ℝ) :
    Rate K ((0, x), θ) (qm m (costY N)) s (fun q =>
      u (gateQ δ q) -
        ∑ i ∈ keep, (mode i (charged k i U ∘ face f k) (gateQ δ q)).re) := by
  apply via ((thin (v := fun q => u q) (Z := fun i => charged k i U ∘ face f k)
    (P := allFreq) δ keep sub hy (fun i e _ => other i e)
    (by simpa [part, allFreq, muted] using (hu.error N θ).mono hs)).clm Complex.reCLM)
  intro _ q
  simp [muted, allFreq]

theorem Close.low (hu : Close K f x U u) (δ : Bool)
    (N : ℕ) (hN : 0 < N) (hs : K.g.Dom (gain k N) s)
    (other : ∀ i : Tone, i.δ ≤ δ → i ≠ 0 →
      Rate K x m s (charged k i U ∘ face f k)) :
    Rate K (0, x) (ym m 1) s (fun z =>
      u (gate δ z, 0) - (Rows.coef 0 U (face f k z.2)).re) := by
  simpa [mode, gateQ, charged] using
    freeze (hu.extract δ {0} N (by simp [hN]) Dom.refl hs (by simpa using other) 0)

theorem Model.collect (hu : Model K f x costY U u) (δ : Bool)
    (N : ℕ) (hy : K.g.Dom (1 : ℋ ℝ) (costY N)) (hs : K.g.Dom (gain k N) s)
    (rates : ∀ i : Tone, i.δ ≤ δ → Rate K x m s (charged k i U ∘ face f k))
    (θ : ℋ ℝ) :
    Rate K ((0, x), θ) (qm m (costY N)) s (u ∘ gateQ δ) := by
  simpa [Function.comp_def] using hu.extract δ ∅ N (by simp) hy hs (fun i h _ => rates i h) θ

/-! ## Missing orders and sharper prices -/

def Absent (h : Hub) (c : ℋ Coil) (l : Strand) (i : Tone) :=
  Ev (Vanishes (l.zone h) (c l) i)

theorem unused (hc : Ready h K c) {l : Strand} {i : Tone}
    (hn : ¬l.used i.k) : Absent h c l i :=
  (fine hc).mono (fun hf => (hf.slot l i).2 hn)

theorem face_cts {f : Face} {k' : ℝ} {y : Pt} :
    ContinuousAt (face f k') y := by
  cases f
  · exact continuousAt_id
  · exact cat_dilate.continuousAt

theorem Site.zone_near (t : Site h K x) (o : On K x f) :
    Ev (∀ᶠ y in 𝓝 x, face f k y ∈ f.zone h) := by
  have ho : IsOpen (f.zone h) := by cases f; exact h.open_punct; exact h.open_cyl
  exact (t.zone o).mono (fun hx => face_cts.eventually (ho.mem_nhds hx))

theorem erased_price {i : Tone} {z : Set Pt}
    (near : Ev (∀ᶠ y in 𝓝 x, face f k y ∈ z)) (hi : Ev (Vanishes z U i)) :
    Rate K x m s (charged k i U ∘ face f k) := by
  apply Sym.zero.congr
  evt [hi, near]
  filter_upwards [near] with y hy
  simp [charged, hi _ hy]

theorem Absent.front {l : Front} {i : Tone} (hi : Absent h c (.front f l) i)
    (t : Site h K x) (o : On K x f) :
    Rate K x m s (charged k i (c (.front f l)) ∘ face f k) :=
  erased_price (t.zone_near o) hi

variable {l : Front} {i : Tone} {j : ℕ}

theorem Absent.term (hi : Absent h c (.front f l) i)
    (hc : Ready h K c) : VoidTerm h c f l i j :=
  (((common hc f i).ph l).term_zero
    (hi.mono (fun hi _ hy => hi _ hy))).mono (fun e => congrFun e j)

theorem void_parity (hc : Ready h K c) (hp : i.n % 4 ≠ j % 4) :
    VoidTerm h c f l i j :=
  (((common hc f i).ph l).expansion.allowed j).parity hp

/-- The sharper price: opposite orders < J missing in the corner expansion. -/
theorem sharp_tag (hc : Ready h K c) (t : Site h K x)
    (ok : f = .outer → Ev (1 ≤ k * rad x)) (J : ℕ)
    (hz : ∀ j, j < J → VoidTerm h c f l i j) :
    Rate K x m (priceTag f k x i.n J) (charged k i (c (.front f l)) ∘ face f k) :=
  t.sharp ok ((common hc f i).ph l) J hz

theorem On.priceTag (o : On K x f) {n N extra : ℕ} (hn : N+extra ≤ n) :
    K.g.Dom (priceTag f k x n N) (a ^ N * gain k extra) := by
  cases f
  · simp only [Transmit.priceTag, cash, flip]
    dominance only [hn, o.s_outer, s_pos (x := x) (K := K)]
  · simp only [Transmit.priceTag, cash, flip]
    dominance only [hn, o.s_inner, s_pos (x := x) (K := K)]

theorem On.tag (o : On K x f) {n N : ℕ} (hn : N ≤ n) :
    K.g.Dom (Transmit.priceTag f k x n N) (a ^ N) := by
  simpa using o.priceTag (extra := 0) hn

/-- Below order N, missing on both faces (when δ=false, only primal modes). -/
def Quiet (h : Hub) (c : ℋ Coil) (l : Front) (δ : Bool) (N : ℕ) :=
  ∀ (f : Face) (i : Tone), i.n < N → i.δ ≤ δ → Absent h c (.front f l) i

theorem Quiet.sharp {δ : Bool} {N : ℕ} (hq : Quiet h c l δ N)
    (hc : Ready h K c) (t : Site h K x) (o : On K x f) (hd : i.δ ≤ δ) :
    Rate K x m (priceTag f k x i.n N) (charged k i (c (.front f l)) ∘ face f k) := by
  refine sharp_tag hc t o.tail_ok N (fun j hj => void_flip hc ?_)
  rintro r rfl ⟨_, hr⟩
  exact (hq _ _ hj (hr.trans_le hd)).term hc

/-! ## Slow field -/

theorem exists_on (K : Scale) (x : ℋ Pt) : ∃ f, On K x f :=
  (inner_or_outer K x).elim (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩)

/-- In a slow field, background static modes and singular fronts start at N (except base). -/
structure Still (h : Hub) (c : ℋ Coil) (δ : Bool) (N : ℕ) : Prop where
  bulk (l : IdS) (i : Tone) (_ : i.n < N) (_ : i.δ ≤ δ) (_ : i ≠ 0) :
    Absent h c (.bg (.bulk l)) i
  quiet (l : IdS) : Quiet h c (.sing l) δ N

/-- If the mean has no increments at formal orders below N on either face, its difference
from the base is order N on screen: for the fronts use the sharpened price. -/
theorem Still.rate {δ : Bool} {N : ℕ} (st : Still h c δ N)
    (hc : Ready h K c) (t : Site h K x) (l : IdS) :
    Rate K (0, x) (ym m 1) (a ^ N) (fun z =>
      mean c k (gate δ z) l - h.g (h.ax.lab z.2) l) := by
  have hs : K.g.Dom (gain k (4*N+1)) (a ^ N) := by dominance only []
  have bulk : Rate K (0, x) (ym m 1) (a ^ N) (fun z =>
      backdrop c k (.bulk l) (gate δ z) - h.g (h.ax.lab z.2) l) := by
    apply ((close_background hc t (.bulk l)).low δ _ (by omega) hs ?_).congr
    · evt [(hc.spec.bg 0 trivial).base (.bulk l) rfl, t.dom] with he hx
      filter_upwards [continuous_snd.continuousAt.eventually (h.open_dom.mem_nhds hx)] with z hz
      rw [show face Face.outer k z.2 = z.2 from rfl, he _ hz]
      rfl
    · intro i hd hi
      rcases lt_or_ge i.n N with hn | hn
      · exact erased_price (f := .outer) (z := h.dom)
          (t.dom.mono fun hx => h.open_dom.mem_nhds hx) (st.bulk l i hn hd hi)
      · exact (regular_price t ((hc.spec.bg i trivial).regular _)).mono (by dominance only [hn])
  have sg : Rate K (0, x) (ym m 1) (a ^ N) (fun z => singular c k l (gate δ z)) := by
    obtain ⟨f, o⟩ := exists_on K x
    refine freeze ((close_singular hc t o l).collect δ _ Dom.refl hs ?_ 0)
    intro i hd
    rcases lt_or_ge i.n N with hn | hn
    · exact (st.quiet l f i hn hd).front t o
    · exact ((st.quiet l).sharp hc t o hd).mono (o.tag hn)
  apply via (bulk.add sg)
  intro _ z
  rw [sub_add_eq_add_sub]
  rfl

theorem no_mean (i : Tone) (hi : i.n = 1) : i.k ≠ 0 := by
  have := i.admits.2.2
  omega

theorem still (hc : Ready h K c) : Still h c true 2 where
  bulk l i hn _ hi := by
    rcases Nat.eq_zero_or_pos i.n with h0 | h1
    · have hd : i.δ = true := by
        by_contra! hd
        exact hi (Tone.tick_eq_zero.mp (Tick.ext h0 (Bool.eq_false_iff.mpr hd)))
      unfold Absent
      evt [(hc.spec.bg i trivial).base (.bulk l) h0] with he
      intro y hy
      simpa [hd] using he _ hy
    · exact unused hc (no_mean i (by omega))
  quiet l f i hn _ := by
    rcases Nat.eq_zero_or_pos i.n with h0 | h1
    · exact (common hc f i).base l h0
    · exact unused hc (no_mean i (by omega))

end

/-! ## Angle substitution and coarse metric bounds -/

theorem mean_diff (hc : Ready h K c) (t : Site h K x) :
    Rate K (0, x) (ym m 1) (a^2) (fun z => mean c k z - h.g (h.ax.lab z.2)) :=
  Sym.pi (fun l => (still hc).rate hc t l)

theorem mean_rate (hc : Ready h K c) (t : Site h K x) :
    Rate K (0, x) (ym m 1) 1 (mean c k) := by
  obtain ⟨f, o⟩ := exists_on K x
  exact Sym.pi (fun l => freeze ((mean_rep hc t o l).bound 0))

theorem joint_rate (hc : Ready h K c) (t : Site h K x) :
    Rate K (0, x) (ym m 1) 1 (joint h c k) := by
  obtain ⟨f, o⟩ := exists_on K x
  exact freeze ((mixed_rep hc t o).bound 0)

local notation "p" => (k⁻¹ / screenScale k x)

def fast (k' : ℝ) (_ : Fin 4) := k'

theorem Site.toFast (t : Site h K x) (j : YI) :
    K.g.Dom (ym m 1 j) (ym (fast k) p⁻¹ j) := by
  cases j
  · change K.g.Dom (1 : ℋ ℝ) p⁻¹
    dominance only [t.s_pos, t.s_large]
  · exact t.cn_hi _

/-- Substitution cost: k in spacetime, p⁻¹ in parameter. In fact the correction can be
priced at p⁻¹ with the original low costs; trade size into the first derivative. -/
theorem angle_ok (hc : Ready h K c) (t : Site h K x) :
    K.g.Drift ⊤ (angle h c k) (0, x) (ym (fast k) p⁻¹) 1 := by
  have corr : Rate K (0, x) (ym m 1) p⁻¹
      (fun z : Y => k * (screenScale k z.2 * joint h c k z)) :=
    ((Sym.const (Dom.refl («a» := k))).mul
      ((on_Y t.scale).mul (joint_rate hc t))).mono (by dominance only [t.s_pos])
  have time : K.g.Drift ⊤ (fun z : Y => z.2 0) (0, x) (ym (fast k) p⁻¹) k⁻¹ :=
    Drift.coord_self (E := Y) (.inr 0) (by simp only [ym, Sum.elim_inr, fast]; dominance only [])
  unfold angle wavePhase
  simp only [mul_add]
  refine Drift.add
    ((time.map ((Dom.refl («a» := k)).clm (ContinuousLinearMap.mul ℝ ℝ))).mono
      (by dominance only [])) (corr.drift.reprice t.toFast ?_)
  simp only [one_mul]
  rintro (_ | i)
  · simp [ym, Dom.refl]
  · by_cases e : i = 0
    · simp only [ym, Sum.elim_inr, fast, cn, ite_eq_left e]
      dominance only [t.s_pos, t.s_small]
    · simp only [ym, Sum.elim_inr, fast, cn, ite_eq_right e]
      dominance only [t.s_pos]

/-- Angle substitution: enlarge the Y costs as needed to make the angle drift fit. -/
theorem substitute {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r r' size : ℋ ℝ} {u : ℋ (Q → F)} {θ : ℋ (Y → ℝ)}
    (cost : ∀ j, K.g.Dom (ym m r j) (ym (fast k) r' j))
    (ok : K.g.Drift ⊤ θ (0, x) (ym (fast k) r') 1)
    (hu : Rate K ((0, x), θ (0, x)) (qm m r) size u) :
    Rate K (0, x) (ym (fast k) r') size (fun z => u (z, θ z)) :=
  pull (f := fun z => (z, θ z)) (g := u) (n := qm (fast k) r')
    (Fits.id.prodMk (ok.fits (fun _ => by simp [Dom.refl])))
    (hu.cost (by rintro (_ | _); exact cost _; exact Dom.refl))

theorem crude (hc : Ready h K c) (t : Site h K x) :
    Rate K (0, x) (fun _ => k) 1 (Function.uncurry (c.metric h k)) := by
  have H : Rate K (0, x) (ym (fast k) p⁻¹) 1 (Function.uncurry (c.metric h k)) := by
    obtain ⟨f, o⟩ := exists_on K x
    have ms := (mean_rate hc t).cost t.toFast
    have pp := (on_Y t.pp).cost t.toFast
    apply Sym.pi
    intro l
    exact (ms.apply l).add ((pp.mul (substitute t.toFast (angle_ok hc t)
      ((close_loud hc t o l).rep.bound _))).mono (by simpa using p_small))
  apply H.cost
  rintro (_ | _)
  · change K.g.Dom p⁻¹ k
    dominance only [t.s_pos, t.s_small]
  · exact Dom.refl

/-! ## Leading term of each phase correction

Compare the primal chi with its formal constant term on the face in use.
To pay a² for order n≥2:

* Outer: the inner base term has a constant expansion at infinity, so the
  opposite order zero is missing. One is also missing (chi has no order 1).
* Inner: for n = 2,3 use parity (again the opposite orders <2 are missing).
  For higher n the plain face price suffices in this region.
-/

section
variable {i : Tone}
variable {B₀ : Branch}

theorem phase_outer_void (hc : Ready h K c) (hh : h.Good)
    (hi : 2 ≤ i.n) (hd : i.δ = false) {r : ℕ} (hr : r < 2) :
    VoidTerm h c .outer (.chi B₀) i r := by
  apply void_flip hc
  rintro u rfl ⟨_, hu⟩
  rcases show u.n = 1 ∨ u.n = 0 by omega with h1 | h0
  · exact (unused hc (l := .front .inner (.chi B₀)) (i := u) (no_mean u h1)).term hc
  · have eq : u = 0 := Tone.tick_eq_zero.mp (Tick.ext h0 (hu.trans hd))
    have base := (hc.spec.inner u trivial).phase B₀ eq
    exact (((common hc .inner u).ph (.chi B₀)).term_of_const hh
      (base.mono (fun h _ hy => h _ hy.1 hy.2)) i.n (by omega))

theorem phase_low (hc : Ready h K c) (t : Site h K x) (o : On K x f) :
    Rate K x m (a^2)
      (fun y => chi c k B₀ (0, y) - (coef 0 (c.chi f B₀) (face f k y)).re) := by
  apply at_zero ((close_chi hc t o B₀).low false 8 (by decide) (by dominance only []) ?_)
  intro i hd hi
  have hd' := le_bot_iff.mp hd
  have hn : i.n ≠ 0 := fun e => hi (Tone.tick_eq_zero.mp (Tick.ext e hd'))
  by_cases h1 : i.n = 1
  · exact (unused hc (l := .front f (.chi B₀)) (i := i) (no_mean i h1)).front t o
  have hi : 2 ≤ i.n := by omega
  cases f
  · exact (sharp_tag hc t o.tail_ok 2
      (fun _ hr => phase_outer_void hc t.good hi hd' hr)).mono (o.tag hi)
  · rcases lt_or_ge i.n 4 with h4 | h4
    · exact (sharp_tag hc t o.tail_ok 2
        (fun _ hr => void_parity hc (by omega))).mono (o.tag hi)
    · apply (sharp_tag hc t o.tail_ok 0 (by intros; omega)).mono
      simp only [priceTag, pow_zero, cash]
      dominance only [o.s_inner, t.s_pos, h4]

end

/-! ## Leading profiles

Suppose the coil starts at a specified tick z, positive degree. The
results are for the primal metric if z primal and variation of the
metric otherwise. Recall `metric = slow + p * loud`. We have:

* Slow part = base metric + higher order.
* Loud = parameter to the variation bit times the leading wave
  plus higher order. After substituting the angle and (in the variation
  case) differentiating, the error is still affordable because of p.
-/

/-- Increment from the base metric, for a field F in axis coordinates. -/
def increment (h : Hub) (δ : Bool) (F : Y → Ten ℝ) : TenF :=
  if δ then fun x => deriv (fun r => F (r, x)) 0 else
    (fun x => F (0, x)) - h.g ∘ h.ax.lab

/-- Extract the variation bit. A decomposition of the field into base + two
errors (E slow, R fast) + leading signal times the appropriate parameter
power, with estimates. In particular, a y-derivative on R is affordable
(the price p⁻¹ canceled by its prefactor p). -/
private theorem extract_bit {F E R L : ℋ (Y → Ten ℝ)} {δ : Bool} {r w : ℋ ℝ}
    (eq : ∀ [Cur] z, F (gate δ z) =
      h.g (h.ax.lab z.2) + E z + (R z + z.1^δ.toNat • L z))
    (he : Rate K (0, x) (ym (fast k) 1) r E)
    (hl : Rate K (0, x) (ym (fast k) p⁻¹) w L)
    (hr : Rate K (0, x) (ym (fast k) p⁻¹) (p*r) R) :
    Rate K x (fast k) r (increment h δ F - fun y => L (0, y)) := by
  cases δ
  · apply via ((at_zero he).add ((at_zero hr).mono
      (by simpa using ((p_small (K := K) (x := x)).mul (Dom.refl («a» := r))))))
    intro _ y
    have hh := eq (0, y)
    simp only [gate, Bool.toNat_false, pow_zero, one_smul] at hh
    simp only [increment, Bool.false_eq_true, ↓reduceIte, Pi.sub_apply, hh,
      Function.comp_apply]
    rw [add_assoc, add_sub_cancel_left, ← add_assoc, add_sub_cancel_right]
  · apply (((at_zero (he.pd (.inl ()) le_top)).mono
      (by simp [ym, Dom.refl])).add
      ((at_zero (hr.pd (.inl ()) le_top)).mono
        (by simp only [ym, Sum.elim_inl]; dominance only []))).congr
    evt [section_diff he, section_diff hl, section_diff hr] with h₁ h₂ h₃
    filter_upwards [h₁, h₂, h₃] with y de dl dr
    have e : (fun t => F (t, y)) =
        fun t => h.g (h.ax.lab y) + E (t, y) + (R (t, y) + t • L (t, y)) :=
      funext (fun t => by simpa [gate] using eq (t, y))
    change deriv (fun t => F (t, y)) 0 - _ = _
    have hh := (de.const_add (h.g (h.ax.lab y))).fun_add
      (dr.fun_add ((hasDerivAt_id' (0:ℝ)).fun_smul dl))
    rw [e, hh.deriv, zero_smul, one_smul]
    rw [zero_add, ← add_assoc, add_sub_cancel_right]

def solo (c : Coil) (k' : ℝ) (f : Face) (l : IdS) (i : Tone) (q : Q) :=
  i.cis q.2 * charged k' i (c.amp f l) (face f k' q.1.2)

/-- Leading amplitude at a tick, with the parameter power stripped. -/
def lead (c : Coil) (k' : ℝ) (f : Face) (z : Tick) (q : Q) : Ten ℝ :=
  fun l => ∑ i ∈ z.tones, (solo c k' f l i q).re

def period (k' : ℝ) (x : Pt) := k'⁻¹ / screenScale k' x

theorem period_inner [Cur] (y : Pt) :
    period k y = (rho (dilate k y))⁻¹ := by
  rw [period, screenScale, div_eq_mul_inv, mul_inv, inv_inv, inv_mul_cancel_left₀ K.pos.ne']

def signal (h : Hub) (c : Coil) (k' : ℝ) (f : Face) (z : Tick) (v : Y) :=
  period k' v.2 • lead c k' f z (v, angle h c k' (gate z.δ v))

def missed (c : Coil) (k' : ℝ) (f : Face) (z : Tick) (q : Q) : Ten ℝ :=
  (fun l => loud c k' l (gateQ z.δ q)) - q.1.1^z.δ.toNat • lead c k' f z q

variable {z : Tick} {T : ℋ Tip}
local notation "A" => (a ^ z.n)
local notation "ε" => (a ^ (1/4:ℝ))
local notation "∆" => (increment h z.δ (Function.uncurry (c.metric h k)))

private theorem start_still (start : Starts h c z T) : Still h c z.δ (z.n+1) := by
  have go (r : Strand) (hr : ∀ g l, r ≠ .front g (.amp l)) (i : Tone)
      (hn : i.n < z.n+1) (hd : i.δ ≤ z.δ) :
      Agrees h c (Coil.rest h) r i := by
    have hi : i.tick ≤ z := ⟨Nat.le_of_lt_succ hn, hd⟩
    rcases hi.lt_or_eq with lt | eq
    · exact start.lower _ _ lt
    · exact start.quiet _ hr _ eq
  constructor
  · intro l i hn hd hi
    exact (go (.bg (.bulk l)) (by simp) i hn hd).mono (fun he y hy => by
      rw [he hy]; simp [Coil.rest, Face.const, hi])
  · intro l f i hn hd
    exact (go (.front f (.sing l)) (by simp) i hn hd).mono (fun he y hy => by
      rw [he hy]; cases f <;> simp [Coil.rest])

private theorem amp_before (start : Starts h c z T) (l : IdS) {i : Tone} (hi : i.tick < z) :
    Absent h c (.front f (.amp l)) i :=
  (start.lower _ _ hi).mono (fun he y hy => by
    rw [he hy]; cases f <;> simp [Coil.rest])

private theorem amp_quiet (start : Starts h c z T) (l : IdS) :
    Quiet h c (.amp l) z.δ z.n := by
  intro g i hn hd
  apply amp_before start
  exact lt_of_le_not_ge ⟨hn.le, hd⟩ (fun h => not_le.mpr hn h.1)

private theorem gate_angle (hc : Ready h K c) (t : Site h K x) (δ : Bool) :
    K.g.Drift ⊤ (angle h c k ∘ gate δ) (0, x) (ym (fast k) p⁻¹) 1 := by
  apply Drift.comp (f := gate δ) _ (fit_gate δ)
  simpa using angle_ok hc t

variable (hc : Ready h K c) (t : Site h K x)
include hc t

section
variable (o : On K x f) (start : Starts h c z T)
include o start

private theorem lead_charge {i : Tone} (hi : i ∈ z.tones) (l : IdS) :
    Rate K x m A (charged k i (c.amp f l) ∘ face f k) := by
  have he := Tick.mem_tones.mp hi
  exact ((amp_quiet start l).sharp hc t o (congrArg Tick.δ he).le).mono
    (o.tag (congrArg Tick.n he).ge)

private theorem lead_rate (θ : ℋ ℝ) :
    Rate K ((0, x), θ) (qm m 1) A (lead c k f z) :=
  Sym.pi (fun l => Sym.sum _ fun i hi =>
    (bare_rate (i := i) (lead_charge hc t o start hi l) (by dominance only []) θ).clm
      Complex.reCLM)

/-- Before angle substitution, the leading term (sum over the tones
at z) approximates the loud field. By mode extraction, charging opposite
order z.n (in addition to active-face order n) because all lower
opposite-face orders vanish too. -/
private theorem lead_error (θ : ℋ ℝ) :
    Rate K ((0, x), θ) (qm m 1) (A * ε) (missed c k f z) := by
  apply Sym.pi
  intro l
  have sub : z.tones ⊆ below (4*z.n+1) := by
    intro i hi
    have : i.n = z.n := congrArg Tick.n (Tick.mem_tones.mp hi)
    rw [mem_below]; omega
  apply via ((close_loud hc t o l).extract z.δ z.tones _ sub Dom.refl
    (by dominance only []) ?_ θ)
  · intro _ q
    simp only [missed, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, lead, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hd : i.δ = z.δ := congrArg Tick.δ (Tick.mem_tones.mp hi)
    cases hh : z.δ <;> simp [solo, mode, gateQ, gate, hd, hh]
  · intro i hd hi
    rcases le_or_gt i.n z.n with hn | hn
    · exact (amp_before start l (lt_of_le_of_ne ⟨hn, hd⟩ (mt Tick.mem_tones.mpr hi))).front t o
    · exact ((amp_quiet start l).sharp hc t o hd).mono (by
        simpa [gain] using o.priceTag (extra := 1) hn)

private theorem signal_rate :
    Rate K (0, x) (ym (fast k) p⁻¹) (p*A) (signal h c k f z) :=
  ((on_Y t.pp).cost t.toFast).smul
    (substitute t.toFast (gate_angle hc t z.δ) (lead_rate hc t o start _))

/-- Extracting the variation bit, the metric increment is exactly the leading
signal up to a gain ε, even if differentiated. -/
private theorem hear :
    Rate K x (fast k) (A * ε) (∆ - fun y => signal h c k f z (0, y)) := by
  have he : Rate K (0, x) (ym (fast k) 1) (A * ε)
      (fun v => mean c k (gate z.δ v) - h.g (h.ax.lab v.2)) := by
    apply Sym.pi
    intro l
    exact (((start_still start).rate hc t l).mono (by dominance only [])).cost
      (by rintro (_ | _); exact Dom.refl; exact t.cn_hi _)
  have hr := ((on_Y t.pp).cost t.toFast).smul
    (substitute t.toFast (gate_angle hc t z.δ) (lead_error hc t o start _))
  apply extract_bit _ he (signal_rate hc t o start) hr
  intro _ v
  simp only [missed, signal, period, smul_sub, Function.comp_apply]
  rw [smul_comm (v.1 ^ _), add_sub_cancel, sub_add_cancel]
  cases z.δ <;> rfl

end

/-! ### Inner phase replacement

In the inner region the angle can be replaced, in the leading signal, by
the base angle read from the inner expansion. Thus by builder radiation
the signal approximates the desired profile.
-/

def center4 (h : Hub) (c : Coil) (k' : ℝ) (x : Pt) :=
  (coef 0 (c.mix h .inner) (dilate k' x)).re

private def target (h : Hub) (c : Coil) (k' : ℝ) (y : Pt) :=
  k' * y 0 + rho (dilate k' y) * center4 h c k' y

section
variable (o : On K x .inner)
include o

private theorem joint_zero :
    Rate K x m (a^2) (fun y => joint h c k (0, y) - center4 h c k y) := by
  have r (b) := phase_low (B₀ := b) hc t o
  apply via (((t.weight.mul (r .incoming)).add
    (((Sym.fixed 1).sub t.weight).mul (r .outgoing))).mono (by simp [Dom.refl]))
  intro _ y
  simp [center4, joint, Coil.mix, Coil.weight, sub_mul, Face.const, face]
  ring

private theorem cis_gap (i : Tone) :
    Rate K x (fast k) ε
      (fun y => i.cis (angle h c k (0, y)) - i.cis (target h c k y)) := by
  have gap : Rate K x (fast k) ε (fun y => angle h c k (0, y) - target h c k y) := by
    apply Sym.cost _ t.cn_hi
    apply via ((((Sym.const (Dom.refl («a» := k))).mul t.scale).mul
      (joint_zero hc t o)).mono (by dominance only [o.s_inner]))
    intro _ y
    have sc : k * screenScale k y = rho (dilate k y) := by
      rw [screenScale, mul_inv_cancel_left₀ K.pos.ne']
    simp only [angle, wavePhase, target, ← sc]
    ring
  have ha : K.g.Drift ⊤ (fun y => angle h c k (0, y)) x (fast k) 1 :=
    (angle_ok hc t).curryRight (fun _ _ => trivial)
  refine gap.comp_sub_one ha ?_ (fun _ _ => ?_)
  · simpa using ha.sub ((gap.mono (by dominance only [])).drift)
  · simpa using (cis (i := fun [Cur] => i) Drift.id (by dominance only [])).drift

variable (start : Starts h c z T) (hz : 0 < z.n) (ht : Tip.OK h K z T)
include start hz ht

private theorem ray_error {i : Tone} (hi : i ∈ z.tones) (l : IdS) :
    Rate K x (fast k) (A*ε) (fun y =>
      period k y • solo c k .inner l i ((0, y), angle h c k (0, y)) -
      A • (i.cis (k * y 0) * pattern T i (dilate k y) l)) := by
  have amp := (lead_charge hc t o start hi l).cost t.cn_hi
  apply (((t.pp.cost t.cn_hi).smul ((cis_gap hc t o i).mul amp)).mono
    (by dominance only [t.s_large])).congr
  have hiz := Tick.mem_tones.mp hi
  have hn : i.n = z.n := congrArg Tick.n hiz
  have works : Works h K c z := hc.spec.mono (subset_univ _) (subset_univ _)
  evt [start.radiation ht works t.good hz hiz l, t.zone_near o] with hs hd
  filter_upwards [hd] with y hy
  have ph : i.cis (target h c k y) =
      i.cis (k*y 0) * Quartic.cis (i.k * rho (dilate k y) * center4 h c k y) := by
    rw [target, Tone.cis_add]
    simp [Tone.cis, Quartic.cis, mul_assoc]
  change _ = period k y • _
  rw [sub_mul, smul_sub]
  congr 1
  rw [← hs (dilate k y) hy, period_inner, ph]
  simp only [center4, Function.comp_apply, charged, face, hn, Pi.smul_apply,
    Complex.real_smul]
  ac_rfl

private theorem signal_profile :
    Rate K x (fast k) (A*ε)
      ((fun y => signal h c k .inner z (0, y)) - A • profile k z T) := by
  apply Sym.pi
  intro l
  apply via (Sym.sum z.tones (fun _ hi =>
    (ray_error hc t o start hz ht hi l).clm Complex.reCLM))
  intro _ y
  simp only [Pi.sub_apply, signal, gate_zero, Pi.smul_apply, smul_eq_mul, lead, profile,
    Complex.re_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, pattern,
    tail_dilate, dilate_time, Complex.real_smul, Complex.reCLM_apply, Complex.sub_re,
    Complex.re_ofReal_mul]

end

/-- Leading estimate. Outer: signal itself small from the p prefactor.
Inner: replace by profile via the phased radiation identity. -/
theorem leading
    (start : Starts h c z T) (hz : 0 < z.n) (ht : Tip.OK h K z T) :
    Rate K x (fast k) A ∆ ∧
    (Ev (rad x ≤ 2*a^3) → Rate K x (fast k) (A*ε) (∆ - A • profile k z T)) ∧
    (Ev (a^3 ≤ rad x) → Rate K x (fast k) (A*ε) ∆) := by
  have go {r : ℋ ℝ} (g : Face) (o : On K x g)
      (he : K.g.Dom (A*ε) r) (hs : K.g.Dom (p*A) r) : Rate K x (fast k) r ∆ := by
    apply via (((hear hc t o start).mono he).add ((at_zero (signal_rate hc t o start)).mono hs))
    intro _ y
    rw [Pi.sub_apply, sub_add_cancel]
  obtain ⟨g, o⟩ := exists_on K x
  refine ⟨go g o (by dominance only []) (by dominance only [t.s_large]), fun hi => ?_, fun ho => ?_⟩
  · have oi : On K x .inner := by unfold On; evt [hi]; price only [hi, apos K]
    apply via ((hear hc t oi start).add (signal_profile hc t oi start hz ht))
    intro _ y
    simp
  · have oo : On K x .outer := by unfold On; evt [ho]; price only [ho, apos K]
    exact go .outer oo Dom.refl (by dominance only [oo.s_outer])

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Transmit
