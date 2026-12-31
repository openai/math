module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Macro.Adjust
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Code.Cabs

/-!
# Tanner palette

For the Tanner layout (Fab.LayK). Given a valid stage, sizes and
threshold, this theorem prepares the real templates and the initial
sampling grids. There are two parts: macroscopic **pairs** (real
geometry) and the actual **palette** (`palette`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Macro

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

/-!
## Macroscopic pairs

The prototype stage for Tanner geometry, ADS, "Simultaneous
choice of the waves."
Select a lock template; build port-primary templates of many
lengths with legs suitable as tails on that lock template. Do this
with a *uniform* neighborhood for lock restoration, while covering
all angles:

* compactness on the circuit for this first tolerance
  (`room`);
* now we may choose the corrections to lock-core data;
* only then choose how small port charges should be;
* again compactness on the circuit (in the palette construction).

Each primary has a buddy port with leg data that are not templated,
but work with the same lock tails and have a certain amount of
genericity. There's just one link between the two ports: their
last legs will be bonded.

* `duet`: satisfactory seeds for both.
* `Duet.move`: adjusting such seeds for charge genericity.
* `tiles`: the data and tolerances for locks. Split the legs of
  a template into pairs, so that even after the permitted
  corrections we can use either arm at the extra legs.

These results are all in real geometry.
-/

@[expose] public section
noncomputable section

section
open Det Filter
open scoped Topology

variable {L N M : ℕ}

/-- We're in charge of bond ratios with this working margin. -/
def StepUp (t q q' : ℝ) : Prop :=
  0 < q' - q ∧ q' - q < (t / 2) * q

def upper (t q : ℝ) : ℝ := (1+t/4) * q

theorem stepUp_upper {t q : ℝ} (ht : 0 < t) (hq : 0 < q) :
    StepUp t q (upper t q) := by
  unfold upper
  constructor <;> linear_combination mul_pos ht hq / 4

theorem StepUp.eventually {t q q' : ℝ} (h : StepUp t q q') :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (q, q'), StepUp t p.1 p.2 :=
  ((isOpen_lt continuous_const (continuous_snd.sub continuous_fst)).inter
    (isOpen_lt (continuous_snd.sub continuous_fst) (continuous_const.mul continuous_fst))
    ).mem_nhds h

/-! ### Reserving room for tails -/

section

variable [Stencil] {m : Model} {g : Shape ℝ L}

/-- A boundary leg in this set of directions can be attached to a
lock with charges and lock-core changes smaller than `δ`. -/
def tube (m : Model) (g : Shape ℝ L) (δ : ℝ) : Set (ℝ × ℝ) :=
  interior {z | ∀ w : Shape ℝ (L+1), w.Balanced →
    dist (w ∘ Quire.old) g < δ → (w Quire.last).dir = z →
    (w Quire.last).q ≠ 0 → |(w Quire.last).q| < δ → Template m w}

theorem tube_anti {δ ε : ℝ} (h : ε ≤ δ) : tube m g δ ⊆ tube m g ε :=
  interior_mono fun _ f w hw hd hz hn hq => f w hw (hd.trans_le h) hz hn (hq.trans_le h)

/-- Found a primary candidate at the angle, with all its directions
available for attaching. -/
def CanLead (m : Model) (g : Shape ℝ L) (δ : ℝ) (N : ℕ) (σ t : ℝ) : Prop :=
  ∃ (a : Shape ℝ (N+1)) (e : Event ℝ (N+1)), Target m a e ∧ e.s = t ∧ Ahead a ∧
    (a Quire.last).spin = σ ∧ ∀ i, (a i).dir ∈ tube m g δ

variable {δ σ t : ℝ}

theorem CanLead.smaller (h : CanLead m g δ N σ t) {ε : ℝ} (he : ε ≤ δ) :
    CanLead m g ε N σ t :=
  let ⟨a, e, p, q, r, s, u⟩ := h
  ⟨a, e, p, q, r, s, fun i => tube_anti he (u i)⟩

theorem CanLead.eventually (h : CanLead m g δ N σ t) (kit : PatternKit m) :
    ∀ᶠ t' in 𝓝 t, ∀ u, Model.SameAngle u t' → CanLead m g δ N σ u := by
  obtain ⟨a, e, ha, rfl, head, hs, hl⟩ := h
  have near : ∀ᶠ v in 𝓝 a, ∀ i, (v i).dir ∈ tube m g δ := by
    rw [eventually_all]
    intro i
    exact ((continuous_apply i).fst.snd.fst.prodMk (continuous_apply i).snd).continuousAt
      (isOpen_interior.mem_nhds (hl i))
  have rest := kit.restore ha _ ((eventually_ahead head).and near)
  have t : Tendsto (fun t => (a, t)) (𝓝 e.s) (𝓝 (a, e.s)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [t.eventually rest] with t f u hu
  obtain ⟨I, e', ⟨p, r⟩, q, h⟩ := f (kit.arranged ⟨_, ha⟩).balanced
  exact ⟨_, _, kit.period q (h.symm ▸ hu), rfl, p, hs, r⟩

theorem room (kit : PatternKit m) (hg : Template m g)
    (N : ℕ) (hs : σ = 1 ∨ σ = -1) :
    ∀ᶠ δ in 𝓝 0, ∀ t, CanLead m g δ N σ t := by
  obtain ⟨R, _, D, ho, hd, ht⟩ := kit.tail hg

  have ok (t) : ∃ δ : {d : ℝ // 0 < d}, CanLead m g δ N σ t := by
    obtain ⟨a, e, ha, he, hf, hs, leg⟩ := kit.build (N+1) t σ R D hs ho hd
    have h : ∀ᶠ δ in 𝓝[>] 0, ∀ i, (a i).dir ∈ tube m g δ := by
      rw [eventually_all]
      intro i
      obtain ⟨d, hδ, h⟩ := ht _ (leg i).2 (leg i).1
      have mem : (a i).dir ∈ tube m g d :=
        mem_interior_iff_mem_nhds.mpr (mem_of_superset (Metric.ball_mem_nhds _ hδ)
          fun _ hz w hw hd hzw => h w hw hd (hzw.symm ▸ hz))
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)]
        with δ (h : δ < d) using tube_anti h.le mem
    obtain ⟨δ, hδ, h⟩ := (eventually_mem_nhdsWithin.and h).exists
    exact ⟨⟨δ, hδ⟩, _, _, ha, he, hf, hs _, h⟩

  obtain ⟨n, f, h⟩ := finite_cover (fun d : {d : ℝ // 0 < d} => CanLead m g d N σ)
    fun t => (ok t).imp fun _ hp => hp.eventually kit
  have near : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ i, δ < (f i).val :=
    eventually_all.mpr fun i => eventually_lt_nhds (f i).property
  filter_upwards [near] with δ hδ t
  obtain ⟨i, hi⟩ := h t
  exact hi.smaller (hδ i).le
end

/-! ### Duet data -/

/-- Suitable charge moments and directions on each leg. -/
structure Narrow (D : Set (ℝ × ℝ)) (ε : ℝ) (u : Leg ℝ) : Prop where
  q : |u.q| < ε
  b : |u.q * u.y| < ε
  dir : u.dir ∈ D
  action : 0 < u.I

structure DuetFace (D : Set (ℝ × ℝ)) (ε : ℝ) (a : Shape ℝ N) : Prop where
  ahead : Ahead a
  narrow (i) : Narrow D ε (a i)
  pitch : Function.Injective fun i => (a i).y

variable {D : Set (ℝ × ℝ)} {ε t : ℝ}

theorem Narrow.eventually {u : Leg ℝ} (h : Narrow D ε u) (hD : IsOpen D) :
    ∀ᶠ v in 𝓝 u, Narrow D ε v := by
  have q : ContinuousAt (fun v => v.q) u := continuous_fst.fst.continuousAt
  have y : ContinuousAt (fun v => v.y) u := continuous_fst.snd.fst.continuousAt
  have i : ContinuousAt (fun v => v.I) u := continuous_snd.continuousAt
  have d : ∀ᶠ v in 𝓝 u, v.dir ∈ D := (y.prodMk_nhds i) (hD.mem_nhds h.dir)
  filter_upwards [q.abs (gt_mem_nhds h.q), (q.mul y).abs (gt_mem_nhds h.b),
    d, i (lt_mem_nhds h.action)] with _ v w x z using ⟨v, w, x, z⟩

theorem DuetFace.eventually {a : Shape ℝ N} (h : DuetFace D ε a) (hD : IsOpen D) :
    ∀ᶠ v in 𝓝 a, DuetFace D ε v := by
  have y (i) : Tendsto (fun v => (v i).y) (𝓝 a) (𝓝 (a i).y) :=
    (continuous_apply i).fst.snd.fst.continuousAt
  have p : ∀ᶠ v in 𝓝 a, ∀ i j, i ≠ j → (v i).y ≠ (v j).y := by
    simp only [eventually_all]
    exact fun i j hij => ((y i).prodMk_nhds (y j))
      ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds (h.pitch.ne hij))
  have u : ∀ᶠ v in 𝓝 a, ∀ i, Narrow D ε (v i) :=
    eventually_all.mpr fun i => ((continuous_apply i).tendsto a).eventually
      ((h.narrow i).eventually hD)
  filter_upwards [eventually_ahead h.ahead, u, p] with _ v w x
  exact ⟨v, w, fun i j e => by_contra fun h => x i j h e⟩

theorem aheadHook {a : Shape ℝ (N+1)} (h : Ahead a) : 0 < (a Quire.last).q :=
  h.2.2.2.2.2 _

/-! ### Making a buddy -/

theorem aheadScale {a b : Shape ℝ N} {r : ℝ} (ha : Ahead a)
    (hr : 0 < r) (he : ∀ i, (b i).q = (a i).q * r) : Ahead b := by
  have neg (x : ℝ) : x*r < 0 ↔ x < 0 := by rw [← mul_lt_mul_iff_left₀ hr (b := x), zero_mul]
  simpa only [Ahead, he, mul_pos_iff_of_pos_right hr, neg] using ha

theorem balanceScale {a b : Shape ℝ N} (ha : a.Balanced) {r : ℝ}
    (s t : ℝ) (he : ∀ i, (b i).q = (a i).q * r) (hy : ∀ i, (b i).y = (a i).y*s+t)
    (hs : ∀ i, (b i).spin = 1 ∨ (b i).spin = -1) : b.Balanced where
  spin := hs
  charge := by simp only [he, ← Finset.sum_mul, ha.charge, zero_mul]
  pitch := by
    simp only [he, hy, show ∀ q y : ℝ, q*r*(y*s+t) = q*y*(r*s) + q*(r*t)
      from fun _ _ => by ring]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ha.pitch, ha.charge]
    simp

theorem times_balanced {a : Shape ℝ N} (ha : a.Balanced) (r : ℝ) : (a.times r).Balanced :=
  balanceScale ha (r := r) 1 0 (fun _ => rfl)
    (fun _ => by rw [mul_one, add_zero]; rfl) ha.spin

theorem eventually_scale {a : Shape ℝ N} (hε : 0 < ε) (ha : Ahead a)
    (hd : ∀ i, (a i).dir ∈ D) (hi : ∀ i, 0 < (a i).I)
    (hp : Function.Injective fun i => (a i).y) :
    ∀ᶠ r in 𝓝[>] 0, DuetFace D ε (a.times r) := by
  have f : ∀ᶠ r in 𝓝 0, ∀ i, Narrow D ε (a.times r i) := by
    rw [eventually_all]
    intro i
    have q : ∀ᶠ r : ℝ in 𝓝 0, |(a i).q * r| < ε :=
      (continuous_const.mul continuous_id').abs.continuousAt
        (gt_mem_nhds (by simpa using hε))
    have b : ∀ᶠ r : ℝ in 𝓝 0, |(a i).q * r * (a i).y| < ε :=
      ((continuous_const.mul continuous_id').mul continuous_const).abs.continuousAt
        (gt_mem_nhds (by simpa using hε))
    filter_upwards [q, b] with r x y using ⟨x, y, hd i, hi i⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds f]
    with r hr h using ⟨aheadScale ha hr (fun _ => rfl), h, hp⟩

variable [Stencil] {m : Model} {s δ : ℝ} {spin : Quire (M+1) → ℝ}

/-- Seeds which support generation of a primary display with a static
buddy. Hook slots already match up (spin explicitly prescribed;
`dir` covers pitch and action). -/
structure Duet (m : Model) (t : ℝ) (D : Set (ℝ × ℝ)) (ε s : ℝ)
    (spin : Quire (M+1) → ℝ) (a : Shape ℝ (N+1)) (b : Shape ℝ (M+1)) : Prop where
  primary : DuetFace D ε a
  buddy : DuetFace D ε b
  aim : ∃ e, Target m a e ∧ e.s = s
  balanced : b.Balanced
  hook : (a Quire.last).spin = spin Quire.last
  tint (i) : (b i).spin = spin i
  dir : (a Quire.last).dir = (b Quire.last).dir
  ratio : StepUp t (a Quire.last).q (b Quire.last).q

theorem duet {g : Shape ℝ L} (kit : PatternKit m) (ht : 0 < t) (hε : 0 < ε)
    (hs : ∀ i, spin i = 1 ∨ spin i = -1)
    (lead : CanLead m g δ N (spin Quire.last) s) :
    ∃ a : Shape ℝ (N+1), ∃ b, Duet m t (tube m g δ) ε s spin a b := by
  obtain ⟨a, e, ha, he, pa, spin_a, da⟩ := lead
  have aa := kit.arranged ⟨_, ha⟩
  let u := a Quire.last
  have qp : 0 < u.q := aheadHook pa

  -- Take any template of the right size. Use its charges (scaled),
  -- and its pitches contracted to the primary hook.
  obtain ⟨c, _, hc, _, pc, _⟩ := kit.build (M+1) s 1 0 _ (.inl rfl) isOpen_univ dense_univ
  have ac := kit.arranged ⟨_, hc⟩
  let v := c Quire.last
  have qv : 0 < v.q := aheadHook pc
  let y (r : ℝ) (i) := (c i).y * r + (u.y - v.y * r)
  have near : ∀ᶠ r in 𝓝[>] 0, ∀ i, (y r i, u.I) ∈ tube m g δ := by
    rw [eventually_all]
    intro i
    have ct : Continuous fun r => (y r i, u.I) := by unfold y; fun_prop
    have z : (y 0 i, u.I) ∈ tube m g δ := by
      simpa only [y, mul_zero, sub_zero, zero_add, Leg.dir] using da Quire.last
    exact mem_nhdsWithin_of_mem_nhds (ct.continuousAt (isOpen_interior.mem_nhds z))
  obtain ⟨r, hr : 0 < r, dir⟩ := (eventually_mem_nhdsWithin.and near).exists
  let k := upper t u.q / v.q
  have hk : 0 < k := div_pos (mul_pos (by positivity) qp) qv
  let b : Shape ℝ (M+1) := fun i => (((c i).q * k, y r i, spin i), u.I)
  have bb := balanceScale (b := b) ac.balanced (r := k) r _ (fun _ => rfl) (fun _ => rfl) hs
  have pb : Ahead b := aheadScale pc hk (fun _ => rfl)
  have inj : Function.Injective (y r) := fun _ _ h =>
    ac.pitch (mul_right_cancel₀ hr.ne' (add_right_cancel h))

  -- Finally shrink all charges.
  have ta := eventually_scale hε pa da aa.action aa.pitch
  have tb := eventually_scale hε pb dir (fun _ => aa.action _) inj
  obtain ⟨R, hR : 0 < R, ta, tb⟩ := (eventually_mem_nhdsWithin.and (ta.and tb)).exists
  refine ⟨_, _, ta, tb, ⟨_, kit.times ha hR, he⟩, times_balanced bb _,
    spin_a, fun _ => rfl, ?_, ?_⟩
  · change (u.y, u.I) = (v.y*r + (u.y - v.y*r), u.I)
    rw [add_sub_cancel]
  · change StepUp t (u.q * R) (v.q * k * R)
    rw [show v.q * k * R = upper t (u.q * R) by
      unfold k upper; rw [mul_div_cancel₀ _ qv.ne', mul_assoc]]
    exact stepUp_upper ht (mul_pos qp hR)

/-! ### Moving charges -/

theorem Duet.move {a : Shape ℝ (N+1)} {b : Shape ℝ (M+1)}
    (h : Duet m t D ε s spin a b) (kit : PatternKit m) (hD : IsOpen D)
    {U : Set (Shape ℝ (N+1) × Shape ℝ (M+1))} (hu : U ∈ 𝓝 (a, b)) :
    ∀ᶠ q in 𝓝 ((fun i => (a i).q), (fun i => (b i).q)),
      ∃ a' b', (a', b') ∈ U ∧ Move a q.1 a' ∧ Move b q.2 b' ∧
        Duet m t D ε s spin a' b' := by
  obtain ⟨e, ha, he⟩ := h.aim
  have ct : Continuous (fun p : Shape ℝ (N+1) × Shape ℝ (M+1) =>
      ((p.1 Quire.last).q, (p.2 Quire.last).q)) :=
    by unfold Leg.q; fun_prop
  obtain ⟨v, hv, w, hw, vw⟩ := mem_nhds_prod_iff.mp
    (inter_mem hu ((ct.tendsto (a, b)).eventually h.ratio.eventually))
  have A := move_target kit ha (inter_mem hv (h.primary.eventually hD))
  have B := move_balanced h.balanced h.buddy.ahead.1.ne' (inter_mem hw (h.buddy.eventually hD))
  filter_upwards [continuous_fst.continuousAt.eventually A,
    continuous_snd.continuousAt.eventually B] with q
    ⟨x, ⟨hx, p⟩, a', e', aim, g⟩ ⟨y, ⟨hy, r⟩, b', bal⟩
  obtain ⟨hu, up⟩ := vw (show (x, y) ∈ _ from ⟨hx, hy⟩)
  exact ⟨x, y, hu, a', b', p, r, ⟨_, aim, g.trans he⟩, bal, (a'.spin _).trans h.hook,
    fun i => (b'.spin i).trans (h.tint i),
    (a'.dir _).trans (h.dir.trans (b'.dir _).symm), up⟩

end

/-! ### Orientations -/

open Det

variable {N : ℕ}
section
variable {F : Type} [Field F]

/-- Both charge and spin oriented. -/
def orient (k : ℤˣ) (u : Leg F) : Leg F :=
  (((k : ℤ) * u.q, u.y, (k : ℤ) * u.spin), u.I)

theorem orient_one (u : Leg F) : orient 1 u = u := by simp [orient, Leg.q, Leg.y, Leg.spin, Leg.I]

theorem orient_neg (u : Leg F) : orient (-1) u = u.opp := by simp [orient, Leg.opp]

theorem orient_mul (k l : ℤˣ) (u : Leg F) :
    orient (k*l) u = orient k (orient l u) := by
  simp only [orient, Leg.q, Leg.y, Leg.spin, Leg.I, Units.val_mul, Int.cast_mul, mul_assoc]

theorem orient_self (k : ℤˣ) (u : Leg F) : orient k (orient k u) = u := by
  rw [← orient_mul, Int.units_mul_self, orient_one]

theorem orient_spin (k : ℤˣ) {u : Leg F} (h : u.spin = 1 ∨ u.spin = -1) :
    (orient k u).spin = 1 ∨ (orient k u).spin = -1 := by
  rcases Int.units_eq_one_or k with rfl|rfl
  · rwa [orient_one]
  rw [orient_neg]
  change -u.spin = 1 ∨ -u.spin = -1
  rcases h with h|h
  · right; rw [h]
  · left; rw [h, neg_neg]

theorem orient_balanced (k : ℤˣ) {w : Shape F N} (h : w.Balanced) :
    Shape.Balanced (orient k ∘ w) where
  spin i := orient_spin k (h.spin i)
  charge := by
    change ∑ i, (k : ℤ) * (w i).q = _
    rw [← Finset.mul_sum, h.charge, mul_zero]
  pitch := by
    change ∑ i, (k : ℤ) * (w i).q * (w i).y = _
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, h.pitch, mul_zero]

end

theorem orient_abs (k : ℤˣ) (u : Leg ℝ) : |(orient k u).q| = |u.q| := by
  rcases Int.units_eq_one_or k with rfl|rfl
  · rw [orient_one]
  · rw [orient_neg]; exact abs_neg _

theorem continuous_orient (k : ℤˣ) : Continuous (orient (F := ℝ) k) := by
  unfold orient Leg.q Leg.y Leg.spin Leg.I
  fun_prop

open ZoomCalc

theorem orient_shadows [Zoom] (k : ℤˣ) {u : Leg K} {v : Leg ℝ} (h : Shadows u v) :
    Shadows (orient k u) (orient k v) :=
  let t := Shadows.intCast (A := K) (k : ℤ)
  ((t.mul h.fst.fst).pair (h.fst.snd.fst.pair (t.mul h.fst.snd.snd))).pair h.snd

theorem of_template_orient [Stencil] {m : Model} (kit : PatternKit m) {w : Shape ℝ N}
    (k : ℤˣ) (h : Template m (orient k ∘ w)) : Template m w := by
  have e : w = orient k ∘ orient k ∘ w := funext fun _ => (orient_self ..).symm
  rw [e]
  generalize orient k ∘ w = v at *
  rcases Int.units_eq_one_or k with rfl|rfl
  · simpa only [Function.comp_def, orient_one]
  · simp only [Function.comp_def, orient_neg]; exact kit.opp h

/-! ### Lock tiles

The tiles are just an array of paired legs, one per hue (leg
position in a prototype lock). They serve the whole hardware: every
lock uses such legs; it can use either member of a pair at an extra,
but only the first member at a principal hue. We record the required
attachment and correction rules here without reference to the
wiring.
-/

structure LegPair (t : ℝ) (u : Bool → Leg ℝ) : Prop where
  positive (i) : 0 < (u i).q
  spin (i) : (u i).spin = 1 ∨ (u i).spin = -1
  action (i) : 0 < (u i).I
  ratio : StepUp t (u false).q (u true).q
  same_y (i j) : (u i).y = (u j).y
  same_spin (i j) : (u i).spin = (u j).spin
  same_action (i j) : (u i).I = (u j).I

def sided {F : Type} (u : Leg F) (q : F) (j : Bool) : Leg F :=
  (((if j then q else u.q), u.y, u.spin), u.I)

theorem legPair_sided {u : Leg ℝ} {t q : ℝ} (hp : 0 < u.q)
    (hs : u.spin = 1 ∨ u.spin = -1) (hi : 0 < u.I) (h : StepUp t u.q q) :
    LegPair t (sided u q) where
  positive j := by
    cases j
    · exact hp
    · exact hp.trans (sub_pos.mp h.1)
  spin _ := hs
  action _ := hi
  ratio := h
  same_y _ _ := rfl
  same_spin _ _ := rfl
  same_action _ _ := rfl

abbrev moment {F : Type} [Mul F] (u : Leg F) := u.q * u.y

def Occupied (i : Quire N) (j : Bool) : Prop := ∀ k, i = .inl k → j = false

structure Retouch (fee : ℝ) (u v : Leg ℝ) : Prop where
  q : |v.q - u.q| ≤ fee
  b : |moment v - moment u| ≤ fee
  spin : v.spin = u.spin
  action : v.I = u.I

variable (mark : Quire N → ℤˣ)

def Painted (f : Quire N → Bool → Leg ℝ) (k : ℤˣ) (w : Shape ℝ N) : Prop :=
  ∀ i, ∃ j, Occupied i j ∧ w i = orient (k * mark i) (f i j)

def Repainted (f : Quire N → Bool → Leg ℝ) (fee : ℝ) (k : ℤˣ) (w : Shape ℝ N) : Prop :=
  ∀ i, ∃ j v, Occupied i j ∧ Retouch fee (f i j) v ∧ w i = orient (k * mark i) v

/-- The allowed moment correction on a principal tile: positivity
and partner margin survive. (`B` is a fixed real cost for projection
on the hardware.) -/
def Headroom (t fee : ℝ) (u : Bool → Leg ℝ) : Prop :=
  ∀ q, |q - (u false).q| ≤ fee → 0 < q ∧ StepUp t q (u true).q

/-- Rules for lock assembly. -/
structure TileRule [Stencil] (m : Model) (D : Set (ℝ × ℝ)) (t ε B : ℝ)
    (f : Quire N → Bool → Leg ℝ) : Prop where
  small : 0 < ε
  pairs (i) : LegPair t (f i)
  give (i) : Headroom t (B*ε) (f (.inl i))
  start {k w} : Painted mark f k w →
    |∑ i, (w i).q| ≤ ε/2 ∧ |∑ i, moment (w i)| ≤ ε/2
  keep {k w} : Repainted mark f (B*ε) k w → w.Balanced → Template m w
  append {k} {w : Shape ℝ (N+1)} :
    Repainted mark f (B*ε) k (w ∘ Quire.old) →
    Narrow D (ε/2) (w Quire.last) → (w Quire.last).q ≠ 0 →
    w.Balanced → Template m w

end
end

noncomputable section

open Det Filter
open scoped Topology

/-- Encode the leg in charge, moment, spin, action coordinates. -/
def codeLeg (u : Leg ℝ) : Leg ℝ := ((u.q, moment u, u.spin), u.I)

def decodeLeg (u : Leg ℝ) : Leg ℝ := ((u.q, u.y/u.q, u.spin), u.I)

theorem continuous_codeLeg : Continuous codeLeg := by
  unfold codeLeg moment Leg.q Leg.spin Leg.y Leg.I
  fun_prop

theorem decode_code {u : Leg ℝ} (h : u.q ≠ 0) : decodeLeg (codeLeg u) = u := by
  change ((u.q, u.q*u.y/u.q, u.spin), u.I) = _
  rw [mul_div_cancel_left₀ _ h]

theorem tendsto_decodeLeg {u : Leg ℝ} (h : u.q ≠ 0) :
    Tendsto decodeLeg (𝓝 (codeLeg u)) (𝓝 u) := by
  have hq : (codeLeg u).1.1 ≠ 0 := h
  have c : ContinuousAt decodeLeg (codeLeg u) := by
    unfold decodeLeg Leg.q Leg.spin Leg.y Leg.I
    fun_prop (disch := assumption)
  simpa only [decode_code h] using c.tendsto

theorem Retouch.dist_code {u v : Leg ℝ} {r : ℝ} (h : Retouch r u v) :
    dist (codeLeg v) (codeLeg u) ≤ r := by
  simp only [codeLeg, Prod.dist_eq, max_le_iff, h.spin, h.action, dist_self, Real.dist_eq]
  have z := (abs_nonneg _).trans h.q
  exact ⟨⟨h.q, h.b, z⟩, z⟩

theorem safe_retouch {u : Leg ℝ} (h : u.q ≠ 0) {P : Leg ℝ → Prop} (hp : ∀ᶠ v in 𝓝 u, P v) :
    ∀ᶠ x : ℝ × Leg ℝ in 𝓝 (0, u), ∀ v, Retouch x.1 x.2 v → P v := by
  have hq : ∀ᶠ z in 𝓝 (codeLeg u), z.1.1 ≠ 0 :=
    continuous_fst.fst.continuousAt.eventually_ne h
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp (hq.and ((tendsto_decodeLeg h).eventually hp))
  have lt : ∀ᶠ x : ℝ × Leg ℝ in 𝓝 (0, u), x.1 + dist (codeLeg x.2) (codeLeg u) < r :=
    (continuous_fst.add
      ((continuous_codeLeg.comp continuous_snd).dist continuous_const)).continuousAt
      (gt_mem_nhds (by simpa using hr))
  filter_upwards [lt] with x hx v hv
  have d : dist (codeLeg v) (codeLeg u) < r :=
    (dist_triangle _ _ _).trans_lt ((add_le_add_left hv.dist_code _).trans_lt hx)
  obtain ⟨hq, hp⟩ := hr' (Metric.mem_ball.mpr d)
  rwa [decode_code (u := v) hq] at hp

theorem LegPair.gives {t : ℝ} {u : Bool → Leg ℝ} (h : LegPair t u) :
    ∀ᶠ r in 𝓝 0, Headroom t r u := by
  have a := eventually_gt_nhds (h.positive false)
  have b := (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually h.ratio.eventually
  obtain ⟨δ, hδ, k⟩ := Metric.mem_nhds_iff.mp (a.and b)
  filter_upwards [eventually_lt_nhds hδ] with r hr q hq
  exact k (Metric.mem_ball.mpr (by rw [Real.dist_eq]; exact hq.trans_lt hr))

variable {N : ℕ} {mark : Quire N → ℤˣ} {g : Shape ℝ N}

section

variable {f : ℝ → Quire N → Bool → Leg ℝ}
variable (thins : ∀ i j, Occupied i j →
  Tendsto (fun τ => f τ i j) (𝓝 0) (𝓝 (orient (mark i) (g i))))
include thins

theorem ev_paint {ε : ℝ} (he : 0 < ε) (hg : g.Balanced) :
    ∀ᶠ τ in 𝓝 0, ∀ k w, Painted mark (f τ) k w →
      |∑ i, (w i).q| ≤ ε/2 ∧ |∑ i, moment (w i)| ≤ ε/2 := by
  rw [eventually_all]
  intro k
  let good (w : Shape ℝ N) := |∑ i, (w i).q| ≤ ε/2 ∧ |∑ i, moment (w i)| ≤ ε/2
  have gh : ∀ᶠ w in 𝓝 (orient k ∘ g), good w := by
    have b := orient_balanced k hg
    have t : Tendsto (fun w => ∑ i, (w i).q) (𝓝 (orient k ∘ g)) (𝓝 0) := by
      rw [← b.charge]
      have : Continuous (fun w : Shape ℝ N => ∑ i, (w i).q) := by unfold Leg.q; fun_prop
      exact this.tendsto _
    have u : Tendsto (fun w => ∑ i, moment (w i)) (𝓝 (orient k ∘ g)) (𝓝 0) := by
      rw [← b.pitch]
      have : Continuous (fun w : Shape ℝ N => ∑ i, moment (w i)) := by
        unfold moment Leg.q Leg.y
        fun_prop
      exact this.tendsto _
    have h := ge_mem_nhds (show |(0:ℝ)| < ε/2 by simpa using he)
    filter_upwards [t.abs h, u.abs h] using fun _ a b => ⟨a, b⟩
  have ok : ∀ᶠ τ in 𝓝 0, ∀ j : Quire N → Bool, (∀ i, Occupied i (j i)) →
      good (fun i => orient (k * mark i) (f τ i (j i))) := by
    simp only [eventually_all]
    intro j hj
    refine Tendsto.eventually ?_ gh
    rw [tendsto_pi_nhds]
    intro i
    have t := (continuous_orient (k * mark i)).tendsto (orient (mark i) (g i))
    rw [orient_mul, orient_self] at t
    exact t.comp (thins _ _ (hj i))
  filter_upwards [ok] with τ h w hw
  choose j hj hj' using hw
  rw [funext hj']
  exact h j hj

theorem ev_repaint (hne : ∀ i, 0 < (orient (mark i) (g i)).q)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ fee in 𝓝 0, ∀ᶠ τ in 𝓝 0, ∀ k w, Repainted mark (f τ) fee k w →
      dist (orient k ∘ w) g < δ := by
  have near : ∀ᶠ x in 𝓝 ((0, 0) : ℝ × ℝ), ∀ i j, Occupied i j →
      ∀ v, Retouch x.1 (f x.2 i j) v → dist (orient (mark i) v) (g i) < δ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun hj => ?_
    have t := (continuous_orient (mark i)).tendsto (orient (mark i) (g i))
    rw [orient_self] at t
    have p : ∀ᶠ v in 𝓝 (orient (mark i) (g i)), dist (orient (mark i) v) (g i) < δ :=
      t (Metric.ball_mem_nhds _ hd)
    exact (continuous_fst.continuousAt.prodMk_nhds ((thins i j hj).comp
      (continuous_snd.tendsto ((0, 0) : ℝ × ℝ)))).eventually (safe_retouch (hne i).ne' p)
  rw [nhds_prod_eq] at near
  filter_upwards [near.curry] with fee h
  filter_upwards [h] with τ h k w hw
  rw [dist_pi_lt_iff hd]
  intro i
  obtain ⟨j, v, hj, hv, e⟩ := hw i
  rw [Function.comp_apply, e, orient_mul, orient_self]
  exact h i j hj v hv

end

/-- Fixed positive split on principal pairs; infinitesimal (in
`τ`) split on extras. -/
def splitLeg (u : Leg ℝ) (t : ℝ) := sided u (upper t u.q)

def splitRate (t τ : ℝ) : Quire N → ℝ := Sum.elim (fun _ => t) (fun _ => τ)

variable {t τ : ℝ} {i : Quire N} {j : Bool} {u : Leg ℝ}

theorem splitLeg_ok (hτ : 0 < τ) (ht : τ ≤ t) (hq : 0 < u.q)
    (hs : u.spin = 1 ∨ u.spin = -1) (hi : 0 < u.I) : LegPair t (splitLeg u τ) := by
  apply legPair_sided hq hs hi
  have k := stepUp_upper hτ hq
  refine ⟨k.1, k.2.trans_le ?_⟩
  gcongr

theorem splitRate_ok (i : Quire N) (hτ : 0 < τ) (ht : τ ≤ t) :
    0 < splitRate t τ i ∧ splitRate t τ i ≤ t := by
  cases i
  · exact ⟨hτ.trans_le ht, le_rfl⟩
  · exact ⟨hτ, ht⟩

theorem split_thins (u : Leg ℝ) (t : ℝ) (h : Occupied i j) :
    Tendsto (fun τ => splitLeg u (splitRate t τ i) j) (𝓝 0) (𝓝 u) := by
  cases j
  · exact tendsto_const_nhds
  rcases i with i|i
  · cases h i rfl
  change Tendsto (fun τ => ((upper τ u.q, u.y, u.spin), u.I)) _ _
  have t : Tendsto (fun τ => upper τ u.q) (𝓝 0) (𝓝 u.q) := by
    have c : Continuous (fun τ => upper τ u.q) := by unfold upper; fun_prop
    simpa [upper] using c.tendsto 0
  exact (t.prodMk_nhds tendsto_const_nhds).prodMk_nhds tendsto_const_nhds

public theorem tiles [Stencil] {m : Model} (kit : PatternKit m) (hg : Template m g)
    (hne : ∀ i, 0 < (orient (mark i) (g i)).q)
    (ht : 0 < t) {δ : ℝ} (hd : 0 < δ) (B : ℝ) :
    ∃ ε f, TileRule mark m (tube m g δ) t ε B f := by
  obtain ⟨r, hr, rp⟩ := Metric.mem_nhds_iff.mp (kit.persist hg)
  let base i := orient (mark i) (g i)
  let f τ i := splitLeg (base i) (splitRate t τ i)
  have thins : ∀ i j, Occupied i j → Tendsto (fun τ => f τ i j)
      (𝓝 0) (𝓝 (orient (mark i) (g i))) := fun i _ => split_thins (base i) t
  have arr := kit.arranged hg
  have pairs (τ) (hp : 0 < τ) (hlt : τ ≤ t) (i) : LegPair t (f τ i) :=
    let ⟨h, k⟩ := splitRate_ok i hp hlt
    splitLeg_ok h k (hne i) (orient_spin _ (arr.balanced.spin i)) (arr.action i)

  have give : ∀ᶠ fee in 𝓝 0, ∀ i, Headroom t fee (f t (.inl i)) :=
    eventually_all.mpr fun _ => (pairs t ht le_rfl _).gives
  have keep := ev_repaint thins hne (lt_min hr hd)
  have bm : Tendsto (fun ε => B * ε) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using (continuous_const.mul continuous_id').tendsto
      (0 : ℝ) (f := fun ε => B * ε)
  obtain ⟨ε, hε, hlt, give, keep⟩ :=
    (frequently_gt_nhds (0 : ℝ)).and_eventually
      ((eventually_lt_nhds hd).and (bm.eventually (give.and keep))) |>.exists

  have balance := ev_paint thins hε arr.balanced
  obtain ⟨τ, hτ, ht, bal, stay⟩ :=
    (frequently_gt_nhds (0 : ℝ)).and_eventually
      ((eventually_lt_nhds ht).and (balance.and keep)) |>.exists

  refine ⟨ε, f τ, hε, pairs τ hτ ht.le, give, fun h => bal _ _ h, ?_, ?_⟩
  · intro k w h b
    exact of_template_orient kit k (rp ((lt_min_iff.mp (stay _ _ h)).1)
      (orient_balanced k b))
  · intro k w h a n b
    apply of_template_orient kit k
    refine interior_subset a.dir _ (orient_balanced k b)
      (lt_min_iff.mp (stay _ _ h)).2 rfl ?_ ?_
    · rw [Function.comp_apply, ← abs_ne_zero, orient_abs]
      exact abs_ne_zero.mpr n
    · rw [Function.comp_apply, orient_abs]
      exact a.q.trans ((half_lt_self hε).trans hlt)

end

/-!
## The palette

Assign initial macros on port-pair panels. This entails compatible
tile art for all the vertex gadgets, a supply of Latin squares,
and control of genericity on the panels. ADS ("Simultaneous choice
of the waves", "Sampling on a level cube"). This stage fixes a
finite (standard) palette of grid patches. These are independent of
the later replication counts and precise locations of the experiments.

The main theorem is `palette`. See:

* `TileRule` above for the corrections supported by the tiles;
* `Drum` for the digit sets and sampling chirps;
* `Plumb`, `PatchRule` below for the macros supplied.
-/

noncomputable section
open Code Det ZoomCalc

variable [Zoom] [Request] [Design] [Forecast] {s : Stage}

@[expose] public section

/-! ### Specification -/

/-- Legs on all slots (before applying signs). -/
abbrev Pack (s : Stage) (F : Type) := Panel s → Leg F

variable {F : Type} [Field F] (c : Cab s)

/-- Signed occurrence legs on a port, primary (`false`) or buddy (`true`). -/
def face (j : Bool) (x : Pack s F) : Shape F (c.n j) :=
  fun i => orient (markSign i) (x (c.seat j i))

/-- Spin and pairing constraints. -/
structure Mated (x : Pack s F) : Prop where
  spin (z) : (x z).spin = 1 ∨ (x z).spin = -1
  pitch (k i j) : (x (k, i)).y = (x (k, j)).y
  partners (k i j) : (x (k, i)).spin = (x (k, j)).spin
  action (k i j) : (x (k, i)).I = (x (k, j)).I

/-- For matching across lines, a principal occurrence needs
matching Latin cell; an extra matches unconditionally. -/
def Rhymes {N : ℕ} (l l' : Line) : Quire N → Prop
  | .inl i => l.cell i = l'.cell i
  | .inr _ => True

omit [Zoom] [Request] [Design] [Forecast] in
theorem rhymes_self {N : ℕ} (l : Line) (i : Quire N) : Rhymes l l i := by
  cases i
  · exact Eq.refl _
  · trivial

/-- Independence for bounded integer coefficients on slots
excluding both pivots. -/
def FreeCharges (M : ℕ) (x : Pack s ℝ) : Prop :=
  Avoid M (fun a => (∀ j, a (c.seat j (.inl 0)) = 0) → a = 0) (fun z => (x z).q)

variable [Stencil]

/-- Requirements at standard part. -/
structure Plumb (M : ℕ) (D : Set (ℝ × ℝ)) (t ε : ℝ) (x : Pack s ℝ) : Prop where
  pairs (k) : LegPair t (fun i => x (k, i))
  balanced (j) : (face c j x).Balanced
  primary : Template s.model (face c false x)
  pitch (j) : Function.Injective fun i => (face c j x i).y
  narrow (z) : Narrow D (ε/2) (x z)
  free : FreeCharges c M x

/-- Panel rules for a grid patch with buddy arm spin `σ`. -/
structure PatchRule (M : ℕ) (D : Set (ℝ × ℝ)) (t ε : ℝ) (σ : ℤˣ)
    {G : Tablet} (a : G → Line → Pack s K) : Prop where
  lifts : Lifts a
  shadow (d l) : ∃ x, Shadows (a d l) x ∧ Plumb c M D t ε x
  mated (d l) : Mated (a d l)
  balanced (d l j) : (face c j (a d l)).Balanced
  tint (d l i) : (a d l (c.seat true i)).spin = ((σ : ℤ) : K)
  stack (d l l' z) : (a d l z).1 = (a d l' z).1
  cell (d l l' i) : Rhymes l l' i →
    (a d l (c.seat false i)).I = (a d l' (c.seat false i)).I

structure Palette (dr : Drum s) (M : ℕ) (t B : ℝ) where
  D : Set (ℝ × ℝ)
  ε : ℝ
  tile : Keys s → Bool → Leg ℝ
  tiles : TileRule markSign s.model D t ε B tile
  n : ℕ
  grid : Cab s → ℤˣ → Fin n → dr.Digit → Line → Pack s K
  rule (c σ j) : PatchRule c M D t ε σ (grid c σ j)
  covers (c σ θ) : ∃ j, Coverage s (fun d l => face c false (grid c σ j d l)) θ

theorem Palette.badge {dr : Drum s} {M : ℕ} {t B : ℝ} (p : Palette dr M t B) :
    Nonempty (Fin p.n) := ⟨(p.covers none 1 0).choose⟩

end

/-! ### Filling a pack

Compile a duet on the primary and buddy ports to all slots,
including private mates.
-/

variable {F : Type} (c : Cab s)

abbrev Sheet (F : Type) (j : Bool) := Shape F (c.n j)

variable {c}
section
variable (a : Sheet c F false) (b : Sheet c F true)

def sheet : (j : Bool) → Sheet c F j
  | false => a
  | true => b

variable [Field F]

/-- The occupied arm for an ordinary (non-mark) leg, before
port sign. -/
def head (k : Fin (mass s)) : Leg F :=
  (fun w : (j : Bool) × Quire (c.extra j) =>
    orient (markSign w.2.old) (sheet a b w.1 w.2.old)) (c.bank.symm k)

theorem head_bank (j i) :
    head a b (c.bank ⟨j, i⟩) =
      orient (markSign i.old) (sheet a b j i.old) := by
  rw [head, Equiv.symm_apply_apply]

variable (p : Fin (mass s) → F)

/-- The remaining input is a list of private charges. -/
def pack : Pack s F
  | (none, j) => sheet a b j Quire.last
  | (some k, j) => sided (head a b k) (p k) j

theorem face_pack (j) : face c j (pack a b p) = sheet a b j := by
  funext i
  unfold face
  cases i using tailCases
  · rw [Cab.seat_old, pack, head_bank]
    exact orient_self _ _
  · rw [Cab.seat_last, pack, markSign_last, orient_one]

theorem pack_seat (j i) :
    pack a b p (c.seat j i) = orient (markSign i) (sheet a b j i) := by
  rw [← face_pack a b p]
  exact (orient_self _ _).symm

theorem pack_mated (ha : a.Balanced) (hb : b.Balanced)
    (hy : (a Quire.last).y = (b Quire.last).y)
    (hs : (a Quire.last).spin = (b Quire.last).spin)
    (hi : (a Quire.last).I = (b Quire.last).I) :
    Mated (pack a b p) := by
  have h (j) : (sheet a b j).Balanced := by cases j; exact ha; exact hb
  have both (f : Bool → F) (e : f false = f true) (i j : Bool) : f i = f j :=
    ((by cases i; exact e; rfl) : f i = f true).trans (by cases j; exact e.symm; rfl)
  constructor
  · rintro ⟨_|k, i⟩
    · exact (h i).spin _
    · induction k using c.bankCases with
      | atBank j l =>
        rw [pack, head_bank]
        exact orient_spin _ ((h j).spin _)
  · rintro (_|_)
    · exact both _ hy
    · exact fun _ _ => rfl
  · rintro (_|_)
    · exact both _ hs
    · exact fun _ _ => rfl
  · rintro (_|_)
    · exact both _ hi
    · exact fun _ _ => rfl

end

open Filter
open scoped Topology

theorem continuous_pack (c : Cab s) :
    Continuous fun z : (Sheet c ℝ false × Sheet c ℝ true) × (Fin (mass s) → ℝ) =>
      pack z.1.1 z.1.2 z.2 := by
  let T := (Sheet c ℝ false × Sheet c ℝ true) × (Fin (mass s) → ℝ)
  have sm (j i) : Continuous fun z : T => sheet z.1.1 z.1.2 j i := by
    cases j
    · exact (continuous_apply i).comp continuous_fst.fst
    · exact (continuous_apply i).comp continuous_fst.snd
  apply continuous_pi
  rintro ⟨_|k, j⟩
  · exact sm j _
  have h : Continuous fun z : T => head z.1.1 z.1.2 k :=
    (continuous_orient _).comp (sm _ _)
  cases j
  · exact h
  · exact (((continuous_apply k).comp continuous_snd).prodMk h.fst.snd).prodMk h.snd

/-! ### Open requirements -/

variable {M : ℕ} {D : Set (ℝ × ℝ)} {t ε : ℝ}

/-- Strict conditions only, without the independence conditions yet. -/
structure Inks (D : Set (ℝ × ℝ)) (t ε : ℝ) (x : Pack s ℝ) : Prop where
  narrow (z) : Narrow D (ε/2) (x z)
  pos (z) : 0 < (x z).q
  ratio (k) : StepUp t (x (k, false)).q (x (k, true)).q

theorem Inks.eventually {x : Pack s ℝ} (h : Inks D t ε x) (hD : IsOpen D) :
    ∀ᶠ y in 𝓝 x, Inks D t ε y := by
  have q (z) := (continuous_apply z).fst.fst.tendsto x
  have n : ∀ᶠ y in 𝓝 x, ∀ z, Narrow D (ε/2) (y z) :=
    eventually_all.mpr fun z =>
      ((continuous_apply z).tendsto x).eventually ((h.narrow z).eventually hD)
  have p : ∀ᶠ y in 𝓝 x, ∀ z, 0 < (y z).q :=
    eventually_all.mpr fun z => q z (lt_mem_nhds (h.pos z))
  have r : ∀ᶠ y in 𝓝 x, ∀ k, StepUp t (y (k, false)).q (y (k, true)).q :=
    eventually_all.mpr fun k =>
      ((q _).prodMk_nhds (q _)).eventually (h.ratio k).eventually
  filter_upwards [n, p, r] using fun _ a b c => ⟨a, b, c⟩

theorem FreeCharges.eventually {x : Pack s ℝ} (h : FreeCharges c M x) :
    ∀ᶠ y in 𝓝 x, FreeCharges c M y := by
  have t : Continuous fun w : Pack s ℝ => fun z => (w z).q :=
    continuous_pi fun z => (continuous_apply z).fst.fst
  exact (t.tendsto x).eventually (Avoid.eventually h)

omit [Zoom] [Request] [Design] [Forecast] in
theorem add_mate {u : Leg ℝ} (ht : 0 < t) (hq : 0 < u.q) (h : Narrow D ε u)
    (hD : IsOpen D) :
    ∃ q, StepUp t u.q q ∧ Narrow D ε (sided u q true) := by
  have c : Continuous (fun q => sided u q true) :=
    (continuous_id'.prodMk continuous_const).prodMk continuous_const
  have n := (c.tendsto u.q).eventually (h.eventually hD)
  obtain ⟨q, lt, r, n⟩ := ((frequently_gt_nhds u.q).and_eventually
    ((eventually_lt_nhds (lt_add_of_pos_right u.q (mul_pos (half_pos ht) hq))).and n)).exists
  exact ⟨q, ⟨sub_pos.mpr lt, sub_lt_iff_lt_add'.mpr r⟩, n⟩

omit [Zoom] [Request] [Design] [Forecast] in
public theorem Narrow.signed {u : Leg ℝ} (h : Narrow D ε u) (k : ℤˣ) :
    Narrow D ε (orient k u) where
  q := by rw [orient_abs]; exact h.q
  b := by rw [abs_mul, orient_abs]; exact (abs_mul u.q u.y ▸ h.b)
  dir := h.dir
  action := h.action

theorem ink_pack {a : Sheet c ℝ false} {b : Sheet c ℝ true}
    (ha : DuetFace D (ε/2) a) (hb : DuetFace D (ε/2) b)
    (hr : StepUp t (a Quire.last).q (b Quire.last).q)
    (ht : 0 < t) (hD : IsOpen D) :
    ∃ p, Inks D t ε (pack a b p) := by
  have h (j) : DuetFace D (ε/2) (sheet a b j) := by cases j; exact ha; exact hb
  have hp (k) : 0 < (head a b k).q := signed_pos (h _).ahead _
  have hn (k) : Narrow D (ε/2) (head a b k) := ((h _).narrow _).signed _
  choose p r n using fun k => add_mate ht (hp k) (hn k) hD
  refine ⟨p, ?_, ?_, ?_⟩
  · rintro ⟨_|k, j⟩
    · exact (h j).narrow _
    cases j
    · exact hn k
    · exact n k
  · rintro ⟨_|k, j⟩
    · exact aheadHook (h j).ahead
    cases j
    · exact hp k
    · exact (hp k).trans (sub_pos.mp (r k).1)
  · rintro (_|k)
    · exact hr
    · exact r k

/-! ### Genericity -/

abbrev Charges (s : Stage) := Panel s → ℝ

def charges (x : Pack s ℝ) : Charges s := fun z => (x z).q

/-- Read back charges for a sheet. -/
def read (c : Cab s) (j : Bool) (q : Charges s) : Quire (c.n j) → ℝ :=
  fun i => (markSign i : ℤ) * q (c.seat j i)

def mate (q : Charges s) : Fin (mass s) → ℝ :=
  fun k => q (some k, true)

variable {a : Sheet c ℝ false} {b : Sheet c ℝ true} {p : Fin (mass s) → ℝ}

theorem tendsto_read (j : Bool) :
    Tendsto (read c j) (𝓝 (charges (pack a b p))) (𝓝 (fun i => (sheet a b j i).q)) := by
  rw [← face_pack a b p]
  have ct : Continuous (read c j) :=
    continuous_pi fun _ => continuous_const.mul (continuous_apply _)
  exact ct.tendsto _

theorem tendsto_mate :
    Tendsto mate (𝓝 (charges (pack a b p))) (𝓝 p) := by
  have ct : Continuous (mate (s := s)) := continuous_pi fun _ => continuous_apply _
  exact ct.tendsto (charges (pack a b p))

theorem free_pack {q : Charges s} (h : Avoid M (· = 0) q)
    (ha : ∀ i, i ≠ .inl 0 → (a i).q = read c false q i)
    (hb : ∀ i, i ≠ .inl 0 → (b i).q = read c true q i) :
    FreeCharges c M (pack a b (mate q)) := by
  intro v hv e hp
  refine h v hv (Eq.trans ?_ e)
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : v z = 0
  · rw [hz, Int.cast_zero, zero_mul, zero_mul]
  refine congrArg _ ?_
  have seat (j i) (hne : v (c.seat j i) ≠ 0) :
      q (c.seat j i) = (pack a b (mate q) (c.seat j i)).q := by
    apply mul_left_cancel₀ (Int.cast_ne_zero.mpr (markSign i).ne_zero)
    change read c j q i = (face c j (pack a b (mate q)) i).q
    rw [face_pack]
    have ne : i ≠ .inl 0 := by rintro rfl; exact hne (hp j)
    cases j
    · exact (ha i ne).symm
    · exact (hb i ne).symm
  rcases z with ⟨_|k, j⟩
  · simpa only [Cab.seat_last] using seat j Quire.last
      (by rw [Cab.seat_last]; exact hz)
  cases j
  · induction k using c.bankCases with
    | atBank j i =>
      simpa only [Cab.seat_old] using seat j i.old (by rw [Cab.seat_old]; exact hz)
  · rfl

/-- After choosing the private mates nearby, we can perturb
charges on all non-pivot slots independently in a small ball.
This is how we get the bounded-integer independence. -/
theorem generic_duet [Stencil] {θ : ℝ} {spin : Quire (c.n true) → ℝ}
    (kit : PatternKit s.model) (ht : 0 < t) (hD : IsOpen D) (M : ℕ)
    (h : Duet s.model t D (ε/2) θ spin a b) :
    ∃ (a : Sheet c ℝ false) (b : Sheet c ℝ true) (p : Fin (mass s) → ℝ),
      Duet s.model t D (ε/2) θ spin a b ∧
      Inks D t ε (pack a b p) ∧ FreeCharges c M (pack a b p) := by
  obtain ⟨p, i⟩ := ink_pack h.primary h.buddy h.ratio ht hD
  obtain ⟨u, hu, v, hv, e⟩ := mem_nhds_prod_iff.mp
    (((continuous_pack c).tendsto ((a, b), p)).eventually (i.eventually hD))
  have fresh : ∃ᶠ q in 𝓝 (charges (pack a b p)), Avoid M (· = 0) q :=
    mem_closure_iff_frequently.mp (dense_avoid M _)
  have mv := h.move kit hD hu
  obtain ⟨q, free, pri, a, b, near, ma, mb, h⟩ := (fresh.and_eventually
    (Eventually.and (show ∀ᶠ q in 𝓝 (charges (pack a b p)), mate q ∈ v from tendsto_mate hv)
      (((tendsto_read false).prodMk_nhds (tendsto_read true)).eventually mv))).exists
  exact ⟨a, b, mate q, h, @e ((a, b), mate q) ⟨near, pri⟩, free_pack free ma.charge mb.charge⟩

/-! ### Macroscopic grids -/

section
omit [Request] [Design] [Forecast]

public theorem shadows_pm {x : K} {a : ℝ} (h : Shadows x a)
    (hx : x = 1 ∨ x = -1) : a = 1 ∨ a = -1 := by
  rcases hx with rfl|rfl
  · exact .inl (h.uniq .one)
  · exact .inr (h.uniq Shadows.one.neg)

public theorem shadows_eq {x y : K} {a b : ℝ} (ha : Shadows x a) (hb : Shadows y b) (e : x = y) :
    a = b := ha.uniq (e.symm ▸ hb)

theorem shadows_balanced {N : ℕ} {w : Shape K N} {v : Shape ℝ N} (hw : w.Balanced)
    (h : Shadows w v) : v.Balanced where
  spin i := shadows_pm (h.apply i).fst.snd.snd (hw.spin i)
  charge := by
    have q : Shadows (∑ i, (w i).q) (∑ i, (v i).q) :=
      .sum fun i _ => (h.apply i).fst.fst
    rw [hw.charge] at q
    exact q.uniq .zero
  pitch := by
    have q : Shadows (∑ i, (w i).q * (w i).y) (∑ i, (v i).q * (v i).y) :=
      .sum fun i _ => (h.apply i).fst.fst.mul (h.apply i).fst.snd.fst
    rw [hw.pitch] at q
    exact q.uniq .zero

public theorem lifts_orient {A R : Type} [Reps A R] {S : Set A} {f : A → Leg K}
    (k : ℤˣ) (h : LiftsOn f S) :
    LiftsOn (fun a => orient k (f a)) S :=
  (((LiftsOn.const _).mul h.fst.fst).pair
    (h.fst.snd.fst.pair ((LiftsOn.const _).mul h.fst.snd.snd))).pair h.snd

end

theorem Mated.pairs {x : Pack s K} {u : Pack s ℝ}
    (h : Mated x) (hu : Shadows x u) (hi : Inks D t ε u) (k) :
    LegPair t (fun i => u (k, i)) where
  positive _ := hi.pos _
  spin _ := shadows_pm (hu.apply _).fst.snd.snd (h.spin _)
  action _ := (hi.narrow _).action
  ratio := hi.ratio k
  same_y i j := shadows_eq (hu.apply _).fst.snd.fst (hu.apply _).fst.snd.fst (h.pitch k i j)
  same_spin i j := shadows_eq (hu.apply _).fst.snd.snd (hu.apply _).fst.snd.snd (h.partners k i j)
  same_action i j := shadows_eq (hu.apply _).snd (hu.apply _).snd (h.action k i j)

variable {aK : Sheet c K false} {bK : Sheet c K true} {pK : Fin (mass s) → K}

theorem pack_shadows (ha : Shadows aK a) (hb : Shadows bK b) (hp : Shadows pK p) :
    Shadows (pack aK bK pK) (pack a b p) := by
  have hs (j) : Shadows (sheet aK bK j) (sheet a b j) :=
    by cases j; exact ha; exact hb
  apply Shadows.pi
  rintro ⟨_|k, i⟩
  · exact (hs i).apply _
  have h : Shadows (head aK bK k) (head a b k) := orient_shadows _ ((hs _).apply _)
  cases i
  · exact h
  exact ((hp.apply k).pair h.fst.snd).pair h.snd

theorem pack_lifts {G : Tablet} {f : G → Sheet c K false} (hf : Lifts f) :
    Lifts (fun d => pack (f d) bK pK) := by
  have hs (j) : Lifts (fun d => sheet (f d) bK j) := by
    cases j
    · exact hf
    · exact .const _
  apply LiftsOn.pi
  rintro ⟨_|k, i⟩
  · exact (hs i).apply _
  have h : Lifts (fun d => head (f d) bK k) := lifts_orient _ ((hs _).apply _)
  cases i
  · exact h
  · exact ((LiftsOn.const _).pair h.fst.snd).pair h.snd

theorem pack_stack {a' : Sheet c K false} (hs : ∀ i, (aK i).1 = (a' i).1)
    (z : Panel s) : (pack aK bK pK z).1 = (pack a' bK pK z).1 := by
  have sh (j i) : (sheet aK bK j i).1 = (sheet a' bK j i).1 :=
    by cases j; exact hs i; exact rfl
  rcases z with ⟨_|k, j⟩
  · exact sh j _
  have hd : (head aK bK k).1 = (head a' bK k).1 := by
    simp only [head, orient, Leg.q, Leg.spin, Leg.y, sh]
  simp only [pack, sided, Leg.q, Leg.spin, Leg.y, hd]

/-- Desired spin on a signed buddy leg. -/
def ink {N : ℕ} (σ : ℤˣ) (i : Quire N) : ℝ :=
  ((markSign i * σ : ℤˣ) : ℤ)

omit [Zoom] [Request] [Design] [Forecast] in
theorem ink_pm {N} (σ : ℤˣ) (i : Quire N) : ink σ i = 1 ∨ ink σ i = -1 := by
  unfold ink
  rcases Int.units_eq_one_or (markSign i * σ) with h|h <;> simp [h]

variable [Stencil] {θ : ℝ} {σ : ℤˣ}

/-- Promote the primary to a drum display covering a neighborhood.
Keep the buddy and the private charges frozen. Since only
principal legs move, this preserves primary-buddy hook matching
exactly. Unbalance is not allowed, even at this stage. -/
theorem patch (dr : Drum s) (kit : PatternKit s.model) (hD : IsOpen D)
    (h : Duet s.model t D (ε/2) θ (ink σ) a b)
    (hi : Inks D t ε (pack a b p)) (hf : FreeCharges c M (pack a b p)) :
    ∃ x : dr.Digit → Line → Pack s K, PatchRule c M D t ε σ x ∧
      ∀ᶠ θ' in 𝓝 θ, ∀ u, Model.SameAngle u θ' →
        Coverage s (fun d l => face c false (x d l)) u := by
  obtain ⟨e, ha, rfl⟩ := h.aim
  have ct : Tendsto (fun a => pack a b p) (𝓝 a) (𝓝 (pack a b p)) :=
    ((continuous_pack c).tendsto ((a, b), p)).comp
      ((tendsto_id.prodMk_nhds tendsto_const_nhds).prodMk_nhds tendsto_const_nhds)
  obtain ⟨r, cov⟩ := dr.show_rot ha
    ((kit.persist ⟨_, ha⟩).and (ct.eventually ((hi.eventually hD).and hf.eventually)))
  let z (k) := K.real (p k)
  let x (d l) := pack (r.rot d l) (promoted b) z
  have bal := promoted_balanced h.balanced
  have occ (d l j) : face c j (x d l) = sheet (r.rot d l) (promoted b) j := face_pack ..
  have last (d l) : r.rot d l Quire.last = promote (a Quire.last) := r.extra ..
  have mate (d l) : Mated (x d l) := by
    apply pack_mated _ _ _ (r.balanced ..) bal <;> rw [last]
    · exact congrArg K.real (Prod.mk.inj h.dir).1
    · exact congrArg K.real (h.hook.trans (h.tint _).symm)
    · exact congrArg K.real (Prod.mk.inj h.dir).2
  refine ⟨x, ?_, ?_⟩
  · constructor
    · exact .pi fun l => pack_lifts (r.lifts.apply l)
    · intro d l
      obtain ⟨v, ⟨templ, i, f⟩, sv⟩ := r.shadow d l
      have sv' : Shadows (x d l) (pack v b p) :=
        pack_shadows sv (promoted_shadows _) (.pi fun _ => .real _)
      have bv := shadows_balanced (r.balanced d l) sv
      have tv := templ bv
      refine ⟨_, sv', (mate d l).pairs sv' i, ?_, ?_, ?_, i.narrow, f⟩
      · intro j
        rw [face_pack]
        cases j; exact bv; exact h.balanced
      · rw [face_pack]
        exact tv
      · intro j
        rw [face_pack]
        cases j
        · exact (kit.arranged tv).pitch
        · exact h.buddy.pitch
    · exact mate
    · intro d l j
      rw [occ]
      cases j; exact r.balanced ..; exact bal
    · intro d l i
      unfold x
      rw [pack_seat]
      change (markSign i : ℤ) * K.real (b i).spin = _
      rw [h.tint, ink, map_intCast, ← Int.cast_mul, ← Units.val_mul, ← mul_assoc,
        Int.units_mul_self, one_mul]
    · exact fun d l l' z => pack_stack (r.stack d l l') z
    · intro d l l' i hi
      change (face c false (x d l) i).I = (face c false (x d l') i).I
      rw [occ, occ]
      change (r.rot d l i).I = (r.rot d l' i).I
      rcases i with i|i
      · rw [r.cell d l l' i hi]
      · rw [r.extra, r.extra]
  · simp only [occ]; exact cov

/-! ### Assembly and finite covering -/

/-- Palette existence. Choose the room for attachment first,
uniformly in angle. Next set tolerances and tiles; finally
construct the campaigns with the required narrowness, and
cover the circuit. -/
public theorem palette (kit : PatternKit s.model) (dr : Drum s)
    (M : ℕ) (ht : 0 < t) (B : ℝ) :
    Nonempty (Palette dr M t B) := by
  obtain ⟨g, _, target, _, ahead, _⟩ :=
    kit.build (Ha s) 0 1 0 _ (.inl rfl) isOpen_univ dense_univ
  have templ : Template s.model g := ⟨_, target⟩
  have near : ∀ᶠ δ in 𝓝 0, ∀ c : Cab s, ∀ σ θ,
      CanLead s.model g δ (c.extra false) (ink (N := c.n true) σ Quire.last) θ :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => room kit templ _ (ink_pm ..)
  obtain ⟨δ, hd, lead⟩ := ((frequently_gt_nhds 0).and_eventually near).exists
  obtain ⟨ε, f, rule⟩ := tiles (mark := markSign) kit templ (signed_pos ahead) ht hd B

  let D := tube s.model g δ
  have hD : IsOpen D := isOpen_interior
  let X (c : Cab s) (σ : ℤˣ) :=
    {x : dr.Digit → Line → Pack s K // PatchRule c M D t ε σ x}
  let good (c σ) (x : X c σ) := Coverage s (fun d l => face c false (x.1 d l))
  have visit (θ c σ) :
      ∃ x, ∀ᶠ θ' in 𝓝 θ, ∀ u, Model.SameAngle u θ' → good c σ x u := by
    obtain ⟨_, _, h⟩ := duet kit ht (half_pos rule.small) (ink_pm _) (lead c σ θ)
    obtain ⟨_, _, _, h', hi, hf⟩ := generic_duet (c := c) kit ht hD M h
    obtain ⟨x, hx, cov⟩ := patch dr kit hD h' hi hf
    exact ⟨⟨x, hx⟩, cov⟩

  let P (x : ∀ c σ, X c σ) (θ : ℝ) := ∀ c σ, good c σ (x c σ) θ
  have visits (θ) : ∃ x, ∀ᶠ θ' in 𝓝 θ, ∀ u, Model.SameAngle u θ' → P x u := by
    choose x hx using visit θ
    refine ⟨x, ?_⟩
    filter_upwards [eventually_all.mpr fun c => eventually_all.mpr (hx c)] with _ h u hu c σ
    exact h c σ u hu
  obtain ⟨n, x, cov⟩ := finite_cover P visits
  refine ⟨D, ε, f, rule, n, fun c σ i => (x i c σ).1, fun c σ i => (x i c σ).2, ?_⟩
  exact fun c σ θ => (cov θ).imp fun _ h => h c σ

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Macro
