module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.RenderAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Slab.Scores
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PairPacketAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.VertexAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickWickAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Slab.Rolling
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Slab.Coin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.RfAmplitude
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickGaussNet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Stencil
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTensor

/-!
# From open prices to realized fields

Proof of `RenderAPI`: Rf slab statistical field estimates and payment,
cf. Rf4–9.

High probability for sensors on whole scenes:

* `Script` and `Valid` scenes (statistical trajectories following the
  prescribed system, seed, and remainder). Bringing forward the
  deterministic estimates from `ScoreAPI`.
* Stability over tiny time increments **along** a scene. All arrays
  tested for realization (`View`) have this property, so we'll be able
  to use a time mesh. We only need column-wise stability.
* Using stability in Wick evaluations. At this stage we only need
  polynomial cardinality of the noise and very crude realization bounds;
  this is not where sharp estimates happen.
* High-probability realization bounds. The main result here is
  `sensors`: we can test any stable sensor at a price that reflects
  only its open price in clustered batches, the degree of evaluation,
  the test-row norm, and entropy costs (net size and cluster scale).
  In particular for soft prices see `Audibly.soft`.

Then: realizing the statistical fields (cf. Rf7–9).

`playback`. High-probability applications of the sensor theorem.

* Playback of the dyadic estimates: test values in physical space on a
  norming grid; achieve soft estimates, plus the sharp rapid wave bound.
* Sampling in the sense of `Sample`: query probes of Wick
  powers of wave in all finite degrees.
* Consequences on a script: amplitude bounds plus cheap side stresses.

Paying the statistical bill:

* Wick algebra. Expand `tab` under realization: subtracting the paired bill
  leaves precisely the realization of the side nodes.
* Setting up the packet: sharp estimates and evolutions for leading wave,
  single insertion, and good/error split of V¹.
* Now the sharp pairing estimate (`PairPacketAPI`) applies.
* Payment, measurement and whole report.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Slab

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped FilterAll MGrow

section

open Micro Ultra Set
open Freq (N)

variable {I : Type} {X : Indices}

/-! ## Scripts and scenes -/

def Valid {P K : Type} [Fintype K]
    (s : Sys I X) (seeds : P → Blocks I K) (N T : ℝ)
    (z : Scene I K) : Prop :=
  z.Honest s N T ∧ z.F 0 ∈ range seeds

variable [Freq]

/-- Enumerated noise, with polynomial size bound. -/
class Choir (K : Hy Type) where
  fin : ∀ [UIdx], Fintype K
  light : Light K

attribute [instance_reducible, local instance 180] Choir.fin

structure Script [Engine] (I : Type) [Fintype I] (X : Indices)
    (P K : Hy Type) where
  s : Hy (Sys I X)
  seeds : Family (P → Blocks I K)
  good : Good s
  seed : Seed seeds
  base : Ev (GenBase N s)
  params : ∀ [UIdx], Nonempty P

variable {P K : Hy Type}

theorem seedPull [MaskTheory] {J : Hy Type} {A : Family (P → Blocks I K)}
    (h : Seed A) (f : Family (J → P)) {B : Family (J → Blocks I K)}
    (he : Ev (∀ j, A (f j) = B j)) : Seed B where
  real := by
    filter_upwards [h.real, he] with _ h he j
    rw [← he]; exact h _
  supp := by
    filter_upwards [h.supp, he] with _ h he j
    rw [← he]; exact h _
  soft b := {
    tail := fun p hp off j k =>
      ((h.soft b).tail p hp off (f j) k).congr (he.mono fun e => by rw [e])
    cost := fun p m x hp need =>
      (((h.soft b).cost p m x hp need).restrict f).congr
        (he.mono fun e => by funext j; rw [e])
  }
  sharpA p hp x j :=
    ((h.sharpA p hp x j).restrict f).congr (he.mono fun e => by funext i; beta_reduce; rw [e])

local instance (priority := 450) viewLight [Light K] (v : View) : Light (v.lbl K) := by
  cases v <;> unfold View.lbl <;> exact inferInstance

attribute [local instance 180] Choir.light

section

variable [Engine] [Fintype I] [Choir K] (σ : Script I X P K) {T t : Hy ℝ}

abbrev Script.valid : Family (ℝ → Scene I K → Prop) := Valid σ.s σ.seeds N

theorem Script.prices [Later] [MaskTheory] [ScoreAPI] {J : Hy Type} [∀ [UIdx], Nonempty J]
    {Z : Family (J → Scene I K)} (h : Ev (∀ j, σ.valid T (Z j)))
    (ht : Ev (t ∈ Icc 0 T)) :
    Prices σ.s T t Z := by
  have : ∀ [UIdx], Nonempty P := σ.params
  have := Light.test (A := K)
  obtain ⟨f, hf⟩ : ∃ f : Family (J → P), Ev (∀ j, σ.seeds (f j) = (Z j).F 0) :=
    ev_exists'.mp (h.mono fun k => Classical.skolem.mp fun j => (k j).2)
  exact ScoreAPI.prices {
    good := σ.good
    time := h.mono fun k => (k (Classical.arbitrary _)).1.hist.time
    honest := h.mono fun k j => (k j).1
    seed := seedPull σ.seed f hf
    card := Light.card K
  } ht

/-- A single valid trajectory. -/
def Trail (T : Hy ℝ) (z : Family (Scene I K)) : Prop := Ev (σ.valid T z)

namespace Trail

variable {σ} {z : Family (Scene I K)} (h : Trail σ T z)

include h

theorem honest : Ev (z.Honest σ.s N T) :=
  filter_all _i => (¡h).1

theorem time : Ev (T ∈ Icc 0 1) :=
  filter_all _i => (¡h).1.hist.time

theorem endpoint : Ev (T ∈ Icc 0 T) :=
  h.time.mono fun k => right_mem_Icc.mpr k.1

theorem restrict (ht : Ev (t ∈ Icc 0 T)) : Trail σ t z :=
  filter_all _i => ⟨(¡h.honest).restrict ¡ht, (¡h).2⟩

theorem cap (ht : Ev (t ∈ Icc 0 T)) (v : View) :
    Ev (∀ k, Capped N (z.showAt σ.s N t v k)) :=
  filter_all _i => (¡h.honest).capped ¡σ.base (¡Freq.huge.one_lt).le ¡ht v

variable [Later] [MaskTheory] [ScoreAPI]

theorem prices (ht : Ev (t ∈ Icc 0 T)) :
    Prices σ.s T t (fun _ : Unit => z) :=
  σ.prices (filter_all _i => fun _ => ¡h) ht

theorem soft (ht : Ev (t ∈ Icc 0 T)) :
    SoftPrices σ.s t (fun _ : Unit => z) := by
  refine (h.prices ht).soft (Freq.huge.one_lt.mono le_of_lt) Freq.large ?_
  unfold Clustered
  filter_upwards [h.honest, Freq.huge.one_lt, radius_huge.one_lt]
    with _ hz hn hr
  obtain ⟨S, hm, hS⟩ := hz.hist.cover N
  exact (cluster_of_mem (one_pos.trans hn) hr.le hn.le hm).subset
    (by rintro _ ⟨_, rfl⟩; exact hS)

end Trail
end

/-! ## Column bounds in a single scene -/

theorem View.rate_small (v : View) (p : Tone) : v.rate N p.p ≲ₛ 1 := by
  have hs (i : Piece) : i.size N p.p / bern p.p ≲ₛ 1 ∧ i.dsize N p.p / bern p.p ≲ₛ 1 := by
    cases i <;> simp only [Piece.dsize, Piece.size, reduceCtorEq, ↓reduceIte] <;>
      mgrow [Freq.huge.one_lt, p.one] unfolding [bern]
  cases v with
  | state b => exact (hs b.piece).1
  | change b => exact (hs b.piece).2
  | side b g =>
    cases g <;> simp [rate, Loose.sideFee] <;>
      mgrow [Freq.huge.one_lt, p.one]

omit [Freq] in
theorem White.column [MaskTheory] {L : Hy Type} {w : Family (P → L → FSeq 3 I)}
    {b : Budget} {f : Hy ℝ} (h : White b w f)
    (j : Family P) (k : Family L) : OBall b 1 (w j k) f := by
  unfold White at h
  exact ((h.fix j).slice k).ball

namespace Trail

variable [Engine] [Fintype I] [Choir K] [Later] [MaskTheory] [ScoreAPI]
    {σ : Script I X P K} {T t : Hy ℝ} {z : Family (Scene I K)} (h : Trail σ T z)

include h

theorem soft_entry (ht : Ev (t ∈ Icc 0 T)) (v : View) (k : Family (v.lbl K)) (i : Hy (Port I)) :
    ‖z.showAt σ.s N t v k i‖ ≲ₛ 1 := by
  have a : OBall subpow 1 (z.showAt σ.s N t v k) 1 :=
    .of_dyads_soft ((h.cap ht v).mono fun g => g k) fun p hp =>
      (((h.soft ht).view v hp).white.column () k).trans (v.rate_small ⟨p, hp⟩)
  simpa only [Wt.one_apply, one_mul] using a.coord i

theorem mod (ht : Ev (t ∈ Icc 0 T)) (v : View) (k : Family (v.lbl K)) :
    ModArr (z.showAt σ.s N t v k) :=
  fun i => (h.soft_entry ht v k i).mono subpow_le_poly

theorem coeff : Ev (∀ t ∈ Icc 0 T, ∀ b k i, ‖z.F t b k i‖ ≤ N ^ 100) := by
  have := Light.test (A := K)
  refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
  refine Filter.eventually_all.mpr fun b => Testable.ev_all fun k => ev_forall.mpr fun i => ?_
  have s := h.soft_entry ht (.state b) k i
  change ‖z.F t b k i‖ ≲ₛ 1 at s
  mgrow [Freq.large, Freq.huge.pos, s]

end Trail

/-! ## Entrywise stability -/

section

variable {u u' v v' w w' : Hy (FSeq 3 I)}

def SoftMatch (u u' : Hy (FSeq 3 I)) := ModArr u ∧ u ≋ u'

theorem mod_add (hu : ModArr u) (hv : ModArr v) : ModArr (u + v) :=
  fun i => (Budget.Bound.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_add_le ..))).trans ((hu i).add (hv i))

namespace SoftMatch

theorem zero : SoftMatch (I := I) 0 0 :=
  ⟨fun _ => by simp only [Pi.zero_apply, norm_zero]; exact .zero, Fuzz.refl _⟩

theorem add (h : SoftMatch u u') (k : SoftMatch v v') :
    SoftMatch (u + v) (u' + v') :=
  ⟨mod_add h.1 k.1, h.2.add k.2⟩

theorem smul (c : ℂ) (h : SoftMatch u u') : SoftMatch (c • u) (c • u') := by
  constructor
  · intro i
    simp only [Pi.smul_apply, norm_smul]
    exact .mul_left (.const _) (h.1 i)
  · intro i
    simp only [Pi.smul_apply, dist_eq_norm, ← smul_sub, norm_smul]
    exact (h.2.norm_sub i).mul_left (.const _)

theorem pass (h : SoftMatch u u') {A : Hy (FOp 3 I I)} (ha : Pass A) :
    SoftMatch (A u) (A u') := by
  refine ⟨fun i => (ha.coord poly u i).trans (h.1 i), fun i => ?_⟩
  have k := ha.coord poly (u - u') i
  simp only [map_sub, Pi.sub_apply] at k
  simp only [dist_eq_norm]
  exact fun g => h.2.norm_sub i (g.trans k)

theorem f (h : SoftMatch u u') (fl : Flavor) :
    SoftMatch (low fl N u) (low fl N u') := by
  refine h.pass (.low (Freq.huge.one_lt.mono fun hn => ?_))
  cases fl <;> exact Real.one_le_rpow hn.le (by norm_num)

theorem sum [Choir K] {x y : Family (K → FSeq 3 I)}
    (h : ∀ k : Family K, SoftMatch (x k) (y k)) :
    SoftMatch (∑ k, x k) (∑ k, y k) := by
  refine ⟨Light.modSum fun k => (h k).1, Fuzz.sub_zero_iff.mp ?_⟩
  simp only [← Finset.sum_sub_distrib]
  exact Light.tinySum (fun k => Fuzz.sub_zero_iff.mpr (h k).2)

variable {s : Hy (Sys I X)} (hs : Raw s) {t t' : Hy ℝ} (ht : Tiny (t - t'))

include hs ht

theorem q (hu : SoftMatch u u') (hv : SoftMatch v v') :
    SoftMatch (s.q N t u v) (s.q N t' u' v') :=
  ⟨hs.q_mod _ hu.1 hv.1, hs.q_fuzz ht hu.1 hv.1 hu.2 hv.2⟩

theorem c (hu : SoftMatch u u') (hv : SoftMatch v v') (hw : SoftMatch w w') :
    SoftMatch (s.c N t u v w) (s.c N t' u' v' w') :=
  ⟨hs.c_mod _ hu.1 hv.1 hw.1, hs.c_fuzz ht hu.1 hv.1 hw.1 hu.2 hv.2 hw.2⟩

theorem ins (fl : Flavor) (hu : SoftMatch u u') (hv : SoftMatch v v') :
    SoftMatch (s.ins N fl t u v) (s.ins N fl t' u' v') := by
  have pg : Pass (I := I) (gate fl N) := by
    refine .sub .id (.low (Freq.huge.one_lt.mono fun hn => ?_))
    cases fl <;> exact Real.one_le_rpow hn.le (by norm_num)
  simp only [Sys.ins_apply, Sys.pot_apply]
  exact ((q hs ht (hu.f fl) (hv.pass pg)).smul 2).add
    ((c hs ht (hu.f fl) (hu.f fl) (hv.pass pg)).smul 3)

end SoftMatch
end

/-! Tiny increments from moderate derivatives -/

theorem trail_mvt {T t t' : Hy ℝ} {x y : Hy (ℝ → FSeq 3 I)}
    (h : Ev (PathDerivOn (Icc 0 T) x y))
    (k : ∀ s : Hy ℝ, Ev (s ∈ Icc 0 T) → ModArr (y s))
    (ht : Ev (t ∈ Icc 0 T)) (ht' : Ev (t' ∈ Icc 0 T))
    (dt : Tiny (t - t')) :
    x t ≋ x t' := by
  intro i
  obtain ⟨C, hc, -, hk⟩ := GRel.uniform (· ∈ Icc 0 T) (fun s => ‖y s i‖) (fun _ => 1)
    (fun s hs => k s hs i)
  simp only [abs_one, mul_one, abs_norm] at hk
  have e : Ev (dist (x t i) (x t' i) ≤ C * |t - t'|) :=
    filter_all _i => by
      rw [dist_eq_norm]
      exact (convex_Icc ..).norm_image_sub_le_of_norm_hasDerivWithin_le
        ((¡h) i) ¡hk ¡ht' ¡ht
  have d : Ev (0 ≤ dist (x t i) (x t' i)) := .of_forall dist_nonneg
  fgrow [hc, dt, e, d]

/-! ## Along a scene -/

namespace Trail

variable [Engine] [Fintype I] [Choir K]
    {σ : Script I X P K} {T t t' : Hy ℝ} {z : Family (Scene I K)}
    (h : Trail σ T z) (ht : Ev (t ∈ Icc 0 T)) (ht' : Ev (t' ∈ Icc 0 T))
    (dt : Tiny (t - t'))

include h ht ht' dt

theorem history : SoftMatch (z.r t) (z.r t') := by
  have cap := h.honest
  have k : OBall poly 1 (z.r t) 1 :=
    Shelled.to_l2 (.of_cap (filter_all _i => (¡cap).cap t ¡ht))
      ⟨_, filter_all _i => (¡cap).hist.ball t ¡ht, by
        fgrow [radius_soft.1.mono subpow_le_poly, Freq.tame.2]⟩
  have k' : Dust (z.r t - z.r t') :=
    Shelled.to_l2 (.of_cap (filter_all _i => ((¡cap).cap t ¡ht).sub ((¡cap).cap t' ¡ht')))
      ⟨_, filter_all _i => (¡cap).hist.lip t ¡ht t' ¡ht', .inr (by
        fgrow [radius_soft.1.mono subpow_le_poly, Freq.tame.2, dt])⟩
  exact ⟨(fun i => by simpa only [Wt.one_apply, one_mul] using k.coord i),
    Fuzz.sub_zero_iff.mp k'.to_fuzz⟩

variable [Later] [MaskTheory] [ScoreAPI] [RawAPI]

theorem state (b : Grade) (k : Family (b.lbl K)) :
    SoftMatch (z.F t b k) (z.F t' b k) := by
  refine ⟨h.mod ht (.state b) k, trail_mvt
    (x := fun r => z.F r b k) (y := fun r => σ.s.fieldRhs N r (z.r r) (z.F r) b k)
    (filter_all _i => (¡h.honest).fields.deriv b k) ?_ ht ht' dt⟩
  intro r hr
  simp only [Sys.fieldRhs_apply]
  exact mod_add (σ.good.raw.lin_mod r (h.mod hr (.state b) k)) (h.mod hr (.change b) k)

abbrev twoTimes (a b : Hy ℝ) : Hy (Bool → ℝ) :=
  fun x => cond x b a

abbrev scenes (σ : Script I X P K) (z : Family (Scene I K)) (t t' : Hy ℝ) :
    Family (Bool → Snapshot I K X) :=
  fun x => z.snap σ.s N (twoTimes t t' x)

-- Each source/side node has this stability thanks to the inputs.
-- Here Ω toggles between our two times and J indexes hyperobjects.

theorem nodes :
    @NodeStable I X UIdx Bool (@K) (@Choir.fin _ (@K) _)
      (@scenes _ _ _ (@P) (@K) _ _ σ (@z) (@t) (@t'))
      (fun v => SoftMatch (v inferInstance false) (v inferInstance true)) where
  zero := .zero
  add := SoftMatch.add
  smul a {_} g := by simpa only [Complex.coe_smul] using g.smul a
  noise_sum g := SoftMatch.sum (fun _ => g _)
  cut c {_} g := g.pass c.pass
  q := SoftMatch.q σ.good.raw dt
  c := SoftMatch.c σ.good.raw dt
  f := (h.history ht ht' dt).f _
  field b _ := h.state ht ht' dt b _

theorem view (v : View) (k : Family (v.lbl K)) :
    SoftMatch (z.showAt σ.s N t v k) (z.showAt σ.s N t' v k) := by
  obtain b | b | ⟨b, _|_⟩ := v
  · exact h.state ht ht' dt b k
  · simp only [Scene.showAt, Scene.speed, Sys.fieldD_apply]
    exact (SoftMatch.ins σ.good.raw dt _ (h.history ht ht' dt) (h.state ht ht' dt b k)).add
      ((h.nodes ht ht' dt).source b (@k))
  · exact (h.nodes ht ht' dt).side b (@k)
  · refine ⟨h.mod ht _ k, trail_mvt
      (y := fun s => σ.s.lin N s (z.showAt σ.s N s (.side b true) k)
        + z.showAt σ.s N s (.side b false) k)
      ?_ (fun s hs => mod_add (σ.good.raw.lin_mod _ (h.mod hs _ k)) (h.mod hs (.side b false) k))
      ht ht' dt⟩
    filter_upwards [Freq.huge.one_lt, h.honest, σ.base] with _ hn hz hb
    exact (hb.lin_fgen hn.le isPreconnected_Icc).respond_deriv
      (left_mem_Icc.mpr hz.hist.time.1)
      (hb.side_on continuousOn_id hz.hist.continuousOn hz.fields.cont b k)

theorem dust (v : View) (k : Family (v.lbl K)) :
    Dust (z.showAt σ.s N t v k - z.showAt σ.s N t' v k) :=
  (Fuzz.sub_zero_iff.mpr (h.view ht ht' dt v k).2).dust_l2 (.of_cap
    (filter_all _i => ((¡(h.cap ht v)) k).sub ((¡(h.cap ht' v)) k)))

theorem lp (v : View) {p : Hy ℝ} (hp : Dyad p) (k : Family (v.lbl K)) :
    Dust (lpBand p (z.showAt σ.s N t v k) - lpBand p (z.showAt σ.s N t' v k)) := by
  simpa only [map_sub, one_mul] using
    ((Pass.band hp.one_le).obd poly 1).ap_right (h.dust ht ht' dt v k)

end Trail

/-! ## Stability through realization -/

variable [Choir K]

/-- Very crude realization bound. -/
def Calm (g : Family (K → ℝ)) : Prop := ∀ k : Family K, g k ≲[poly] 1

theorem calm [WickTheory] [MaskTheory] {D : Hy ℝ} (hD : D ≲[poly] 1) :
    ∀ᶠ g in gauss K D, Calm g := by
  filter_upwards [gauss_ball (K := K) (b := poly)] with g hg k
  have h := hg.coord k
  simp only [Wt.one_apply, one_mul, Complex.norm_real, Real.norm_eq_abs] at h
  mgrow [h, hD, Light.card K]

theorem Calm.eval [WickTheory] {g : Family (K → ℝ)} (hg : Calm g)
    {L Y : Hy Type} [∀ [UIdx], Fintype L] [Light L]
    {v : Family (L → Arr Y)} {d : ℕ} (e : Family (L ≃ (Fin d → K)))
    (h : ∀ k : Family L, Dust (v k)) :
    Dust (wickEval e g v) := by
  have := Light.test (A := L)
  simp only [wickEval_apply]
  refine (RBall.hsum_const (r := 1) ?_).trans ?_
  · intro k _
    have hw := wickWeight_bound hg (e k)
    simpa only [Complex.coe_smul, one_mul] using
      (h k).smul (a := wickWeight g (e k)) (s := 1)
        (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hw.abs)
  · simpa only [Finset.card_univ, mul_one] using Light.card L

/-! ## High probability across clusters

We use `gaussNet` at two levels, for the cluster union and for a finite
net of tests. We start by making the domination step allow internal
constraints. Here the adaptivity parameter will be a scene and the
constraint its validity, possibly including cluster membership.
-/

open Filter

section

variable {α Y : Hy Type}

/-- Transfer a high probability bound (including a constraint), from
a fixed parameter α to nets. -/
theorem transfer (D : Hy ℝ) (p : Family (α → Y → Prop))
    (f : Family (α → (K → ℝ) → Y → ℝ)) :
    ∀ᶠ a in gaussNet K D α, ∀ ⦃b : Budget⦄ ⦃B : Hy ℝ⦄,
      (∀ᶠ (g : Family (K → ℝ)) in gauss K D, ∀ y : Family Y, Ev (p a.1 y) → f a.1 g y ≲[b] B) →
      ∀ y : Family Y, Ev (p a.1 y) → f a.1 a.2 y ≲[b] B := by
  classical
  filter_upwards [gaussNet.of_bound_adaptive D (fun x g y => if p x y then f x g y else 0)]
    with a h b B hp y hy
  refine (Budget.Bound.of_ev_eq (hy.mono fun k => (ite_eq_left k).symm)).trans (h ?_ y)
  filter_upwards [hp] with g k z
  by_cases hz : Ev (p a.1 z)
  · exact (Budget.Bound.of_ev_eq (hz.mono fun e => ite_eq_left e)).trans (k z hz)
  · exact (Budget.Bound.of_ev_eq ((ev_not.mpr hz).mono fun e => ite_eq_right e)).trans .zero

omit [Freq] in
theorem of_size {s : Family (Finset α)} {c D : Hy ℝ}
    (h : Ev (1 + (s.card : ℝ) ≤ 3 * Real.exp c)) (k : c ≲ max 1 D) : NetSize D s := by
  unfold NetSize
  refine Bound.trans (Bound.of_le (.of_forall (Real.log_nonneg (by simp)))
    (h.mono fun e => Real.log_le_log (by positivity) e)) ?_
  simp only [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (Real.exp_pos _).ne', Real.log_exp]
  exact .add ((Bound.const _).trans (Bound.of_le (.of_forall zero_le_one)
    (.of_forall (le_max_left ..)))) k

end

/-- Enlarged entropy for a union over clusters. -/
def extra (D d : Hy ℝ) : Hy ℝ :=
  max (max 1 D) (radius N * d ^ 2802)

theorem one_extra (D d : Hy ℝ) : Ev (1 ≤ extra D d) :=
  .of_forall ((le_max_left ..).trans (le_max_left ..))

section

variable [Engine] [Fintype I] [Later] {σ : Script I X P K}
    {T d B : Hy ℝ}

abbrev groups (I : Type) [Fintype I] (T d : Hy ℝ) :=
  show Hy (Finset (Set (ℝ → FSeq 3 I))) from clusters N (radius N) T d

omit [Engine] in
theorem groups_size (D T : Hy ℝ) (hd : Ev (1 ≤ d)) :
    NetSize (extra D d) (groups I T d) := by
  let c : ℝ := 18 * (8 * Fintype.card I + 1)^2
  refine of_size (c := c * radius N * (8*d)^2802) ?_ ?_
  · filter_upwards [radius_huge.one_lt, hd] with _ hr hd
    have hr0 := one_pos.trans hr
    have hd0 := one_pos.trans_le hd
    have hc : 0 ≤ c := by unfold c; positivity
    exact (add_le_add (Real.one_le_exp (by positivity))
      (clusters_card N _ T d hr.le hd)).trans
        (le_trans (two_mul _).symm.le (mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le))
  · have k : radius N * d^2802 ≲ max 1 (extra D d) := by
      refine Bound.of_le (filter_all _i => mul_nonneg (¡radius_pos).le
        (pow_nonneg (zero_le_one.trans ¡hd) _)) ?_
      exact .of_forall ((le_max_right ..).trans (le_max_right ..))
    simp only [mul_pow]
    exact (Bound.of_ev_eq (.of_forall (mul_mul_mul_comm ..))).trans
      (((Bound.const _).mul k).trans (.of_ev_eq (.of_forall (one_mul _))))

local instance {I K : Type} : Nonempty (Scene I K) :=
  ⟨⟨0, 0⟩⟩

/-- A clustered batch of valid scenes, indexed for convenience by scenes. -/
def Crew (σ : Script I X P K) (T d : Hy ℝ)
    (Z : Family (Scene I K → Scene I K)) : Prop :=
  Ev (∀ j, σ.valid T (Z j)) ∧ Clustered T d Z

/-- For estimates at one time it suffices to test on crews at
additional entropy. -/
theorem via_crews (D : Hy ℝ) {b : Budget} (hd : Ev (1 ≤ d))
    (f : Family ((K → ℝ) → Scene I K → ℝ))
    (h : ∀ Z : Family (Scene I K → Scene I K), Crew σ T d Z →
      ∀ᶠ (g : Family (K → ℝ)) in gauss K (extra D d),
        ∀ j : Family (Scene I K), f g (Z j) ≲[b] B) :
    ∀ᶠ (g : Family (K → ℝ)) in gauss K D,
      ∀ z : Family (Scene I K), Trail σ T z → f g z ≲[b] B := by
  classical
  refine Filter.Eventually.filter_mono (gauss_le (E := extra D d)
    (Bound.of_le (.of_forall (zero_le_one.trans (le_max_left ..)))
      (.of_forall ((le_max_left ..).trans (le_max_right ..))))) ?_
  let ok : Family (Set (ℝ → FSeq 3 I) → Scene I K → Prop) :=
    fun C z => σ.valid T z ∧ z.r ∈ C
  filter_upwards [gaussNet.all (groups_size D T hd)
    (transfer _ ok (fun _ => f))] with g hg z hz
  obtain ⟨C, hc⟩ := ev_exists.mp (hz.honest.mono fun k => k.hist.cover d)
  obtain ⟨hm, hr⟩ := ev_and.mp hc
  have hz' : Ev (ok C z) := filter_all _i => ⟨¡hz, ¡hr⟩
  let Z : Family (Scene I K → Scene I K) := fun j => if ok C j then j else z
  have crew : Crew σ T d Z := by
    have clean : Ev (∀ j, ok C (Z j)) := hz'.mono fun k j => by
      unfold Z; split <;> assumption
    refine ⟨clean.mono (fun k j => (k j).1), ?_⟩
    unfold Clustered
    filter_upwards [clean, hm, Freq.huge.pos, radius_huge.one_lt, hd] with _ k m hn hr hd
    exact (cluster_of_mem hn hr.le hd m).subset (by rintro _ ⟨j, rfl⟩; exact (k j).2)
  refine hg C hm ?_ z hz'
  filter_upwards [h Z crew] with _ k y hy
  exact (Budget.Bound.of_ev_eq (hy.mono fun e => congrArg (f _) (ite_eq_left e).symm)).trans (k y)

theorem Crew.prices [MaskTheory] [ScoreAPI] {Z : Family (Scene I K → Scene I K)}
    (c : Crew σ T d Z) : Prices σ.s T T Z := by
  have hz : Trail σ T (Z (Classical.arbitrary _)) := c.1.mono fun k => k _
  exact σ.prices c.1 hz.endpoint

end
/-! ## Time mesh -/

/-- Entropy scale for a time mesh of tiny spacing. -/
def tempo : Hy ℝ := Real.log N ^ (1.05 : ℝ)

theorem tempo_one : Ev (1 ≤ tempo) :=
  Freq.huge.log.one_lt.mono fun k => Real.one_le_rpow k.le (by norm_num)

/-- Admissible entropy scale: pays for our time mesh, is subpower. -/
structure Limit (D : Hy ℝ) : Prop where
  mesh : tempo ≲ max 1 D
  soft : D ≲ₛ 1

theorem Limit.log {D : Hy ℝ} (h : Limit D) : Real.log N ≲ max 1 D :=
  (show Real.log N ≲ tempo by unfold tempo; fgrow [Freq.huge.log.one_lt]).trans h.mesh

theorem tempo_limit : Limit tempo where
  mesh := Bound.of_le (tempo_one.mono (zero_le_one.trans ·)) (.of_forall (le_max_right ..))
  soft := by unfold tempo; fgrow [log_soft.1, log_pos]

abbrev ticks : Hy (Finset ℝ) := Stencil.ticks (Real.exp tempo)

theorem ticks_size {D : Hy ℝ} (h : Limit D) : NetSize D ticks := by
  refine of_size ?_ h.mesh
  filter_upwards [tempo_one] with _ k
  have h' := Real.one_le_exp (zero_le_one.trans k)
  exact (add_le_add h' ((Stencil.ticks_card' (Real.exp_pos _).le).trans (add_le_add le_rfl h'))).trans
    (by rw [← add_assoc, ← two_mul, ← add_one_mul]; norm_num)

theorem tickNear [Later] {T : Hy ℝ} (ht : Ev (T ∈ Icc 0 1)) :
    ∃ t : Hy ℝ, Ev (t ∈ ticks) ∧ Ev (t ∈ Icc 0 T) ∧ Tiny (T - t) := by
  obtain ⟨t, ht⟩ := ev_exists.mp (ht.mono fun k => Stencil.mem_ticks_near (Real.exp_pos tempo) k)
  refine ⟨t, ht.mono And.left, ht.mono (fun h =>
    ⟨(Stencil.ticks_subset (Real.exp_pos _) h.1).1, h.2.1⟩), ?_⟩
  refine tiny_iff.mpr fun m => ?_
  have e : Ev ((m : ℝ) * Real.log N < tempo) := by
    unfold tempo
    fgrow [log_large.strict, log_pos]
  filter_upwards [Freq.huge.pos, ht, e] with _ hn ht he
  refine (mul_le_mul_of_nonneg_left ht.2.2 (pow_nonneg hn.le _)).trans_lt ?_
  rwa [← mul_div_assoc, mul_one, div_lt_one (Real.exp_pos _),
    ← Real.log_lt_iff_lt_exp (pow_pos hn _), Real.log_pow]

/-! ## Sensor estimates

A sensor is an array depending on time and the scene, with noise labels.
We test it against a row after realization in Wick noise. There are two
properties we'll require in order to guarantee a good bound.

* On clustered batches, pay an open white price.
* Along each trajectory, have stability over tiny increments of time.
-/

/-- The signal being observed. -/
abbrev Signal (I K L Y : Type) := ℝ → Scene I K → L → Arr Y

variable [Engine] [Fintype I] {Y L α : Hy Type} (σ : Script I X P K)

/-- Time stability along valid scenes. -/
def Clear (f : Family (Signal I K L Y)) : Prop :=
  ∀ ⦃T t : Hy ℝ⦄ ⦃z : Family (Scene I K)⦄, Trail σ T z → Ev (t ∈ Icc 0 T) →
    Tiny (T - t) → ∀ i : Family L, Dust (f T z i - f t z i)

/-- Price on clustered batches. At any time T, we require a price for
the signals then over batches valid up to T. -/
def Emits (f : Family (Signal I K L Y)) (b : Budget) (d A : Hy ℝ) : Prop :=
  ∀ ⦃T : Hy ℝ⦄ ⦃Z : Family (Scene I K → Scene I K)⦄, Crew σ T d Z →
    Open b (mask2 false true) (fun j ik => f T (Z j) ik.1 ik.2) A

/-- Loss in addition to the open price. It includes the
extra entropy paid to use clusters. -/
def loss (n : ℕ) (D d : Hy ℝ) : Hy ℝ :=
  Real.sqrt (max 1 (extra D d)) ^ n

variable [∀ [UIdx], Fintype L] {n : ℕ}
    (e : Family (L ≃ (Fin n → K)))

def Hears (g : Family (K → ℝ)) (row : Family (Arr Y)) (f : Family (Signal I K L Y))
    (b : Budget) (B : Hy ℝ) : Prop :=
  ∀ ⦃T : Hy ℝ⦄ ⦃z : Family (Scene I K)⦄, Trail σ T z →
    ‖pair row (wickEval e g (f T z))‖ ≲[b] B * wnorm 1 row

/-- Good realization: the expected estimate whenever the properties hold. -/
def Audibly (D : Hy ℝ) (g : Family (K → ℝ))
    (row : Family (Arr Y)) (f : Family (Signal I K L Y)) : Prop :=
  Ev (FinSupp row) → Clear σ f → ∀ ⦃d A : Hy ℝ⦄ ⦃b : Budget⦄,
    Ev (1 ≤ d) → Tame A → Emits σ f b d A →
    Hears σ e g row f b (A * loss n D d)

variable {σ} {f : Family (Signal I K L Y)} {row : Family (Arr Y)}
    {d A : Hy ℝ} {b : Budget}

omit [Engine] [Freq] in
theorem row_bill (b : Budget) (hr : Ev (FinSupp row)) :
    OBall b 1 row (wnorm 1 row) :=
  .of_ball (hr.mono fun h => (h.fits 1).self)

theorem fixed_time [Later] [MaskTheory] [WickTheory] (D T : Hy ℝ)
    (hr : Ev (FinSupp row)) (hd : Ev (1 ≤ d)) (hf : Emits σ f b d A) :
    ∀ᶠ (g : Family (K → ℝ)) in gauss K D, ∀ z : Family (Scene I K), Trail σ T z →
      ‖pair row (wickEval e g (f T z))‖ ≲[b] A * loss n D d * wnorm 1 row := by
  apply via_crews D hd (fun g z => ‖pair row (wickEval e g (f T z))‖)
  intro Z hz
  have hp : Open b (mask false) (fun j i => pair row (f T (Z j) i)) (A * wnorm 1 row) := by
    refine ((hf hz).test (MaskOBd.of_ball (row_bill b hr).star).const).congr ?_
    filter_upwards [hr] with _ hr
    funext j i
    exact (tsum_congr fun _ => mul_comm ..).trans (hr.hasSum_pair_left _).tsum_eq
  filter_upwards [hp.wickEval e] with g hg j
  refine Budget.Bound.trans (Budget.Bound.of_ev_eq (.of_forall
    (congrArg norm (map_wickEval' e g (pairForm row) (f T (Z j)))))) ((hg j).trans ?_)
  exact .of_ev_eq (.of_forall (mul_right_comm ..))

omit [Engine] in
theorem slide {D : Hy ℝ} {x y : Family (Arr Y)}
    (hr : Ev (FinSupp row)) (ha : Tame A) (hxy : Dust (x - y))
    (hy : ‖pair row y‖ ≲[b] A * loss n D d * wnorm 1 row) :
    ‖pair row x‖ ≲[b] A * loss n D d * wnorm 1 row := by
  have r : OBall b (1 : Wt Y)⁻¹ row (wnorm 1 row) := by
    simp only [inv_one]
    exact row_bill b hr
  have low : 1 ≲[b] loss n D d :=
    .of_le (.of_forall zero_le_one)
      (.of_forall (one_le_pow₀ (Real.one_le_sqrt.mpr (le_max_left ..))))
  have h : ‖pair row (x - y)‖ ≲[b] A * loss n D d * wnorm 1 row := by
    refine (r.pair (hxy.tiny_big ha)).trans ?_
    refine (Budget.Bound.of_ev_eq (.of_forall (mul_comm ..))).trans (.mul ?_ .rfl)
    exact (Budget.Bound.of_ev_eq (.of_forall (mul_one _).symm)).trans (.mul .rfl low)
  refine (Budget.Bound.of_le (.of_forall (norm_nonneg _)) ?_).trans (h.add hy)
  exact .of_forall (by intro; rw [pair_sub_right]; exact norm_le_norm_sub_add _ _)

/-- Net theorem. Simultaneously for every sensor in a family indexed by α
(in a net) we get the good realization guarantee. This already includes
simultaneity over time. -/
theorem sensors [Later] [MaskTheory] [WickTheory] [Light L] {D : Hy ℝ}
    (σ : Script I X P K) (hD : Limit D)
    (f : Family (α → Signal I K L Y)) (row : Family (α → Arr Y)) :
    ∀ᶠ a in gaussNet K D α,
      Audibly σ e D a.2 (row a.1) (f a.1) := by
  filter_upwards [
    gaussNet.of_gauss α (calm (hD.soft.mono subpow_le_poly)),
    gaussNet.more (ticks_size hD)
      (transfer D (fun i : α × ℝ => σ.valid i.2)
        (fun i g z => ‖pair (row i.1) (wickEval e g (f i.1 i.2 z))‖))]
      with a hg k hr hc d A b hd ha hf T z hz
  obtain ⟨t, mt, ht, dt⟩ := tickNear hz.time
  refine slide hr ha ?_
    (k t mt (fixed_time e D t hr hd hf) z (hz.restrict ht))
  simp only [← map_sub]
  exact hg.eval e (hc hz ht dt)

/-! ## Removing the loss

On soft prices available for every growing clustering parameter,
we can absorb loss by picking the parameter slow enough.
-/

omit [Engine] in
theorem slow {x y : Hy ℝ} (k : ℕ)
    (h : ∀ d : Hy ℝ, Ev (1 ≤ d) → 1 ≺ₛ d → x ≲ₛ d ^ k * y) :
    x ≲ₛ y := by
  have h' (d : Hy ℝ) (hd : Ev (1 ≤ d)) (u : 1 ≺ₛ d) : x ≲ₛ d * y := by
    by_cases hk : k = 0
    · have hx := h d hd u
      simp only [hk, pow_zero] at hx
      exact hx.trans (u.bound.mul .rfl)
    let s : Hy ℝ := d ^ (k : ℝ)⁻¹
    have hs : Ev (1 ≤ s) := hd.mono fun g => Real.one_le_rpow g (by positivity)
    have e : Ev (s ^ k = d) := hd.mono fun g => Real.rpow_inv_natCast_pow (zero_le_one.trans g) hk
    refine (h s hs ?_).trans ((Budget.Bound.of_ev_eq e).mul .rfl)
    intro g
    apply u
    simpa only [one_pow] using
      (Budget.Bound.of_ev_eq (e.mono Eq.symm)).trans (g.pow k)
  by_cases hz : Ev (y = 0)
  · fgrow [hz, h' N (Freq.huge.one_lt.mono le_of_lt) Freq.large]
  by_contra xy
  change y ≺ₛ x at xy
  have hx := h' (Real.sqrt (|x| / |y|)) (by fgrow [xy, hz]) (by fgrow [xy, hz])
  apply xy
  fgrow [xy, hz, hx]

omit [Engine] in
theorem loss_soft {D d : Hy ℝ} (hD : Limit D) (hd : Ev (1 ≤ d)) :
    loss n D d ≲ₛ d ^ (1401 * n) := by
  simp only [loss, extra, pow_mul]
  refine Budget.Bound.pow ?_ n
  have maxD : max 1 D ≲ₛ 1 := Budget.Bound.max .rfl hD.soft
  have m : max 1 (extra D d) ≲ₛ d ^ 2802 := by
    have hi : 1 ≲ₛ d ^ 2802 := .of_le (.of_forall zero_le_one) (hd.mono fun e => one_le_pow₀ e)
    exact hi.max ((maxD.trans hi).max (radius_soft.1.mul_left .rfl))
  change Real.sqrt (max 1 (extra D d)) ≲ₛ _
  fgrow [m, hd, one_extra D d]

variable {e} {g : Family (K → ℝ)} {D : Hy ℝ}

/-- Absorb loss in soft prices available at arbitrarily slow powers. -/
theorem Audibly.soft (h : Audibly σ e D g row f) (hD : Limit D)
    (hr : Ev (FinSupp row)) (hc : Clear σ f)
    (ha : Tame A)
    (hf : ∀ d : Hy ℝ, Ev (1 ≤ d) → 1 ≺ₛ d → Emits σ f subpow d A) :
    Hears σ e g row f subpow A := by
  intro T z hz
  refine slow (1401 * n) fun d hd k => (h hr hc hd ha (hf d hd k) hz).trans ?_
  refine ((Budget.Bound.mul .rfl (loss_soft hD hd)).mul .rfl).trans (.of_ev_eq (.of_forall ?_))
  intro; beta_reduce; rw [mul_comm A, mul_assoc]

end

section

open Micro Ultra Set Filter
open Freq (N)

attribute [local instance 180] Choir.fin Choir.light
attribute [local instance 450] viewLight

variable {I : Type} {X : Indices}

section

variable {K : Type} [Fintype K]

abbrev Scene.sound (z : Scene I K) (s : Sys I X) (N : ℝ) (g : K → ℝ) (t : ℝ) (v : View) :=
  v.wick g (z.showAt s N t v)

end

variable [Engine] [Freq] [Fintype I] {P K : Hy Type} [Choir K] (σ : Script I X P K)

/-! ## Realizing the statistical fields -/

/-- Estimates upon realization on all the dyadic pieces. -/
structure Volume (g : Family (K → ℝ)) (t : Hy ℝ) (z : Family (Scene I K)) : Prop where
  peak (v : View) {p : Hy ℝ} : Dyad p →
    Peak subpow (lpBand p (z.sound σ.s N g t v)) (v.rate N p * bern p)
  off (v : View) {p : Hy ℝ} : Dyad p → ¬ v.InBand p → lpBand p (z.sound σ.s N g t v) ≋ 0
  sharp {p : Hy ℝ} : Dyad p → ∀ j : ℝ,
    Peak sharp (lpBand p (z.sound σ.s N g t (.state .a))) (Real.log N ^ (0.7 : ℝ) * wt N p ^ j)

/-! ## The sharp entropy cost

Degree one, at entropy `tempo`. The extra loss for frequencies above
N can be absorbed by rapid decay.
-/

section

omit [Engine]

theorem base_tame : Tame (baseFee N) :=
  Freq.tame.rpow_posBase Freq.huge.pos _

section

variable [Later]

abbrev gain (p : Hy ℝ) (l : ℝ) : Hy ℝ :=
  baseFee N * wt N p ^ l * Real.exp (radius N ^ 2)

theorem gain_log : Real.exp (radius N ^ 2) ≺[sharp] Real.log N ^ (0.1 : ℝ) :=
  exp_radius_log 2 (by norm_num; exact .rfl) (by norm_num)

variable {p : Hy ℝ}

theorem gain_tame (hp : Dyad p) (l : ℝ) : Tame (gain p l) := by
  have le := gain_log.bound.mono (sharp_le.trans subpow_le_poly)
  have el : Ev (1 ≤ Real.exp (radius N ^ 2)) := .of_forall (Real.one_le_exp (sq_nonneg _))
  exact (base_tame.mul (hp.wpow l)).mul
    (by fgrow [le, el, log_soft.1.mono subpow_le_poly, log_pos])

theorem gain_covers (hp : Dyad p) (j : ℝ) :
    gain p (j - 1403) * loss 1 tempo (max 1 (p / N)) * bern p ≲[sharp]
      Real.log N ^ (0.7 : ℝ) * wt N p ^ j := by
  let d : Hy ℝ := max 1 (p / N)
  have pw : Ev (p / N ≤ wt N p) :=
    filter_all _i => le_add_of_nonneg_right (div_nonneg (¡Freq.huge.pos).le (¡hp.pos).le)
  have dw : Ev (d ≤ wt N p) :=
    filter_all _i => max_le ¡hp.wlower ¡pw
  have d1 : Ev (1 ≤ d) := .of_forall (le_max_left ..)
  have e : Ev (wt N p ^ (j - 1403) = wt N p ^ j / wt N p ^ (1403 : ℝ)) :=
    hp.wpos.mono fun k => Real.rpow_sub k _ _
  have rad : radius N ≺[sharp] tempo := radius_log (by norm_num)
  have l : max 1 (extra tempo d) ≲[sharp] tempo * wt N p ^ 2802 := by
    have i : 1 ≲[sharp] tempo * wt N p ^ 2802 := by fgrow [tempo_one, hp.wlower]
    refine i.max ((i.max ?_).max ?_)
    · fgrow [tempo_one, hp.wlower]
    · exact rad.bound.mul ((Budget.Bound.of_le (d1.mono (zero_le_one.trans ·)) dw).pow _)
  unfold gain loss baseFee bern
  change _ * (Real.sqrt (max 1 (extra tempo d))) ^ 1 * _ ≲[sharp] _
  have x : Ev (0 < max 1 (extra tempo d)) := .of_forall (lt_max_of_lt_left one_pos)
  mgrow [l, pw, hp.wlower, e, hp.pos, Freq.huge.pos, Freq.huge.log.one_lt, gain_log.bound, x]
    unfolding [tempo]

end

/-! ## LP sensors -/

theorem rate_tame (v : View) {p : Hy ℝ} (hp : Dyad p) : Tame (v.rate N p) := by
  have hs (i : Piece) : Tame (i.size N p / bern p) ∧ Tame (i.dsize N p / bern p) := by
    cases i <;> simp only [Piece.dsize, Piece.size, reduceCtorEq, ↓reduceIte] <;>
      mgrow [Freq.tame, Freq.huge.pos, hp.tame, hp.pos] unfolding [bern]
  cases v with
  | state b => exact (hs b.piece).1
  | change b => exact (hs b.piece).2
  | side b g =>
    exact (Freq.tame.rpow_posBase Freq.huge.pos _).mul (hp.tame.rpow_posBase hp.pos _)

abbrev width : Hy ℝ := 3 * (8 * N ^ 2)

theorem w_one : Ev (1 ≤ width) := by mgrow [Freq.huge.one_lt] unfolding [width]

open Stencil in
theorem peak_test {p A : Hy ℝ} (hp : Dyad p) (b : Budget)
    (u : Hy (FSeq 3 I))
    (h : ∀ x : Hy (V 3), Ev (x ∈ points 3 width) → ∀ i : Hy I,
      ‖pair (row (3 * p) x i) (lpBand p u)‖ ≲[b] A * wnorm 1 (row (3 * p) x i)) :
    Peak b (lpBand p u) (A * bern p) := by
  have bd : Ev (Stencil.Band (3 * p) (lpBand p u)) :=
    hp.one_le.mono fun hp k hk => supported_lpBand hp u k fun hu =>
      hk.not_ge ((norm_le_brk _).trans hu.2)
  have big : Ev (Stencil.Band width (lpBand p u)) :=
    filter_all _j => fun k hk =>
      (¡bd) k ((mul_le_mul_of_nonneg_left ¡hp.upper (by norm_num)).trans_lt hk)
  refine Stencil.peak w_one big fun x hx i => ?_
  have norm : wnorm 1 (row (3 * p) x i) ≲[b] bern p := by
    have po : Ev (1 ≤ 3 * p) := by mgrow [hp.one_le]
    refine (RBall.of_ball (b := b) (po.mono fun hh => row_ball hh x i)).norm.trans ?_
    norm_num
    mgrow [hp.pos] unfolding [bern]
  exact (Budget.Bound.of_ev_eq (bd.mono fun k => congrArg _ (k.read x i))).trans
    ((h x hx i).trans (.mul .rfl norm))

end

abbrev snapSignal (v : View) :
    Family (ℝ → Signal I K (v.lbl K) (Port I)) :=
  fun p t z k => lpBand p (z.showAt σ.s N t v k)

/-- The audible row estimates, over all views on the grid. -/
def Shows (g : Family (K → ℝ)) : Prop :=
  ∀ v : View, ∀ ⦃p : Hy ℝ⦄, Dyad p → ∀ x : Hy (V 3), Ev (x ∈ Stencil.points 3 width) →
  ∀ i : Hy I, Audibly σ v.slots tempo g (Stencil.row (3 * p) x i) (snapSignal σ v p)

omit [Engine] in
theorem gauss_base (D : Hy ℝ) : gauss K 1 ≤ gauss K D :=
  gauss_le (.of_le (.of_forall (zero_le_one.trans (le_max_left ..)))
    (.of_forall (max_le (le_max_left ..) (le_max_left ..))))

section

variable [Later] [MaskTheory] [WickTheory]

theorem shows : ∀ᶠ g in gauss K 1, Shows σ g := by
  have gp := Stencil.points_poly 3 w_one (by mgrow [Freq.tame] unfolding [width])
  have log := tempo_limit.log
  have ns : NetSize tempo (dyads N ×ˢ Stencil.points 3 width ×ˢ (Finset.univ (α := I))) :=
    (NetSize.of_poly log (dyads_card.mono subpow_le_poly)).product
      ((NetSize.of_poly log gp).product (.of_poly log (.const _)))
  refine eventually_all.mpr fun v => Eventually.filter_mono (gauss_base tempo) ?_
  filter_upwards [gaussNet.all ns (sensors v.slots σ tempo_limit
    (fun a => snapSignal σ v a.1) (fun a => Stencil.row (3 * a.1) a.2.1 a.2.2))]
    with g h p hp x hx i
  exact h (p, x, i) (filter_all _j => by simp [¡hp, ¡hx])

variable [ScoreAPI] [RawAPI]

omit [WickTheory] in
theorem snap_clear (v : View) {p : Hy ℝ} (hp : Dyad p) :
    Clear σ (snapSignal σ v p) :=
  fun _ _ _ h ht dt => h.lp h.endpoint ht dt v hp

/-- High probability playback. -/
theorem volume : ∀ᶠ g in gauss K 1, ∀ ⦃T : Hy ℝ⦄ ⦃z : Family (Scene I K)⦄,
    Trail σ T z → Volume σ g T z := by
  filter_upwards [shows σ, calm .rfl] with g h hg T z hz
  constructor
  · intro v p hp
    refine peak_test hp _ _ fun x hx i => ?_
    simp only [Scene.sound, View.wick, map_wickEval']
    refine (h v hp x hx i).soft tempo_limit (.of_forall (Stencil.row_fin ..))
      (snap_clear σ v hp) (rate_tame v hp) ?_ hz
    intro d hd dl t Z c
    have w := ((c.prices.soft hd dl c.2).view v hp).white
    unfold White at w
    exact w
  · intro v p hp off k
    simp only [Scene.sound, View.wick, map_wickEval', Pi.zero_apply, dist_zero_right]
    have b := hg.eval v.slots (v := snapSignal σ v p T z)
      (((hz.soft hz.endpoint).view v hp).off off ())
    have d := b.coord k
    simp only [Wt.one_apply, one_mul] at d
    mgrow [d]
  · intro p hp j
    refine (peak_test hp _ _ ?_).trans (gain_covers hp j)
    intro x hx i
    simp only [Scene.sound, View.wick, map_wickEval']
    let v : View := .state .a
    refine h v hp x hx i (.of_forall (Stencil.row_fin ..)) (snap_clear σ v hp)
      (.of_forall (le_max_left ..)) (gain_tame hp _) ?_ hz
    intro t Z c
    have w := c.prices.wave hp c.2 (j - 1403)
    unfold White at w
    exact w

end

/-! ## Sampling

Test the Wick powers of the wave.
-/

theorem probe [Later] [MaskTheory] [WickTheory]
    {Y L : Hy Type} [∀ [UIdx], Fintype L] [Light L] {n : ℕ}
    (e : Family (L ≃ (Fin n → K)))
    {f : Family (Signal I K L Y)} {A : Hy ℝ}
    {S : Family (Finset (Arr Y))}
    (hs : Real.log (S.card + 2) ≲ₛ 1)
    (hr : Ev (∀ x ∈ S, FinSupp x))
    (hc : Clear σ f) (ha : Tame A)
    (hf : ∀ d : Hy ℝ, Ev (1 ≤ d) → 1 ≺ₛ d → Emits σ f subpow d A) :
    ∀ᶠ g in gauss K 1, ∀ x : Family (Arr Y), Ev (x ∈ S) →
      Hears σ e g x f subpow A := by
  let D : Hy ℝ := max tempo (Real.log (S.card + 2))
  have hd : Limit D :=
    ⟨Bound.of_le (tempo_one.mono (zero_le_one.trans ·))
      (.of_forall ((le_max_left ..).trans (le_max_right ..))), tempo_limit.soft.max hs⟩
  have ns : NetSize D S := by
    refine Bound.of_le (.of_forall (Real.log_nonneg (le_add_of_nonneg_right
      (Nat.cast_nonneg _)))) (.of_forall ?_)
    intro
    exact (Real.log_le_log (by positivity) (by linarith)).trans
      ((le_max_right ..).trans (le_max_right ..))
  refine Eventually.filter_mono (gauss_base D) ?_
  filter_upwards [gaussNet.all ns (sensors e σ hd (fun _ => f) id)] with g h x hx
  exact (h x hx).soft hd (filter_all _i => (¡hr) x ¡hx) hc ha hf

section

open Rolling

abbrev tensorSignal (n : ℕ) :
    Family (Signal I K (Spool K n) (Spool (Port I) n)) :=
  fun t z => columns (z.wave t) n

omit [Engine] in
lemma spoolLight (n : ℕ) : Light (Spool K n) := by
  induction n with
  | zero => change Light K; infer_instance
  | succ n ih => change Light (K × Spool K n); infer_instance

variable [Later] [MaskTheory] [ScoreAPI]

theorem emits (n : ℕ) (d : Hy ℝ) (hd : Ev (1 ≤ d)) (ld : 1 ≺ₛ d) :
    Emits σ (tensorSignal n) subpow d (baseFee N ^ (n+1)) := by
  intro t Z c
  have h := (c.prices.soft hd ld c.2).whole
  unfold White at h
  induction n with
  | zero => simp only [zero_add, pow_one]; exact h
  | succ n ih =>
    simp only [pow_succ' _ (n+1)]
    exact (h.outer ih).pull
      (Equiv.prodProdProdComm K (Spool K n) (Port I) (Spool (Port I) n))
      (.of_forall (fun e => Equiv.injective _ e)) (.of_forall (fun _ _ => rfl))

theorem trail_wave_bound {T t : Hy ℝ} {z : Family (Scene I K)}
    (h : Trail σ T z) (ht : Ev (t ∈ Icc 0 T))
    (n : ℕ) (k : Family (Spool K n)) :
    OBall poly 1 (columns (z.wave t) n k) 1 := by
  have b (i : Family K) : OBall poly 1 (z.wave t i) 1 :=
    (Shelled.of_cap ((h.cap ht (.state .a)).mono fun g => g i)).from_entries
      (h.mod ht (.state .a) i)
  induction n with
  | zero => exact b k
  | succ n ih =>
    change Family (K × Spool K n) at k
    exact ((b k.1).outer_one (ih k.2)).trans (.of_ev_eq (.of_forall (mul_one _)))

variable [RawAPI]

theorem tensor_clear (n : ℕ) : Clear σ (tensorSignal n) := by
  intro T t z h ht dt k
  have diff (i : Family K) : Dust (z.wave T i - z.wave t i) :=
    h.dust h.endpoint ht dt (.state .a) i
  have b (i : Family K) : OBall poly 1 (z.wave t i) 1 := trail_wave_bound σ h ht 0 i
  unfold tensorSignal
  induction n with
  | zero => exact diff k
  | succ n ih =>
    change Family (K × Spool K n) at k
    have g := ((diff k.1).outer_one (trail_wave_bound σ h h.endpoint n k.2)).add
      ((b k.1).outer_one_right (ih k.2))
    simp only [mul_one, map_sub, LinearMap.sub_apply, sub_add_sub_cancel] at g
    exact g

theorem sample [WickTheory] {Q : Hy (Query I)} (hq : CheapQuery Q) :
    ∀ᶠ (g : Family (K → ℝ)) in gauss K 1, ∀ ⦃T : Hy ℝ⦄ ⦃z : Family (Scene I K)⦄, Trail σ T z →
      Sample Q (pieces g (z.F T) .a) (cov N (z.wave T)) := by
  have h : ∀ᶠ g in gauss K 1,
      ∀ (n : ℕ) (x : Hy (Arr (Spool (Port I) n))), Ev (x ∈ Q.rows n) →
      Hears σ (slots n) g x (tensorSignal n) subpow (baseFee N ^ (n+1)) := by
    refine eventually_countable_forall.mpr fun n => ?_
    have := spoolLight (K := K) n
    exact probe σ (slots n) (hq.card n) (hq.fin n) (tensor_clear σ n)
      (base_tame.pow _) (emits σ n)
  filter_upwards [h] with g hg T z hz
  simp only [pieces_a]
  refine ⟨roll (z.wave T) g, ?_, ?_⟩
  · filter_upwards [Freq.huge.pos, hz.cap hz.endpoint (.state .a)] with _ hn hc
    rw [cov, pairing_def, Complex.coe_smul, inv_smul_smul₀ (pow_ne_zero _ hn.ne')]
    exact roll_matches g fun k => (hc k).finSupp (finite_cap _)
  · intro n x hx
    have b : baseFee N ≲ₛ (bern N)⁻¹ := by
      mgrow [Freq.huge.pos] unfolding [baseFee, bern]
    exact (hg n x hx hz).trans (.mul (b.pow _) .rfl)

end

/-! ## Amplitude -/

section

variable {K : Type} [Fintype K]

abbrev Scene.voices (z : Scene I K) (g : K → ℝ) (t : ℝ) :=
  pieces g (z.F t)

abbrev Scene.rhs (z : Scene I K) (s : Sys I X) (N t : ℝ) :=
  s.fieldRhs N t (z.r t) (z.F t)

abbrev Scene.voices' (z : Scene I K) (s : Sys I X) (N : ℝ) (g : K → ℝ) (t : ℝ) :=
  pieces g (z.rhs s N t)

end

omit [Engine] [Fintype I] in
theorem tail_sum {J : Type} {s : Finset J} {f : Hy (J → FSeq 3 I)}
    (h : ∀ j ∈ s, f j ≋ 0) : ∑ j ∈ s, f j ≋ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .refl _
  | insert _ _ hj ih =>
    simp only [Finset.sum_insert hj]
    simpa only [add_zero] using (h _ (Finset.mem_insert_self ..)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

variable {σ} {g : Family (K → ℝ)} {z : Family (Scene I K)} {T t : Hy ℝ}

theorem Volume.amp (h : Volume σ g t z) :
    Amp σ.s t (z.voices g t) (z.voices' σ.s N g t) := by
  unfold Scene.voices Scene.voices' Scene.rhs
  constructor
  · intro i p hp
    simp only [pieces_apply, map_sum]
    refine Peak.sum fun b hb => (h.peak (.state b) hp).trans ?_
    rw [← Piece.mem_grades.mp hb]
    simp only [View.rate]; mgrow [hp.pos] unfolding [bern]
  · intro i p hp
    simp only [Sys.pieces_fieldRhs, add_sub_cancel_left]
    simp only [pieces_apply, map_sum]
    refine Peak.sum fun b hb => (h.peak (.change b) hp).trans ?_
    rw [← Piece.mem_grades.mp hb]
    simp only [View.rate]; mgrow [hp.pos] unfolding [bern]
  · intro i p hp off
    simp only [pieces_apply, map_sum]
    refine tail_sum fun b hb => h.off (.state b) hp ?_
    rw [← Piece.mem_grades.mp hb] at off
    exact off
  · intro i p hp off
    simp only [Sys.pieces_fieldRhs, add_sub_cancel_left]
    simp only [pieces_apply, map_sum]
    refine tail_sum fun b hb => h.off (.change b) hp ?_
    rw [← Piece.mem_grades.mp hb] at off
    exact off
  · intro p hp j
    simp only [pieces_a]
    exact h.sharp hp j

/-! ## Side stresses -/

section

variable {K : Type} [Fintype K]

def Scene.sideMix (z : Scene I K) (s : Sys I X) (N : ℝ) (g : K → ℝ) (u : Bool) (t : ℝ) :=
  ∑ b : Side, z.sound s N g t (.side b u)

omit [Engine] [Fintype I] [Freq] in
theorem Scene.sideMix_respond (z : Scene I K) (s : Sys I X) (N : ℝ) (g : K → ℝ) (t : ℝ) :
    respond (s.lin N) 0 (z.sideMix s N g false) t = z.sideMix s N g true t := by
  simp only [sideMix, sound, View.wick, wickEval_apply, showAt]
  have eq : z.sideMix s N g false = ∑ b : Side, ∑ i, wickWeight g (b.slots i) •
      (fun u => (z.snap s N u).side b i) := by
    funext u
    simp only [sideMix, sound, View.wick, wickEval_apply, showAt,
      Finset.sum_apply, Pi.smul_apply]
    rfl
  simp only [eq, map_sum, LinearMap.map_smul_of_tower, Finset.sum_apply, Pi.smul_apply]
  rfl

end

theorem side_price [VertexAPI] (h : Trail σ t z) (v : Volume σ g t z)
    (u : Bool) :
    RBall subpow.Little (vsob (if u then 0.505 else -0.465))
      (z.sideMix σ.s N g u t) N⁻¹ := by
  unfold Scene.sideMix
  refine RBall.sum fun b _ => .of_dyads_soft
    ((h.cap h.endpoint (.side b u)).mono fun k => supported_wick _ _ k) fun p hp => ?_
  refine ((v.peak (.side b u) hp).ball.lpBand_up hp.one_le _).trans_rel ?_
  cases u <;> simp only [View.rate, Loose.sideFee, Bool.false_eq_true, ↓reduceIte] <;>
    mgrow [hp.pos, Freq.huge.pos, Freq.large] unfolding [bern]

/-! ## The high probability input -/

structure Playback (σ : Script I X P K) (Q : Hy (Query I)) (g : Family (K → ℝ))
    (T : Hy ℝ) (z : Family (Scene I K)) : Prop where
  trail : Trail σ T z
  run : Ev (RunPieces N T (z.voices g) (z.voices' σ.s N g))
  amp {t : Hy ℝ} : Ev (t ∈ Icc 0 T) → Amp σ.s t (z.voices g t) (z.voices' σ.s N g t)
  side : Cheap σ.s T (z.sideMix σ.s N g false)
  sample {t : Hy ℝ} :
    Ev (t ∈ Icc 0 T) → Sample Q (z.voices g t .a) (cov N (z.wave t))

theorem playback [Later] [MaskTheory] [WickTheory] [ScoreAPI] [RawAPI] [VertexAPI]
    (σ : Script I X P K) {Q : Hy (Query I)} (hq : CheapQuery Q) :
    ∀ᶠ g in gauss K 1, ∀ ⦃T : Hy ℝ⦄ ⦃z : Family (Scene I K)⦄,
      Trail σ T z → Playback σ Q g T z := by
  filter_upwards [volume σ, sample σ hq] with g v m T z h
  exact {
    trail := h
    run := filter_all _i =>
      (¡h.honest).fields.run ¡σ.base (¡h.honest).hist.continuousOn (¡Freq.huge.one_lt).le g
    amp ht := (v (h.restrict ht)).amp
    side := {
      raw ht := side_price (h.restrict ht) (v (h.restrict ht)) false
      resp := fun t ht => by
        simp only [Scene.sideMix_respond]
        exact side_price (h.restrict ht) (v (h.restrict ht)) true
    }
    sample ht := m (h.restrict ht)
  }

end

/-! ## Wick algebra -/

open Micro

section

variable {I K : Type} [Fintype K] {X : Indices}

namespace Snapshot

variable (n : Snapshot I K X) (g : K → ℝ)

local notation "A₁" => pieces g n.F Piece.a
local notation "Z" => pieces g n.F Piece.z
local notation "H" => pieces g n.F Piece.h
local notation "Vₛ" => pieces g n.F Piece.v

def avgZ : FSeq 3 I :=
  ∑ k, (n.Q (n.A k) (n.A k) + (3 : ℂ) • n.C n.f (n.A k) (n.A k))

def avgCross : FSeq 3 I :=
  ∑ k, (2 : ℂ) • n.Q (n.A k) (hSingle g n.F k + n.F .v1 k)

theorem sm₂ (x : FSeq 3 I) : (2 : ℂ) • x = (2 : ℝ) • x := by
  rw [two_smul, two_smul]

theorem sm₃ (x : FSeq 3 I) : (3 : ℂ) • x = (3 : ℝ) • x := by
  rw [← IsScalarTower.algebraMap_smul ℂ (3 : ℝ), map_ofNat]

variable [WickTheory]

theorem z_eq :
    n.Q A₁ A₁ + (3 : ℂ) • n.C n.f A₁ A₁ =
      n.avgZ + wick2 g n.z := by
  rw [pieces_a, wick_mul11, wick_mul11, avgZ, z, map_add, map_smul,
    Finset.sum_add_distrib, ← Finset.smul_sum, smul_add, sm₃]
  exact (add_add_add_comm ..).trans (add_comm ..)

theorem h_eq :
    (2 : ℂ) • n.Q A₁ (wick2 g n.minus) =
      pieces g n.source .h := by
  rw [pieces_a, wick_mul12, pieces_h]
  change _ = wick1 g n.h1 + wick3 g n.h3
  rw [h1, h3, map_smul, map_smul, sm₂, smul_add]
  exact add_comm ..

theorem v_eq :
    (2 : ℂ) • n.Q A₁ (wick2 g n.plus) + n.C A₁ A₁ A₁ =
      wick1 g n.v1 + wick3 g n.v3 := by
  have hs (x y z) : n.C x y z = n.C y z x :=
    (n.s.c_swap₁₂ ..).trans (n.s.c_swap₂₃ ..)
  have hs' (x : FSeq 3 I) : (3 : ℕ) • x = (3 : ℝ) • x :=
    (Nat.cast_smul_eq_nsmul ℝ 3 x).symm
  rw [pieces_a, wick_mul12, wick_sym111 _ hs, v1, v3, sm₂, smul_add,
    map_add, map_smul, map_add, map_smul _ (2 : ℝ)]
  simp only [hs']
  exact (add_add_add_comm ..).trans (add_comm ..)

theorem hv_eq :
    (2 : ℂ) • n.Q A₁ Z + n.C A₁ A₁ A₁ =
      pieces g n.source .h + (wick1 g n.v1 + wick3 g n.v3) := by
  have e : n.minus + n.plus = n.F .z :=
    funext fun _ => (add_comm ..).trans (Cut.op_add ..)
  rw [← h_eq, ← v_eq, ← add_assoc, ← smul_add, ← map_add, ← map_add, e, pieces_z]

theorem w_eq :
    (2 : ℂ) • n.Q (Cut.minusZ.op n.N Z) H =
      pieces g n.source .w := by
  have e : Cut.minusZ.op n.N Z = wick2 g n.minus := by
    rw [pieces_z]
    exact map_wick ..
  rw [e, pieces_h, map_add, pieces_w]
  change _ = wick1 g n.w1 + wick3 g n.w3 + wick5 g n.w5
  have comm (x y) : n.Q x y = n.Q y x := n.s.q_comm ..
  rw [comm, wick_mul12, wick_mul23, w1, w3, w5, map_smul, map_add, map_smul,
    map_add, map_smul, ← smul_add, ← smul_add, sm₂]
  congr 1
  ac_rfl

omit [WickTheory] in
theorem avgCross_eq :
    n.avgCross g =
      (2 : ℂ) •
        (cross11₀ (n.pair n.A (n.F .h1)) +
         wick2 g (cross13₂head (n.pair n.A (n.F .h3))) +
         cross11₀ (n.pair n.A (n.F .v1))) := by
  have e : cross13₂head (K := K) (n.pair n.A (n.F .h3)) =
      ∑ k : K, (fun i => n.Q (n.A k) (n.F .h3 (k, i))) :=
    funext fun i => by rw [Finset.sum_apply]; rfl
  simp only [avgCross, hSingle, map_add]
  rw [← Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, e, map_sum]
  exact congrArg (fun x => (2 : ℂ) • (_ + x + _))
    (Finset.sum_congr rfl fun _ _ => map_wick ..)

theorem cross_eq :
    (2 : ℂ) • n.Q A₁ (H + Vₛ) =
      n.avgCross g + (wick2 g n.cross2 + wick4 g n.cross4) := by
  rw [pieces_a, pieces_h, pieces_v, map_add, map_add, map_add,
    wick_mul11, wick_mul13, wick_mul11, wick_mul13, cross2, cross4, avgCross_eq]
  simp only [sm₂, map_smul, map_add, ← smul_add]
  refine congrArg ((2 : ℝ) • ·) ?_
  ac_rfl

def ze := wick2 g n.z
def ve := wick1 g n.v1 + wick3 g n.v3
def ce := wick2 g n.cross2 + wick4 g n.cross4

local notation "low" => Cut.lo.op n.N
local notation "high" => Cut.hi.op n.N
local notation "res" => Cut.residual.op n.N

section
omit [WickTheory]

theorem source_a : pieces g n.source .a = 0 := by
  rw [pieces_a]
  exact map_zero _

theorem source_z : high (n.ze g) = pieces g n.source .z := by
  rw [pieces_z, ze]
  exact map_wick ..

theorem source_v : high (n.ve g) = pieces g n.source .v := by
  rw [pieces_v, ve, map_add]
  exact congrArg₂ (· + ·) (map_wick ..) (map_wick ..)

theorem side_eval :
    low (n.ze g) + low (n.ve g) + res (n.ce g) =
      ∑ b : Side, b.wick g (n.side b) := by
  rw [ze, ve, ce, map_add, map_add, Side.sum]
  change _ = wick1 g (n.select .lo n.v1) +
    wick2 g (n.select .lo n.z + n.select .residual n.cross2) +
    wick3 g (n.select .lo n.v3) +
    wick4 g (n.select .residual n.cross4)
  rw [map_add]
  simp only [wick1, wick2, wick3, wick4, map_wick]
  ac_rfl

end

theorem bill (d : FSeq 3 I) :
    d + (n.Q A₁ A₁ + (3 : ℂ) • n.C n.f A₁ A₁)
      + (2 : ℂ) • n.Q A₁ Z
      + n.C A₁ A₁ A₁
      + (2 : ℂ) • n.Q (Cut.minusZ.op n.N Z) H
      + res ((2 : ℂ) • n.Q A₁ (H + Vₛ)) =
    d + n.avgZ + res (n.avgCross g) +
      (∑ b : Side, b.wick g (n.side b)) +
      combine (pieces g n.source) := by
  rw [add_assoc _ _ (n.C A₁ _ _), z_eq, hv_eq, w_eq, cross_eq,
    ← ze, ← ve, ← ce, map_add]
  have split (x : FSeq 3 I) : x = high x + low x := (Cut.op_add ..).symm
  rw [split (n.ze g), split (n.ve g), ← side_eval, combine_eq,
    source_z, source_v, source_a, zero_add]
  ac_rfl

end Snapshot

variable (s : Sys I X) (N t : ℝ) (r : FSeq 3 I) (F : Blocks I K) (g : K → ℝ)

theorem realize_lin :
    combine (pieces g (s.fieldRhs N t r F)) - s.lin N t (combine (pieces g F)) =
      combine (pieces g (s.fieldSrc N t r F)) +
      combine (s.influ N t r (pieces g F)) := by
  rw [combine_pieces, combine_pieces, s.value_fieldRhs, add_sub_cancel_left,
    ← combine_pieces, s.pieces_fieldD, map_add]
  exact add_comm ..

/-- After taking out the paired bill, only side nodes remain. -/
theorem bill_eval [WickTheory] :
    s.tab N t r (pieces g F) (pieces g (s.fieldRhs N t r F)) -
      s.tabMean N t r (F .a) (hSingle g F) (F .v1) =
    ∑ b : Side, b.wick g ((s.snap N t r F).side b) := by
  rw [Sys.tabMean, Sys.tab, realize_lin, sub_eq_iff_eq_add', sub_eq_iff_eq_add, ← add_assoc]
  exact congrArg (· + combine (s.influ N t r (pieces g F)))
    ((s.snap N t r F).bill g (s.src N t))

end

/-! ## Sharp columns -/

open Ultra Set
open Freq (N)

attribute [local instance 180] Choir.fin Choir.light

section

variable {I : Type} {X : Indices}

theorem White.operator [MaskTheory] {K : Hy Type}
    {w : Family (Unit → K → FSeq 3 I)}
    {A : Hy ℝ} (h : White sharp w A) :
    OBd sharp 1 1 (cols (w ())) A := by
  unfold White at h
  simp only [cols_def]
  exact MaskOBd.mat_iff.mp (h.fix ()).swap

namespace Scene

variable {K : Type} [Fintype K] (z : Scene I K) (s : Sys I X) (N : ℝ)
    (g : K → ℝ) (t : ℝ)

/-- Single insertion column. -/
abbrev inset := hSingle g (z.F t)

/-- Low field for insertion. -/
abbrev riff := Cut.minusZ.op N (z.voices g t .z)
abbrev riff' := Cut.minusZ.op N (z.voices' s N g t .z)

/-- Extra small source. -/
abbrev charge := z.source s N t .h1

abbrev shortLong := z.F t .v1

/-- V¹ error, accrued response at rate N^.70. `rebate` is the rate times it. -/
abbrev error (i : K) :=
  accrue (s.gen N .soft z.r) (Mode.tight.rate N)
    (fun u => z.source s N u .v1 i) t

/-- Good columns. -/
abbrev long := z.shortLong t - z.error s N t

end Scene

section Sharp

variable [Engine] [Freq] [Later] [Fintype I] {P K : Hy Type} [Choir K]
    {σ : Script I X P K} {z : Family (Scene I K)} {T : Hy ℝ}
    [MaskTheory] [ScoreAPI] [PairingAPI]

namespace Trail

omit [PairingAPI] in
theorem soloPrice (h : Trail σ T z) {t p : Hy ℝ}
    (ht : Ev (t ∈ Icc 0 T)) (hp : Dyad p) :
    SoloPrices σ.s t p (fun _ : Unit => z) :=
  (h.prices ht).solo (.of_forall inferInstance) hp

theorem waveRuns (h : Trail σ T z) :
    WaveRuns σ.s T z.r z.wave where
  deriv := h.honest.mono fun k => k.fields.deriv_a
  cap := h.honest.mono fun k _ ht => k.fields.capped ht _
  op ht := by
    have := Light.test (A := K)
    refine PairingAPI.of_lpOp (h.cap ht (.state .a)) fun p hp j => ?_
    refine ((h.soloPrice ht hp).wave (-j)).operator.trans ?_
    have e : Ev (wt N p ^ (-(j : ℝ)) = (wt N p ^ j)⁻¹) :=
      hp.wpos.mono fun k => by rw [Real.rpow_neg k.le, Real.rpow_natCast]
    mgrow [Freq.huge.pos, e] unfolding [bern, baseFee]

theorem insertRuns (h : Trail σ T z) (g : Family (K → ℝ)) :
    InsertRuns σ.s T z.r z.wave (z.riff N g) (z.inset g) (z.charge σ.s N) := by
  have force : Ev (ColPath.Good N T (z.charge σ.s N)) :=
    filter_all _i => {
      cont := (¡h.honest).fields.cont_src ¡σ.base (¡h.honest).hist.continuousOn .h1
      cap t ht := σ.s.capped_fieldSrc (¡Freq.huge.one_lt).le t _ ((¡h.honest).fields.capped ht) _
    }
  refine {
    force := force
    deriv := h.honest.mono fun k i => (k.fields.deriv_single g i).congr (fun _ _ => rfl)
      (fun _ _ => congrArg (Add.add _) (add_comm ..))
    cap := h.honest.mono fun k _ ht => supported_hSingle g (k.fields.capped ht)
    hs := ?_
  }
  intro t ht
  have := Light.test (A := K)
  refine (ColBd.of_lpOp (filter_all _i => (¡force).cap t ¡ht) ?_).toColBall
  intro p hp j
  refine ((h.soloPrice ht hp).charge (-j)).operator.trans ?_
  have e : Ev (wt N p ^ (-(j : ℝ)) = (wt N p ^ j)⁻¹) :=
    hp.wpos.mono fun k => by rw [Real.rpow_neg k.le, Real.rpow_natCast]
  mgrow [Freq.huge.one_lt, e] unfolding [bern, baseFee]

theorem rebate_hs (h : Trail σ T z) {t : Hy ℝ}
    (ht : Ev (t ∈ Icc 0 T))
    (hc : Ev (∀ k, Capped N (z.rebate σ.s N t k))) :
    OBall sharp 1 (Function.uncurry (z.rebate σ.s N t)) N⁻¹ := by
  let f : Family (ℝ → Arr (K × Port I)) :=
    fun p => Function.uncurry (fun k => lpBand p (z.rebate σ.s N t k))
  have e : Ev (∑ p ∈ dyads N, f p = Function.uncurry (z.rebate σ.s N t)) := by
    filter_upwards [hc, Freq.huge.one_lt] with _ hc hn
    funext i
    simpa only [Finset.sum_apply, f, Function.uncurry] using
      congrFun (sum_dyads_lpBand hn.le (hc i.1)) i.2
  have := Light.test (A := K)
  refine (RBall.sum_dyads_wt (a := -0.02) Freq.huge.pos (by norm_num) ?_).congr e
  intro p hp
  have b : Ev (1 ≤ 3 * p) := by mgrow [hp.one_le]
  refine (PairingAPI.hs_fball (h.soloPrice ht hp).rebate.operator b (hp.one_le.mono
    (fun k _ => (supported_lpBand k _).mono (ann_subset_fball ..)))).trans ?_
  simp only [Tight.settle, Mode.discount]
  mgrow [hp.pos, hp.wpos, Freq.huge.pos] unfolding [bern]

end Trail
end Sharp

/-! ## Good columns

V¹ splits into long columns plus an accrued error. Hence the source
of the long columns is the rebate, which has been paid sharply.
-/

namespace Scene

variable {K : Type} [Fintype K] (z : Scene I K) (s : Sys I X) (N : ℝ)

theorem long_zero : z.long s N 0 = z.shortLong 0 :=
  funext fun i => by rw [long, Pi.sub_apply, error, accrue_zero, sub_zero]

theorem rebate_eq (t : ℝ) (i : K) :
    z.rebate s N t i = Mode.tight.rate N • z.error s N t i :=
  collect_apply ..

structure Split (T : ℝ) : Prop where
  rebate : ColPath.Good N T (z.rebate s N)
  cap : ∀ t ∈ Icc 0 T, ∀ k, Capped N (z.long s N t k)
  deriv (k : K) : PathDerivOn (Icc 0 T) (fun t => z.long s N t k)
    (fun t => s.gen N .soft z.r t (z.long s N t k) + z.rebate s N t k)

theorem split [Fintype I] {T : ℝ}
    (h : z.Honest s N T) (hs : GenBase N s) (hN : 1 ≤ N) :
    z.Split s N T := by
  have h₀ := left_mem_Icc.mpr h.hist.time.1
  have A := hs.gen_fgen hN .soft isPreconnected_Icc h.hist.continuousOn
  have c := h.fields.cont_src hs h.hist.continuousOn .v1
  have d (i : K) : PathDerivOn (Icc 0 T) (fun t => z.error s N t i)
      (fun t => s.gen N .soft z.r t (z.error s N t i) + z.source s N t .v1 i
        - Mode.tight.rate N • z.error s N t i) :=
    accrue_deriv _ A h₀ (c i)
  have b (i : K) : ∀ t ∈ Icc 0 T, Capped N (z.error s N t i) :=
    accrue_supported _ A h₀ (c i) fun t ht =>
      s.capped_fieldSrc hN t _ (h.fields.capped ht) _ _
  constructor
  · exact {
      cont k := by
        simp only [rebate_eq]
        exact (d k).continuousOn.const_smul (Mode.tight.rate N)
      cap t ht k := by
        rw [rebate_eq]; exact supported_real_smul _ (b k t ht)
    }
  · exact fun t ht k => (h.fields.capped ht .v1 k).sub (b k t ht)
  · intro k
    refine ((h.fields.deriv_gen .v1 k).sub (d k)).congr (fun _ _ => rfl) (fun t _ => ?_)
    simp only [Pi.sub_apply, rebate_eq, long, map_sub]
    rw [sub_sub_eq_add_sub, add_sub_right_comm, add_sub_add_right_eq_sub]
    rfl

end Scene

variable [Freq]

/-- Hilbert–Schmidt propagation. -/
theorem carry {K : Hy Type}
    {T t C : Hy ℝ} {x y : Family (ColPath I K)}
    {A : Hy (ℝ → FOp 3 I I)}
    (hA : Ev (FGenOn (Icc 0 T) (cap N) A))
    (ht : Ev (t ∈ Icc 0 T)) (h₁ : Ev (t ≤ 1))
    (hb : ∀ r : Hy ℝ, Ev (r ∈ Icc 0 t) → OBd sharp 1 1 (prop A t r) 1)
    (hd : Ev (∀ k, PathDerivOn (Icc 0 T) (fun r => x r k)
      (fun r => A r (x r k) + y r k)))
    (hy : ∀ r : Hy ℝ, Ev (r ∈ Icc 0 T) → OBall sharp 1 (Function.uncurry (y r)) C)
    (hx : OBall sharp 1 (Function.uncurry (x 0)) C) :
    OBall sharp 1 (Function.uncurry (x t)) C := by
  let send : Family (ℝ → (K → FSeq 3 I) → Arr (K × Port I)) :=
    fun r v => Function.uncurry (fun k => prop A t r (v k))
  have d : Ev (PathDerivOn (Icc 0 t)
      (fun r => send r (x r)) (fun r => send r (y r))) := by
    filter_upwards [hA, ht, hd] with _ hA ht hd
    refine PathDerivOn.mono ?_ (Icc_subset_Icc_right ht.2)
    intro i
    have eq := hA.transport_deriv ht (hd i.1)
    simp only [add_sub_cancel_left] at eq
    exact eq i.2
  have pay {r : Hy ℝ} (hr : Ev (r ∈ Icc 0 t))
      (v : Family (K → FSeq 3 I)) (hv : OBall sharp 1 (Function.uncurry v) C) :
      OBall sharp 1 (send r v) C := by
    have g := ((hb r hr).onSnd_one K).ap_right hv
    simp only [one_mul] at g
    exact g.congr (.of_forall (by intro; funext i; rw [onSnd_apply]; rfl))
  have ht0 := ht.mono (fun k => k.1)
  have start := ht0.mono left_mem_Icc.mpr
  have fin := ht0.mono right_mem_Icc.mpr
  have g := RBall.mean d (.of_forall isPreconnected_Icc) start fin
    (fun r hr => pay hr (y r) (hy r
      (filter_all _i => Icc_subset_Icc_right (¡ht).2 ¡hr)))
  simp only [sub_zero] at g
  have q : C * |t| ≲[sharp] C := by mgrow [h₁, ht0]
  have k := (g.trans q).add (pay start (x 0) hx)
  simpa only [sub_add_cancel, send, prop_self, LinearMap.id_apply] using k

variable [Engine] [Later] [Fintype I]
    {P K : Hy Type} [Choir K] {σ : Script I X P K}
    {T : Hy ℝ} {z : Family (Scene I K)}

theorem Trail.longRuns [MaskTheory] [ScoreAPI] [PairingAPI] [EnergyAPI]
    (h : Trail σ T z)
    (hi : OBall sharp 1 (Function.uncurry (z.shortLong 0)) N⁻¹) :
    LongRuns σ.s T z.r z.shortLong (z.long σ.s N) (z.rebate σ.s N) := by
  have split : Ev (z.Split σ.s N T) :=
    filter_all _i => z.split σ.s N ¡h.honest ¡σ.base (¡Freq.huge.one_lt).le
  have hs (t : Hy ℝ) (ht : Ev (t ∈ Icc 0 T)) :=
    h.rebate_hs ht (filter_all _i => (¡split).rebate.cap t ¡ht)
  have deriv := split.mono Scene.Split.deriv
  refine {
    good := h.honest.mono fun k => {
      cont := k.fields.col .v1
      cap _ ht := k.fields.capped ht .v1
    }
    force := split.mono Scene.Split.rebate
    deriv := deriv
    cap := split.mono Scene.Split.cap
    close := ?_
    long := ?_
    hs := hs _
  }
  · intro t ht
    have b := (hs t ht).rsmul (.refl (Mode.tight.rate N)⁻¹)
    refine ((b.trans (s := N ^ (-1.7 : ℝ)) ?_).mono sharp_le).congr ?_
    · simp only [Mode.rate]; mgrow [Freq.huge.pos]
    · filter_upwards [Freq.huge.pos] with _ hn
      have nz : Mode.tight.rate N ≠ 0 := (Real.rpow_pos_of_pos hn _).ne'
      funext i
      simp only [Pi.smul_apply, Function.uncurry, Scene.rebate_eq,
        inv_smul_smul₀ nz, Scene.long, sub_sub_cancel]
  · intro t ht
    refine carry ?_ ht (filter_all _i => (¡ht).2.trans (¡h.time).2) (fun r hr =>
      (EnergyAPI.prop_gen σ.good .soft (h.honest.mono Scene.Honest.hist) ht hr).l2) deriv hs ?_
    · exact filter_all _i => (¡σ.base).gen_fgen (¡Freq.huge.one_lt).le .soft
        isPreconnected_Icc (¡h.honest).hist.continuousOn
    · simp only [Scene.long_zero]; exact hi

/-! ## The low field for insertion -/

variable {Q : Hy (Query I)} {g : Family (K → ℝ)}
    [VertexAPI] [PassAPI] [RawAPI]

theorem Playback.insertLow (h : Playback σ Q g T z) :
    InsertLow T (z.riff N g) (z.riff' σ.s N g) := by
  have hp : Ev (1 ≤ N ^ (0.97 : ℝ)) :=
    Freq.huge.one_lt.mono fun k => Real.one_le_rpow k.le (by norm_num)
  have low {p a : Hy ℝ} {u : Hy (FSeq 3 I)} (hu : Peak subpow (lpBand p u) a) :
      Peak subpow (lpBand p (Cut.minusZ.op N u)) a := by
    have w : Peak subpow (Cut.minusZ.op N (lpBand p u)) a := by
      simpa only [one_mul] using! (Pass.low hp).peak subpow hu
    refine w.congr (.of_forall ?_)
    intro; funext i
    simp only [Cut.op_apply, lpBand_apply]; exact mul_left_comm ..
  constructor
  · filter_upwards [h.run] with _ k i t ht
    simp only [Scene.riff, Scene.riff', Cut.op_apply]
    exact (k.deriv .z i t ht).const_mul _
  · exact h.run.mono fun k => (Cut.minusZ.continuous N).comp_continuousOn (k.cont .z)
  · exact hp.mono fun k _ _ => supported_lpLow k _
  · exact hp.mono fun k _ _ => supported_lpLow k _
  · exact fun ht d => low ((h.amp ht).peak .z d)
  · intro t p ht d
    exact low ((h.amp ht).deriv σ.good .z (filter_all _i => (¡h.run).capped ¡ht .z) d).peak

/-! ## Payment, measurement, completion -/

omit [Engine] [VertexAPI] [PassAPI] [RawAPI] [Later] in
theorem move_passed {q : Hy (MSym 3 I I)} {F F' : Family (Blocks I K)}
    (h : Passed q g F) (he : Ev (F = F')) : Passed q g F' where
  cov := {
    close := PairBd.congr h.cov.close (he.mono fun e => by beta_reduce; rw [e])
    cost := h.cov.cost.congr (he.mono fun e => by rw [e])
  }
  ins := PairBall.congr h.ins (he.mono fun e => by beta_reduce; rw [e])
  softHS := h.softHS.congr (he.mono fun e => by rw [e])

variable [Spectral] [MaskTheory] [WickTheory] [EnergyAPI] [ScoreAPI] [PairingAPI] [PairPacketAPI]
    {q : Hy (Spectrum I)}

theorem Playback.report (h : Playback σ Q g T z)
    (hq : Model σ.s q)
    {r' : Hy (ℝ → FSeq 3 I)} (hr : Ev (StrongHist N T z.r r'))
    (hi : Passed (qsum q 0) g (z.F 0)) :
    Report σ.s q Q g T z.r r' z.F := by
  have := Light.test (A := K)
  obtain ⟨bill, close⟩ := PairPacketAPI.pay σ.good hq hr h.trail.waveRuns
    h.insertLow (h.trail.insertRuns g) (h.trail.longRuns hi.softHS) hi.cov hi.ins
  refine {
    coeff := h.trail.coeff
    real := h.trail.honest.mono fun k _ ht => real_pieces g (k.fields.real ht)
    run := h.run
    amp := h.amp
    posted := ⟨_, bill, ?_⟩
    measured := ?_
  }
  · convert h.side using 1
    funext _i t
    exact bill_eval ..
  · intro t ht
    exact ⟨cov N (z.wave t),
      (h.trail.cap ht (.state .a)).mono fun k => supported_pairing N k k,
      close t ht, h.sample ht⟩

end

public theorem renderAPI [Engine] [Spectral]
    [MaskTheory] [WickTheory] [GalAPI] [EnergyAPI] [VertexAPI] [PassAPI] [RawAPI]
    [ScoreAPI] [PairingAPI] [PairPacketAPI] : RenderAPI := by
  constructor
  intro _ _ I _ X P K _ _ _ s q Q F₀ hs hq hQ hF hK
  by_cases hp : ∀ [UIdx], Nonempty P
  · let : Choir K := ⟨fun {_} => inferInstance, Light.of_card hK⟩
    let σ : Script I X P K := ⟨s, F₀, hs, hF, hs.genBase, hp⟩
    filter_upwards [playback σ hQ] with g pg p hi T r r' F hr hf he
    have trail : Trail σ T ⟨r, F⟩ :=
      filter_all _i => ⟨⟨(¡hr).toAdmissible, fun _ => (¡hr).capped, ¡hf⟩, p, (¡he).symm⟩
    exact (pg trail).report hq hr (move_passed hi (he.mono Eq.symm))
  · exact .of_forall fun _ p => (hp ⟨p⟩).elim

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.Rf.Slab.renderAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Slab
