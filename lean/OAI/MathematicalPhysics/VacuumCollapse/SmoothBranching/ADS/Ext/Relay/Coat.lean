module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastCoatAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Spark.Socket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTruck
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegular
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWidths
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DScopeRates
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DClipBreeze
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Iso.Axial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# From snapshots to cuffs

Propagation of our snapshot criterion for angular separation from
the cheap annulus geometry. See `Tailor` for the criterion.
This is mostly price arithmetic, plus applying the arc criteria from
`Spark`. The small budget for using axial separation (even after
normalization losses) helps here. In particular we assume the axial
vector has price zero at the snapshot and the metric nearly matches
a healthy metric on the encounter zone.

First: `Pattern`, at a test covector expected to be representative.
We can transport to other points (actual displaced contacts) and the
actual quiet metric and scale by a rate or frequency factor.

Then:
* `Outfit.cuff` in a zone;
* lining for the environment of an order;
* passing the angular test through observer changes;
* verification in an actual order (or the special case of vacancy);
* `check` for the solver.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Coat

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open D.Geo.Pair ZoomCalc Silo DSL Stave Wing Spark
open scoped Matrix

section
open scoped RealArith

variable [Zoom]

section

variable {p q : ℝ}

lemma inv_high {G N : M4} (hp : 0 ≤ p) (h : Healthy G) (n : N.det ≠ 0)
    (near : High p (G - N)) : High p (G⁻¹ - N⁻¹) := by
  have both : IsUnit G ↔ IsUnit N :=
    iff_of_true ((Matrix.isUnit_iff_isUnit_det G).mpr h.det_neg.ne.isUnit)
      ((Matrix.isUnit_iff_isUnit_det N).mpr n.isUnit)
  zprice [hp, h.inv_price, near, Matrix.inv_sub_inv both]

lemma dot_high {a a' b b' : K4}
    (ha : Price 0 a) (hb : Price 0 b')
    (h : High p (a' - a)) (k : High p (b' - b)) :
    High p (a' ⬝ᵥ b' - a ⬝ᵥ b) := by
  rw [← sub_add_sub_cancel _ (a ⬝ᵥ b'), ← sub_dotProduct, ← dotProduct_sub]
  apply High.add
  · zprice [hb, h]
  · zprice [ha, k]

lemma prod_high {G N : M4} {a b : K4}
    (hg : Price 0 G) (hb : Price (-q) b)
    (metric : High (p+q) (G-N)) (h : High p (a-b)) :
    High p (G *ᵥ a - N *ᵥ b) := by
  rw [← sub_add_sub_cancel _ (G *ᵥ b), ← Matrix.mulVec_sub, ← Matrix.sub_mulVec]
  apply High.add
  · zprice [hg, h]
  · zprice [hb, metric]

lemma axis_high {x y : K4} (h : High p (y - x)) :
    High p (AxK.axis y - AxK.axis x) := by
  apply high_pi_iff.mpr
  intro i
  fin_cases i
  · change High p ((0:K) - 0)
    rw [sub_self]
    exact .zero
  · change High p (- y 2 - - x 2)
    rw [neg_sub_neg, ← neg_sub]
    exact (h.apply 2).neg
  · exact h.apply 1
  · change High p ((0:K) - 0)
    rw [sub_self]
    exact .zero

structure Pattern (W σ b : ℝ) (N : M4) (x T : K4) : Prop where
  fee : 0 ≤ W
  small : 0 ≤ σ
  width : σ ≤ b
  det : N.det ≠ 0
  axis : Price 0 (AxK.axis x)
  attire : Attire σ N x T

structure Like (W σ : ℝ) (N : M4) (x T : K4) (G : M4) (y Q : K4) : Prop where
  metric : High (W + 8*σ) (G-N)
  health : Healthy G
  pos : High (W + 8*σ) (y-x)
  cov : High (W + 8*σ) (Q-T)

namespace Pattern
variable {W σ b : ℝ} {N : M4} {x T : K4}
variable (P : Pattern W σ b N x T)

lemma normed_scale {k : K} (hk : k ≠ 0) (Q : K4) :
    normed (k • Q) = normed Q := by
  change (k * Q 0)⁻¹ • k • Q = _
  rw [smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hk, mul_one]
  rfl

include P

lemma recover : T 0 • normed T = T := smul_inv_smul₀ P.attire.low.ne_zero _

lemma price : Price (-σ/100) T := by
  rw [← P.recover]
  simpa only [add_zero] using P.attire.price.smul P.attire.direction

variable {G : M4} {y Q : K4}

lemma low (L : Like W σ N x T G y Q) : Low (σ/100) (Q 0) := by
  have d : High _ (Q 0 - T 0) := L.cov.apply 0
  zprice [d, P.attire.low, P.fee, P.small]

lemma variation (L : Like W σ N x T G y Q) :
    High (W + 4*σ) (normed Q - normed T) := by
  have d : High _ (Q 0 - T 0) := L.cov.apply 0
  rw [show normed Q - normed T =
    (Q 0)⁻¹ • ((Q-T) - (Q 0 - T 0) • normed T) by
      rw [sub_smul, P.recover, sub_sub_sub_cancel_right, smul_sub,
        inv_smul_smul₀ (P.low L).ne_zero]
      rfl]
  zprice [L.cov, d, P.attire.direction, P.low L, P.small]

lemma major (L : Like W σ N x T G y Q)
    {o : ℝ} {k : K} {Q' : K4} (hk : Low (o + b/20) k) (eqn : Q' = k • Q) :
    Major σ b o G y Q' := by
  subst Q'
  have v := P.variation L
  have p := P.attire.direction
  have h : 4*σ ≤ W + 4*σ := by rarith [P.fee]
  have s := P.small
  have h₈ : W + 4*σ ≤ W + 8*σ := by rarith [s]
  have q : Price 0 (normed Q) := by zprice [p, v, h, s]
  constructor
  · exact (hk.mul (P.low L)).mono (by rarith [P.width, s])
  · rwa [normed_scale hk.ne_zero]
  · rw [normed_scale hk.ne_zero]
    have a := (axis_high L.pos).mono h₈
    have b : Price 0 (AxK.axis y) := by zprice [P.axis, a, h, s]
    zprice [P.attire.axial, dot_high p b v a, h, s]
  · rw [normed_scale hk.ne_zero]
    have i := inv_high (by rarith [s, h]) L.health P.det (L.metric.mono h₈)
    have a := prod_high L.health.inv_price (q := 0)
      (by rw [neg_zero]; exact p) (by rw [add_zero]; exact i) v
    have b : Price 0 (G⁻¹ *ᵥ normed Q) :=
      (L.health.inv_price.mulVec q).mono (by rarith)
    have d : High (W + 4*σ) (quadForm G (normed Q) - quadForm N (normed T)) :=
      dot_high p b v a
    zprice [d, P.attire.null, h, s]

lemma smooth [ArcTheory] {g : K → M4} {y Q : K → K4}
    (L : ∀ t ∈ delta, Like W σ N x T (g t) (y t) (Q t))
    {o : ℝ} {k : K → K} {Q' : K → K4} (c : Certain W k) (hk : Low (o + b/20) (k 0))
    (eqn : ∀ t ∈ delta, Q' t = k t • Q t) (arc : Arc Q') :
    SmoothMajor W σ b o g y Q' := by
  have L₀ := L 0 zero_mem_delta
  refine ⟨P.major L₀ hk (eqn 0 zero_mem_delta), arc, ?_, ?_⟩
  · have q : Certain W (fun t => Q t 0) := by
      refine (Certain.const W P.attire.low.ne_zero).change P.fee (P.low L₀) fun t ht => ?_
      exact ((L t ht).cov.mono (by rarith [P.small])).apply 0
    exact ((c.mul q).congr (g := fun t => Q' t 0) fun t ht => by
      dsimp only
      rw [eqn t ht]
      rfl).firm (arc 0)
  · rintro t ht
    obtain ⟨_, p, _⟩ := c
    rw [eqn t ht, eqn 0 zero_mem_delta, normed_scale (p t ht).ne_zero,
      normed_scale hk.ne_zero, ← sub_sub_sub_cancel_right _ _ (normed T)]
    exact ((P.variation (L t ht)).sub (P.variation L₀)).mono (by rarith [P.small])

end Pattern

/-! ## Testing a cuff -/

variable {ρ : Type}

/-- Encounter readiness. Use a local-geometry zone. -/
structure Outfit (P : Tabs.Weather ρ) (Z : Set K4) (g : K4 → M4)
    (W σ : ℝ) (c : Cell ρ) : Prop extends Entry c where
  wage : 0 ≤ W
  small : 0 ≤ σ
  space : W + 8*σ ≤ c.gear.cap

  health {y} : y ∈ Z → Healthy (g y)
  background (v) {x y} : x ∈ Z → y ∈ Z → High c.gear.cap (y - x) →
    High (W + 9*σ) (g y - c.nom v x)
  arc {x : K4} {y} : Arc y → (∀ t ∈ delta, High c.gear.cap (y t - x)) →
    (∀ t ∈ delta, y t ∈ Z) → Arc (fun t => g (y t))

  wing {e v a x} : x ∈ Z → (c.half e v).win.pos a = x →
    Bright ((c.half e v).light a) →
    Price 0 (AxK.axis x) ∧ Attire σ (c.nom v x) x
      (c.nom v x *ᵥ (c.shot e v).head 0 a)
  sail {e v a x} : x ∈ Z → (c.half e v).win.pos a = x →
    Bright ((c.half e v).mark c.short a) →
    Price 0 (AxK.axis x) ∧ Attire σ (c.nom v x) x ((c.shot e v).gradient a)
  covered : Covers P c.gear.b (fun v x => Jacket W (c.pull v) x)

abbrev tangent (c : Cell ρ) (e : Bool) (v : (ρ → K)) (z : K) (a : Coord K) : K4 :=
  fun i => (Spark.wing c e v).jac z a i 3

variable {P : Tabs.Weather ρ} {Z : Set K4} {g : K4 → M4} {W σ : ℝ} {c : Cell ρ} {e : Bool}

namespace Outfit
variable (O : Outfit P Z g W σ c)
include O

section
variable {v : (ρ → K)} {x T : K4}

lemma pattern (h : Price 0 (AxK.axis x) ∧ Attire σ (c.nom v x) x T) :
    Pattern W σ c.gear.b (c.nom v x) x T :=
  ⟨O.wage, O.small, by rarith [O.wage, O.small, O.space, O.valid.cap_le],
    (O.det v x).ne_zero, h.1, h.2⟩

lemma like (hx : x ∈ Z) {y Q} (hy : y ∈ Z) (p : High c.gear.cap (y-x))
    (cov : High (W+8*σ) (Q-T)) :
    Like W σ (c.nom v x) x T (g y) y Q :=
  ⟨(O.background v hx hy p).mono (by rarith [O.small]),
    O.health hy, p.mono O.space, cov⟩

lemma direction {J J' : K4}
    (tmpl : Pattern W σ c.gear.b (c.nom v x) x (c.nom v x *ᵥ J))
    (hx : x ∈ Z) {y} (hy : y ∈ Z)
    (p : High c.gear.cap (y-x)) (d : High c.gear.cap (J'-J)) :
    Like W σ (c.nom v x) x (c.nom v x *ᵥ J) (g y) y (g y *ᵥ J') := by
  have near := O.background v hx hy p
  have i : Price 0 (c.nom v x)⁻¹ := by
    have h := inv_high (by rarith [O.wage, O.small]) (O.health hy) tmpl.det near
    zprice [h, (O.health hy).inv_price, O.wage, O.small]
  have j : Price (-σ) J := by
    have h := i.mulVec tmpl.price
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ tmpl.det.isUnit, Matrix.one_mulVec] at h
    exact h.mono (by rarith [O.small])
  exact O.like hx hy p (prod_high (O.health hy).price j (near.mono (by rarith)) (d.mono O.space))

omit O in
private lemma same {p : ℝ} {x : K4} : High p (x-x) := by rw [sub_self]; exact .zero

lemma one_low : Low (0+c.gear.b/20) (1:K) :=
  ExactPrice.one.low.mono (by rarith [O.width])

lemma wave_low : Low (-c.gear.pitch+c.gear.b/20) (sign e / (c.shot e v).tau) :=
  (O.wave_price _ _).low.mono (by rarith [O.width])

variable [Finite ρ] [Stave.Theory] [Lens.Theory]

lemma shift {a z} (l : Bright ((c.half e v).light a)) (hz : z ∈ c.gear.band (1/10) (9/10)) :
    High c.gear.cap ((Spark.wing c e v).hit z a - (c.half e v).win.pos a) ∧
    High c.gear.cap (tangent c e v z a - (c.shot e v).head 0 a) := by
  have b := O.book e
  have room := O.valid.cap_le
  have pitch := O.valid.lt_pitch
  refine ⟨((b.hit l z).snd.high (by rarith [room, pitch, O.width])), ?_⟩
  rw [← O.jac_zero l]
  have pose := (b.rich v).posed (Tabs.Keeper.in_band O.valid hz) l
  exact high_pi_iff.mpr fun i => (pose.jac_small.entry i 3).high (by rarith [room, pitch, O.width])

omit [Stave.Theory] [Lens.Theory] in
lemma low [Lens.ChargesTheory] {a} (l : Bright ((c.half e v).light a)) :
    Low (c.gear.b/20) ((c.shot e v).rate a)⁻¹ :=
  ((O.rate_price l).inv (O.center l).rate_pos.ne').mono (by rarith [O.width, O.room])

lemma vel_eq [ChartTheory] [ArcTheory] {a}
    (l : Bright ((c.half e v).light a)) (p : (c.half e v).win.pos a = x) :
    g x *ᵥ Spark.vel c e v x =
      ((c.shot e v).rate a)⁻¹ • (g x *ᵥ (c.shot e v).head 0 a) := by
  rw [← p, O.run l, Matrix.mulVec_smul]

end

variable {v : K → ρ → K} {x : K → K4}

omit O in
private lemma ray_inj : Function.Injective (Tabs.ray (ρ := ρ)) := by
  intro a b h
  cases h
  rfl

variable [Finite ρ] [ArcTheory] [Lens.ChargesTheory] [Lens.Theory]

lemma wears (h : Tabs.ray (fun t => (v t, x t)) ∈ P \ Tabs.iso (1000*c.gear.b)) :
    ∃ echo s, Spark.Pose c W echo v x s ∧ Lined (c.pull v) x s := by
  obtain ⟨v', x', test, eq⟩ := O.covered _ h
  have k := ray_inj eq
  have ve : v = v' := funext fun i => congrArg Prod.fst (congrFun k i)
  have xe : x = x' := funext fun i => congrArg Prod.snd (congrFun k i)
  subst v' x'
  rcases test with ⟨⟨y, rfl⟩, _, rep⟩ | ⟨_, j, z⟩
  · refine ⟨_, _, ⟨O.toEntry, O.echo rep W y⟩, fun e {_} p => ?_⟩
    have r := O.still rep p.stamp
    exact ⟨Fixed.moves (fun _ _ => rfl), fun _ => r.head.moves, fun _ => r.grad.moves⟩
  exact ⟨_, _, ⟨O.toEntry, j⟩, z⟩

variable [Hammock.Theory]

lemma light_pose (h : Tabs.ray (fun t => (v t, x t)) ∈ P \ Tabs.iso (1000*c.gear.b))
    (l : Bright (pad c e (v 0) (x 0))) :
    ∃ echo s a, Spark.Pose c W echo v x s ∧ On c e v x s a ∧
      Spark.Lit (fun t => c.half e (v t)) a ∧ Moves c.gear.cap x ∧
      Moves c.gear.cap (fun t => (c.shot e (v t)).head 0 (a t)) := by
  obtain ⟨_, _, j, z⟩ := O.wears h
  obtain ⟨_, pa, la, _⟩ := (j.vent e).pad_place l
  exact ⟨_, _, _, j, pa, la, (z e pa).1, (z e pa).2.1 la⟩

variable [Stave.Theory] [ChartTheory]

lemma hem (e : Bool) :
    Hem P W σ c.gear.b g (Prod.snd ⁻¹' Z) (Spark.ray c e) where
  point hx l := by
    obtain ⟨_, p, la⟩ := O.pad_witness l
    have t := O.pattern (O.wing hx p la)
    exact t.major (O.direction t hx hx same same)
      (by rw [zero_add]; exact O.low la) (O.vel_eq la p)
  smooth {v x} h arc hx l := by
    have z := hx _ zero_mem_delta
    obtain ⟨_, _, a, j, p, la, m, d⟩ := O.light_pose h l
    have la₀ := la _ zero_mem_delta
    have r := O.pattern (O.wing z (p.pos _ zero_mem_delta) la₀)
    exact r.smooth (fun t ht => O.direction r z (hx t ht) (m t ht) (d t ht))
      (j.rate p la).inv (by rw [zero_add]; exact O.low la₀) (fun t ht => O.vel_eq (la t ht) (p.pos t ht))
      ((O.arc arc m hx).mulVecZ (O.vel_arc p la))

theorem cuff :
    Cuff P W σ c.gear g (Prod.snd ⁻¹' Z) c.stave c.mast where
  hem := O.hem
  lapel := {
    wing := fun e _ _ _ hx l p => by
      have r := O.pattern (O.wing hx p l)
      rw [O.jac_zero l]
      exact r.major (O.direction r hx hx same same) O.one_low (one_smul _ _).symm
    sail := fun hx b => by
      obtain ⟨_, _, rfl, la⟩ := O.mast_witness b
      have r := O.pattern (O.sail hx rfl la)
      exact r.major (O.like hx hx same same) O.wave_low (O.freq la)
    sail_smooth := fun {v x} h _ hx b => by
      have z := hx _ zero_mem_delta
      obtain ⟨_, _, j, d⟩ := O.wears h
      obtain ⟨e, _, p, la⟩ := j.mark_place b
      have r := O.pattern (O.sail z (p.pos _ zero_mem_delta) (la _ zero_mem_delta))
      obtain ⟨m, _, u⟩ := d e p
      refine r.smooth (fun t ht => O.like z (hx t ht) (m t ht) ((u la t ht).mono O.space))
        (O.wave_certain e W v) O.wave_low ?_ (O.freq_arc p la)
      intro t ht
      rw [← p.pos t ht]
      exact O.freq (la t ht)
    wing_smooth := fun {v x} h arc hx e {z} hz b => by
      have z₀ := hx _ zero_mem_delta
      obtain ⟨_, _, a, _, p, la, m, d⟩ := O.light_pose h b
      let y := fun t => (Spark.wing c e (v t)).hit z (a t)
      let J := fun t => tangent c e (v t) z (a t)
      have ay : Arc y := O.hit_arc arc p z
      refine ⟨a, fun t ht => ⟨la t ht, p.pos t ht⟩, ay, fun hy => ?_⟩
      have r := O.pattern (O.wing z₀ (p.pos _ zero_mem_delta) (la _ zero_mem_delta))
      have u (t) (ht : t ∈ delta) : High c.gear.cap (y t - x 0) := by
        rw [← sub_add_sub_cancel _ (x t)]
        refine High.add ?_ (m t ht)
        rw [← p.pos t ht]
        exact (O.shift (la t ht) hz).1
      have vj (t) (ht : t ∈ delta) :
          High c.gear.cap (J t - (c.shot e (v 0)).head 0 (a 0)) := by
        rw [← sub_add_sub_cancel _ ((c.shot e (v t)).head 0 (a t))]
        exact (O.shift (la t ht) hz).2.add (d t ht)
      have aj : Arc J := fun i =>
        Lens.Shot.Along.jac (O.solo_path _ _) p.hazy.toAlong hz i 3
      exact r.smooth (fun t ht => O.direction r z₀ (hy t ht) (u t ht) (vj t ht))
        (Certain.const W one_ne_zero) O.one_low (fun _ _ => (one_smul _ _).symm)
        ((O.arc ay u hy).mulVecZ aj) }

end Outfit

end

/-!
## Environment for a cuff test

It is important to distinguish:
* the nominal metric of whichever pen we are treating (and this
  includes passage to a moving frame),
* the actual quiet metric on the encounter zone,
* the nominal metric used in the *first year* of the order.

The latter will coincide exactly with the quiet metric there. Thus
even if a nominal metric in the second year is only very close to
it we can use exact quiet geometry for the separation test. And we
pay for its variations using a very cheap global extension, one
that's also toric.
-/

open Stage Silo.Warden Rotate Rotate.Iso
section

variable [Request] [Design] [Forecast]

private lemma diameter {y : Slip} (h : y.Cut) :
    3 * y.year.η < y.dialPrices.W ∧ (y.age ≠ 0 → 10*y.old < y.dialPrices.W) := by
  have l : (y.oldPage.v 244.9 : ℝ) ≤ y.page.v 244.9 :=
    Nat.cast_le.mpr (h.page.le _)
  have e : y.year.η ≤ y.x / y.oldPage.v 244.9 :=
    div_le_div_of_nonneg_left y.pos.le (by eprice []) l
  simp only [Slip.dialPrices, D.Dial.fees, beq_iff_eq]
  constructor
  · refine (mul_le_mul_of_nonneg_left e (by norm_num)).trans_lt ?_
    split
    · eprice [y.pos]
    · eprice [h.old_pos, h.rate]
  · intro k
    rw [ite_eq_right k]
    eprice [h.old_pos]

private lemma fund {a y : Slip} (page : a.page.Next y.page) (x : a.x ≤ y.x) :
    stipend a ≤ y.year.η := by
  have l : (y.page.v 244.9 : ℝ) ≤ (a.page.v 244.9 : ℝ) + 1 := by
    exact_mod_cast page.small 244.9
  exact div_le_div₀ y.pos.le x (by eprice []) (l.trans (by eprice []))

private lemma width_small [Block] {y : Slip} {dw : ℝ} (h : y.Patterns dw) :
    dw * s 630 < 3 * y.year.η := by
  have h₀ : dw = 0 ∨ dw = 1 :=
    h.d_cases.imp And.left And.left
  change dw * s 630 < 3 * (y.x / (y.page.v 244.9 : ℝ))
  eprice [h₀, h.x_base, y.pos]

variable [Block] [Aperture] [Vista] [Bell] [Rider] [AlmanacTables] [Desk] [Calendar]
  {p : Province} {e : Ensemble}

abbrev radius (e : Ensemble) : K :=
  2 * e.y.b.slip.dial.Hdiam

abbrev zone (e : Ensemble) : Set K4 :=
  {x | |e.y.b.hall.level x| ≤ radius e}

abbrev quietMap (p : Province) :=
  repairK p.hall.ann p.venue

structure Lining (p : Province) (e : Ensemble) : Prop where
  province : p.OK
  show_ok : e.OK p
  small : radius e ≤ p.hall.d ^ s 630 / 100
  quiet {x} : x ∈ zone e → quietMap p x = p.hall.ann.gCart x
  nom {x} : x ∈ zone e → ∀ v, e.y.b.nom v x = p.hall.ann.gCart x
  toric (x) : AxK.ToricAt (quietMap p) x
  health (x) : Healthy (quietMap p x)
  width : UniformZ e.y.b.slip.year.η (quietMap p)

lemma lining [Forecast.Ready] (P : p.OK) (h : e.OK p)
    {r} (F : Foundation (Calendar.slip 0) p.hall p.venue r) :
    Lining p e := by
  let := P.compact
  have i : Calendar.Run e.y.i := Calendar.today.mono
    (h.y.index.elim (fun k => k.ge) (fun k => k.ge.trans' (by decide)))
  have cut : e.y.b.slip.Cut := h.y.edition.slip.symm ▸ Calendar.cut i
  have patt : e.y.b.slip.Patterns Calendar.dw :=
    h.y.edition.slip.symm ▸ Calendar.patterns P.main i
  have funded : stipend (Calendar.slip 0) ≤ e.y.b.slip.year.η := by
    rcases h.y.index with k|k
    · rw [h.y.edition.slip, k]
      exact fund (.refl _) le_rfl
    · have next : (Calendar.slip 0).SendsTo e.y.b.slip := by
        rw [h.y.edition.slip, k]
        exact Calendar.sendsTo Calendar.today
      apply fund (next.page ▸ cut.page)
      rw [next.x]
      eprice [(Calendar.slip 0).pos]
  have main : p.hall.lane = .main := by
    rw [← h.y.hall, h.y.edition.hall]; exact P.main
  obtain ⟨cost, second⟩ := diameter cut
  have rad : Price e.y.b.slip.dialPrices.W (radius e) := by
    zprice [e.y.b.slip.scale.Hdiam]
  have bound {x} (hx : x ∈ zone e) : |p.hall.level x| ≤ radius e := by
    rw [← h.y.hall]
    exact hx
  have small : radius e ≤ p.hall.d ^ s 630 / 100 := by
    have d := P.conditions.coins.d.pow (s 630)
    zprice +sign [(rad.high ((width_small patt).trans cost)), d.low, d.pos]
  refine ⟨P, h, small, ?_, ?_, F.toric main,
    F.paid.healthy 0, F.width.mono' funded⟩
  · intro x hx
    refine F.central x ((bound hx).trans ?_)
    have a := F.regular.a
    have q := F.regular.quiet
    have hi := rad.high (show 2 * stipend (Calendar.slip 0) < _ by
      rarith [cost, F.stipend_pos, funded])
    zprice +sign [hi, a.inv, a.pos, q.inv, q.pos]
  · intro x hx v
    by_cases m : e.y.b.slip.age = 0
    · exact h.y.wide m v x ((bound hx).trans small)
    refine h.y.near v x ((bound hx).trans ?_)
    rw [cut.oldX]
    zprice +sign [rad.high (second m)]

omit [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [Rider]
  [AlmanacTables] [Desk] [Calendar] in
lemma az_price (a b : K) : Price 0 (az a b).m := by
  rw [m_az]
  intro i j
  simp only [azMat, Matrix.of_apply]
  split <;> zprice []

namespace Lining
variable (L : Lining p e)
include L

lemma level (a b : K) (x) : p.hall.level ((az a b).pos x) = p.hall.level x := by
  have m := L.province.conditions.margin Calendar.today
  rw [pos_az_eq, m.level_time, m.level_rot]

lemma zone_pos (a b : K) {x} (hx : x ∈ zone e) : (az a b).pos x ∈ zone e := by
  change |e.y.b.hall.level _| ≤ _
  rw [L.show_ok.y.hall, L.level, ← L.show_ok.y.hall]
  exact hx

lemma breeze (a b : K) (x) :
    Breeze.base (az a b) (quietMap p) x = quietMap p x := by
  have orth : (AxK.rotM b)ᵀ * AxK.rotM b = 1 :=
    (m_az a b).trans (azMat_eq_rotM b) ▸ (az a b).orth
  rw [Breeze.base, pos_az_eq, (L.toric _).time, (L.toric x).axial,
    m_az, azMat_eq_rotM, ← mul_assoc, ← mul_assoc, orth,
    mul_assoc, orth, one_mul, mul_one]

local notation "Y" => e.y.b.slip.year

lemma plain (d : Bool) (v) {x} (hx : x ∈ zone e) :
    High (Y).uCap (quietMap p x - (e.day d).b.nom v x) := by
  rw [L.quiet hx, ← L.nom hx v]
  unfold Ensemble.day
  split
  · by_cases h : e.pair
    · have cost (s : Slip) : s.year.uCap < s.x * s.page.v 221 := by
        change s.x / s.page.v 244.4 < _
        eprice [s.pos]
      exact ((L.show_ok.pair h).2.2.price v x).high (cost _)
    · rw [← L.show_ok.solo (by simpa using h), sub_self]; exact .zero
  rw [sub_self]; exact .zero

lemma pull (d : Bool) (a b : K) (v) {x} (hx : x ∈ zone e) :
    High (Y).uCap (quietMap p x - Breeze.base (az a b) ((e.day d).b.nom v) x) := by
  rw [← L.breeze a b x, Breeze.base, Breeze.base, ← sub_mul, ← mul_sub]
  zprice [L.plain d v (L.zone_pos a b hx), az_price a b]

lemma healthy {x} (hx : x ∈ zone e) : Healthy (p.hall.ann.gCart x) :=
  L.quiet hx ▸ L.health x

lemma arc {x : K4} {y} (ay : Arc y) (m : ∀ t ∈ delta, High (Y).uCap (y t - x))
    (hy : ∀ t ∈ delta, y t ∈ zone e) :
    Arc (fun t => p.hall.ann.gCart (y t)) := by
  have k : (Y).η ≤ (Y).uCap := by eprice [(Y).pos]
  exact ((L.width.hol x).arc ay fun _ ht => (m _ ht).mono k).congr
    (fun _ ht => L.quiet (hy _ ht))

lemma background [ArcTheory] (d : Bool) (a b : K) (v)
    {x y} (hx : x ∈ zone e) (hy : y ∈ zone e) (m : High (Y).uCap (y-x)) :
    High ((Toll.base Y).wide + 9*(Y).η)
      (p.hall.ann.gCart y - Breeze.base (az a b) ((e.day d).b.nom v) x) := by
  rw [← L.quiet hy, ← sub_add_sub_cancel _ (quietMap p x)]
  have price : Price 0 (quietMap p) := fun _ => (L.health _).price
  change High ((Y).η * c 60 + 9*(Y).η) _
  exact ((L.width.high_sub price m).mono (by eprice [(Y).pos])).add
    ((L.pull d a b v hx).mono (by eprice [(Y).pos]))

end Lining

end

/-! ## Passing the attire test through observer changes -/

lemma dot_id (i : Iso) (Q v : K4) :
    (i.mᵀ *ᵥ Q) ⬝ᵥ v = Q ⬝ᵥ (i.m *ᵥ v) := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

lemma quad_id (i : Iso) (Q : K4) (G : M4) :
    quadForm (i.mᵀ * G * i.m) (i.mᵀ *ᵥ Q) = quadForm G Q := by
  rw [quadForm, dot_id, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    Matrix.inv_eq_left_inv i.orth, Matrix.inv_eq_left_inv i.orth',
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← mul_assoc, ← mul_assoc,
    i.orth', one_mul, mul_assoc, i.orth', mul_one]
  rfl

lemma axis_pos (a b : K) (x : K4) :
    (az a b).m *ᵥ AxK.axis x = AxK.axis ((az a b).pos x) := by
  rw [pos_az, m_az, azMat_mulVec]
  funext i
  fin_cases i
  · rfl
  · change b.cos * (-x 2) - b.sin * x 1 = -(b.sin * x 1 + b.cos * x 2)
    ring
  · change b.sin * (-x 2) + b.cos * x 1 = b.cos * x 1 - b.sin * x 2
    ring
  · rfl

lemma attire_pos {σ : ℝ} (a b : K) (G : K4 → M4) (x) {Q}
    (h : Attire σ (G ((az a b).pos x)) ((az a b).pos x) Q) :
    Attire σ (Breeze.base (az a b) G x) x ((az a b).mᵀ *ᵥ Q) := by
  have time : ((az a b).mᵀ *ᵥ Q) 0 = Q 0 := by
    rw [m_az, ← azMat_neg, azMat_mulVec]
    rfl
  have n : normed ((az a b).mᵀ *ᵥ Q) = (az a b).mᵀ *ᵥ normed Q := by
    rw [normed, normed, time, Matrix.mulVec_smul]
  constructor
  · rw [time]; exact h.low
  · rw [time]; exact h.price
  · rw [n]
    zprice [az_price a b, h.direction]
  · rw [n, dot_id, axis_pos]
    exact h.axial
  · rw [n, Breeze.base, quad_id]
    exact h.null

lemma cov_pos (i : Iso) (G : K4 → M4) (x J : K4) :
    Breeze.base i G x *ᵥ (i.mᵀ *ᵥ J) = i.mᵀ *ᵥ (G (i.pos x) *ᵥ J) := by
  rw [Breeze.base, Matrix.mulVec_mulVec, mul_assoc, i.orth', mul_one, Matrix.mulVec_mulVec]

lemma axis_price {r : Gear} {f : Half K} (g : f.Groom r)
    {a b : K} {u : Coord K} (h : Bright (f.ink u)) {x}
    (p : f.win.pos u = (az a b).pos x) :
    Price 0 (AxK.axis x) := by
  have k := g.seat h
  have s : Price 0 (Fin.tail ((az a b).pos x)) := by
    rw [← p]
    change Price 0 (Fin.tail (f.bare.win.pos u))
    rw [eq_of_eventuallyEq_nhdsZ k.pos]
    exact k.space
  have v : Price 0 (AxK.axis ((az a b).pos x)) := by
    intro i; fin_cases i
    · exact Price.zero
    · exact (s 1).neg
    · exact s 0
    · exact Price.zero
  rw [show AxK.axis x = (az a b).mᵀ *ᵥ AxK.axis ((az a b).pos x) by
    rw [← axis_pos, Matrix.mulVec_mulVec, orth, Matrix.one_mulVec]]
  zprice [v, az_price a b]

/-! ## Application in one order -/

end
open Stage Rotate Silo.Passport
variable [Request] [Design] [Forecast] [Block] [PiecerAll]
variable [Aperture] [Vista] [Bell] [Rider]

section
variable [AlmanacTables] [Zoom] [Desk] [Calendar]
variable {p : Province} {o : Order} {d : Bool} {a : Take}

local notation "cₒ" => Costume.sky (a.costume o.toll)
local notation "Y" => o.e.y.b.slip.year

variable (L : Lining p o.e) (k : a.At (o.e.day d) o.toll)
variable (D : (a.costume o.toll).Dressed a.band) (sₐ : a.Solo o.toll)

section
variable {e : Bool} {v : Sky} {u : Coord K} {x : K4}

omit [Block] [Aperture] [Vista] [Bell] [Rider] [AlmanacTables] [Desk] [Calendar] in
lemma pos (h : ((cₒ).half e v).win.pos u = x) :
    (a.half e (v 2)).win.pos u = (wind v).pos x :=
  h ▸ ((wind v).pos_pos_symm _).symm

include L k

lemma near (hx : x ∈ o.zone) (h : ((cₒ).half e v).win.pos u = x) :
    |a.b.hall.level ((a.half e (v 2)).win.pos u)| ≤ a.b.hall.d ^ s 630 / 100 := by
  have eq := (L.show_ok.day d).hall
  rw [pos h, k.eq, eq, L.level]
  refine le_trans ?_ L.small
  rw [← L.show_ok.y.hall]
  exact hx

include D sₐ

local notation "f" => Costume.half cₒ e v
local notation "g" => Costume.nom cₒ v x

lemma directions (hx : x ∈ o.zone) (h : (f).win.pos u = x)
    (clad : ∀ i, a.Clad o.toll i) :
    (Bright ((f).light u) →
      Price 0 (AxK.axis x) ∧ Attire o.toll.η g x (g *ᵥ (f).shot.head 0 u)) ∧
    (Bright ((f).mark (cₒ).short u) →
      Price 0 (AxK.axis x) ∧ Attire o.toll.η g x ((f).shot.gradient u)) := by
  have p₁ := pos h
  have m := D.entry.trim e v
  have r := clad _ _ _ (near L k hx h)
  rw [p₁] at r
  have ax := axis_price ((sₐ.fit.broad e).groom (v 2))
    (a := v 0) (b := v 1) (u := u)
  constructor
  · intro hl
    have hi := full (D.entry.ink hl)
    refine ⟨ax hi p₁, ?_⟩
    have b : (f).shot.head 0 u = _ := (D.breezy hi).head
    rw [b]
    change Attire _ _ _ (Breeze.base (wind v) (a.b.nom (v 2)) x *ᵥ _)
    rw [cov_pos]
    exact attire_pos _ _ _ _ (r.1 hl)
  · intro hl
    have hi := full (m.ink ((m.of_mark (bright_pos hl)) ▸ bright_one))
    refine ⟨ax hi p₁, ?_⟩
    have b : (f).shot.gradient u = _ := (D.breezy hi).gradient
    rw [b]
    exact attire_pos _ _ _ _ (r.2 hl)

end

include L k D

lemma vacant [Hammock.Theory] (dummy : a.Dummy) (P) :
    Cuff P o.toll.wide o.toll.η (cₒ).gear p.hall.ann.gCart
      (Prod.snd ⁻¹' o.zone) (cₒ).stave (cₒ).mast :=
  .vacant D.entry.stave
    (fun _ _ _ hx l =>
      let ⟨_, h, j⟩ := D.entry.pad_witness l
      (dummy _ _ _ (near L k hx h)).1 j)
    (fun _ _ hx m =>
      let ⟨_, _, h, j⟩ := D.entry.mast_witness m
      (dummy _ _ _ (near L k hx h)).2 j)

include sₐ

lemma outfit [Press] [ArcTheory] (ok : o.OK p)
    (clad : ∀ v, a.Clad o.toll v) (use_cap : o.toll.cap ≠ 0)
    {P} (cov : Covers P (cₒ).gear.b (fun v x => Jacket o.toll.wide ((cₒ).pull v) x)) :
    Outfit P o.zone p.hall.ann.gCart o.toll.wide o.toll.η cₒ := by
  rcases ok.2.rate.2 with rate | flat
  swap
  · exact (use_cap (congrArg Toll.cap flat.symm)).elim
  have cap : (cₒ).gear.cap = (Y).uCap := congrArg Toll.cap rate.symm
  have eta : o.toll.η = (Y).η := congrArg Toll.η rate.symm
  have wage : o.toll.wide = (Y).η * c 60 := congrArg Toll.wide rate.symm
  exact {
    toEntry := D.entry
    wage := by rw [wage]; eprice [(Y).pos]
    small := by rw [eta]; eprice [(Y).pos]
    space := by rw [wage, eta, cap]; eprice [(Y).pos]
    health := L.healthy
    background := fun v x y hx hy m => by
      change High _ (_ - Breeze.base (wind v) (a.b.nom (v 2)) x)
      rw [k.eq, wage, eta]
      exact L.background d _ _ _ hx hy (cap ▸ m)
    arc := fun ay m => L.arc ay (cap ▸ m)
    wing := fun hx h => (directions L k D sₐ hx h clad).1
    sail := fun hx h => (directions L k D sₐ hx h clad).2
    covered := cov }

end

variable [ArcTheory] [ChartTheory] [Stave.Theory] [Hammock.Theory]
  [Lens.Theory] [Lens.ChargesTheory]
variable [Press] [Forecast.Ready] [T.Ridge] [T.Glide.Loop] [T.Glide.Cap]
  [T.Bridge.Outlook] [Geod.RoundTheory] [Margin] [Province.Trust]

public theorem check : CoatCheck where
  cuff hp ho k s D h := by
    obtain ⟨_, F⟩ := hp.depot.budget
    have L := lining hp ho.1 F
    rcases h with vac | ⟨clad, fee, cov⟩
    · exact vacant L k D vac _
    exact (outfit L k D s ho clad fee cov).cuff

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Coat.check

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Coat
