module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Pool.Pool
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.CoordsBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.Punct -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Deep.Energy -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.SplitMaps -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ShellWave -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcOnFiber

-- internal

/-!
# Applying wedge energy in a punctured tip

Spot geometry and energy estimate (`Deep.energy`).

For energy the center of interest is an **open** Spot (a comoving
shell event in wedge interior). We'll fit a strictly inset backwards
energy region through the event; then all needed events are open
spots too. The stripe condition allows freezing the stripe scale in
this one energy application.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Pool

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped Dominance VDom

open Wedge Cyl Wave Set Filter Topology

variable {P : Pool}

/-! ## Spot geometry -/

namespace Spot

public lemma d_pos (z : P.Spot) : Ev (0 < z.d) := /-impl-/
  Ev.all (depth_pos ..)

public lemma d_bound (z : P.Spot) : P.G.Dom z.d 1 := /-impl-/ by
  vdom! [z.cold]

-- begin internal

abbrev angle (x : X 4) := X.tail (X.tail x)

lemma z_bound (z : P.Spot) : P.G.Dom (z.x 1) 1 := by
  change P.G.Dom (X.tail z.x 0) 1
  vdom [z.pos]

lemma y_bound (z : P.Spot) : P.G.Dom (angle z.x) 1 :=
  z.pos.mono_left (Ev.all (X.norm_tail_le _))

lemma bounded {G : Gauge} {x : ℋ (X 4)}
    (hx : G.Dom (x 1) 1) (hy : G.Dom (angle x) 1) :
    G.Dom (X.tail x) 1 := by
  refine .pi (Fin.cases hx fun i => ?_)
  change G.Dom (angle x i) 1
  vdom [hy]

-- end internal

variable (hp : P.Good) (z : P.Spot)
include hp

-- begin internal

lemma sound : Ev P.D.Sound :=
  hp.slow.sound

lemma weights : Weights P.b :=
  hp.rates.weights

lemma beta_pos : 0 < barrierExp P.b :=
  div_pos (weights hp 0).1 (by norm_num)

lemma center : Ev (P.D.o = focus) :=
  (sound hp).mono (fun h => h.center)

lemma scaled : Ev (P.D.rel z.y = dil P.b z.d (X.tail z.x)) := by
  evt [center hp] with h
  rw [Drum.rel, Spot.y, Spot.map, tail_com, h, add_sub_cancel_left]

lemma v_eq : Ev (P.D.v z.y = z.d * z.x 1) := by
  evt [scaled hp z] with h
  rw [Drum.v, h, dil_first]
  rfl

lemma θ_eq : Ev (P.D.θ z.y = adil P.b z.d (angle z.x)) := by
  evt [scaled hp z] with h
  rw [Drum.θ, h, tail_dil]

lemma rho_eq : Ev (P.D.ρ z.y = z.d * rho P.b (angle z.x)) := by
  evt [θ_eq hp z, hp.rate, d_pos z] with h hb hd
  rw [Drum.ρ, hb, h, (weights hp).rho_adil hd.le]

abbrev point (t v : ℝ) (y : X 2) : X 4 :=
  X.cons t (X.cons v y)

-- end internal

public lemma depth :
    P.G.Dom z.d (P.D.ρ z.y) ∧ P.G.Dom (P.D.ρ z.y) z.d := /-impl-/ by
  have h := (weights hp).rho_dom_one.mpr (y_bound z)
  have g : P.G.Dom (1 : ℋ ℝ) (rho P.b (angle z.x)) :=
    (weights hp).one_dom_rho.mpr z.lit
  constructor <;> dominance! only [h, g, rho_eq hp z]

public lemma vertical : P.G.Dom (P.D.v z.y) z.d := /-impl-/ by
  vdom [v_eq hp z, z_bound z]

public lemma spot_cold : ¬ P.G.Dom (1 : ℋ ℝ) ‖X.tail z.y - focus‖ := /-impl-/ by
  obtain ⟨a, -, hmin⟩ := Finset.exists_min_image Finset.univ (wt P.b) Finset.univ_nonempty
  have h : P.G.Dom (X.tail z.y - focus) (z.d ^ wt P.b a) := by
    refine .pi fun i => ?_
    have he : Ev ((X.tail z.y - focus) i = z.d ^ wt P.b i * X.tail z.x i) := by
      evt [scaled hp z, center hp] with hs hc
      rw [Drum.rel, hc] at hs
      rw [hs, dil_apply]
    have hi : P.G.Dom (X.tail z.x i) 1 := by vdom [z.pos]
    dominance! only [hi, d_pos z, d_bound z, hmin i (Finset.mem_univ i), he]
  dominance! only [z.cold, h, d_pos z, ((weights hp).wt_mem a).1]

public lemma cove : Ev (z.y ∈ P.D.cove P.D.tail ∧ z.y ∈ P.D.punct) := /-impl-/ by
  have hc : ¬ P.G.Dom (1 : ℋ ℝ) ‖P.D.rel z.y‖ := by
    refine fun h => spot_cold hp z (h.congr_right ?_)
    evt [center hp] with he
    rw [Drum.rel, he]
  have hn : Ev (P.D.ρ z.y ≠ 0) := by vdom [d_pos z, (depth hp z).1]
  evt [hp.slow.in_zone hc, hp.slow.zone, hn] with hz he hn
  rw [he] at hz
  refine ⟨interior_subset hz, fun he => hn ?_⟩
  rw [Drum.ρ, Drum.θ, Drum.rel, he, sub_self]
  exact rho_zero

-- begin internal

lemma bigger : Ev (z.y ∈ P.D.cove (20 * P.D.tail)) := by
  evt [cove hp z, sound hp] with hc h
  exact h.cove_mono (by linarith only [h.tail_pos]) hc.1

-- end internal

public lemma closed_iff : z.Closed ↔ Ev (P.D.v z.y ≤ P.D.hi (P.D.θ z.y)) := /-impl-/
  Ev.iff_iff.mp (by
    evt [bigger hp z, sound hp] with hc h
    exact h.wedge_on_cove hc)

public lemma open_iff : z.Open ↔ Ev (P.D.v z.y < P.D.hi (P.D.θ z.y)) := /-impl-/
  Ev.iff_iff.mp (by
    evt [bigger hp z, sound hp] with hc h
    exact ⟨fun hi => Drum.interior_below hi (h.cove_rel hc),
      fun hv => h.mem_interior_wedge (h.cove_full hc) (fun _ => hv)⟩)

/-- Change vertical position with the same time and angle. -/
public lemma shift {v : ℋ ℝ} (hv : P.G.Dom v z.d) :
    ∃ w : P.Spot, (w.t : ℋ ℝ) = (z.t : ℋ ℝ) ∧ (w.ref : ℋ ℝ) = (z.ref : ℋ ℝ) ∧
      Ev (w.y = P.D.pt z.t v (P.D.θ z.y)) := /-impl-/ by
  have hb : P.G.Dom (v / z.d) 1 := by dominance only [hv, d_pos z]
  let w : P.Spot :=
    { z with
      x := point z.t (v / z.d) (angle z.x)
      pos := bounded hb (y_bound z) }
  refine ⟨w, rfl, rfl, ?_⟩
  evt [v_eq hp w, θ_eq hp w, θ_eq hp z, d_pos z] with e f g hd
  have he : P.D.v w.y = v := e.trans (mul_div_cancel₀ _ hd.ne')
  have hf : P.D.θ w.y = P.D.θ z.y := f.trans g.symm
  rw [← hf]
  exact (P.D.pt_proj w.y).symm.trans (by rw [he]; rfl)

/-! The soft and hard costs. -/

-- begin internal

lemma Rge : Ev (1 ≤ P.R) :=
  hp.slow.one_le

lemma Rbig : P.G.Dom (1 : ℋ ℝ) P.R := by
  vdom [Rge hp]

lemma tVec_bound (i) : P.G.Dom (tVec P.b z.d i) 1 := by
  have h : 0 < 1/2 - αs P.b i := by linarith only [(weights hp i).2]
  unfold tVec
  dominance only [h, d_pos z, d_bound z]

omit hp in
lemma tVec_pos (i) : Ev (0 < tVec P.b z.d i) := by
  evt [d_pos z] with hd
  exact Real.rpow_pos_of_pos hd _

abbrev wid (z : P.Spot) : ℋ ℝ := P.S.wid z.y

lemma width_pos : Ev (0 < wid z) := by
  evt [hp.slow.pos] with h
  exact h _ _

lemma width : P.G.Dom (P.R * wid z) 1 :=
  hp.slow.small _ _

lemma cap_ge (i) : P.G.Dom P.R (z.cap i) := by
  revert i
  refine Fin.cases .refl (Fin.cases .refl (fun i => ?_))
  change P.G.Dom P.R (min (P.R / tVec P.b z.d i) (wid z)⁻¹)
  dominance only [Rge hp, width_pos hp z, width hp z, tVec_pos z i, tVec_bound hp z i]

-- end internal

public lemma cradle : z.soft.Cradle := /-impl-/ by
  refine ⟨⟨hp.rates, d_bound z, z.pos, .refl, fun _ => .refl⟩, rfl, z.cold, ?_⟩
  have h (i) : P.G.Dom (sVec P.b z.d i) 1 :=
    Fin.cases (motive := fun j => P.G.Dom (sVec P.b z.d j) 1)
      .refl (Fin.cases .refl (tVec_bound hp z)) i
  intro i
  change P.G.Dom (sVec P.b z.d i * 1) 1
  vdom [h i]

public lemma hard_cradle (pc : ℋ ℝ) : (z.hard pc).Cradle := /-impl-/ by
  refine ⟨⟨hp.rates, d_bound z, z.pos, Rbig hp, cap_ge hp z⟩, rfl, z.cold, ?_⟩
  have h : P.G.Dom (1 * P.R) P.R := by vdom []
  refine Fin.cases h (Fin.cases h (fun i => ?_))
  change P.G.Dom (tVec P.b z.d i * min (P.R / tVec P.b z.d i) (wid z)⁻¹) P.R
  dominance only [Rge hp, width_pos hp z, tVec_pos z i]

end Spot

open Spot hiding depth cap

-- begin internal

namespace EnergyProof

/-! ## Stripe comparison. Freeze the cap in a halo. -/

section
variable (hp : P.Good) (z : P.Spot)
include hp

lemma stripe_eq {c : ℋ ℝ} (hc : Ev (z.ref = c)) :
    Ev (P.S.stripe z.t (adil P.S.b (depth P.S.b c z.t) (angle z.x)) = wid z) := by
  have hr : Ev (P.S.b = P.b) := hp.rate
  evt [hr, hc, θ_eq hp z] with hr hc hg
  rw [hr, ← hc]
  exact congrArg (P.S.stripe z.t) hg.symm

lemma width_cmp (q : P.Spot) (hc : Ev (z.ref = q.ref))
    (hn : ¬ P.G.Dom (1 : ℋ ℝ) ‖angle z.x - angle q.x‖) :
    P.G.Dom (wid z) (wid q) :=
  ((hp.slow.comparable z.t q.t q.ref (angle z.x) (angle q.x) (y_bound z)
    z.lit hn).congr (stripe_eq hp z hc)).congr_right (stripe_eq hp q (Ev.all rfl))

abbrev cap (z : P.Spot) (q : P.Spot) : ℋ (X 4) :=
  twoCap P.b z.d P.R (wid q)

lemma cap_mono (a b : P.Spot) (h : P.G.Dom (wid b) (wid a)) (i) :
    P.G.Dom (cap z a i) (cap z b i) := by
  revert i
  have low : P.G.Dom P.R P.R := .refl
  refine Fin.cases low (Fin.cases low (fun i => ?_))
  change P.G.Dom (min (P.R / tVec P.b z.d i) (wid a)⁻¹)
    (min (P.R / tVec P.b z.d i) (wid b)⁻¹)
  dominance only [Rge hp, tVec_pos z i, width_pos hp a, width_pos hp b, h]

end

/-! ## Comoving barriers

In shell coordinates the upper bound for open wedge membership is a
smooth graph above any angular point of interest here (bounded away
from zero in gauge sense). Not only decreasing in time; we have a
lower bound on the speed, as needed in the energy estimate.
-/

def roof (b : Rates) (r a : ℝ) (q : ℝ × X 2) : ℝ :=
  let v := rho b q.2
  v * a - v * v ^ barrierExp b * depth b r q.1 ^ barrierExp b

lemma roof_eq (hp : P.Good) (z : P.Spot) (a : ℋ ℝ) :
    Ev (barrier P.D.b a (P.D.θ z.y) =
      z.d * roof P.b z.ref a (z.t, angle z.x)) := by
  evt [hp.rate, θ_eq hp z, d_pos z] with hr he hd
  rw [hr, he, barrier, (weights hp).rho_adil hd.le,
    Real.mul_rpow hd.le ((weights hp).rho_nonneg _)]
  simp only [Spot.d, roof]
  ring

lemma roof_iff (hp : P.Good) (z : P.Spot) (a : ℋ ℝ) :
    Ev (P.D.v z.y < barrier P.D.b a (P.D.θ z.y)) ↔
    Ev (z.x 1 < roof P.b z.ref a (z.t, angle z.x)) := by
  apply Ev.iff_iff.mp
  evt [roof_eq hp z a, v_eq hp z, d_pos z] with he hg hd
  rw [he, hg, mul_lt_mul_iff_right₀ hd]

/-- Inner decreasing graph in comoving coordinates, passing through z. -/
def graph (z : P.Spot) : ℋ (ℝ × X 2 → ℝ) :=
  fun q => roof P.b z.ref P.D.upper q -
    (roof P.b z.ref P.D.upper (z.t, angle z.x) - z.x 1)

/-- A vertical cutoff scale below the lower graph. -/
def cutoff (z : P.Spot) : ℋ ℝ :=
  rho P.b (fun _ => ‖angle z.x‖ + 1) * (|P.D.lower| + 1)

structure Near (z : P.Spot) (t : ℋ ℝ) (y : ℋ (X 2)) : Prop where
  time : Ev (t ≤ z.t)
  close : ¬ P.G.Dom (1 : ℋ ℝ) ‖y - angle z.x‖

namespace Near

variable (hp : P.Good) {z : P.Spot} {t : ℋ ℝ} {y : ℋ (X 2)}
  (hn : Near z t y)

lemma center (z : P.Spot) : Near z z.t (angle z.x) :=
  ⟨Ev.all le_rfl, by vdom []⟩

include hn

lemma bound : P.G.Dom y 1 := by
  vdom [hn.close, y_bound z]

lemma unit : P.G.Dom (1 : ℋ ℝ) ‖y‖ := by
  vdom! [hn.close, z.lit]

lemma nz : Ev (y ≠ 0) := by vdom [hn.unit]

include hp

lemma cold : ¬ P.G.Dom (1 : ℋ ℝ) (depth P.b z.ref t) := by
  have he : Ev (depth P.b z.ref t ≤ z.d) := by
    evt [hn.time] with ht
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (sub_le_sub_right ht _) hp.rates.pos.le)
  vdom! [z.cold, he, Ev.all (depth_pos P.b z.ref t)]

lemma small : P.G.Dom (depth P.b z.ref t) 1 := by
  vdom [hn.cold hp]

lemma rho_pos : Ev (0 < rho P.b y) :=
  hn.nz.mono (fun hy => (weights hp).rho_pos.mpr hy)

lemma rho_bound : P.G.Dom (rho P.b y) 1 :=
  (weights hp).rho_dom_one.mpr hn.bound

lemma rho_unit : P.G.Dom (1 : ℋ ℝ) (rho P.b y) :=
  (weights hp).one_dom_rho.mpr hn.unit

lemma rho_pow (a : ℝ) : P.G.Dom (rho P.b y ^ a) 1 := by
  dominance only [hn.rho_pos hp, hn.rho_bound hp, hn.rho_unit hp]

lemma roof_sym : P.G.Sym ⊤ (roof P.b z.ref P.D.upper) (t, y) 1 1 := by
  have hr (a : ℝ) : P.G.Sym ⊤ (fun q => rho P.b q.2 ^ a) (t, y) 1 1 := by
    have h := ((weights hp).sym_rho P.G a hn.nz).mono (hn.rho_pow hp a)
    apply (h.liftRight (c := 1)).cost
    rintro (i|i)
    · exact .refl
    · exact hn.rho_pow hp _
  have hr1 := hr 1
  simp only [Real.rpow_one] at hr1
  have hd : P.G.Sym ⊤ (fun q => depth P.b z.ref q.1 ^ barrierExp P.b) (t, y) 1 1 := by
    refine (((sym_depth ..).liftLeft (d := 1)).mono ?_).cost ?_
    · dominance only [hn.small hp, beta_pos hp, Ev.all (depth_pos P.b z.ref t)]
    · rintro (i|i) <;> exact .refl
  exact ((hr1.mul (.const hp.slow.upper)).mono (by vdom [])).sub
    (((hr1.mul (hr _)).mul hd).mono (by vdom []))

lemma graph_sym : P.G.Sym ⊤ (graph z) (t, y) 1 1 :=
  (hn.roof_sym hp).sub (.const (((center z).roof_sym hp).val.sub (z_bound z)))

omit hp hn in
private lemma pd_graph [Cur] {z : P.Spot} (t : ℝ) (y : X 2)
    (hs : DifferentiableAt ℝ (graph z) (t, y)) :
    pd (.inl ()) (graph z) (t, y) =
      -(rho P.b y * rho P.b y ^ barrierExp P.b *
        (depth P.b z.ref t ^ barrierExp P.b * (barrierExp P.b * P.b.κ))) := by
  have hx : HasDerivAt (fun a => (a, y)) (1, 0) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t y)
  apply (hs.hasFDerivAt.comp_hasDerivAt t hx).unique
  have hd : HasDerivAt (fun a => depth P.b z.ref a ^ barrierExp P.b)
      (depth P.b z.ref t ^ barrierExp P.b * (barrierExp P.b * P.b.κ)) t := by
    simp only [depth_rpow]
    simpa only [mul_one] using
      (((hasDerivAt_id' t).sub_const z.ref).const_mul (barrierExp P.b * P.b.κ)).exp
  simp only [Function.comp_def, graph, roof]
  exact ((hd.const_mul _).const_sub _).sub_const _

lemma margin :
    Ev (pd (.inl ()) (graph z) (t, y) < 0) ∧
      P.G.Dom (depth P.b z.ref t ^ barrierExp P.b) (pd (.inl ()) (graph z) (t, y)) := by
  have he := ((hn.graph_sym hp).uc.diff le_top).mono (pd_graph t y)
  have hc := mul_pos (beta_pos hp) hp.rates.pos
  constructor
  · evt [he, hn.rho_pos hp] with he h
    rw [he]
    exact neg_neg_of_pos (mul_pos (mul_pos h (Real.rpow_pos_of_pos h _))
      (mul_pos (Real.rpow_pos_of_pos (depth_pos ..) _) hc))
  · dominance only [he, hc, hn.rho_pos hp, hn.rho_bound hp, hn.rho_unit hp]

lemma low_roof :
    Ev (-cutoff z ≤ roof P.b z.ref P.D.lower (t, y)) := by
  have he : Ev (‖y‖ ≤ ‖angle z.x‖ + 1) := by vdom [hn.close]
  have hd : Ev (rho P.b y ^ barrierExp P.b *
      depth P.b z.ref t ^ barrierExp P.b ≤ 1) := by
    dominance only [hn.rho_pow hp (barrierExp P.b), hn.cold hp, beta_pos hp,
      Ev.all (depth_pos P.b z.ref t)]
  evt [he, hd, hn.rho_pos hp] with he hd hp'
  have hy : rho P.b y ≤ rho P.b (fun _ => ‖angle z.x‖ + 1) :=
    (weights hp).rho_mono fun i => (norm_le_pi_norm y i).trans (he.trans (le_abs_self _))
  simp only [cutoff, roof]
  linarith only [mul_le_mul_of_nonneg_left hd hp'.le,
    mul_le_mul_of_nonneg_left (neg_abs_le P.D.lower) hp'.le,
    mul_le_mul_of_nonneg_right hy (by positivity : 0 ≤ |P.D.lower| + 1)]

end Near

lemma cutoff_bound (hp : P.Good) (z : P.Spot) : P.G.Dom (cutoff z) 1 := by
  have h : P.G.Dom (rho P.b (fun _ => ‖angle z.x‖ + 1)) 1 :=
    (weights hp).rho_dom_one.mpr (.pi fun _ => (y_bound z).norm.add .refl)
  have hl : P.G.Dom P.D.lower 1 := hp.slow.lower
  unfold cutoff
  vdom [h, hl]

lemma past (hp : P.Good) {z : P.Spot} {t : ℋ ℝ} (ht : Ev (t ≤ z.t)) :
    Ev (t ∈ P.I) := by
  evt [hp.past, ht, z.time] with h ht hz
  exact h.lower ht hz

structure Reach (z : P.Spot) (x : ℋ (X 4)) : Prop where
  near : Near z (x 0) (angle x)
  bound : P.G.Dom (x 1) 1
  below : Ev (x 1 ≤ graph z (x 0, angle x))

namespace Reach

variable (hp : P.Good) {z : P.Spot} {x : ℋ (X 4)} (hx : Reach z x)
include hp hx

def spot : P.Spot :=
  ⟨z.ref, x, bounded hx.bound hx.near.bound, hx.near.unit,
    hx.near.cold hp, past hp hx.near.time⟩

lemma opened (hz : z.Open) : (hx.spot hp).Open := by
  apply (open_iff hp _).mpr
  apply (roof_iff hp _ P.D.upper).mpr
  have h := (roof_iff hp z P.D.upper).mp ((open_iff hp z).mp hz)
  evt [hx.below, h] with hb h
  exact hb.trans_lt (sub_lt_self _ (sub_pos.mpr h))

lemma low (h : Ev (x 1 < -cutoff z)) :
    Ev (P.D.v (hx.spot hp).y < P.D.lo (P.D.θ (hx.spot hp).y)) :=
  (roof_iff hp (hx.spot hp) P.D.lower).mpr (by
    evt [h, hx.near.low_roof hp] with h hr
    exact h.trans_le hr)

lemma widths : P.G.Dom (wid (hx.spot hp)) (wid z) ∧ P.G.Dom (wid z) (wid (hx.spot hp)) := by
  have h : ¬ P.G.Dom (1 : ℋ ℝ) ‖angle z.x - angle x‖ := by vdom [hx.near.close]
  exact ⟨width_cmp hp _ _ (Ev.all rfl) hx.near.close, width_cmp hp _ _ (Ev.all rfl) h⟩

end Reach

abbrev vertex (z : P.Spot) (t : ℋ ℝ) : ℋ (X 4) :=
  point t (graph z (t, angle z.x)) (angle z.x)

lemma reach (hp : P.Good) {z : P.Spot} {t : ℋ ℝ} (ht : Ev (t ≤ z.t)) :
    Reach z (vertex z t) := by
  have hn : Near z t (angle z.x) := ⟨ht, (Near.center z).close⟩
  exact ⟨hn, (hn.graph_sym hp).val, Ev.all le_rfl⟩

/-! ## Change of coordinates for the field -/

lemma map_drift (hp : P.Good) (z : P.Spot) : P.G.Drift ⊤ z.map z.x 1 1 := by
  refine .pi (Fin.cases ?_ fun i => ?_)
  · exact Gauge.Drift.id.apply 0
  · have hi : P.G.Dom (X.tail z.x i) 1 := by vdom [z.pos]
    have hd := (sym_com P.b z.ref focus i (p := z.x) hi).drift
    have hd' : P.G.Drift ⊤ (fun x => z.map x i.succ - focus i) z.x 1 1 := by
      refine (hd.mono ?_).cost ?_
      · change P.G.Dom (z.d ^ wt P.b i) 1
        dominance only [d_pos z, d_bound z, ((weights hp).wt_mem i).1]
      · intro j
        change P.G.Dom _ 1
        dominance only
    simpa only [sub_add_cancel] using hd'.add (.const (focus i))

private lemma map_fits (hp : P.Good) (z : P.Spot) :
    P.G.Fits ⊤ z.map z.x (fun _ => P.R / z.d^2) (fun _ => P.R / z.d) := by
  refine Gauge.Fits.of_inv fun j => ?_
  have h := (map_drift hp z).coord j
  refine ⟨h.uc, fun w hw _ _ => (h.bound w hw le_top).trans ?_⟩
  change P.G.Dom (1 * (w.map (fun _ => 1)).prod) _
  simp only [List.map_const', List.prod_replicate, one_pow, one_mul]
  dominance only [Rge hp, d_pos z, d_bound z,
    show 1 ≤ w.length from List.length_pos_iff.mpr hw]

variable {ι : Type} [Fintype ι]

lemma factor_sym (hp : P.Good) (z : P.Spot)
    {L : ℋ (LinearEq ι)} {axis : ℋ (ℝ → Coeff ι)}
    (hm : z.Models L axis) :
    P.G.Sym ⊤ (fun x => depth P.b z.ref (x 0) / Source.crossCoeff (axis (x 0))) z.x z.cap z.d := by
  have hd := sym_depth P.G P.b z.ref z.t 1
  simp only [Real.rpow_one] at hd
  obtain ⟨_, _, hw⟩ := hm
  have ok := (cradle hp z).toOk
  obtain ⟨pos, unit, _⟩ := hw.positive ok
  have cross : P.G.Sym ⊤ (fun t => Source.crossCoeff (axis t)) z.t 1 1 :=
    (hw.cross ok).onFiber
  have hi := cross.inv (unit.of_ordinary.trans .self_norm) (pos.mono fun h => h.1.ne')
  simp only [div_eq_mul_inv]
  refine ((hd.mul hi).comp (f := fun x : X 4 => x 0) ?_).mono ?_
  · refine (Gauge.Drift.coord_self 0 ?_).fits_one
    simpa only [one_mul] using! (Rbig hp).trans (cap_ge hp z 0)
  · change P.G.Dom (z.d * 1⁻¹) _
    dominance only

/-! ## Apply wedge energy -/

/-- Bookkeeping for an energy application. -/
structure Case (P : Pool) (ι : Type) [Fintype ι] [DecidableEq ι] where
  u : ℋ (X 4 → ι → ℝ)
  L : ℋ (LinearEq ι)
  axis : ℋ (ℝ → Coeff ι)
  w : ℋ (ℝ → ℝ)
  N : ℝ
  n : ℝ
  hp : P.Good
  h : P.Deep u L axis w N n
  z : P.Spot
  hz : z.Open

namespace Case

variable [DecidableEq ι] (c : Case P ι)

def task : Wedge.Deep ι where
  G := P.G
  b := P.b
  N := c.N
  n := c.n
  y := angle c.z.x
  c := c.z.ref
  e := c.z.t
  l := wid c.z
  R := P.R
  w := c.w
  graph := graph c.z
  B := cutoff c.z
  A := fun t => modelA (c.axis t)
  M := fun t => Source.indicial P.b (c.axis t)
  a := shellOp P.b c.z.ref c.L c.axis
  u := c.u ∘ c.z.map

lemma ok : c.task.Ok where
  κ := c.hp.rates.pos
  rates := weights c.hp
  N := c.h.range.1
  n := c.h.range.2
  deep := c.z.cold
  R := Rge c.hp
  l := width_pos c.hp c.z
  width := width c.hp c.z
  w ht := by
    evt [c.h.envelope.nonneg, past c.hp (z := c.z) ht] with he ht
    exact he _ ht
  past ht hr := c.h.envelope.past (hr.and (past c.hp ht))
  B := cutoff_bound c.hp c.z
  graph ht hy := Near.graph_sym c.hp ⟨ht, hy⟩
  margin ht hy := Near.margin c.hp ⟨ht, hy⟩

lemma center : c.task.Region c.z.x :=
  ⟨Ev.all le_rfl, (Near.center c.z).close, z_bound c.z, Ev.all (by
    intro
    change c.z.x 1 ≤ graph c.z (c.z.t, angle c.z.x)
    rw [graph, sub_sub_cancel])⟩

variable {x : ℋ (X 4)}

lemma hits (hx : c.task.Region x) : Reach c.z x :=
  ⟨⟨hx.time, hx.near⟩, hx.z, hx.below⟩

lemma model (hx : Reach c.z x) : (hx.spot c.hp).soft.Ok ∧ (hx.spot c.hp).Models c.L c.axis :=
  ⟨(cradle c.hp _).toOk, c.h.model _ (hx.opened c.hp c.hz)⟩

lemma wave : c.task.Wave where
  a {x} hx := by
    let q := (c.hits hx).spot c.hp
    obtain ⟨ok, _, _, hw⟩ := c.model (c.hits hx)
    refine (hw.approx ok).onFiber.mono ?_
    change P.G.Dom (q.d ^ shellGain P.b) ((q.d ^ barrierExp P.b) ^ 2)
    have e : 2 * barrierExp P.b ≤ shellGain P.b := by
      unfold barrierExp shellGain
      linarith only [((weights c.hp) 0).1]
    dominance only [d_pos q, d_bound q, e]
  principal hx := by
    obtain ⟨ok, _, _, hw⟩ := c.model (c.hits hx)
    exact (hw.symm ok).mono fun h => ⟨h.1, h.2.le⟩
  A ht := by
    obtain ⟨ok, _, _, hw⟩ := c.model (reach c.hp ht)
    exact (hw.modelA ok).onFiber
  positive ht := by
    obtain ⟨ok, _, _, hw⟩ := c.model (reach c.hp ht)
    obtain ⟨he, _, ha⟩ := hw.positive ok
    exact ⟨he.mono (fun h => h.2), ha.of_ordinary⟩
  M ht := by
    obtain ⟨ok, _, _, hw⟩ := c.model (reach c.hp ht)
    exact (hw.indicial ok).onFiber
  flow ht hr := c.h.growth _ _ (hr.and (past c.hp ht))

lemma crude (hx : c.task.Region x) :
    c.task.G.Sym ⊤ c.task.u x (fun _ => c.task.R / c.task.d (x 0)^2)
      (c.task.size 0 0 (x 0)) := by
  let q := (c.hits hx).spot c.hp
  refine ((c.h.crude q ((c.hits hx).opened c.hp c.hz)).comp
    (f := q.map) (x := q.x) (map_fits c.hp q)).mono ?_
  change P.G.Dom (c.w q.t) (c.w q.t * P.R^0 * q.d ^ (0 : ℝ))
  simp only [pow_zero, Real.rpow_zero, mul_one]
  exact .refl

lemma field : c.task.Field where
  vanishes {x} hx hl I := by
    have r := c.hits hx
    let q := r.spot c.hp
    change Ev (pds I (c.u ∘ q.map) q.x = 0)
    evt [c.h.vanishes q (r.opened c.hp c.hz) (r.low c.hp hl)] with hv
    exact (pds_congr I (hv.comp_tendsto
      (com_reg focus P.b q.ref q.x).continuousAt)).trans (pds_zero I)
  low hx := by
    unfold Wedge.Deep.size
    simp only [pow_zero, mul_one]
    have r := c.hits hx
    exact c.h.low (r.spot c.hp) (r.opened c.hp c.hz)
  crude := ⟨0, fun _ => c.crude⟩
  rhs k {x} hx hu := by
    have r := c.hits hx
    let q := r.spot c.hp
    have ho := r.opened c.hp c.hz
    -- Pay with the variable cap on both sides of the conditional hypothesis.
    have hr := c.h.rhs q ho k (hu.cost (cap_mono c.hp q c.z q (r.widths c.hp).1))
    have hs := ((factor_sym c.hp q (c.h.model q ho)).lower le_top).smul hr
    refine ((hs.congr ?_).cost (cap_mono c.hp q q c.z (r.widths c.hp).2)).mono ?_
    · evt [(c.h.crude q ho).uc 2 le_top] with hreg
      filter_upwards [(com_reg focus P.b q.ref q.x).continuousAt.eventually
        (hreg.eventually (by simp))] with y hy
      exact shellOp_apply P.b q.ref c.L c.axis hy
    · change P.G.Dom (q.d * (c.w q.t * q.d ^ (c.n - 1)))
        (c.w q.t * P.R^0 * q.d ^ c.n)
      simp only [pow_zero, mul_one]
      dominance only [d_pos q]

lemma energy : c.z.At ⊤ c.u (c.w c.z.t * P.R^4 * c.z.d ^ c.n) :=
  c.task.energy c.ok c.wave c.field c.center

end Case
end EnergyProof

-- end internal

variable (hp : P.Good)
include hp
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Upgrade the tail at each open spot by comoving energy. -/
public theorem Deep.energy {u L axis w N n}
    (h : P.Deep (ι := ι) u L axis w N n)
    (z : P.Spot) (hz : z.Open) :
    z.At ⊤ u (w z.t * P.R^4 * z.d ^ n) := /-impl-/
  EnergyProof.Case.energy ⟨_, _, _, _, _, _, hp, h, z, hz⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Pool
