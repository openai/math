module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Prices
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Law.Budget
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.BillSmooth
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.FarAxisCap
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Factoring
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.WeightFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Tame estimates for far coefficients

The vanishing parts need not just zeroth-order smallness, but
factorization: e.g., the `pp` component of the system coefficients
has its own (better) prices; we also replace the slot there to see
only `deep` variables with their own prices. The resulting nonlinear
estimates now follow by the ordinary tame calculus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Ultra Jet
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {d : Drum}

/-! ## Arithmetic of prices -/

namespace Market
open scoped SmoothBranching.Ultra.Grow

variable {s : Market d}

lemma X_pos (s : Market d) : Ev (0 < s.X) :=
  (weight_x s.p.x).1

variable (s)

lemma X_eq (s : Market d) : Ev (s.X = x s.p.x) := .of_forall rfl

lemma deeper : s.X * (s.X * s.R) * s.V ≲ s.G := by
  unfold R V G
  ugrow [s.X_pos]

def target [UIdx] : ℝ := s.ε * s.p.A / √(farWeight s.l s.p.x)

lemma polar_out :
    (s.ε * (s.X * s.R) * s.V) * (s.ε * s.R * s.V) ≲ s.target^2 := by
  unfold target V R H
  ugrow [s.X_pos, weight_far_pos s.l s.p.x]

lemma shallow_transport :
    s.ε * (s.X * s.R) * s.V ≲ s.ε * s.p.A / √(transportWeight s.l s.p.x * s.X) := by
  unfold R V H
  ugrow [s.X_pos, s.X_eq, weight_far_pos s.l s.p.x, weight_transport s.l s.p.x]

variable {s}
variable (h : s.Good)
include h

lemma Good.inward : s.U ≲ s.V := by
  unfold U V
  ugrow [s.X_pos, h.pos, h.lower]

lemma Good.discount : s.G ≺₀ s.V := by
  unfold G V
  ugrow [s.X_pos, h.tiny]

lemma Good.cross : s.X * s.R * s.V ≲ s.y * s.R * s.U := by
  unfold U V
  ugrow [s.X_pos, h.pos, h.lower]

lemma Good.cheap : s.G ≺₀ s.X * s.R * s.V := by
  unfold G R V
  ugrow [s.X_pos, h.tiny]

lemma Good.polar_in :
    (s.ε * s.R * s.U) * (s.ε * (s.y * s.R) * s.U) ≲ s.target^2 := by
  unfold target U R H
  ugrow [s.X_pos, h.pos, weight_far_pos s.l s.p.x]

lemma Good.deep_transport :
    s.ε * s.G ≺₀ s.ε * s.p.A / √(deepWeight s.l s.p.x * s.X) := by
  unfold G H
  ugrow [s.X_pos, s.X_eq, h.tiny, weight_far_pos s.l s.p.x, weight_level s.l s.p.x,
    weight_deep s.l s.p.x, weight_far_lower s.l s.p.x]
end Market

/-! ## Factoring coefficients -/

variable {P W A : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup A] [NormedSpace ℝ A]

variable {L : Law P W A} {w w' : Wave d P W A}
section
variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ A] [CompleteSpace W]

lemma Law.Good.K_prices (h : L.Good) {ι : Type*} {c : Counter d.zone ι} {T ε : Hy ℝ}
    (hT : 1 ≲ T)
    (ha : Quote c ε T false d.jang d.jang 1)
    (hp : Quote c ε T true ((d.jx.pair w.p).pair (L.basic w))
      ((d.jx.pair w'.p).pair (L.basic w')) 1)
    (i : Option Axis) : Quote c ε T true (L.Kj w i) (L.Kj w' i) 1 :=
  (h.factorK i).prices hT (ha.pair hp.bound) hp
    (fun z => ⟨Law.ang_unit z, rfl, rfl⟩) (fun z => ⟨Law.ang_unit z, rfl, rfl⟩)

end

namespace Market
variable {s : Market d}

lemma jang_price (s : Market d) : Quote s.c s.ε 1 false d.jang d.jang 1 :=
  Cap.bill (d.jang_pcap s.p.x s.n).zcap |>.quote

lemma jx_price (s : Market d) : Quote s.c s.ε 1 false d.jx d.jx s.X :=
  Cap.bill (d.jx_cap s.p.x s.n) |>.quote

lemma split_bill (s : Market d) (L : Law P W A) :
    Bill s.c 1 false (L.splitJ d) 1 :=
  s.jang_price.left.smooth .rfl L.cdSplit

namespace Rates
variable (r : s.Rates L w w')
include r

lemma xp : Quote s.c s.ε 1 true (d.jx.pair w.p) (d.jx.pair w'.p) 1 :=
  (s.jx_price.gain r.tiny.little).pair r.p

lemma basic : Quote s.c s.ε s.G true (L.basic w) (L.basic w') 1 :=
  r.a.map L.drop

lemma rest :
    Quote s.c s.ε (boost s.G) true ((d.jx.pair w.p).pair (L.basic w))
      ((d.jx.pair w'.p).pair (L.basic w')) 1 :=
  (r.xp.grow one_boost).pair (r.basic.grow self_boost)

lemma slot : Quote s.c s.ε (boost s.G) false (L.slot w) (L.slot w') 1 :=
  (s.jang_price.grow one_boost).pair r.rest.bound

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ A]

lemma K [CompleteSpace W] (h : L.Good) (i : Option Axis) :
    Quote s.c s.ε (boost s.G) true (L.Kj w i) (L.Kj w' i) 1 :=
  h.K_prices one_boost (s.jang_price.grow one_boost) r.rest i

lemma sourceW [CompleteSpace W] :
    Quote s.c s.ε s.G true (L.sourceW w) (L.sourceW w') 1 :=
  ((r.slot.smooth one_boost L.cdf).ap (r.basic.pair r.q) .rfl).trans (by
    simp only [one_mul]; exact .rfl)

lemma sourceA :
    Quote s.c s.ε s.G true (L.sourceA w) (L.sourceA w') 1 := by
  let := FiniteDimensional.complete ℝ A
  have hh := (s.jang_price.pair r.xp.bound).smooth .rfl L.cdh
  exact (hh.ap (r.a.pair r.q) one_boost).trans (by simp only [one_mul]; exact .rfl)

lemma R : Quote s.c s.ε (boost s.G) false (L.Rj w) (L.Rj w') 1 := by
  let := FiniteDimensional.complete ℝ A
  exact r.slot.smooth one_boost L.cdR

lemma RP (h : L.Good) : Quote s.c s.ε (boost s.G) false (L.RP w) (L.RP w') s.X :=
  (h.coupling_prices one_boost r.slot (s.jx_price.grow one_boost)).1

lemma SR (h : L.Good) : Quote s.c s.ε (boost s.G) false (L.SR w) (L.SR w') s.X :=
  (h.coupling_prices one_boost r.slot (s.jx_price.grow one_boost)).2

lemma pp [CompleteSpace W] (h : L.Good) (i : Option Axis) :
    Quote s.c s.ε (boost s.U) true (L.shape.pp (L.Kj w i)) (L.shape.pp (L.Kj w' i)) s.y := by
  have he (v : Wave d P W A) [UIdx] (z : d.zone.Loc) :
      L.shape.pp (L.Kj v i) z = L.PP i (ang z, (x z, v.p z), L.deep v z) := by
    change L.PP i (ang z, (x z, v.p z), L.drop (v.a z)) = _
    rw [h.splitPP i (Law.ang_unit z), h.split_drop]
    rfl
  have hp := r.xp.grow (show 1 ≲ boost s.U from one_boost)
  have hs := (s.jang_price.grow one_boost).pair (hp.pair (r.deep.trans r.upper)).bound
  have hy : s.X * 1 ≲ s.y := by simpa only [mul_one] using r.lower
  have hu := ((s.jx_price.bilin hp (.lsmul ℝ ℝ) one_boost).trans hy).pair r.deep
  exact (h.factorPP i).prices one_boost hs hu
    (fun z => ⟨Law.ang_unit z, he _ z, rfl⟩) (fun z => ⟨Law.ang_unit z, he _ z, rfl⟩)

end Rates
end Market

lemma x_gate {X : Hy ℝ} (h : X ≺ 1) : Ev (X ≤ 1/8) := by
  filter_upwards [h.lt_mul (show (0:ℝ) < 1/8 from by positivity)] with i hi
  exact (le_abs_self _).trans (by simpa only [abs_one, mul_one] using hi.le)

/-! ## All-point coefficient test for energy -/

lemma Law.Pair.coeff
    [FiniteDimensional ℝ P] [FiniteDimensional ℝ A] [CompleteSpace W]
    {N : ℕ} {ε : Hy ℝ} {t : d.Time} (hp : L.Pair w w' N ε false t)
    (z : ∀ [UIdx], d.zone.Loc) (ht : Ev (z.val 0 ≤ t.val)) (hx : x z ≺ 1) (i : Axis) :
    Ev (L.shape.Sym (L.Kj w (some i) z)) ∧ ‖L.Kj w (some i) z‖ ≺ 1 := by
  refine ⟨Ev.of_forall (hp.good.symK i _), ?_⟩
  have hx' : ZCap z (N-15) true d.jx 1 :=
    (d.jx_cap z _).trans_rel hx.little
  have ha : ZCap z (N-15) true (L.basic w) 1 := by
    have hd : ZCap z (N-15) true (L.basic (w-w')) 1 :=
      (hp.peak z ht (x_gate hx)).trans_rel hp.tiny
    simpa only [basic_sub, sub_add_cancel] using hd.add (hp.peak' z ht (x_gate hx))
  have hq : ZCap z (N-15) true w.p 1 := by
    have hd : ZCap z (N-15) true (w-w').p 1 := (hp.param.p _ z ht).trans_rel hp.tiny
    simpa only [Wave.sub_p, sub_add_cancel] using hd.add (hp.param'.p _ z ht)
  have hk := hp.good.K_prices (c := .flat d.vec z (N-15)) (ε := ε) (w := w) (w' := w)
    .rfl (Cap.bill (d.jang_pcap z (N-15)).zcap).quote
    (Cap.bill ((hx'.pair hq).pair ha)).quote (some i)
  exact little_one_iff.mp hk.left.lo.val

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far
