module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Counter.Tower.Fountain

/-!
# Comparing the rotation diagnostics

Use the shaft equation of `Geod`, normalized by glider units.
This file studies perturbations of the diagnostics furnished
by this equation, in pure two-by-two terms.

* algebra for a sampled feed (Gram, Gram-rate, basis change)
  and state vector (coefficients);
* stability down the interval. A small error along an
  existing solution suffices; the propagator has an ordinary-real
  bound. Use differential Gronwall, needing liftability just
  of state paths;
* in particular, preserve strict diagnostics under a mist-scale error.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Counter.Tower

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal throughout; use standing assumptions also for ancillary lemmas.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open ZoomCalc Ultra Geod DSL T.Glide
open ZoomCalc.Cart hiding uIcc
open scoped Matrix

-- Faster synthesizer paths

attribute [local instance 1001] AddCommGroup.toAddCommMonoid DivisionSemiring.toSemiring

open Filter Set Meter

variable [Request] [Design] [Forecast] [Block] [T.Ridge] [Loop] [Cap] [Zoom]
variable [GenericTheory] [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] [ElemTheory]
variable [SolveTheory] [Geod.Theory] [J.PlaneTheory]

section
namespace Feed

variable (z : Feed) (x : Vec2 K)

/-- Shaft equation in unit time. -/
def rhs : Vec2 K :=
  z.1⁻¹ *ᵥ ![x 1, -x 0]

def shift : Mat2 K :=
  !![1,x 0;0,x 1]

def slide : Mat2 K :=
  !![0,(z.rhs x) 0;0,(z.rhs x) 1]

def gram : Mat2 K :=
  mix (shift x) z.1

def rate : Mat2 K :=
  let P := shift x
  let D := z.slide x
  Dᵀ * z.1 * P + Pᵀ * z.2.1 * P + Pᵀ * z.1 * D

def form : Mat2 K :=
  mix z.2.2 (z.gram x)

def change : Mat2 K :=
  mix z.2.2 (z.rate x)

def score : K :=
  Chirp.numerator (z.form x) (z.change x)

end Feed
end

section
namespace Feed

structure Light (M : Meter) (n : ℕ) (z : Feed) : Prop where
  ok : M.OK n z
  determinant : M.Box n z.1.det

/-- Guarantees on a sample. -/
structure Seal (M : Meter) (n : ℕ) (z : Feed) (x : Vec2 K) : Prop
    extends Light M n z where
  point : M.OK n x
  ratio : M.Box n (x 1)
  det : M.Box n (z.form x).det
  first : M.Box n (z.form x 0 0)
  spin : M.Box n (z.score x)

/-- Paired inputs. -/
structure Bond (M : Meter) (ε : K) (n : ℕ) (z z' : Feed) (x x' : Vec2 K) : Prop where
  both : M.Both ε n z z'
  left : M.Box n z.1.det
  right : M.Box n z'.1.det
  point : M.Both ε n x x'

variable {M : Meter} {ε : K} {n m : ℕ} {z z' : Feed} {x x' : Vec2 K}

theorem Light.up (h : Light M n z) (hn : n ≤ m := by decide) : Light M m z :=
  ⟨h.ok.up,h.determinant.up⟩

theorem Seal.up (h : Seal M n z x) (hn : n ≤ m := by decide) : Seal M m z x :=
  ⟨h.toLight.up hn,h.point.up,h.ratio.up,h.det.up,h.first.up,h.spin.up⟩

theorem Light.same (h : Light M n z) (k : M.OK n x) :
    Bond M 0 n z z x x :=
  ⟨h.ok.self,h.determinant,h.determinant,k.self⟩

theorem Light.op (h : Light M n z) (hx : M.O ε m x) :
    M.O ε (max n m + 40) (z.rhs x) := by
  have k : M.O ε m ![x 1, -x 0] :=
    .pi (by intro i; fin_cases i; exact hx.eval 1; exact (hx.eval 0).neg)
  exact ((h.ok.fst.mi h.determinant.mag).mv k).up (by rw [show Nat.factorial 2 = 2 by rfl]; omega)

theorem rhs_sub (z : Feed) (x x' : Vec2 K) :
    z.rhs (x-x') = z.rhs x - z.rhs x' := by
  unfold rhs
  rw [← Matrix.mulVec_sub]
  congr 1
  ext i
  fin_cases i <;> simp [sub_eq_add_neg,add_comm]

namespace Bond
variable (h : Bond M ε n z z' x x')
include h

theorem rhs : M.Both ε (n+40) (z.rhs x) (z'.rhs x') := by
  have k : M.Both ε n ![x 1,-x 0] ![x' 1,-x' 0] :=
    .pi (by intro i; fin_cases i; exact h.point.eval 1; exact (h.point.eval 0).neg)
  exact ((h.both.fst.mi h.left.mag h.right.mag).mv k).up (by rw [show Nat.factorial 2 = 2 by rfl]; omega)

theorem shift : M.Both ε n (Feed.shift x) (Feed.shift x') := by
  refine .matrix fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact (M.one.refl h.both.nn).up
  · exact h.point.eval 0
  · exact (M.ok_zero.refl h.both.nn).up
  · exact h.point.eval 1

theorem slide : M.Both ε (n+40) (z.slide x) (z'.slide x') := by
  refine .matrix fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact (M.ok_zero.refl h.both.nn).up
  · exact h.rhs.eval 0
  · exact (M.ok_zero.refl h.both.nn).up
  · exact h.rhs.eval 1

theorem gram : M.Both ε (n+10) (z.gram x) (z'.gram x') :=
  ((h.shift.transpose.mm h.both.fst).mm h.shift).up

theorem rate : M.Both ε (n+55) (z.rate x) (z'.rate x') := by
  have p := h.shift
  have d := h.slide
  have a := h.both.fst
  have u := ((d.transpose.mm a).mm p).pad (n+50)
  have v := ((p.transpose.mm h.both.snd.fst).mm p).pad (n+50)
  have w := ((p.transpose.mm a).mm d).pad (n+50)
  exact ((u.add v).add w).up

theorem form : M.Both ε (n+20) (z.form x) (z'.form x') :=
  ((h.both.snd.snd.transpose.mm h.gram).mm h.both.snd.snd).up

theorem change : M.Both ε (n+65) (z.change x) (z'.change x') :=
  ((h.both.snd.snd.transpose.mm h.rate).mm h.both.snd.snd).up

theorem score : M.Both ε (n+70) (z.score x) (z'.score x') :=
  (((h.form.entry 0 0).mul (h.change.entry 0 1)).sub
    ((h.form.entry 0 1).mul (h.change.entry 0 0))).up

end Bond
end Feed
end

open scoped KSolve

open Feed

/-- A path, time rescaled to the unit interval regardless of
duration and orientation. -/
structure Ticket where
  t : K
  f : K → Feed
  p : K → Vec2 K

def Ticket.der (a : Ticket) (u : K) : Vec2 K :=
  a.t • (a.f u).rhs (a.p u)

structure Runs (c : Tower) (a : Ticket) : Prop where
  time : c.R.OK 0 a.t
  start : a.p 0 = ![0,1]
  lifts : LiftsOn a.p (Icc 0 1)
  dif : ∀ {u}, u ∈ Icc 0 1 → HasDifZ a.p u 1 (a.der u)

def Wins (c : Tower) (n : ℕ) (a : Ticket) : Prop :=
  ∀ ⦃u⦄, u ∈ Icc 0 1 → Seal c.R n (a.f u) (a.p u)

structure Paired (c : Tower) (ε : K) (a b : Ticket) : Prop where
  small : ε ≤ 1
  time : c.M.Both ε 700 a.t b.t
  feed : ∀ {u}, u ∈ Icc 0 1 → c.M.Both ε 700 (a.f u) (b.f u)

/-! ## Gronwall step -/

section
open scoped KArith
variable (c : Tower)

private def rms (δ : K) (x : Vec2 K) :=
  x 0 * x 0 + x 1 * x 1 + δ^2

private theorem radius (δ : K) (x : Vec2 K) :
    ∃ r, rms δ x = r ^ 2 ∧ δ ≤ r ∧ size x ≤ r := by
  have a := sq_nonneg (x 0)
  have b := sq_nonneg (x 1)
  have d := sq_nonneg δ
  have p : 0 ≤ rms δ x := by unfold rms; karith [a,b,d]
  refine ⟨_,(K.sq_sqrt p).symm,le_of_sq_le_sq ?_ (K.sqrt_nonneg _),size_pi.mpr fun i => ?_⟩
  · rw [K.sq_sqrt p,rms]; karith [a,b]
  · refine le_of_sq_le_sq ?_ (K.sqrt_nonneg _)
    rw [K.sq_sqrt p,rms,size_k,sq_abs]
    fin_cases i <;> norm_num <;> karith [a,b,d]

private theorem growth {x : K → Vec2 K} {δ : K} (hd : 0 ≤ δ)
    (h0 : x 0 = 0) (hl : LiftsOn x (Icc 0 1))
    (test : ∀ u ∈ Icc 0 1, ∀ r, δ ≤ r → size (x u) ≤ r →
      ∃ v, HasDifZ x u 1 v ∧ c.R.O r 1200 v)
    {t : K} (ht : t ∈ Icc 0 1) :
    c.M.O δ 0 (x t) := by
  have ha := (c.R.pos _).le.trans (c.room 0)
  have hi : |∫ᶻ _ in 0..t, K.real c.A| ≤ K.real c.A := by
    rw [integralZ_const_boxZ,content_k,smul_eq_mul,sub_zero,abs_of_nonneg (mul_nonneg ht.1 ha)]
    exact mul_le_of_le_one_left ha ht.2
  have he : growthZ (fun _ => K.real c.A) 0 t ≤ c.M 0 :=
    (K.exp_le_exp (.real _) hi).trans ((K.exp_real _).trans_le c.capExp)
  have sub : Icc 0 t ⊆ Icc 0 1 := Icc_subset_Icc_right ht.2
  have lift : LiftsOn (fun u => rms δ (x u)) (Icc 0 1) :=
    (((hl.apply 0).mul (hl.apply 0)).add ((hl.apply 1).mul (hl.apply 1))).add (.const _)
  have z := gronwallZ_diff ht.1 (lift.mono sub) (.const _) (fun _ _ => ha)
    ((ExpOK.real _).of_le hi) (fun u hu => by
      obtain ⟨r,eq,hr,hx⟩ := radius δ (x u)
      obtain ⟨v,d,p⟩ := test u (sub (Ioo_subset_Icc_self hu)) r hr hx
      have ei (i) : c.R.O (r^2) 1201 (v i * x u i + x u i * v i) := by
        have b := size_pi.mp hx i
        rw [size_k] at b
        have m : c.R.O (r^2) 1200 (v i * x u i) := by
          apply Meter.of_abs
          rw [abs_mul,sq,← mul_assoc]
          exact mul_le_mul (p.eval i).abs b (abs_nonneg _)
            (mul_nonneg (c.R.pos _).le (hd.trans hr))
        rw [mul_comm (x u i)]
        exact m.add m
      refine ⟨_,(((d.apply 0).mul (d.apply 0)).add
        ((d.apply 1).mul (d.apply 1))).add (.const _),?_⟩
      rw [eq,add_zero]
      exact (le_abs_self _).trans (((ei 0).add (ei 1)).abs.trans
        (mul_le_mul_of_nonneg_right (c.room _) (sq_nonneg _))))
  obtain ⟨r,e,_,k⟩ := radius δ (x t)
  rw [e,h0,show rms δ 0 = δ ^ 2 by simp [rms]] at z
  refine k.trans (le_of_sq_le_sq (z.trans ?_) (mul_nonneg (c.M.pos _).le hd))
  rw [mul_comm (c.M 0),mul_pow]
  exact mul_le_mul_of_nonneg_left (he.trans (le_self_pow₀ (c.M.large _) (by decide))) (sq_nonneg _)

end

variable {c : Tower} {a b : Ticket} {ε : K}

theorem Paired.compare (h : c.Paired ε a b) (ha : c.Runs a) (hb : c.Runs b)
    (fa : ∀ ⦃u⦄, u ∈ Icc 0 1 → Light c.R 1000 (a.f u)) (fb : c.Wins 1000 b)
    {u} (hu : u ∈ Icc 0 1) :
    Bond c.M ε 1000 (a.f u) (b.f u) (a.p u) (b.p u) := by
  let k := c.change 1000
  let δ := c.M 800 * ε
  have err := c.growth (δ := δ) (mul_nonneg (c.M.pos _).le h.time.nn)
    (x := fun v => a.p v - b.p v)
    (by rw [ha.start,hb.start,sub_self]) (ha.lifts.sub hb.lifts)
    (fun v hv r hr hx => by
      refine ⟨_,(ha.dif hv).sub (hb.dif hv),?_⟩
      have g := ha.time.smul ((fa hv).op (c.R.unit hx))
      rw [rhs_sub,smul_sub] at g
      have bind : Bond c.M ε 700 (a.f v) (b.f v) (b.p v) (b.p v) := by
        exact ⟨h.feed hv, ((fa hv).determinant.weaker k).up, ((fb hv).determinant.weaker k).up,
          (((fb hv).point.weaker k).refl h.time.nn).up⟩
      exact (g.triangle (c.R.unit
        (((h.time.smul bind.rhs).gap.pad 800).bd.trans hr))).up)
    hu
  have gap : c.M.O ε 810 (a.p u - b.p u) := by
    refine err.bd.trans ?_
    dsimp only [δ]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((c.M.mul _ _).trans (c.M.mono (by decide))) h.time.nn
  exact ⟨(h.feed hu).up, ((fa hu).determinant.weaker k).up, ((fb hu).determinant.weaker k).up,
    (Both.of_gap ((fb hu).point.weaker k) gap h.small).up⟩

/-! ## Freezing preserves strictness -/

variable (c : Tower) {X : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]

private theorem mist_ok {x y : X} (hy : c.R.OK 500 y)
    (h : c.M.Both c.mist 1200 x y) :
    c.R.OK 1000 x := by
  have d := c.tiny c.mist_tiny h.gap
  exact (hy.plus_dist (c.R.small (d.trans (by ksolve (dial := c.dial) [])))).up

private theorem mist_box {x y} (hy : c.R.Box 500 y)
    (h : c.M.Both c.mist 1200 x y) :
    c.R.Box 1000 x :=
  (hy.perturb ((c.tiny_abs c.mist_tiny h.gap).trans
    ((c.tiny_le 0).trans (one_div_le_one_div_of_le (c.R.pos _) (c.change _))))).up

variable {c}

theorem Paired.preserve (h : c.Paired c.mist a b)
    (ha : c.Runs a) (hb : c.Runs b) (w : c.Wins 500 b) :
    c.Wins 1000 a := by
  have light (v) (hv : v ∈ Icc 0 1) : Light c.R 1000 (a.f v) :=
    ⟨c.mist_ok (w hv).ok (h.feed hv).up,
     c.mist_box (w hv).determinant (h.feed hv).fst.det.up⟩
  intro u hu
  have d := h.compare ha hb (fun {v} => light v) (fun _ hv => (w hv).up) hu
  exact ⟨light u hu,
    c.mist_ok (w hu).point d.point.up,
    c.mist_box (w hu).ratio (d.point.eval 1).up,
    c.mist_box (w hu).det d.form.det.up,
    c.mist_box (w hu).first (d.form.entry 0 0).up,
    c.mist_box (w hu).spin d.score.up⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Counter.Tower
