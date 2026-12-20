module
public import OAI.NumberTheory.BSD.C11.D.Joint.Lattice
public import OAI.NumberTheory.BSD.C11.E.Harvest.Walk.Average
public import OAI.NumberTheory.BSD.C11.C.Lift.RawTagLaw
public import OAI.NumberTheory.BSD.C11.E.Harvest.LexCell
public import OAI.NumberTheory.BSD.Prob.Degree.Law
public import OAI.NumberTheory.BSD.Prob.Law.Square
public import OAI.NumberTheory.BSD.C11.E.Harvest.Walk.Seed
public import OAI.NumberTheory.BSD.C05.Flags.Basic
public import OAI.NumberTheory.BSD.Cat.Grid.DegDefs
public import Mathlib.Data.Sigma.Order

/-!
# Adaptive lexicographic slicing of grids

Append another factor, grading it differently depending on the grade of
the first factor.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.BSD.Grading

variable {L M P : Type*} [RankLat L] [RankLat M] [RankLat P]
  (g : Grading L) (R : Rect L M P) (h : g.I → Grading M)

/-- Adaptive appending, for a rectangle grid. -/
def lex : Grading P where
  I := Σₗ i, (h i).I
  fintype := inferInstanceAs (Fintype (Σ i, (h i).I))
  lo := fun ⟨i,j⟩ => R.corner (g.lo i) (g.hi i) ((h i).lo j) ⊤
  hi := fun ⟨i,j⟩ => R.corner (g.lo i) (g.hi i) ((h i).hi j) ⊤
  le := fun ⟨i,j⟩ => R.corner_mono le_rfl le_rfl ((h i).le j) le_rfl
  before := by
    rintro ⟨i,j⟩ ⟨k,l⟩ lt
    cases lt with
    | left _ _ lt =>
      exact (R.corner_le_box (g.le i) le_top).trans
        ((R.box_mono (g.before lt) le_rfl).trans le_sup_left)
    | right _ _ lt =>
      exact R.corner_mono le_rfl le_rfl ((h _).before lt) le_rfl
  tele f := by
    change ∑ p : Σ i, (h i).I, _ = _
    rw [Fintype.sum_sigma]
    calc
      _ = ∑ i, (f (R.left (g.hi i)) - f (R.left (g.lo i))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have m : R.left (g.lo i) ≤ R.left (g.hi i) := by
          simpa using R.box_mono (g.le i) (le_refl ⊤)
        simpa [Rect.corner, sup_eq_right.mpr m] using
          (h i).tele fun x => f (R.corner (g.lo i) (g.hi i) x ⊤)
      _ = _ := by simpa using g.tele fun x => f (R.left x)

theorem sum_lex {A : Type*} [AddCommMonoid A] (f : (g.lex R h).I → A) :
    ∑ p, f p = ∑ i, ∑ j, f ⟨i,j⟩ := Fintype.sum_sigma (α := fun i => (h i).I) f

theorem len_lex (i : g.I) (j : (h i).I) :
    len ((g.lex R h).hi ⟨i,j⟩) - len ((g.lex R h).lo ⟨i,j⟩) =
      (len (g.hi i) - len (g.lo i)) *
        (len ((h i).hi j) - len ((h i).lo j)) := by
  dsimp [lex]
  rw [R.len_corner (g.le i) le_top, R.len_corner (g.le i) le_top]
  ring

end OAI.NumberTheory.BSD.Grading

namespace OAI.NumberTheory.BSD.C11.E

open Walk

/-- A grading with proposed means and budgets. -/
structure Furrow (L : Type*) [RankLat L] extends Grading L where
  vol : total L = 1
  z : I → Mark
  h : Fin 2 → ℝ
  d : (Fin 2 → ℤ) → ℝ
  e : Vec → Vec → ℝ

namespace Furrow

variable {L M P : Type*} [RankLat L] [RankLat M] [RankLat P]
  (s : Furrow L)

def p (i : s.I) : ℝ := len (s.hi i) - len (s.lo i)

lemma nonneg (i : s.I) : 0 ≤ s.p i :=
  sub_nonneg_of_le (len_mono (s.le i))

lemma sum_p : ∑ i, s.p i = 1 := by
  simpa [p, ← s.vol] using s.tele len

lemma exists_cell : Nonempty s.I := by
  by_contra! h
  simpa using s.sum_p

def pack : Pack where
  I := s.I
  p := s.p
  nonneg := s.nonneg
  sum_p := s.sum_p
  z := s.z
  h := s.h
  d := s.d
  e := s.e

def step (δ c : ℝ) (r : Dir) : Furrow L :=
  let p := s.pack.step δ c r
  { s with z := p.z, h := p.h, d := p.d, e := p.e }

lemma step_pack (δ c : ℝ) (r : Dir) :
    (s.step δ c r).pack = s.pack.step δ c r := rfl

variable (R : Rect L M P) (t : s.I → Furrow M)

def append : Furrow P where
  toGrading := s.lex R (fun i => (t i).toGrading)
  vol := by
    obtain ⟨i⟩ := s.exists_cell
    have e : total P = total L * total M := by simpa using R.len_box ⊤ ⊤
    rw [e, s.vol, (t i).vol, one_mul]
  z := fun ⟨i,j⟩ => s.z i + (t i).z j
  h k := s.h k + ∑ i, s.p i * (t i).h k
  d w := s.d w + ∑ i, s.p i * (t i).d w
  e x y := s.e x y + ∑ i, s.p i * (t i).e x y

lemma sum_append {A : Type*} [AddCommMonoid A] (f : (s.append R t).I → A) :
    ∑ k, f k = ∑ i, ∑ j, f ⟨i,j⟩ :=
  s.sum_lex R (fun i => (t i).toGrading) f

lemma p_append (i : s.I) (j : (t i).I) :
    (s.append R t).p ⟨i,j⟩ = s.p i * (t i).p j :=
  s.len_lex R (fun i => (t i).toGrading) i j

lemma e_append (x y : Vec) (c : ℝ) (h : ∀ i, (t i).e x y = c) :
    (s.append R t).e x y = s.e x y + c := by
  dsimp [append]
  simp_rw [h, ← Finset.sum_mul, s.sum_p, one_mul]

/-- Budget inequality for either additive expense (arithmetic or
section), with each expected total bounded by the budget times a factor
depending on the probe. -/
lemma cost_append (cs : s.I → ℝ) (ct : ∀ i, (t i).I → ℝ)
    {c : (s.append R t).I → ℝ}
    (cost : ∀ i j, c ⟨i,j⟩ = cs i * (t i).p j + s.p i * ct i j)
    {F bs : ℝ} {bt : s.I → ℝ}
    (hs : ∑ i, cs i ≤ F * bs)
    (ht : ∀ i, ∑ j, ct i j ≤ F * bt i) :
    ∑ k, c k ≤ F * (bs + ∑ i, s.p i * bt i) := by
  rw [s.sum_append, mul_add]
  simp_rw [cost, Finset.sum_add_distrib, ← Finset.mul_sum, sum_p, mul_one]
  apply add_le_add hs
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm F]
  exact mul_le_mul_of_nonneg_left (ht i) (s.nonneg i)

lemma av_append (f : Mark → ℝ) :
    (s.append R t).pack.av f = ∑ i, s.p i * (t i).pack.av (fun z => f (s.z i + z)) := by
  change ∑ k, (s.append R t).p k * _ = _
  rw [s.sum_append]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pack.av, Finset.mul_sum]
  simp_rw [p_append, mul_assoc]
  rfl

lemma app {A B : Pack} {ok : Mark → Bool}
    (ht : ∀ i, (t i).pack = if ok (s.z i) then A else B) :
    s.pack.App ok A B (s.append R t).pack where
  law f := by
    rw [s.av_append]
    simp_rw [ht]
    rfl
  h k := by
    change s.h k + ∑ i, s.p i * (t i).pack.h k = _
    simp_rw [ht]
    rfl
  d w := by
    change s.d w + ∑ i, s.p i * (t i).pack.d w = _
    simp_rw [ht]
    rfl
  e x y := by
    change s.e x y + ∑ i, s.p i * (t i).pack.e x y = _
    simp_rw [ht]
    rfl

end Furrow

namespace Walk

open scoped Matrix

lemma quad_turnMat (r : Dir) (t : Mat) (w : Fin 2 → ℤ) :
    (turnMat r t).quad (rvec w) = t.quad (rvec (turn r *ᵥ w)) := by
  cases r with
  | none => simp [turnMat, turn]
  | some i =>
    simp [turnMat, turn, Herm.quad_eq, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      rvec_apply, axis, Matrix.vecMulVec]
    ring

lemma quad_read (t : Mat) (x y : Vec) :
    t.quad (x+y) - t.quad (x-y) = 4 * (x ⬝ᵥ t.mat *ᵥ y) := by
  have e : y ⬝ᵥ t.mat *ᵥ x = x ⬝ᵥ t.mat *ᵥ y := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, t.symm 1 0]
    ring
  simp only [Herm.quad_eq, star_trivial, Matrix.mulVec_add, Matrix.mulVec_sub,
    add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub, e]
  ring

def unitZ (i : Fin 2) : Fin 2 → ℤ := Pi.single i 1

lemma entry_via_quad (t : Mat) (i j : Fin 2) :
    t i j = (t.quad (rvec (unitZ i + unitZ j)) - t.quad (rvec (unitZ i - unitZ j)))/4 := by
  rw [rvec_add, rvec_sub, quad_read]
  simp [unitZ, rvec_single]

lemma mat_ext_z {t u : Mat} (h : ∀ w, t.quad (rvec w) = u.quad (rvec w)) : t = u := by
  ext i j
  rw [entry_via_quad t, entry_via_quad u, h, h]

lemma mat_ext {t u : Mat} (h : ∀ w, t.quad w = u.quad w) : t = u :=
  mat_ext_z (fun _ => h _)

lemma Pack.centered_of_av {P : Pack}
    (h : ∀ x, P.av (fun z => z.1.quad x) = 0)
    (t : ∀ w, P.av (fun z => z.2.quad (rvec w)) = 0) :
    P.Centered := by
  unfold Pack.Centered
  apply Prod.ext
  · apply mat_ext
    intro x
    change gSide (quad x) (∑ i, P.p i • P.z i) = gSide (quad x) 0
    simp only [map_sum, map_smul, map_zero]
    exact h x
  · apply mat_ext_z
    intro w
    change tSide (quad (rvec w)) (∑ i, P.p i • P.z i) = tSide (quad (rvec w)) 0
    simp only [map_sum, map_smul, map_zero]
    exact t w

end Walk
end OAI.NumberTheory.BSD.C11.E

/-!
## Carrying interval laws through adaptive steps

To a Furrow at a given probe is assigned a law per cell. The law must
match the proposed score mean, and the total within-cell variance has
a budget. Adjacent factors contributing additively to the score combine
by convolution.
-/

namespace OAI.NumberTheory.BSD.C11.E

open Walk HeckeWeil.AR
open Filter Topology
open scoped Matrix

namespace Furrow

variable {L M P : Type*} [RankLat L] [RankLat M] [RankLat P]

/-- Mass and proposed mean of interval laws, and finiteness of variance. -/
structure Pays (s : Furrow L) (d : s.I → Law) (f : Mark →ₗ[ℝ] ℝ) : Prop where
  mass (i) : (d i).mass = s.p i
  mean (i) : (d i).mean = s.p i * f (s.z i)
  sq (i) : (d i).Sq

variable {s : Furrow L} {d : s.I → Law} {f : Mark →ₗ[ℝ] ℝ}

set_option backward.isDefEq.respectTransparency false in
theorem Pays.step (u : s.Pays d f) {δ c} {r} {g : Mark →ₗ[ℝ] ℝ}
    (scale : ∀ z, g (scaled δ c r z) = f z) : (s.step δ c r).Pays d g where
  mass := u.mass
  mean i := by
    change (d i).mean = s.p i * g (scaled δ c r (s.z i))
    rw [scale, u.mean]
  sq := u.sq

section Append
variable {R : Rect L M P} {t : s.I → Furrow M} {b : ∀ i, (t i).I → Law}
  {e : (s.append R t).I → Law}

theorem Pays.append (u : s.Pays d f) (v : ∀ i, (t i).Pays (b i) f)
    (conv : ∀ i j, e ⟨i,j⟩ = d i * b i j) :
    (s.append R t).Pays e f where
  mass := by
    rintro ⟨i,j⟩
    rw [conv, Law.mass_mul, u.mass, (v i).mass, p_append]
  mean := by
    rintro ⟨i,j⟩
    rw [conv, Law.mean_mul, u.mean, (v i).mean, u.mass, (v i).mass, p_append]
    change _ = _ * f (s.z i + (t i).z j)
    rw [map_add]
    ring
  sq := by
    rintro ⟨i,j⟩
    rw [conv]
    exact (u.sq i).mul ((v i).sq j)

theorem Pays.budget (u : s.Pays d f) (v : ∀ i, (t i).Pays (b i) f)
    (conv : ∀ i j, e ⟨i,j⟩ = d i * b i j)
    {F bs : ℝ} {bt : s.I → ℝ}
    (hs : ∑ i, (d i).variance ≤ F * bs)
    (ht : ∀ i, ∑ j, (b i j).variance ≤ F * bt i) :
    ∑ k, (e k).variance ≤ F * (bs + ∑ i, s.p i * bt i) := by
  refine cost_append s R t _ _ ?_ hs ht
  intro i j
  rw [conv, Law.variance_mul (u.sq i) ((v i).sq j), u.mass, (v i).mass]

end Append

theorem Pays.av_eq (u : s.Pays d f) :
    s.pack.av f = ∑ i, (d i).mean := by
  simp_rw [u.mean]
  rfl

lemma Pays.weighted (u : s.Pays d f) (i : s.I) (φ : ℝ → ℝ) :
    (d i).mass * φ (d i).avg = s.p i * φ (f (s.z i)) := by
  rw [u.mass]
  by_cases h : s.p i = 0
  · simp [h]
  rw [Law.avg, u.mean, u.mass, mul_div_cancel_left₀ _ h]

theorem Pays.second (u : s.Pays d f) :
    ∑ i, (d i).second = (∑ i, (d i).variance) + s.pack.av (fun z => f z ^ 2) := by
  simp_rw [Law.second_eq (u.sq _), fun i => u.weighted i (· ^ 2), Finset.sum_add_distrib]
  rfl

lemma Pays.call (u : s.Pays d f) (strike : Mark → ℝ) :
    (∑ i, (d i).call (strike (s.z i))) ^ 2 ≤
      (∑ i, (d i).variance) + s.pack.av (fun z => (f z - strike z)^2) := by
  let l i := (d i).shift (- strike (s.z i))
  let t := ∑ i, l i
  have hs i : (l i).Sq := (u.sq i).shift _
  have m : t.mass = 1 := by simp [t, l, Law.mass_sum, u.mass, s.sum_p]
  calc
    _ = t.call 0 ^ 2 := by simp [t, Law.call_sum, l]
    _ ≤ t.absMean ^ 2 := by
      rw [Law.absMean_eq]
      exact pow_le_pow_left₀ (t.call_nonneg 0) (le_add_of_nonneg_right (t.put_nonneg 0)) _
    _ ≤ t.mass * t.second :=
      Law.absMean_sq_le_second ((Law.sq_sum ..).mpr fun i _ => hs i)

    _ = _ := by
      rw [m, one_mul, Law.second_sum (fun i _ => hs i)]
      dsimp [l]
      simp_rw [Law.second_shift_eq (u.sq _), Finset.sum_add_distrib]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ =>
        u.weighted i (fun x => (x - strike (s.z i))^2))

lemma zipAv (c : ℝ) (φ : Mark → ℝ) :
    c * s.pack.av φ = s.pack.av (fun z => c * φ z) := by
  rw [Pack.av, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => mul_left_comm c _ _)

lemma Pays.call_scaled {b : ℝ} (u : s.Pays d (b^2 • f)) (hb : 0 < b) (strike : Mark → ℝ)
    {cost : ℝ} (hc : ∑ i, (d i).variance ≤ b^4 * cost) :
    ((∑ i, (d i).call (b^2 * strike (s.z i))) / b^2)^2 ≤
      cost + s.pack.av (fun z => (f z - strike z)^2) := by
  rw [div_pow, ← pow_mul, show 2 * 2 = 4 from rfl, div_le_iff₀' (by positivity : 0 < b^4)]
  refine (u.call (fun z => b^2 * strike z)).trans ?_
  rw [mul_add, zipAv]
  refine add_le_add hc (le_of_eq (congrArg s.pack.av (funext fun z => ?_)))
  change (b^2 * f z - b^2 * strike z)^2 = _
  ring

end Furrow
end OAI.NumberTheory.BSD.C11.E

/-!
## Sharing a budget between filtrations

Suppose we may bound the arithmetic energies after either filtration
by the first one. If the first has calibrated Euler and small residual
energy, the second only needs to match its covariance (all asymptotic).
-/

namespace OAI.NumberTheory.BSD.C11.E

open Walk HeckeWeil.AR
open Filter Topology
open scoped Matrix

namespace Walk

def unit (i : Fin 2) : Vec := Pi.single i 1

namespace Pack

def cov (P : Pack) (x y : Vec) : ℝ :=
  P.av (fun z => z.1.quad x * z.1.quad y)

lemma cov_diag (P : Pack) (x) :
    P.cov x x = P.av (fun z => z.1.quad x ^ 2) := by simp [cov, sq]

lemma fee_diag (P : Pack) (β x) :
    P.test β (.fee x x) = P.e x x - (1-β) * P.cov x x := by
  rw [test, cov_diag, ← P.av_mul]
  congr 1
  refine P.congr fun z _ => ?_
  simp only [bill, Herm.quad_eq, star_trivial]
  ring

lemma fee_cov (P : Pack) (β x y) :
    P.test β (.fee x y) = P.e x y - P.cov x y + (β/16) *
      (P.cov (x+y) (x+y) + P.cov (x-y) (x-y) - 2 * P.cov (x+y) (x-y)) := by
  rw [test, sub_add]
  congr 1
  unfold cov
  rw [← P.av_add, ← P.av_mul 2, ← P.av_sub, ← P.av_mul, ← P.av_sub]
  refine P.congr fun z _ => ?_
  have h : x ⬝ᵥ z.1.mat *ᵥ y = (z.1.quad (x+y) - z.1.quad (x-y)) / 4 := by
    rw [quad_read]
    ring
  rw [bill, h]
  ring

def Backed (P : Pack) (β : ℝ) (capital : Fin 2 → ℝ) : Prop :=
  ∀ i, P.h i = (capital i - P.e (unit i) (unit i)) / β - P.cov (unit i) (unit i)

lemma Backed.h {P : Pack} {β : ℝ} {capital} (h : P.Backed β capital)
    (hb : 0 < β) (i) :
    P.h i = ((capital i - P.cov (unit i) (unit i)) - P.test β (.fee (unit i) (unit i))) / β := by
  rw [h i, fee_diag]
  field_simp
  ring

end Pack

structure Pulse (β : ℝ) (capital : ℕ → Fin 2 → ℝ) (P : ℕ → Pack) : Prop where
  calib (x y) : Tendsto (fun n => (P n).test β (.fee x y)) atTop (𝓝 0)
  tight (x : Vec) : ∃ b, ∀ᶠ n in atTop, (P n).cov x x ≤ b
  residual (i) :
    Tendsto (fun n => capital n i - (P n).cov (unit i) (unit i)) atTop (𝓝 0)


variable {β : ℝ} {capital : ℕ → Fin 2 → ℝ} {P Q : ℕ → Pack}

theorem Pulse.transfer (h : Pulse β capital P)
    (e : ∀ n, (P n).e = (Q n).e)
    (cov : ∀ x y, Tendsto (fun n => (P n).cov x y - (Q n).cov x y) atTop (𝓝 0)) :
    Pulse β capital Q where
  calib x y := by
    have t := ((h.calib x y).add (cov x y)).sub
      ((((cov (x+y) (x+y)).add (cov (x-y) (x-y))).sub
        ((cov (x+y) (x-y)).const_mul 2)).const_mul (β/16))
    simp only [add_zero, sub_zero, mul_zero] at t
    refine t.congr fun n => ?_
    rw [Pack.fee_cov, Pack.fee_cov, e]
    ring
  tight x := by
    obtain ⟨b, hb⟩ := h.tight x
    use b + 1
    filter_upwards [hb, (cov x x).eventually (lt_mem_nhds (by norm_num : (-1:ℝ) < 0))] with n hi lo
    change -1 < _ at lo
    linarith only [hi, lo]
  residual i := by
    simpa using (h.residual i).add (cov (unit i) (unit i))

theorem Pulse.clean (h : Pulse β capital P)
    (hb : 0 < β)
    (backed : ∀ n, (P n).Backed β (capital n))
    (center : ∀ n, (P n).Centered)
    (small : ∀ w, Tendsto (fun n => (P n).d w) atTop (𝓝 0)) :
    Clean β P where
  center := center
  calib := h.calib
  tight x := by simpa only [Pack.cov_diag] using h.tight x

  small_d := small
  small_h i := by
    simp_rw [fun n => (backed n).h hb i]
    simpa using ((h.residual i).sub (h.calib (unit i) (unit i))).div_const β

end Walk
end OAI.NumberTheory.BSD.C11.E

/-!
## Section degrees through adaptive steps

On this side probes must be integral and the actual test is larger
by a denominator B than the normalized plane probe. The degree at
each probe is separate: the invariant uses no homogeneity in probes.
-/

namespace OAI.NumberTheory.BSD.C11.E

open Walk HeckeWeil.AR
open Filter Topology
open scoped Matrix

abbrev VecZ := Fin 2 → ℤ

variable {L M P : Type*} [RankLat L] [RankLat M] [RankLat P]

def between (g : Grading L) (d : Degree L) (i : g.I) : Law :=
  d.lawBetween (g.lo i) (g.hi i)

/-- Interval estimates at integral plane probes. -/
structure SoundD (s : Furrow L) (B : ℕ) (d : VecZ → Degree L) : Prop where
  lo (w i) : (d w).reg (s.lo i)
  hi (w i) : (d w).reg (s.hi i)
  pays (w) : s.Pays (between s.toGrading (d w)) ((B:ℝ)^2 • tSide (quad (rvec w)))
  var_le (w) :
    ∑ i, (between s.toGrading (d w) i).variance ≤ (B:ℝ)^4 * s.d w

namespace SoundD

variable {s : Furrow L} {B : ℕ} {d : VecZ → Degree L}

theorem step (h : SoundD s B d) {N : ℕ} (hN : 0 < N) (c : ℝ) (r : Dir) :
    SoundD (s.step (N:ℝ)⁻¹ c r) (B * N) (fun w => d (turn r *ᵥ w)) where
  lo _ := h.lo _
  hi _ := h.hi _

  pays w := (h.pays _).step (by
    intro z
    change ((B*N:ℕ) : ℝ)^2 * quad (rvec w) ((N:ℝ)⁻¹^2 • turnMat r z.2) =
      (B:ℝ)^2 * z.2.quad _
    rw [map_smul, smul_eq_mul, ← quad_turnMat r, Nat.cast_mul]
    change _ = _ * quad (rvec w) (turnMat r z.2)
    field_simp)
  var_le w := (h.var_le (turn r *ᵥ w)).trans_eq (by
    change _ = _ * ((N:ℝ)⁻¹^4 * s.d (turn r *ᵥ w))
    rw [Nat.cast_mul]
    field_simp)

theorem append (h : SoundD s B d) {R : Rect L M P} {t : s.I → Furrow M}
    {e : VecZ → Degree M} {f : VecZ → Degree P}
    (k : ∀ i, SoundD (t i) B e)
    (g : ∀ w, R.Grid (d w) (e w) (f w))
    (hc : ∀ w, R.CellConv (d w) (e w) (f w)) :
    SoundD (s.append R t) B f := by
  have conv (w i j) :
      between (s.append R t).toGrading (f w) ⟨i,j⟩ =
      between s.toGrading (d w) i * between (t i).toGrading (e w) j :=
    (hc w).lex_cell (g w) (s.le i) ((t i).le j)
      (h.lo w i) (h.hi w i) ((k i).lo w j) ((k i).hi w j)
  constructor
  · rintro w ⟨i,j⟩
    exact (g w).reg_corner (h.lo w i) (h.hi w i) ((k i).lo w j) (e w).reg_top
  · rintro w ⟨i,j⟩
    exact (g w).reg_corner (h.lo w i) (h.hi w i) ((k i).hi w j) (e w).reg_top
  · intro w
    exact (h.pays w).append (fun i => (k i).pays w) (conv w)
  · intro w
    exact (h.pays w).budget (fun i => (k i).pays w) (conv w)
      (h.var_le w) (fun i => (k i).var_le w)

lemma call (h : SoundD s B d) (hb : 0 < B) (w : VecZ)
    (hd : (d w).Closed) :
    ((∑ i, (d w).callBetween (s.lo i) (s.hi i)
      ((B:ℝ)^2 * (nearest (s.z i).2).quad (rvec w))) / (B:ℝ)^2)^2 ≤
    s.d w + s.pack.av (fun z => (z.2.quad (rvec w) - (nearest z.2).quad (rvec w))^2) := by
  simp_rw [← hd.call_lawBetween (h.lo w _) (s.le _) (h.hi w _)]
  exact (h.pays w).call_scaled (by exact_mod_cast hb)
    (fun z => (nearest z.2).quad (rvec w)) (h.var_le w)

lemma centered (h : SoundD s B d) (hb : 0 < B) (w : VecZ)
    (hd : (d w).Closed) (top : (d w).d ⊤ = 0) :
    s.pack.av (fun z => z.2.quad (rvec w)) = 0 := by
  apply (mul_eq_zero.mp _).resolve_left (by positivity : (B:ℝ)^2 ≠ 0)
  rw [Furrow.zipAv]
  exact (h.pays w).av_eq.trans (by
    unfold between
    simp_rw [hd.mean_lawBetween (h.lo w _) (s.le _) (h.hi w _)]
    rw [s.tele, top]
    simp)

end SoundD
end OAI.NumberTheory.BSD.C11.E

/-!
## Extracting calibration from walk
-/

namespace OAI.NumberTheory.BSD.C11.E

open Walk HeckeWeil.AR
open Filter Topology
open scoped Matrix

lemma retag {I : Type*} {L : I → Type*} [∀ i, Fintype (L i)]
    {u v : Filter I} {a : ℝ} {p p' : ∀ i, L i → ℝ} {t t' : ∀ i, L i → Tag}
    (h : RawTagLaw u a p t) (hv : v ≤ u)
    (mass : ∀ i j, p' i j = p i j)
    (tag : ∀ i j, p i j ≠ 0 → t' i j = t i j) :
    RawTagLaw v a p' t' := by
  have e (f : Tag → ℝ) (i : I) :
      ∑ j, p' i j * f (t' i j) = ∑ j, p i j * f (t i j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mass]
    by_cases z : p i j = 0
    · simp [z]
    rw [tag i j z]
  constructor
  · intro i
    refine Eq.trans ?_ (h.mean_g i)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mass]
    by_cases z : p i j = 0
    · simp [z]
    rw [tag i j z]
  · intro k l
    simp_rw [e (fun z => (z.g k l)^4)]
    exact h.fourth k l
  · intro k l
    simp_rw [e (fun z => z.T k l)]
    exact (h.mean_T k l).mono_left hv
  · simp_rw [e (fun z => z.T.det)]
    exact h.mean_det.mono_left hv

  · intro x y
    simp_rw [e (fun z => z.g.quad x * z.T.quad y)]
    exact (h.cross x y).mono_left hv

namespace Walk

def Pack.tag (P : Pack) (j : P.I) : Tag := ((P.z j).1, nearest (P.z j).2)

theorem Success.tag {P : ℕ → Pack} {a β} (h : Success β a P) :
    RawTagLaw atTop a (fun n => (P n).p) (fun n => (P n).tag) where
  mean_g n := by
    have := congrArg (LinearMap.fst ℝ Mat Mat) (h.center n)
    simp only [map_sum, map_smul, map_zero] at this
    exact this
  fourth k l := by
    obtain ⟨b, hb⟩ := h.fourth
    exact ⟨b, fun n => hb n k l⟩
  mean_T := h.mean
  mean_det := h.det
  cross := h.mix

end Walk
end OAI.NumberTheory.BSD.C11.E
