module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Kit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Price.ArchPrice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Assembly.Weld
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Radius.Radius


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Odd.Assembly
open P2 P4 P5 P5.Trial Log BSD.Bound
open Trip SharedCat
open Real

variable {I : Type}

structure Ready (u x y : I → ℝ) (b : I → Backdrop) (a v ε z : I → ℝ) : Prop where
  pair : ∀ i, x i ≠ y i
  pos : ∀ i, 0 < a i
  tolerance : ∀ i, 0 < ε i
  long : ∀ i, (b i).mass + a i ≤ z i
  bg : ExpLin u (fun i => (b i).size)
  cut : ExpLin u a
  back : ExpLin u (fun i => (a i)⁻¹)
  test : ExpLin u (fun i => exp (v i))
  aim : ExpLin u (fun i => (ε i)⁻¹)
  stop : ExpLin u z

abbrev goalpost (b : I → Backdrop) (a : I → ℝ) (i : I) := (b i).mass - a i

variable (R : Realization) [R.World] (T : Primary)

/-- Starting anywhere up to the prefix target, one short extension. -/
def Starter (κ : ℝ) : Prop :=
  ∀ {I : Type} {u x y : I → ℝ} {b : I → Backdrop} {a v ε p z : I → ℝ},
    Ready u x y b a v ε z → ExpLin u p → (∀ i, p i ≤ goalpost b a i) →
    Batch R T u x y b a v ε p (fun i => p i + κ * a i) z

lemma starter (lo : T.Low) : ∃ κ : ℝ, 0 < κ ∧ Starter R T κ := by
  obtain ⟨κ,hk,_,start⟩ := fountains R T lo
  refine ⟨κ,hk,?_⟩
  intro I u x y b a v ε p z ready hp h
  have w i : p i + a i ≤ (b i).mass := le_sub_iff_add_le.mp (h i)
  let j (i : I) : Pulse.Job :=
    { x := x i
      y := y i
      ne := ready.pair i
      b := b i
      a := a i
      v := v i
      ε := ε i
      ε_pos := ready.tolerance i
      p := p i
      z := z i
      pos := ready.pos i
      width := le_sub_iff_add_le'.mpr (w i)
      long := (w i).trans
        ((le_add_of_nonneg_right (ready.pos i).le).trans (ready.long i)) }
  have speed : Pulse.Job.Speed u j :=
    ⟨ready.bg, hp, ready.stop, ready.cut, ready.back, ready.test, ready.aim⟩
  obtain ⟨_,_,flow⟩ := start speed
  exact flow.batch

variable {R T} {κ : ℝ}

lemma Starter.iterate (start : Starter R T κ) (hk : 0 < κ)
    {u x y : I → ℝ} {b : I → Backdrop} {a v ε z : I → ℝ}
    (ready : Ready u x y b a v ε z)
    (n : ℕ) {p : I → ℝ} (hp : ExpLin u p) (h : ∀ i, p i ≤ goalpost b a i)
    (reach : ∀ i, goalpost b a i ≤ p i + (n+1 : ℝ) * (κ * a i)) :
    Batch R T u x y b a v (fun i => (n+1 : ℝ) * ε i) p (goalpost b a) z := by
  have t := (ExpLin.const u κ).mul ready.cut
  have target : ExpLin u (goalpost b a) :=
    (ready.bg.of_le' (fun _ => Backdrop.abs_mass_le _)).sub ready.cut
  induction n generalizing p with
  | zero =>
    simp only [Nat.cast_zero, zero_add, one_mul] at reach ⊢
    exact (start ready hp h).trim hp target (hp.add t) reach
  | succ n ih =>
    let q i := min (p i + κ * a i) (goalpost b a i)
    have hq : ExpLin u q := (hp.add t).min target
    have pq i : p i ≤ q i :=
      le_min (le_add_of_nonneg_right (mul_pos hk (ready.pos i)).le) (h i)
    have qb i : q i ≤ goalpost b a i := min_le_right ..
    have more i : goalpost b a i ≤ q i + (n+1 : ℝ) * (κ * a i) := by
      rw [← sub_le_iff_le_add]
      refine le_min ?_ (sub_le_self _ (mul_nonneg (by positivity)
        (mul_pos hk (ready.pos i)).le))
      have hi := reach i
      rw [Nat.cast_succ] at hi
      linarith
    have head := (start ready hp h).trim hp hq (hp.add t) (fun _ => min_le_left ..)
    refine (head.splice (ih hq qb more) ready.pos pq qb
      (fun i => (qb i).trans (sub_le_self _ (ready.pos i).le))
      hp hq target ready.stop).widen (fun i => ?_)
    rw [Nat.cast_succ]
    exact le_of_eq (by ring)

/-! ## One family and radius for a shape bound -/

variable (R T)

structure Show (B : ℝ) where
  u : ℝ
  x : ℝ
  y : ℝ
  v : ℝ
  b : Backdrop
  a : ℝ
  p : ℝ
  z : ℝ
  pair : x ≠ y
  test : exp v ≤ exp u
  fits : (R.kit T).Fits u b a p z
  pos : 0 < a
  wide : 2 * a ≤ b.mass - p
  upper : b.mass - p ≤ B * a
  long : b.mass + a ≤ z

variable {R T} {B : ℝ}

namespace Show

lemma low (s : Show R T B) : s.p ≤ s.b.mass - s.a := by
  linarith [s.wide, s.pos]

lemma high (s : Show R T B) {d : ℝ} (hd : B ≤ d * κ) :
    s.b.mass - s.a ≤ s.p + d * (κ * s.a) := by
  linarith [s.upper, s.pos, mul_le_mul_of_nonneg_right hd s.pos.le]

def ε (n : ℕ) (s : Show R T B) := exp (-s.u) / (n + 1)

variable (R T B)

lemma base : ExpLin (u (R := R) (T := T) (B := B)) (fun s => exp s.u) :=
  (Lin.refl _).exp

lemma ready (n : ℕ) :
    Ready (u (R := R) (T := T) (B := B)) x y b a v (ε n) z := by
  have e := base R T B
  refine ⟨pair, pos, fun s => by unfold ε; positivity, long,
    e.of_le' ?_, e.of_le' ?_, e.of_le' ?_, e.of_le' ?_, ?_, e.of_le' (fun s => s.fits.right)⟩
  · intro s
    rw [abs_of_nonneg ((abs_nonneg _).trans s.b.abs_mass_le)]
    exact s.fits.bg
  · intro s
    rw [abs_of_pos s.pos]
    exact s.fits.cutoff
  · intro s
    rw [abs_of_pos (inv_pos.mpr s.pos)]
    exact s.fits.inv
  · intro s
    rw [abs_of_pos (exp_pos _)]
    exact s.test
  · refine ((ExpLin.const _ (n+1 : ℝ)).mul e).congr (fun s => ?_)
    rw [ε, inv_div, exp_neg, div_inv_eq_mul]

lemma batch (lo : T.Low) :
    Batch R T (u (R := R) (T := T) (B := B)) x y b a v
      (fun s => exp (-s.u)) p (goalpost b a) z := by
  obtain ⟨κ,hk,start⟩ := starter R T lo
  obtain ⟨n,hn⟩ := exists_nat_gt (B/κ)
  have d : B ≤ (n+1 : ℝ) * κ := (div_le_iff₀ hk).mp (by linarith)
  refine (start.iterate hk (ready R T B n) n
    ((base R T B).of_le' (fun s => s.fits.left)) low (fun s => s.high d)).widen ?_
  intro s
  rw [ε, mul_div_cancel₀ _ (by positivity : (n+1 : ℝ) ≠ 0)]

end Show

lemma pulses (R : Realization) [R.World] (T : Primary) (lo : T.Low) :
    (R.kit T).Pulses .slow := by
  intro B
  obtain ⟨f,w,c⟩ := Show.batch R T B lo
  obtain ⟨D,r⟩ := Radius.of_ordinary (R.W.plotA_quick (F := f) c).1
  refine ⟨D, Filter.Eventually.of_forall ?_⟩
  intro u x y pair v test b a p z fits pos wide upper long
  let s : Show R T B :=
    ⟨u, x, y, v, b, a, p, z, pair, test, fits, pos, wide, upper, long⟩
  exact ⟨f s, (w s).over, r s, (w s).short, (w s).error⟩

end BSD.P3.Odd.Assembly

namespace BSD.P2.Realization
open P3 P3.Odd P4

public theorem kit_pulses_core_low (R : Realization) [R.World] (P : Primary) (lo : P.Low) :
    (R.kit P).Pulses .slow :=
  Assembly.pulses R P lo

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
