module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Lance.Ground.Ground

/-!
# Continuity with polynomial growth

Calculus for handling the limit of the ground-mode vertex under
the integral. Compare two evaluations (parameter infinitesimal
and zero) after division by a large enough power of 1+x².
This comparison persists through differentiation, including
for the phase factors.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Lance.Ground

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Mode Mode.Ladder
open scoped Matrix ComplexConjugate

variable [Zoom]

def wt (x : K) := 1 + x ^ 2

theorem wt_one (x : K) : 1 ≤ wt x := le_add_of_nonneg_right (sq_nonneg _)
theorem wt_pos (x : K) : 0 < wt x := zero_lt_one.trans_le (wt_one x)

theorem wt_inv (x : K) : Limited (wt x)⁻¹ :=
  Limited.one.of_le (inv_nonneg.mpr (wt_pos x).le) (inv_le_one_of_one_le₀ (wt_one x))

def Pair (x a b : K) : Prop := ∃ (n : ℕ) (r : ℝ),
  Shadows (a / wt x ^ n) r ∧ Shadows (b / wt x ^ n) r

namespace Pair

variable {x a b c d : K}

theorem same {r : ℝ} (ha : Shadows a r) (hb : Shadows b r) : Pair x a b :=
  ⟨0, r, by simpa, by simpa⟩

theorem self (h : Limited a) : Pair x a a :=
  let ⟨_, h⟩ := h; same h h

theorem coord (x : K) : Pair x x x := by
  have := wt_pos x
  have lim : Limited (x / wt x ^ 1) := Limited.one.of_abs_le (by
    rw [pow_one, abs_one, abs_div, abs_of_pos this, div_le_one this]
    rw [abs_le]; unfold wt; constructor <;> nlinarith)
  exact ⟨1, _, lim.choose_spec, lim.choose_spec⟩

theorem add (h : Pair x a b) (k : Pair x c d) : Pair x (a + c) (b + d) := by
  obtain ⟨n, r, ha, hb⟩ := h
  obtain ⟨m, s, hc, hd⟩ := k
  obtain ⟨t, w⟩ := wt_inv x
  refine ⟨n + m, r * t ^ m + s * t ^ n, ?_, ?_⟩
  · convert (ha.mul (w.pow m)).add (hc.mul (w.pow n)) using 1
    ring
  · convert (hb.mul (w.pow m)).add (hd.mul (w.pow n)) using 1
    ring

theorem neg (h : Pair x a b) : Pair x (-a) (-b) := by
  obtain ⟨n, r, ha, hb⟩ := h
  refine ⟨n, -r, ?_⟩
  rw [neg_div, neg_div]
  exact ⟨ha.neg, hb.neg⟩

theorem mul (h : Pair x a b) (k : Pair x c d) : Pair x (a * c) (b * d) := by
  obtain ⟨n, r, ha, hb⟩ := h
  obtain ⟨m, s, hc, hd⟩ := k
  refine ⟨n + m, r * s, ?_⟩
  rw [pow_add, ← div_mul_div_comm, ← div_mul_div_comm]
  exact ⟨ha.mul hc, hb.mul hd⟩

theorem map (h : Pair x a b) {f : K → K}
    (ha : Limited (f a)) (hb : Limited (f b))
    (cont : ∀ r, Shadows a r → Shadows b r → ∃ s, Shadows (f a) s ∧ Shadows (f b) s) :
    Pair x (f a) (f b) := by
  obtain ⟨s, w⟩ := wt_inv x
  by_cases zero : s = 0
  · subst s
    refine ⟨1, 0, ?_⟩
    simpa [div_eq_mul_inv] using And.intro (ha.choose_spec.mul w) (hb.choose_spec.mul w)
  · obtain ⟨n, r, u, v⟩ := h
    obtain ⟨_, p, q⟩ := cont (r * (s⁻¹) ^ n) (by
      simpa [div_mul_cancel₀ _ (pow_ne_zero n (wt_pos x).ne')] using u.mul ((w.inv zero).pow n)) (by
      simpa [div_mul_cancel₀ _ (pow_ne_zero n (wt_pos x).ne')] using v.mul ((w.inv zero).pow n))
    exact same p q

theorem absorb (h : Pair x a b) (k : ∀ n : ℕ, Limited (c * wt x ^ n)) :
    Shadows (c * (a - b)) 0 := by
  obtain ⟨n, _, u, v⟩ := h
  have := (k n).choose_spec.mul (u.sub v)
  rw [← sub_div, sub_self, mul_zero] at this
  convert this using 1
  have := wt_pos x
  field_simp

end Pair

abbrev RF := K → K4 → K
abbrev CF := K → K4 → KC

structure Mild (f : RF) : Prop where
  lifts : Lifts (fun z : K × K4 => f z.1 z.2)
  pair : ∀ p, Shadows p 0 → ∀ x s, Limited s → Pair x (f p ![0, 0, x, s]) (f 0 ![0, 0, x, s])

/-- Mild through some number of derivatives. -/
def Good : ℕ → RF → Prop
  | 0, f => Mild f
  | n + 1, f => Mild f ∧ ∀ i : Fin 4, ∃ g, Good n g ∧
      ∀ p X, HasDifZ (f p) X (Pi.single i 1) (g p X)

namespace Good

variable {n : ℕ} {f g : RF}

theorem mild (h : Good n f) : Mild f := by
  cases n
  · exact h
  · exact h.1

theorem down (h : Good (n + 1) f) : Good n f := by
  induction n generalizing f with
  | zero => exact h.1
  | succ n ih =>
    refine ⟨h.1, fun i => ?_⟩
    obtain ⟨_, a, b⟩ := h.2 i
    exact ⟨_, ih a, b⟩

theorem parameter (a : K → K) (l : Lifts a)
    (sh : ∀ p, Shadows p 0 → ∃ r, Shadows (a p) r ∧ Shadows (a 0) r) :
    Good n (fun p _ => a p) := by
  induction n generalizing a with
  | zero | succ n ih =>
    have m : Mild (fun p _ => a p) :=
      ⟨l.comp LiftsOn.id.fst (fun _ _ => trivial), fun p hp _ _ _ =>
        let ⟨_, u, v⟩ := sh p hp; Pair.same u v⟩
    first
    | exact m
    | exact ⟨m, fun _ => ⟨_, ih (fun _ => 0) (.const _) (fun _ _ => ⟨_, .zero, .zero⟩),
        fun _ _ => .const _⟩⟩

theorem const {a} (h : Limited a) : Good n (fun _ _ => a) :=
  parameter _ (.const _) (fun _ _ => ⟨_, h.choose_spec, h.choose_spec⟩)

theorem zero : Good n (fun _ _ => 0) := const .zero
theorem one : Good n (fun _ _ => 1) := const .one
theorem two : Good n (fun _ _ => 2) := const (Shadows.ofNat _).limited
theorem half : Good n (fun _ _ => 1 / 2) :=
  const (Shadows.one.div (Shadows.ofNat _) (by norm_num)).limited

theorem add {n} {f g : RF} (a : Good n f) (b : Good n g) : Good n (fun p X => f p X + g p X) := by
  have m : Mild (fun p X => f p X + g p X) := ⟨a.mild.lifts.add b.mild.lifts, fun p hp x s hs =>
    (a.mild.pair p hp x s hs).add (b.mild.pair p hp x s hs)⟩
  cases n with
  | zero => exact m
  | succ n =>
    refine ⟨m, fun i => ?_⟩
    obtain ⟨_, a, da⟩ := a.2 i
    obtain ⟨_, b, db⟩ := b.2 i
    exact ⟨_, add a b, fun p X => (da p X).add (db p X)⟩

theorem neg {n} {f : RF} (a : Good n f) : Good n (fun p X => -(f p X)) := by
  have m : Mild (fun p X => -(f p X)) := ⟨a.mild.lifts.neg, fun p hp x s hs =>
    (a.mild.pair p hp x s hs).neg⟩
  cases n with
  | zero => exact m
  | succ n =>
    refine ⟨m, fun i => ?_⟩
    obtain ⟨_, a, da⟩ := a.2 i
    exact ⟨_, neg a, fun p X => (da p X).neg⟩

theorem sub (a : Good n f) (b : Good n g) : Good n (fun p X => f p X - g p X) := by
  simpa only [sub_eq_add_neg] using a.add b.neg

theorem mul {n} {f g : RF} (a : Good n f) (b : Good n g) : Good n (fun p X => f p X * g p X) := by
  have m : Mild (fun p X => f p X * g p X) := ⟨a.mild.lifts.mul b.mild.lifts, fun p hp x s hs =>
    (a.mild.pair p hp x s hs).mul (b.mild.pair p hp x s hs)⟩
  cases n with
  | zero => exact m
  | succ n =>
    refine ⟨m, fun i => ?_⟩
    obtain ⟨_, u, da⟩ := a.2 i
    obtain ⟨_, v, db⟩ := b.2 i
    exact ⟨_, (mul u b.down).add (mul a.down v), fun p X => (da p X).mul (db p X)⟩

theorem sq (a : Good n f) : Good n (fun p X => f p X ^ 2) := by
  simpa only [pow_two] using a.mul a

theorem coord (i : Fin 4) : Good n (fun _ X => X i) := by
  have m : Mild (fun _ X => X i) := by
    refine ⟨LiftsOn.id.snd.apply i, fun _ _ x _ hs => ?_⟩
    fin_cases i
    · exact .self .zero
    · exact .self .zero
    · exact .coord x
    · exact .self hs
  cases n with
  | zero => exact m
  | succ n =>
    exact ⟨m, fun j => ⟨(fun _ _ => (Pi.single j 1 : K4) i), const (by
      rw [Pi.single_apply]; split <;> [exact Limited.one; exact Limited.zero]),
      fun _ _ => HasDifZ.id.apply i⟩⟩

theorem inv {n} {u : K4 → K} (a : Good n (fun _ X => u X)) (b : ∀ X, Plane.Appreciable (u X)) :
    Good n (fun _ X => (u X)⁻¹) := by
  have m : Mild (fun _ X => (u X)⁻¹) :=
    ⟨a.mild.lifts.inv (fun _ _ => (b _).ne), fun _ _ _ _ _ => .self (b _).inv.limited⟩
  cases n with
  | zero => exact m
  | succ n =>
    refine ⟨m, fun i => ?_⟩
    obtain ⟨_, t, d⟩ := a.2 i
    refine ⟨_, t.neg.mul (inv a.down b).sq, fun p X => ?_⟩
    simpa only [div_eq_mul_inv, inv_pow] using (d p X).inv (b _).ne

theorem sqrt_appr {x} (h : Plane.Appreciable x) (p : 0 < x) :
    Plane.Appreciable (K.sqrt x) :=
  let ⟨_, a, b⟩ := h
  ⟨_, a.sqrt, (Real.sqrt_pos.mpr ((a.nonneg p.le).lt_of_ne b.symm)).ne'⟩

variable [ElemTheory]

theorem sqrt {n} {u : K4 → K} (a : Good n (fun _ X => u X))
    (b : ∀ X, Plane.Appreciable (u X)) (pos : ∀ X, 0 < u X) :
    Good n (fun _ X => K.sqrt (u X)) := by
  have P X := sqrt_appr (b X) (pos X)
  have m : Mild (fun _ X => K.sqrt (u X)) :=
    ⟨a.mild.lifts.sqrt, fun _ _ _ _ _ => .self (P _).limited⟩
  cases n with
  | zero => exact m
  | succ n =>
    refine ⟨m, fun i => ?_⟩
    obtain ⟨_, t, d⟩ := a.2 i
    refine ⟨_, t.mul (half.mul ((sqrt a.down b pos).inv P)), fun p X => ?_⟩
    convert (d p X).sqrt (pos X) using 1
    ring

theorem exp {n} (a : Good n f) (b : ∀ p X, f p X ≤ 0) :
    Good n (fun p X => K.exp (f p X)) := by
  have ok p X : ExpOK (f p X) := .of_nonpos (b p X)
  have lim p X : Limited (K.exp (f p X)) := Limited.one.of_le (K.exp_nonneg (ok p X)) (by
    simpa using K.exp_le_exp (.of_nonpos le_rfl) (b p X))
  have m : Mild (fun p X => K.exp (f p X)) :=
    ⟨a.mild.lifts.exp (fun _ _ => ok ..), fun p hp x s hs =>
      (a.mild.pair p hp x s hs).map (lim ..) (lim ..) (fun _ u v => ⟨_, u.exp, v.exp⟩)⟩
  cases n with
  | zero => exact m
  | succ n =>
    refine ⟨m, fun i => ?_⟩
    obtain ⟨_, t, d⟩ := a.2 i
    exact ⟨_, (exp a.down b).mul t, fun p X => (d p X).exp (ok p X)⟩

theorem trig {n} (a : Good n f) :
    Good n (fun p X => K.cos (f p X)) ∧ Good n (fun p X => K.sin (f p X)) := by
  have cos (x : K) : Limited (K.cos x) :=
    Limited.one.of_abs_le (by rw [abs_one]; exact K.abs_cos_le_one x)
  have mcos : Mild (fun p X => K.cos (f p X)) :=
    ⟨a.mild.lifts.cos, fun p hp x s hs =>
      (a.mild.pair p hp x s hs).map (cos _) (cos _) (fun _ u v => ⟨_, u.cos, v.cos⟩)⟩
  have sin (x : K) : Limited (K.sin x) :=
    Limited.one.of_abs_le (by rw [abs_one]; exact K.abs_sin_le_one x)
  have msin : Mild (fun p X => K.sin (f p X)) :=
    ⟨a.mild.lifts.sin, fun p hp x s hs =>
      (a.mild.pair p hp x s hs).map (sin _) (sin _) (fun _ u v => ⟨_, u.sin, v.sin⟩)⟩
  cases n with
  | zero => exact ⟨mcos, msin⟩
  | succ n =>
    obtain ⟨C, S⟩ := trig a.down
    refine ⟨⟨mcos, fun i => ?_⟩, ⟨msin, fun i => ?_⟩⟩
    · obtain ⟨_, t, d⟩ := a.2 i
      exact ⟨_, S.neg.mul t, fun p X => (d p X).cos⟩
    · obtain ⟨_, t, d⟩ := a.2 i
      exact ⟨_, C.mul t, fun p X => (d p X).sin⟩

end Good

structure Sweet (n : ℕ) (f : CF) : Prop where
  re : Good n (fun p X => (f p X).re)
  im : Good n (fun p X => (f p X).im)

theorem Good.ofK {n f} (a : Good n f) : Sweet n (fun p X => f p X) := by
  constructor <;> simp; exact a; exact .zero

theorem Good.phase [ElemTheory] {n f} (a : Good n f) :
    Sweet n (fun p X => KC.phase (f p X)) := by
  constructor <;> simp; exact a.trig.1; exact a.trig.2

namespace Sweet

variable {n : ℕ} {f g : CF}

theorem lifts (a : Sweet n f) : Lifts (fun z : K × K4 => f z.1 z.2) := by
  simpa using a.re.mild.lifts.mk a.im.mild.lifts

theorem down (a : Sweet (n + 1) f) : Sweet n f := ⟨a.re.down, a.im.down⟩

theorem const {z} (a : Limited z) : Sweet n (fun _ _ => z) :=
  let ⟨u, v⟩ := limited_complex_iff.mp a
  ⟨.const u, .const v⟩

theorem zero : Sweet n (fun _ _ => 0) := const .zero
theorem one : Sweet n (fun _ _ => 1) := const .one
theorem I : Sweet n (fun _ _ => KC.I) := const Shadows.I.limited

theorem add (a : Sweet n f) (b : Sweet n g) :
    Sweet n (fun p X => f p X + g p X) := by
  constructor
  · simpa using a.re.add b.re
  · simpa using a.im.add b.im

theorem sub (a : Sweet n f) (b : Sweet n g) :
    Sweet n (fun p X => f p X - g p X) := by
  constructor
  · simpa using a.re.sub b.re
  · simpa using a.im.sub b.im

theorem mul (a : Sweet n f) (b : Sweet n g) :
    Sweet n (fun p X => f p X * g p X) := by
  constructor
  · simpa using (a.re.mul b.re).sub (a.im.mul b.im)
  · simpa using (a.re.mul b.im).add (a.im.mul b.re)

theorem neg (a : Sweet n f) : Sweet n (fun p X => -f p X) := by
  simpa using zero.sub a

theorem sq (a : Sweet n f) : Sweet n (fun p X => f p X ^ 2) := by
  simpa only [pow_two] using a.mul a

theorem star (a : Sweet n f) : Sweet n (fun p X => conj (f p X)) := by
  constructor
  · simpa using a.re
  · simpa using a.im.neg

theorem sum {ι : Type} {s : Finset ι} {u : ι → CF} (h : ∀ i, Sweet n (u i)) :
    Sweet n (fun p X => ∑ i ∈ s, u i p X) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (n := n))
  | @insert i _ hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem dif (a : Sweet (n + 1) f) (i : Fin 4) :
    Sweet n (fun p X => difZ (f p) X (Pi.single i 1)) := by
  obtain ⟨u, U, du⟩ := a.re.2 i
  obtain ⟨v, V, dv⟩ := a.im.2 i
  have e p X : difZ (f p) X (Pi.single i 1) = u p X + v p X * KC.I := by
    simpa [KC.re_add_im] using
      ((ofK_dv (du p X)).add ((ofK_dv (dv p X)).mul (HasDifZ.const KC.I))).difZ
  constructor
  · simpa [e] using U
  · simpa [e] using V

theorem jet {F : K → MF} (a : ∀ i j, Sweet 2 (fun p X => F p X i j)) (r : Invoice.Spot) :
    Sweet 0 (fun p X => jet4 (F p) X r) := by
  cases r with
  | v i j => exact (a i j).down.down
  | d k i j => exact ((a i j).dif k).down
  | dd k l i j => exact ((a i j).dif l).dif k

end Sweet

def dn (n : ℕ) (u : K → K) (s : K) := iterZ n u s (fun _ => 1)

theorem dn_succ (n : ℕ) (u : K → K) :
    dn (n + 1) u = fun s => difZ (dn n u) s 1 :=
  funext fun _ => iterZ_succ ..

section
variable [ArcTheory] [TransferTheory] [FilterTheory] {w : ℝ}

theorem angle {u : K → K} {v} (a : UniformZ w u) (b : Plane.ModelsSix u v)
    {n m : ℕ} (h : n + m ≤ 6) : Good n (fun _ X => dn m u (X 3)) := by
  have reg k : UniformZ w (dn k u) := by
    induction k with
    | zero => exact a
    | succ k ih => rw [dn_succ]; exact ih.difZ_dir _
  have mild k (hk : k ≤ 6) : Mild (fun _ X => dn k u (X 3)) :=
    ⟨(reg k).lifts.comp (LiftsOn.id.snd.apply 3) (fun _ _ => trivial),
      fun _ _ _ _ hs => .self (b k hk _ _ hs.choose_spec).limited⟩
  induction n generalizing m with
  | zero => exact mild m (by omega)
  | succ n ih =>
    refine ⟨mild m (by omega), fun i => ?_⟩
    by_cases e : 3 = i
    · subst i
      refine ⟨_, ih (m := m + 1) (by omega), fun p X => ?_⟩
      rw [dn_succ]
      exact ((reg m).holAt (X 3) |>.hasDifZ 1).congr_line (.of_forall fun _ => by simp)
    · exact ⟨_, .zero, fun p X =>
        (HasDifZ.const (x := X) (v := Pi.single i 1) (dn m u (X 3))).congr_line
          (.of_forall fun _ => by simp [e])⟩

structure Base (z : Plane) : Prop where
  A : Good 2 (fun _ X => z.A (X 3))
  B : Good 2 (fun _ X => z.B (X 3))
  C : Good 2 (fun _ X => z.C (X 3))
  ρ : Good 2 (fun _ X => z.ρ (X 3))
  ξ : Good 2 (fun _ X => z.ξ (X 3))
  ψ : Good 2 (fun _ X => z.ψ (X 3))
  W : Good 2 (fun _ X => z.W (X 3))
  S : Good 2 (fun _ X => z.S (X 3))
  dρ : Good 2 (fun _ X => difZ z.ρ (X 3) 1)
  dξ : Good 2 (fun _ X => difZ z.ξ (X 3) 1)
  dA : Good 2 (fun _ X => difZ z.A (X 3) 1)
  a (x : K) : Plane.Appreciable (z.A x)
  r (x : K) : Plane.Appreciable (z.ρ x)
  pos (x : K) : 0 < z.A x * z.ρ x

theorem base [PlaneTheory] {z : Plane} (hz : z.Valid w) : Base z := by
  obtain ⟨q, hq, m⟩ := hz.has_model
  have c := PlaneTheory.calculus hz
  have b := PlaneTheory.bounds hz
  have v := PlaneTheory.matches_model hz hq m
  exact ⟨
    angle (m := 0) hz.A_reg.uniform m.A (by decide),
    angle (m := 0) hz.B_reg.uniform m.B (by decide),
    angle (m := 0) hz.C_reg.uniform m.C (by decide),
    angle (m := 0) hz.ρ_reg.uniform m.ρ (by decide),
    angle (m := 0) hz.ξ_reg.uniform m.ξ (by decide),
    angle (m := 0) c.ψ_uniform v.ψ (by decide),
    angle (m := 0) c.W_uniform v.W (by decide),
    angle (m := 0) c.S_uniform v.S (by decide),
    angle (m := 1) hz.ρ_reg.uniform m.ρ (by decide),
    angle (m := 1) hz.ξ_reg.uniform m.ξ (by decide),
    angle (m := 1) hz.A_reg.uniform m.A (by decide),
    b.A_unit, b.ρ_unit, fun x => mul_pos (hz.A_pos x) (hz.ρ_pos x)⟩

end

namespace Base

variable {z : Plane} (h : Base z)
include h

theorem iw : Good 2 (fun _ X => invWidth z (X 3)) := h.ρ.inv fun _ => h.r _

theorem sl : Good 2 (fun _ X => slope z (X 3)) := h.dρ.mul h.iw

theorem sk [ElemTheory] : Good 2 (fun _ X => skin z (X 3)) :=
  let un x := (h.a x).mul (h.r x)
  ((h.A.mul h.ρ).sqrt (fun _ => un _) (fun _ => h.pos _)).inv (fun _ =>
    Good.sqrt_appr (un _) (h.pos _))

theorem al : Sweet 2 (fun _ X => α z (X 3)) :=
  h.iw.sq.ofK.neg.add (h.sl.ofK.mul .I)

theorem aInv : Good 2 (fun _ X => (z.A (X 3))⁻¹) := h.A.inv fun _ => h.a _

theorem gc (i j : Fin 4) : Sweet 2 (fun _ X => z.rest.gc X i j) := by
  apply Good.ofK (f := fun _ X => z.metric X i j)
  revert i j
  apply Plane.byFour <;> apply Plane.byFour <;>
    simp only [Plane.metric, Matrix.of_apply, Plane.getFour]
  all_goals first
  | exact Good.zero
  | exact Good.one
  | exact h.A.sq
  | exact h.B.mul (.coord 2)
  | exact h.C.mul (Good.coord 2).sq

variable {σ : K} {u v : K → K}
  (hu : Good 2 (fun p _ => u p))
  (hv : Good 2 (fun p _ => v p))
  (hs : Good 2 (fun _ _ => σ))

include hu hv

theorem t_good : Good 2 (fun p X => t z (u p) (v p) X) :=
  (hu.mul (.coord 2)).sub (hv.mul h.ξ)

theorem decay_good : Good 2 (fun p X => decay z (u p) (v p) X) :=
  (Good.half.mul (h.iw.mul (h.t_good hu hv)).sq).neg

include hs

theorem arg_good : Good 2 (fun p X => arg z σ (u p) (v p) X) :=
  (((((hu.sq.mul (.coord 1)).add ((hu.mul hv).mul
      ((Good.coord 0).add (h.dξ.mul (.coord 2))))).sub
      ((Good.half.mul hv.sq).mul ((h.dξ.mul h.ξ).add h.W))).add
      ((Good.half.mul h.sl).mul (h.t_good hu hv).sq)).add
      (hs.mul h.S)).sub (Good.half.mul h.ψ)

theorem kernel_sweet (i j : Fin 4) : Sweet 2 (fun p X => kernel z σ (u p) (v p) X i j) := by
  have b : Good 2 (fun p X => tilt z σ (u p) (v p) X) :=
    (hs.mul (hv.sub ((hu.mul h.B).mul (.coord 2)))).mul h.aInv
  have M : Sweet 2 (fun p X => m z σ (u p) (v p) X) :=
    ((h.al.mul (h.t_good hu hv).ofK).add ((hv.ofK.mul h.dξ.ofK).mul .I)).sub b.ofK
  have D : Sweet 2 (fun _ X => d z σ (X 3)) :=
    h.al.add ((hs.ofK.mul h.B.ofK).mul h.aInv.ofK)
  have A : Sweet 2 (fun p X => accel z σ (u p) (v p) X) :=
    (M.sq.neg.sub D).add ((h.dA.ofK.mul h.aInv.ofK).mul .I)
  have P k : Sweet 2 (fun _ X => Plane.pol σ (z.A (X 3)) k) := by
    revert k
    apply Plane.byFour <;> simp only [Plane.pol, Plane.getFour, KC.smul_def]
    · exact (hs.mul h.A).ofK.mul .I
    · exact .zero
    · exact .one
    · exact .zero
  have E k : Sweet 2 (fun _ _ => e k) :=
    Plane.byFour (P := fun i => Sweet 2 (fun _ _ => e i)) Sweet.zero Sweet.zero Sweet.zero Sweet.one k
  exact ((((hu.ofK.sq.mul (P i)).mul (P j)).add
    (((Sweet.I.mul hu.ofK).mul M).mul (((P i).mul (E j)).add ((E i).mul (P j))))).add
    ((A.mul (E i)).mul (E j)))

theorem sweet [ElemTheory] (i j : Fin 4) : Sweet 2 (fun p X => G z σ (u p) (v p) X i j) :=
  ((h.sk.mul ((h.decay_good hu hv).exp (fun _ _ => decay_nonpos ..))).ofK.mul
    (h.arg_good hu hv hs).phase).mul (h.kernel_sweet hu hv hs i j)

end Base

theorem port {z : Plane} {w} (g : z.Geometry w) (h : Base z) (a : Invoice.Port) :
    Sweet 0 (fun _ X => z.rest.base X a) := by
  cases a with
  | aux => exact Sweet.zero
  | lam => exact Good.zero.ofK
  | metric a => exact Sweet.jet (F := fun _ => z.rest.gc) h.gc a
  | vol =>
    change Sweet 0 (fun _ X => (EE.Spot.vol z.metric X : K))
    simp only [g.vol]
    exact h.A.ofK.down.down
  | di =>
    have eq X : (z.rest.gc X).det⁻¹ = -(((z.A (X 3))⁻¹ : K) : KC) ^ 2 := by
      unfold Rest.gc
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det,
        show z.rest.g = z.metric from rfl, g.metric_det]
      simp [inv_pow]
    change Sweet 0 (fun _ X => (z.rest.gc X).det⁻¹)
    simp only [eq]
    exact h.aInv.ofK.sq.neg.down.down

theorem coeff {z : Plane} {w} (g : z.Geometry w) (h : Base z)
    {d c} {f} (hf : Invoice.Coeff d c f) :
    Sweet 0 (fun _ X => f (z.rest.base X)) := by
  induction hf with
  | atom a => exact port g h a
  | zero => exact .zero
  | one => exact .one
  | half =>
    simpa [EE.half] using (Good.half (n := 0)).ofK
  | mono _ _ ih => exact ih
  | neg _ ih => exact ih.neg
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

theorem sweet_D2 {z : Plane} {w} (g : z.Geometry w) (h : Base z) {u v : K → MF}
    (a : ∀ i j, Sweet 2 (fun p X => u p X i j))
    (b : ∀ i j, Sweet 2 (fun p X => v p X i j))
    (i j : Fin 4) : Sweet 0 (fun p X => z.rest.D2 (u p) (v p) X i j) := by
  simp only [Rest.expand_D2]
  apply Sweet.sum; intro r
  apply Sweet.sum; intro s
  exact ((coeff g h (Invoice.kernel_B r s i j).recipe).mul (Sweet.jet a r)).mul (Sweet.jet b s)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Lance.Ground
