module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Wire
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Reverse

/-!
# Pairing and augmentation; integrality and calibration
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North

open Common Common.Hodge Module
open scoped BSD.ModuleTop

variable {p : Nat.Primes}

open Brand

abbrev Target.flip {b : Branch p} (n : Target b) : Target (-b) :=
  ⟨-n, by unfold On; rw [Int.cast_neg]; exact congrArg Neg.neg n.property.1,
    by have := n.property.2; unfold Reg at *; omega⟩

abbrev Fleet (V : Hue p) := ∀ b, Wire V b

variable {V : Hue p}

/-- Duality input: testing a Λ pairing unit on positive against negative. -/
def Kiss (W : Fleet V) (x : V.Frames) (d : Branch p → (Λ p)ˣ) : Prop :=
  ∀ b (n : Target b), 2 ≤ n.val →
    ev p n (d b) * (W b).y x 0 n * (W (-b)).y x 0 n.flip = -1

/-- Slope input. -/
def Steps (W : Fleet V) (x : V.Frames) (f : ℤ) : Prop :=
  ∀ b c, c = b ∨ c = -b → ∃ (n : Target b) (m : Target c),
    2 ≤ n.val ∧ n.val < m.val ∧
      Padic.valuation ((W b).y x f n) = Padic.valuation ((W c).y x f m)

private lemma nz : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr p.2.ne_zero

private lemma read_k (n k : ℤ) {x : Λ p} (u : IsUnit x) :
    Padic.valuation ((p : ℚ_[p]) ^ k * ev p n x) = k := by
  have ne := (u.map (ev p n)).ne_zero
  rw [Padic.valuation_mul (zpow_ne_zero _ nz) ne, Padic.valuation_zpow,
    Padic.valuation_p, mul_one, add_eq_left]
  have g : 1 < (p:ℝ) := by exact_mod_cast p.2.one_lt
  apply neg_eq_zero.mp
  apply (zpow_right_inj₀ (zero_lt_one.trans g) g.ne').mp
  rw [←Padic.norm_eq_zpow_neg_valuation ne, norm_ev _ _ u, zpow_zero]

namespace Sail
variable {b : Branch p} {w : Wire V b} {x : V.Frames}

lemma charge (s : Sail w x) (g : ℤ) (n : Target b) :
    Padic.valuation (w.y x g n) = s.k + n.val * (g-s.f) := by
  rw [← read_k (p:=p) n.val (s.k + n.val * (g-s.f)) s.u.isUnit,
    zpow_add₀ nz, mul_right_comm, ←s.agrees,
    Wire.y_zero _ _ g, Wire.y_zero _ _ s.f,
    mul_assoc, ← zpow_add₀ nz, mul_sub, add_sub_cancel]

lemma fix (s : Sail w x) (g : ℤ) (n m : Target b) (lt : n.val < m.val)
    (step : Padic.valuation (w.y x g n) = Padic.valuation (w.y x g m)) : g = s.f := by
  rw [s.charge, s.charge] at step
  by_contra ne
  exact lt.ne (mul_right_cancel₀ (sub_ne_zero.mpr ne) (add_left_cancel step))

lemma unique (s t : Sail w x) : s = t := by
  obtain ⟨n, m, -, lt⟩ := Target.two b
  have f := t.fix s.f n m lt (by rw [s.charge, s.charge]; simp)
  have k : s.k = t.k := by
    simpa [f] using (s.charge _ n).symm.trans (t.charge t.f n)
  have u : s.u = t.u := by
    refine Units.ext (ev_dense b (fun a ha r => ?_))
    let n : Target b := ⟨a, ha, .inl r⟩
    change ev p n _ = ev p n _
    apply mul_left_cancel₀ (zpow_ne_zero s.k (nz (p:=p)))
    rw [← s.agrees, k, f, t.agrees]
  cases s
  cases t
  congr

/-- Coordinate of the augmented rational frame. ev p 0 sends X to 0. -/
def face (s : Sail w x) : ℚ_[p] := (p : ℚ_[p]) ^ s.k * ev p 0 s.u

lemma face_read (s : Sail w x) : Padic.valuation s.face = s.k :=
  read_k _ _ s.u.isUnit

end Sail

/-- p^k · z = −1 (denominators cleared). -/
def Minus (k : ℤ) (z : Λ p) : Prop :=
  (p : Λ p) ^ k.toNat * z = -((p : Λ p) ^ (-k).toNat)

private lemma flip (k : ℤ) (a : ℚ_[p]) :
    (p : ℚ_[p]) ^ k.toNat * a = -((p : ℚ_[p]) ^ (-k).toNat) ↔
    (p : ℚ_[p]) ^ k * a = -1 := by
  rw [← zpow_natCast, show (k.toNat:ℤ) = (-k).toNat+k by omega, zpow_add₀ nz, zpow_natCast,
    mul_assoc, ←mul_neg_one ((p : ℚ_[p]) ^ (-k).toNat)]
  exact ⟨mul_left_cancel₀ (pow_ne_zero _ nz), fun h => by rw [h]⟩

lemma Minus.aug {k} {z : Λ p} (h : Minus k z) :
    (p : ℚ_[p]) ^ k * ev p 0 z = -1 := by
  apply (flip _ _).mp
  simpa using congrArg (ev p 0) h

variable {W : Fleet V} {x : V.Frames} {d : Branch p → (Λ p)ˣ} (kiss : Kiss W x d)
include kiss

/-- Pair of rational frames on opposite branches. -/
lemma paired (b : Branch p) (s : Sail (W b) x) (t : Sail (W (-b)) x)
    (f : s.f = t.f) :
    Minus (s.k+t.k) ((d b).val * s.u.val * reverse p t.u) := by
  apply ev_dense b
  intro n hn r
  let i : Target b := ⟨n, hn, .inl r⟩
  have hit :
      ev p n (d b) * (W b).y x s.f i * (W (-b)).y x t.f i.flip = -1 := by
    rw [f, Wire.y_zero _ _ t.f i, Wire.y_zero _ _ t.f i.flip,
      show i.flip.val = -i.val from rfl, neg_mul, zpow_neg]
    have ne := zpow_ne_zero (i.val*t.f) (nz (p:=p))
    field_simp
    exact kiss b i r
  rw [map_mul, map_pow, map_neg, map_pow, map_natCast, flip,
    map_mul, map_mul, ev_reverse, zpow_add₀ nz]
  rw [s.agrees, t.agrees, show i.flip.val = -n from rfl, show i.val = n from rfl] at hit
  rw [←hit]
  ring

/-- Pairing specializes at augmentation. -/
lemma paired_face (b : Branch p) (s : Sail (W b) x) (t : Sail (W (-b)) x)
    (f : s.f = t.f) :
    ev p 0 (d b) * s.face * t.face = -1 := by
  rw [←(paired kiss b s t f).aug, zpow_add₀ nz, map_mul, map_mul, ev_reverse, neg_zero,
    Sail.face, Sail.face]
  ring

omit kiss in
lemma via_augmentation {b c : Branch p} {s : Sail (W b) x} {t : Sail (W c) x} {u : (Λ p)ˣ}
    (face : ev p 0 u * s.face * t.face = -1) :
    s.k + t.k = 0 := by
  have h : ev p 0 u * s.face * t.face ≠ 0 := by rw [face]; simp
  obtain ⟨a, b⟩ := mul_ne_zero_iff.mp h
  obtain ⟨c, d⟩ := mul_ne_zero_iff.mp a
  have cost : Padic.valuation (ev p 0 u) = 0 := by simpa using read_k 0 0 u.isUnit
  have v := congrArg Padic.valuation face
  rw [Padic.valuation_mul a b, Padic.valuation_mul c d, cost, zero_add,
    s.face_read, t.face_read] at v
  exact v.trans (by simpa using read_k 0 0 (isUnit_one (M:=Λ p)).neg)

variable (S : ∀ b, Sail (W b) x)

/-- At a self-opposite branch: no calibration needed, pair with itself. -/
lemma paired_self (b : Branch p) (self : -b = b) :
    ev p 0 (d b) * (S b).face * (S b).face = -1 := by
  have h := paired_face kiss b (S b) (S (-b)) (by rw [self])
  rwa [self] at h

lemma integral_self (b : Branch p) (self : -b = b) : (S b).k = 0 := by
  have := via_augmentation (paired_self kiss S b self)
  omega

lemma integral_two (two : p.val = 2) (b : Branch p) : (S b).k = 0 := by
  refine integral_self kiss S b ?_
  apply neg_eq_of_add_eq_zero_left
  rw [← two_mul]
  have h : (2 : Branch p) = 0 := by
    simpa [period_two p two] using ZMod.natCast_self (period p)
  rw [h, zero_mul]

variable {g : ℤ} (steps : Steps W x g)
include steps

omit kiss in
lemma speed (b) : (S b).f = g := by
  obtain ⟨n, m, -, lt, step⟩ := steps b b (.inl rfl)
  exact ((S b).fix g n m lt step).symm

lemma integral (b : Branch p) : (S b).k = 0 := by
  by_cases h : p.val = 2
  · exact integral_two kiss S h b
  by_cases self : -b = b
  · exact integral_self kiss S b self
  obtain ⟨n, m, -, -, step⟩ := steps b (-b) (.inr rfl)
  rw [(S b).charge, (S (-b)).charge, speed S steps, speed S steps, sub_self, mul_zero,
    mul_zero, add_zero, add_zero] at step
  have := via_augmentation
    (paired_face kiss b (S b) (S (-b)) (by rw [speed S steps, speed S steps]))
  omega

omit kiss steps

/-- Integral frames, pairing and interpolation. -/
theorem breeze (I : Interpolation p) (h : V.Nice) (pair : Kiss W x d) (steps : Steps W x g) :
    ∃ u : Branch p → (Λ p)ˣ,
      (∀ b, (d b).val * (u b).val * reverse p (u (-b)) = -1) ∧
      ∀ b n, (W b).y x g n = ev p n (u b) := by
  let S b := (I V h b (W b) x).some
  have k := integral pair S steps
  have f := speed S steps
  refine ⟨fun b => (S b).u, fun b => ?_, fun b n => ?_⟩
  · simpa [Minus, k] using paired pair b (S b) (S (-b)) (by rw [f, f])
  · simpa [k, f] using (S b).agrees n

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North
