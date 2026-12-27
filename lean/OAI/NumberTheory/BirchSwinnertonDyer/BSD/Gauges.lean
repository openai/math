module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Currency
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Slots

/-!
# Gauge bookkeeping for PP presentations

A gauge is a sequence of positive real numbers. It controls auxiliary
row dimensions and normalizes total volumes.
A live slot has its own gauge (its dimensions). Passing to larger
gauges costs an explicit resize factor.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD BSD.Ad BSD.H.Row Filter Topology

namespace BSD.Ad

@[ext]
structure Gauge where
  size : ℕ → ℝ
  pos : ∀ i, 0 < size i

namespace Gauge

instance : CoeFun Gauge (fun _ => ℕ → ℝ) := ⟨size⟩

theorem nonneg (d : Gauge) (i) : 0 ≤ d i := (d.pos i).le

instance : One Gauge := ⟨⟨1, fun _ => one_pos⟩⟩

instance : Mul Gauge :=
  ⟨fun a b => ⟨a.size * b.size, fun i => mul_pos (a.pos i) (b.pos i)⟩⟩

@[simp] theorem size_one : (1 : Gauge).size = 1 := rfl

@[simp] theorem size_mul (a b : Gauge) : (a * b).size = a.size * b.size := rfl

instance : CommMonoid Gauge where
  one_mul a := by ext; simp
  mul_one a := by ext; simp
  mul_assoc a b c := by ext; simp [mul_assoc]
  mul_comm a b := by ext; simp [mul_comm]

end Gauge
end BSD.Ad

variable {A B C : Slot}

namespace BSD.H.Row.Shape

def dim (A : Slot) (i : ℕ) : ℝ := A.card i

theorem dim_nonneg (A : Slot) (i) : 0 ≤ A.dim i := Nat.cast_nonneg _

theorem dim_pos (A : Slot) [Live A] (i) : 0 < A.dim i := Nat.cast_pos.mpr (Live.pos i)

@[simp] theorem dim_zero : (0 : Slot).dim = 0 := by funext i; simp [dim, card]
@[simp] theorem dim_one : (1 : Slot).dim = 1 := by funext i; simp [dim, card]

@[simp] theorem dim_add (A B : Slot) : (A + B).dim = A.dim + B.dim := by
  funext i; simp [dim]

@[simp] theorem dim_mul (A B : Slot) : (A * B).dim = A.dim * B.dim := by
  funext i; simp [dim]

def own (A : Slot) [Live A] : Gauge := ⟨A.dim, A.dim_pos⟩

@[simp] theorem size_own (A : Slot) [Live A] : A.own.size = A.dim := rfl

@[simp] theorem own_one : (1 : Slot).own = 1 := Gauge.ext dim_one

theorem own_mul (A B : Slot) [Live A] [Live B] :
    (A * B).own = A.own * B.own := Gauge.ext (dim_mul ..)

end BSD.H.Row.Shape

namespace BSD.Ad.Place

variable (p : Place)

/-- Normalize a sequence by gauge. -/
def tally (a : Gauge) : (ℕ → ℝ) →+ p.Z where
  toFun f := p.ζ (f/a.size)
  map_zero' := by rw [← map_zero p.ζ]; congr 1; funext; simp
  map_add' f g := by rw [← map_add]; congr 1; funext; simp [add_div]

theorem tally_def (a : Gauge) (f) : p.tally a f = p.ζ (f/a.size) := rfl

variable {f g : ℕ → ℝ}

theorem tally_cash (a : Gauge) {x} :
    p.tally a f = p.cash x ↔ Tendsto (fun i => f i / a i) p.u (𝓝 x) := p.ζ_cash

theorem tally_mono (a : Gauge) (h : ∀ᶠ i in p.u, f i ≤ g i) : p.tally a f ≤ p.tally a g :=
  p.ζ_mono (h.mono fun i hi => div_le_div_of_nonneg_right hi (a.nonneg i))

theorem tally_nonneg (a : Gauge) (h : ∀ i, 0 ≤ f i) : 0 ≤ p.tally a f := by
  rw [← map_zero (p.tally a)]
  exact p.tally_mono a (Eventually.of_forall h)

@[simp] theorem tally_mul (a : Gauge) (f) : p.tally a (a.size * f) = p.ζ f := by
  rw [tally_def]
  congr 1
  funext i
  exact mul_div_cancel_left₀ _ (a.pos i).ne'

@[simp] theorem tally_size (a : Gauge) : p.tally a a.size = p.cash 1 := by
  simpa using! p.tally_mul a 1

theorem surj_tally (a : Gauge) : Function.Surjective (p.tally a) := by
  intro x
  obtain ⟨f, rfl⟩ := p.surj x
  exact ⟨_, p.tally_mul a f⟩

/-- Gauge comparison: a ≤ Cb. -/
def GLe (a b : Gauge) := (p.tally b a.size).Finite

/-- Dimension ≤ C × gauge. -/
def Fits (a : Gauge) (A : Slot) := (p.tally a A.dim).Finite

/-- Multiplication by a/b. -/
def resize (a b : Gauge) : p.Z →+ p.Z := p.scale (a.size/b.size)

/-- Multiplication by dimension/gauge. -/
def weight (a : Gauge) (A : Slot) : p.Z →+ p.Z := p.scale (A.dim/a.size)

/-- Relative dimension (ultralimit). -/
def mass (a : Gauge) (A : Slot) : ℝ := (p.tally a A.dim).std

theorem resize_mono (a b : Gauge) : Monotone (p.resize a b) :=
  p.scale_mono (Eventually.of_forall fun i => div_nonneg (a.nonneg i) (b.nonneg i))

theorem weight_mono (a : Gauge) (A : Slot) : Monotone (p.weight a A) :=
  p.scale_mono (Eventually.of_forall fun i => div_nonneg (A.dim_nonneg i) (a.nonneg i))

theorem resize_cash (a b : Gauge) (x) :
    p.resize a b (p.cash x) = p.cash ((p.tally b a.size).std * x) := scale_cash ..

theorem weight_cash (a : Gauge) (A : Slot) (x) :
    p.weight a A (p.cash x) = p.cash (p.mass a A * x) := scale_cash ..

theorem GLe.refl (a : Gauge) : p.GLe a a := by simp [GLe]
theorem fits_own (A : Slot) [Live A] : p.Fits A.own A := GLe.refl ..

theorem fits_zero (a : Gauge) : p.Fits a 0 := by simp [Fits]

variable {p} {a b c d : Gauge}

theorem GLe.resize_tally (h : p.GLe a b) (f) :
    p.resize a b (p.tally a f) = p.tally b f := by
  rw [resize, tally_def, scale_ζ h, tally_def]
  congr 1
  funext i
  simp
  field_simp [(a.pos i).ne']

theorem GLe.trans (hab : p.GLe a b) (hbc : p.GLe b c) : p.GLe a c := by
  unfold GLe; rw [← hbc.resize_tally]
  exact Z.Finite.scale hab _

theorem Fits.mono (ha : p.Fits a A) (hab : p.GLe a b) : p.Fits b A := by
  unfold Fits; rw [← hab.resize_tally]
  exact Z.Finite.scale ha _

private theorem finite_tally_mul (hf : (p.tally a f).Finite) (hg : (p.tally b g).Finite) :
    (p.tally (a * b) (f * g)).Finite := by
  rw [tally_def, show f * g / (a * b).size = (f/a.size) * (g/b.size) by
    funext; simp [div_mul_div_comm]]
  exact finite_mul hf hg

theorem GLe.mul (hab : p.GLe a b) (hcd : p.GLe c d) : p.GLe (a * c) (b * d) :=
  finite_tally_mul hab hcd

theorem Fits.mul (h : p.Fits a A) (g : p.Fits b B) : p.Fits (a * b) (A * B) := by
  rw [Fits, Shape.dim_mul]; exact finite_tally_mul h g

theorem Fits.add (h : p.Fits a A) (g : p.Fits a B) : p.Fits a (A + B) := by
  rw [Fits, Shape.dim_add, map_add]; exact Z.Finite.add h g

theorem Fits.smaller (h : p.Fits a A) (g : ∀ i, B.dim i ≤ A.dim i) : p.Fits a B :=
  Z.finite_of_mem Z.finite_zero h (p.tally_nonneg a B.dim_nonneg)
    (p.tally_mono a (Eventually.of_forall g))

theorem Fits.left (h : p.Fits a (A + B)) : p.Fits a A :=
  h.smaller fun i => by simp [B.dim_nonneg]

theorem Fits.right (h : p.Fits a (A + B)) : p.Fits a B :=
  h.smaller fun i => by simp [A.dim_nonneg]

theorem Fits.weight_ζ (h : p.Fits a A) (f) :
    p.weight a A (p.ζ f) = p.tally a (A.dim * f) := by
  rw [weight, scale_ζ h, tally_def]
  congr 1; funext; simp [div_mul_eq_mul_div]

theorem Fits.weight_tally (h : p.Fits a A) (b f) :
    p.weight a A (p.tally b f) = p.tally (a * b) (A.dim * f) := by
  rw [weight, tally_def, scale_ζ h, tally_def]
  congr 1; funext; simp [div_mul_div_comm]

theorem Fits.weight_add (h : p.Fits a A) (g : p.Fits a B) (x) :
    p.weight a (A + B) x = p.weight a A x + p.weight a B x := by
  obtain ⟨_, rfl⟩ := p.surj x
  rw [(h.add g).weight_ζ, h.weight_ζ, g.weight_ζ, Shape.dim_add, add_mul, map_add]

theorem Fits.weight_mul (h : p.Fits a A) (g : p.Fits b B) (x) :
    p.weight (a * b) (A * B) x = p.weight a A (p.weight b B x) := by
  obtain ⟨_, rfl⟩ := p.surj x
  rw [(h.mul g).weight_ζ, g.weight_ζ, h.weight_tally, Shape.dim_mul, mul_assoc]

@[simp] theorem resize_self (x : p.Z) : p.resize a a x = x := by
  obtain ⟨_, rfl⟩ := p.surj_tally a x
  exact (GLe.refl p a).resize_tally _

@[simp] theorem weight_own [Live A] (x : p.Z) : p.weight A.own A x = x :=
  resize_self (a:=A.own) x

theorem Fits.cash_mass (h : p.Fits a A) : p.cash (p.mass a A) = p.tally a A.dim :=
  Z.Finite.cash_std h

theorem Fits.tendsto (h : p.Fits a A) :
    Tendsto (fun i => A.dim i / a i) p.u (𝓝 (p.mass a A)) :=
  (p.tally_cash a).mp h.cash_mass.symm

theorem Fits.mass_nonneg (h : p.Fits a A) : 0 ≤ p.mass a A := by
  rw [← p.cash_nonneg, h.cash_mass]
  exact p.tally_nonneg a A.dim_nonneg

theorem Fits.mass_add (h : p.Fits a A) (k : p.Fits a B) :
    p.mass a (A + B) = p.mass a A + p.mass a B := by
  rw [← p.cash_inj, (h.add k).cash_mass, map_add, h.cash_mass, k.cash_mass,
    Shape.dim_add, map_add]

@[simp] theorem mass_zero : p.mass a 0 = 0 := by simp [mass]

@[simp] theorem mass_own [Live A] : p.mass A.own A = 1 := by
  rw [← p.cash_inj, (p.fits_own _).cash_mass]
  exact p.tally_size _

theorem fits_iff :
    p.Fits a A ↔ ∃ c : ℝ, ∀ᶠ i in p.u, A.dim i ≤ c * a i := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := exists_gt (p.mass a A)
    exact ⟨c, (h.tendsto.eventually (gt_mem_nhds hc)).mono fun i hi =>
      (div_le_iff₀ (a.pos i)).mp hi.le⟩
  · rintro ⟨c, h⟩
    exact Z.finite_of_mem Z.finite_zero (Z.finite_cash (a:=c)) (p.tally_nonneg a A.dim_nonneg)
      (p.ζ_mono (h.mono fun i => (div_le_iff₀ (a.pos i)).mpr))

section
variable [Live A] [Live B] [Live C] {D : Slot} [Live D]

/-- Comparable sizes. -/
structure Peers (p : Place) (A B : Slot) [Live A] [Live B] : Prop where
  fits : p.Fits B.own A
  fits' : p.Fits A.own B

/-- Ultralimit of A/B dimension ratio. -/
def ratio (p : Place) (A B : Slot) [Live A] [Live B] := p.mass B.own A

@[simp] theorem ratio_self : p.ratio A A = 1 := mass_own

theorem Fits.gle (h : p.Fits a A) : p.GLe A.own a := h

omit [Live A] in
theorem Fits.trans (h : p.Fits B.own A) (k : p.Fits a B) : p.Fits a A := h.mono k.gle

namespace Peers

theorem refl : p.Peers A A := ⟨p.fits_own _, p.fits_own _⟩

theorem symm (h : p.Peers A B) : p.Peers B A := ⟨h.fits', h.fits⟩

theorem trans (h : p.Peers A B) (k : p.Peers B C) : p.Peers A C :=
  ⟨h.fits.trans k.fits, k.fits'.trans h.fits'⟩

theorem mul (h : p.Peers A B) (k : p.Peers C D) : p.Peers (A * C) (B * D) :=
  ⟨by rw [Shape.own_mul]; exact h.fits.mul k.fits,
   by rw [Shape.own_mul]; exact h.fits'.mul k.fits'⟩

theorem left (h : p.Peers A B) : p.Peers A (A + B) :=
  ⟨(p.fits_own _).left, (p.fits_own _).add h.fits'⟩

theorem right (h : p.Peers A B) : p.Peers B (A + B) := h.symm.trans h.left

theorem tendsto (h : p.Peers A B) :
    Tendsto (fun i => A.dim i / B.dim i) p.u (𝓝 (p.ratio A B)) := h.fits.tendsto

theorem mul_ratio (h : p.Peers A B) (k : p.Peers B C) :
    p.ratio A B * p.ratio B C = p.ratio A C := by
  apply tendsto_nhds_unique (h.tendsto.mul k.tendsto)
  exact (h.trans k).tendsto.congr fun i => by field_simp [(B.dim_pos i).ne']

theorem pos (h : p.Peers A B) : 0 < p.ratio A B := by
  have hp : 0 < p.ratio A B * p.ratio B A := by
    rw [h.mul_ratio h.symm]; simp
  exact pos_of_mul_pos_left hp h.fits'.mass_nonneg

end Peers

theorem resize_ratio (x) :
    p.resize A.own B.own (p.cash x) = p.cash (p.ratio A B * x) := by
  rw [resize_cash]
  rfl

end
end BSD.Ad.Place

end OAI.NumberTheory.BirchSwinnertonDyer
