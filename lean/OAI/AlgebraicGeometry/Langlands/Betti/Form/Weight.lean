module

public import OAI.AlgebraicGeometry.Langlands.Betti.Blade.Paint
public import OAI.AlgebraicGeometry.Langlands.Betti.Form

/-!
Conjugation and type operators on forms.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

namespace Form

open scoped ComplexConjugate
variable {X : Type} [TopologicalSpace X] [PlotSpace X] {n : ℕ}

private def cc' (a : Form X) : Form X :=
  ⟨fun _ p z => Blade.cc (a.ev p z),
    fun _ => {
      cd := fun _ _ _ _ hp => cdLin Blade.ccLin (a.cd hp)
      rule := by
        intro _ _ p q h z _ hp hh hq
        rw [a.rule hp hh hq, Blade.pull_cc]
    },
    fun _ _ _ hp => congrArg Blade.cc (a.2.2 hp)⟩

/-- Complex conjugation of forms (not acting on the space variable). -/
@[no_expose] def cc : Form X →+* Form X where
  toFun := cc'
  map_add' a b := ext fun _ p z _ => map_add Blade.cc (a.ev p z) (b.ev p z)
  map_zero' := ext fun _ _ _ _ => map_zero Blade.cc
  map_mul' a b := ext fun _ p z _ => map_mul Blade.cc (a.ev p z) (b.ev p z)
  map_one' := ext fun _ _ _ _ => map_one Blade.cc

@[simp] lemma ev_cc (a : Form X) (p : V n → X) (z) :
    (cc a).ev p z = Blade.cc (a.ev p z) := by rfl

lemma cc_smul (r : ℂ) (a : Form X) :
    cc (r • a) = conj r • cc a :=
  ext fun _ p z _ => Blade.cc_smul r (a.ev p z)

@[simp] lemma cc_cc (a : Form X) : cc (cc a) = a :=
  ext fun _ p z _ => Blade.cc_cc (a.ev p z)

private def paint' (f : ℕ → ℕ → ℂ) (a : Form X) : Form X :=
  ⟨fun _ p z => Blade.paint f (a.ev p z),
    fun _ => {
      cd := fun _ _ _ _ hp => cdLinC (Blade.paint f) (a.cd hp)
      rule := by
        intro _ _ p q h z _ hp hh hq
        rw [a.rule hp hh hq, hh.differentiableAt.fderiv_restrictScalars ℝ, Blade.paint_pull]
    },
    fun _ _ _ hp => congrArg (Blade.paint f) (a.2.2 hp)⟩

/-- Multiply by f on each bidegree. -/
@[no_expose] def paint (f : ℕ → ℕ → ℂ) : Form X →ₗ[ℂ] Form X where
  toFun := paint' f
  map_add' a b := ext fun _ p z _ => map_add (Blade.paint f) (a.ev p z) (b.ev p z)
  map_smul' r a := ext fun _ p z _ => map_smul (Blade.paint f) r (a.ev p z)

@[simp] lemma ev_paint (f : ℕ → ℕ → ℂ) (a : Form X) (p : V n → X) (z) :
    (paint f a).ev p z = Blade.paint f (a.ev p z) := by rfl

lemma paint_cc (f : ℕ → ℕ → ℂ) (a : Form X) :
    paint f (cc a) = cc (paint (fun p q => conj (f q p)) a) :=
  ext fun _ p z _ => Blade.paint_cc f (a.ev p z)

lemma paint_paint (f g : ℕ → ℕ → ℂ) (a : Form X) :
    paint f (paint g a) = paint (fun p q => f p q * g p q) a :=
  ext fun _ p z _ => Blade.paint_paint f g (a.ev p z)

variable (X) in
def band (P : ℕ → ℕ → Prop) : Submodule ℂ (Form X) where
  carrier := {a | ∀ ⦃n : ℕ⦄ ⦃p : V n → X⦄ ⦃z⦄, Plot p z → a.ev p z ∈ Blade.band n P}
  zero_mem' := fun n _ _ _ => (Blade.band n P).zero_mem
  add_mem' ha hb n _ _ hp := (Blade.band n P).add_mem (ha hp) (hb hp)
  smul_mem' r _ ha n _ _ hp := (Blade.band n P).smul_mem r (ha hp)

variable (X) in
/-- Total degree k. -/
def grade (k : ℕ) : Submodule ℂ (Form X) := band X (fun p q => p+q=k)

variable (X) in
/-- Holomorphic degree ≥ k. -/
def fil (k : ℕ) : Submodule ℂ (Form X) := band X (fun p _ => k ≤ p)

variable {P Q R : ℕ → ℕ → Prop} {a b : Form X}

lemma mem_band : a ∈ band X P ↔
    ∀ ⦃n : ℕ⦄ ⦃p : V n → X⦄ ⦃z⦄, Plot p z → a.ev p z ∈ Blade.band n P := Iff.rfl

lemma mem_band' : a ∈ band X P ↔ ∀ f : ℕ → ℕ → ℂ,
    (∀ ⦃p q⦄, P p q → f p q = 0) → paint f a = 0 := by
  constructor
  · intro h f hf
    exact ext fun _ _ _ hp => Blade.mem_band'.mp (h hp) f hf
  · intro h _ p z hp
    rw [Blade.mem_band']
    intro f hf
    rw [← ev_paint, h f hf, ev_zero]

lemma band_mono (h : ∀ ⦃p q⦄, P p q → Q p q) : band X P ≤ band X Q := by
  intro _ ha
  rw [mem_band']
  exact fun f hf => mem_band'.mp ha f (fun _ _ hp => hf (h hp))

lemma mul_mem_band (ha : a ∈ band X P) (hb : b ∈ band X Q)
    (h : ∀ ⦃p q p' q'⦄, P p q → Q p' q' → R (p+p') (q+q')) :
    a*b ∈ band X R :=
  fun _ _ _ hp => Blade.mul_mem_band (ha hp) (hb hp) h

lemma cc_mem_band (ha : a ∈ band X P) (h : ∀ ⦃p q⦄, P p q → Q q p) :
    cc a ∈ band X Q := by
  rw [mem_band']
  intro f hf
  rw [paint_cc, mem_band'.mp ha, map_zero]
  intro p q hpq
  rw [hf (h hpq), map_zero]

lemma paint_eq_of_mem_band {f : ℕ → ℕ → ℂ} {r : ℂ}
    (ha : a ∈ band X P) (hf : ∀ ⦃p q⦄, P p q → f p q = r) :
    paint f a = r • a :=
  ext fun _ _ _ hp => Blade.paint_eq_of_mem_band (ha hp) hf

variable {k l : ℕ}

lemma mul_mem_grade (ha : a ∈ grade X k) (hb : b ∈ grade X l) :
    a*b ∈ grade X (k+l) :=
  mul_mem_band ha hb (by intros; omega)

lemma mul_mem_fil (ha : a ∈ fil X k) (hb : b ∈ fil X l) :
    a*b ∈ fil X (k+l) :=
  mul_mem_band ha hb (fun _ _ _ _ => Nat.add_le_add)

lemma graded_comm (ha : a ∈ grade X k) (hb : b ∈ grade X l) :
    a*b = (-1 : ℂ)^(k*l) • (b*a) :=
  ext fun _ _ _ hp => Blade.graded_comm (ha hp) (hb hp)

lemma cc_mem_grade (ha : a ∈ grade X k) :
    cc a ∈ grade X k :=
  cc_mem_band ha (fun _ _ h => (Nat.add_comm ..).trans h)

lemma fil_anti (h : k ≤ l) : fil X l ≤ fil X k :=
  band_mono (fun _ _ h' => h.trans h')

lemma mem_fil_zero (a : Form X) : a ∈ fil X 0 :=
  fun _ _ _ _ _ hw => (hw (Nat.zero_le _)).elim

end Form
end OAI.AlgebraicGeometry.Langlands.Betti
