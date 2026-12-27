module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Equivariance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Length
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Entropy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Continuous
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Rings

/-!
# Snapshots, coils and approximation tests
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD BSD.P3
open _root_.CategoryTheory CategoryTheory Limits Filter Topology

open Probe Probe.RAb P3 P3.Vol P3.Support SharedCat
open scoped ENNReal ERankMetric
attribute [-simp] End.one_def End.mul_def

variable (R : Realization)

/-! ## Words, levels and paint -/

/-- A rational word. Not restricted to tame words here. -/
abbrev Word := End R.W

/-- A finite-level operator. We allow level zero: the lattice itself. -/
abbrev At (m : ℕ) := End (R.Wmod m)

/-- A binary relation at finite level. -/
abbrev Bin (m : ℕ) := Subobject (Power (R.Wmod m) Bool)

abbrev Paint (m : ℕ) := R.paint.finite m

abbrev arch : Word R →+* End R.W.arch :=
  Lat.archAct (RingHom.id _)

theorem arch_injective : Function.Injective (arch R) :=
  Lat.archAct_injective _ Function.injective_id

variable {R} {m : ℕ}

abbrev Integral (f : Word R) : Prop := f.asHom.Integral

abbrev Standard (f : Word R) : Prop := R.paint.Operator (arch R f)

abbrev picture (x : At R m) : Bin R m := graphRel x.asHom

/-- The integral graph (both legs on the lattice). -/
def disc (f : Word R) : Bin R 0 :=
  (graphRel (arch R f).asHom.hom).pull (powerMap _ R.wincl)

/-- The integral graph reduced modulo `m`. -/
def snap (m : ℕ) (f : Word R) : Bin R m :=
  (disc f).push (powerMap _ (R.trans (dvd_zero m)))

/-! ## Primary towers -/

variable (R)

@[ext] structure Coil (p : Nat.Primes) where
  entry (j : ℕ) : At R (p.val^j)
  red {i j} (h : i ≤ j) : R.red (pow_dvd_pow _ h) (entry j) = entry i

variable {R} {p : Nat.Primes}

/-- This word acts at `p`, giving the indicated tower. -/
def Coil.Acts (κ : Coil R p) (f : Word R) : Prop :=
  ∀ j, snap (p.val^j) f = picture (κ.entry j)

/-- Integral action at level m. -/
def ink (m : ℕ) {f : Word R} (h : Integral f) : At R m :=
  R.red (dvd_zero m) (End.of (show R.Wmod 0 ⟶ R.Wmod 0 from f.asHom.disc h))

/-- Integral words act everywhere. -/
def integralCoil (p : Nat.Primes) {f : Word R} (h : Integral f) : Coil R p where
  entry j := ink (p.val^j) h
  red _ := by simp [ink, R.red_red]

/-! ## Approximation -/

def weight (m : ℕ) : ℝ≥0∞ := ENNReal.ofReal (Real.log m)

def loss (a b : Bin R m) : ℝ≥0∞ := edist a b / weight m

def CloseTo (m : ℕ → ℕ) (a b : ∀ i, Bin R (m i)) : Prop :=
  Tendsto (fun i => loss (a i) (b i)) atTop (𝓝 0)

def Shadows (P : ∀ q : Nat.Primes, ∀ j : ℕ, Bin R (q.val^j) → Prop) (f : Word R) : Prop :=
  ∃ (q : ℕ → Nat.Primes) (k : ℕ → ℕ) (a : ∀ i, Bin R ((q i).val ^ k i)),
    (∀ i, P (q i) (k i) (a i)) ∧
    Tendsto (fun i => (q i).val ^ k i) atTop atTop ∧
    CloseTo (fun i => (q i).val ^ k i) (fun _ => snap _ f) a

def Tracks (P : ∀ j : ℕ, Bin R (p.val^j) → Prop) (κ : Coil R p) : Prop :=
  ∃ (k : ℕ → ℕ) (a : ∀ i, Bin R (p.val ^ k i)),
    (∀ i, P (k i) (a i)) ∧
    Tendsto k atTop atTop ∧
    CloseTo (fun i => p.val ^ k i) (fun i => picture (κ.entry (k i))) a

/-! ## Some useful simplifications -/

theorem weight_ne_top (m : ℕ) : weight m ≠ ∞ := ENNReal.ofReal_ne_top

theorem elen_eq (R : Realization) (m : ℕ) [NeZero m] :
    elen (R.Wmod m) = weight m := R.entropy_Wmod m

theorem elen_finite (R : Realization) (m : ℕ) [NeZero m] :
    elen (R.Wmod m) ≠ ∞ := (elen_eq R m).trans_ne (weight_ne_top m)

theorem ink_red {n} (d : m ∣ n) {f : Word R} (h : Integral f) :
    R.red d (ink n h) = ink m h := by rw [ink, R.red_red]; rfl

theorem loss_self (a : Bin R m) : loss a a = 0 := by simp [loss]

theorem closeTo_self (m : ℕ → ℕ) (a : ∀ i, Bin R (m i)) : CloseTo m a a := by
  unfold CloseTo
  simp only [loss_self]
  exact tendsto_const_nhds

lemma Shadows.mono {P Q : ∀ q : Nat.Primes, ∀ j : ℕ, Bin R (q.val^j) → Prop}
    {f : Word R} (h : Shadows P f) (le : P ≤ Q) : Shadows Q f := by
  obtain ⟨q,k,a,h,t,c⟩ := h
  exact ⟨q,k,a,fun i => le _ _ _ (h i),t,c⟩

lemma Tracks.mono {P Q : ∀ j : ℕ, Bin R (p.val^j) → Prop}
    {κ : Coil R p} (h : Tracks P κ) (le : P ≤ Q) : Tracks Q κ := by
  obtain ⟨k,a,h,t,c⟩ := h
  exact ⟨k,a,fun i => le _ _ (h i),t,c⟩

/-! ## Snapshots, paint and integrality -/

theorem snap_zero (f : Word R) : snap 0 f = disc f := by simp [snap]

theorem push_snap {n} (h : m ∣ n) (f : Word R) :
    (snap n f).push (powerMap Bool (R.trans h)) = snap m f := by
  rw [snap, ← Subobject.push_comp, ← powerMap_comp, trans_trans]
  rfl

theorem Standard.disc_paint {f : Word R} (h : Standard f) :
    R.paint.disc.Good (disc f) :=
  R.paint.restrict (R.paint.localPP.closed_graphRel _) h

theorem Standard.paint {f : Word R} (h : Standard f) (m) :
    (Paint R m).Good (snap m f) :=
  PPSystem.Descends.push (R.paint.descends m) h.disc_paint

lemma pull_graphRel {C : Type*} [Category* C] [Abelian C] {X Y : C}
    {a : X ⟶ X} {b : Y ⟶ Y} (g : X ⟶ Y) [Mono g] (h : a ≫ g = g ≫ b) :
    (graphRel b).pull (powerMap Bool g) = graphRel a := by
  refine eq_of_forall_le_iff fun s => ?_
  rw [← Subobject.push_arrow_top s, Subobject.push_top, ← Subobject.push_le_iff_le_pull,
    ← Subobject.image_comp, image_le_graphRel, image_le_graphRel]
  conv_rhs => rw [← cancel_mono g]
  simp [h]

theorem snap_ink (m : ℕ) {f : Word R} (h : Integral f) :
    snap m f = picture (ink m h) := by
  let x : At R 0 := End.of (show R.Wmod 0 ⟶ R.Wmod 0 from f.asHom.disc h)
  have : disc f = picture x :=
    pull_graphRel _ (f.asHom.hasDisc h)
  rw [snap, this]
  exact graphRel_naturality _ (R.trans_red' _ x).symm

theorem integralCoil_acts (p : Nat.Primes) {f : Word R} (h : Integral f) :
    (integralCoil p h).Acts f := fun _ => snap_ink _ h

theorem Coil.Acts.unique {κ μ : Coil R p} {f : Word R}
    (h : κ.Acts f) (h' : μ.Acts f) : κ = μ :=
  Coil.ext <| funext fun j => graphRel_injective ((h j).symm.trans (h' j))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits
