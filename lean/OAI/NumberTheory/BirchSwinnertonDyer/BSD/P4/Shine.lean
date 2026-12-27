module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SurfMist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Freq
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.Period
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.FrameRules
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.Represents

/-!
# Phase integral representatives of crystalline periods
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open Common.Hodge P3 _root_.MeasureTheory MeasureTheory Filter

namespace MatRep

variable {p : Nat.Primes} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A simple integral representative throughout phase space. -/
def Shines (X : LocalRep p ι) (c : ℝ) (N : ℕ) (v : X.DC) (a : ι → Mist p) :=
  ∀ θ, X.Represents (freq p c θ) (X.frame (freq p c θ)) N v (fun i => a i θ)

/-- A crystalline vector is clear if it has an integral representative
up to the indicated exponent, at this cutoff. -/
def Clear (X : LocalRep p ι) (c : ℝ) (N : ℕ) (v : X.DC) :=
  ∃ a, X.Shines c N v a

variable {X : LocalRep p ι} {c : ℝ} {N N' : ℕ}
variable {v w : X.DC} {a b : ι → Mist p}

namespace Shines

lemma clear (ha : X.Shines c N v a) : X.Clear c N v := ⟨_,ha⟩

lemma zero (h : X.IsDR) : X.Shines c N 0 0 :=
  fun _ => Represents.zero (h.isFrame _)

lemma mono (ha : X.Shines c N v a) (le : N' ≤ N) : X.Shines c N' v a :=
  fun _ => (ha _).mono le

lemma add (ha : X.Shines c N v a) (hb : X.Shines c N w b) :
    X.Shines c N (v+w) (a+b) :=
  fun _ => (ha _).add (hb _)

lemma neg (ha : X.Shines c N v a) : X.Shines c N (-v) (-a) :=
  fun _ => (ha _).neg

lemma smul (ha : X.Shines c N v a) (x : ℤ_[p]) :
    X.Shines c N ((x : ℚ_[p]) • v) (algebraMap _ (Mist p) x • a) :=
  fun _ => (ha _).smul x

lemma scale (ha : X.Shines c N v a) (k : ℕ) :
    X.Shines c N ((p : ℚ_[p])^k • v) ((p : Mist p)^k • a) := by
  simpa using ha.smul ((p : ℤ_[p])^k)

lemma unique (ha : X.Shines c N v a) (hb : X.Shines c N v b) (i) :
    Mist.z p ^ N ∣ a i - b i :=
  (Mist.z_pow_dvd ..).mpr (fun _ => (ha _).unique (hb _) i)

lemma congr (ha : X.Shines c N v a)
    (d : ∀ i, Mist.z p ^ N ∣ a i - b i) :
    X.Shines c N v b :=
  fun _ => (ha _).congr fun i => (Mist.z_pow_dvd ..).mp (d i) _

end Shines

namespace Clear

lemma mono (h : X.Clear c N v) (le : N' ≤ N) : X.Clear c N' v :=
  let ⟨_,ha⟩ := h
  (ha.mono le).clear

lemma add (h : X.Clear c N v) (h' : X.Clear c N w) :
    X.Clear c N (v+w) :=
  let ⟨_,ha⟩ := h
  let ⟨_,hb⟩ := h'
  (ha.add hb).clear

lemma neg (h : X.Clear c N v) : X.Clear c N (-v) :=
  let ⟨_,ha⟩ := h
  ha.neg.clear

lemma sub (h : X.Clear c N v) (h' : X.Clear c N w) :
    X.Clear c N (v-w) := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

lemma smul (h : X.Clear c N v) (x : ℤ_[p]) :
    X.Clear c N ((x : ℚ_[p]) • v) :=
  let ⟨_,ha⟩ := h
  (ha.smul x).clear

lemma scale (h : X.Clear c N v) (k : ℕ) :
    X.Clear c N ((p : ℚ_[p])^k • v) :=
  let ⟨_,ha⟩ := h
  (ha.scale k).clear

lemma scale_mono {k k' : ℕ} (h : X.Clear c N ((p : ℚ_[p])^k • v)) (le : k ≤ k') :
    X.Clear c N ((p : ℚ_[p])^k' • v) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [add_comm,pow_add,mul_smul]
  exact h.scale j

end Clear

lemma clear_iff : X.Clear c N v ↔
    ∀ θ, ∃ a, X.Represents (freq p c θ) (X.frame (freq p c θ)) N v a := by
  refine ⟨fun ⟨_,ha⟩ _ => ⟨_,ha _⟩, fun h => ?_⟩
  obtain ⟨g,hg⟩ := SimpleFunc.pointwise_choice
    (fun j => X.Represents j (X.frame j) N v) (freq p c) h
  exact ⟨fun i => g.map (fun x : ι → AInf p => x i), hg⟩

namespace IsDR

lemma clear_zero (h : X.IsDR) : X.Clear c N 0 :=
  (Shines.zero h).clear

lemma eventually_clear (h : X.IsDR) (c) (N) (v) :
    ∀ᶠ k : ℕ in atTop, X.Clear c N ((p : ℚ_[p])^k • v) := by
  simp only [clear_iff]
  apply SimpleFunc.eventually_pointwise (freq p c)
    (fun j k => ∃ a, X.Represents j (X.frame j) N ((p : ℚ_[p])^k • v) a)
  intro θ
  obtain ⟨k,_,ha⟩ := (h.isFrame (freq p c θ)).exists_represents N v
  filter_upwards [eventually_ge_atTop k] with k' le
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [add_comm,pow_add,mul_smul]
  exact ⟨_,ha.scale j⟩

end IsDR

end MatRep

namespace Surf

open MatRep

variable {ι κ : Type} [DecidableEq ι] [Fintype κ]
variable {A B : Type*} [CommRing A] [CommRing B]

/-- Inverse witness in one direction, modulo an element and up to scalar. -/
def Turns (z d : A) (M : Matrix ι κ A) (N : Matrix κ ι A) :=
  ∀ i j, z ∣ (M * N - d • (1 : Matrix ι ι A)) i j

namespace Turns

variable {z d : A} {M : Matrix ι κ A} {N : Matrix κ ι A}

lemma scale (h : Turns z d M N) (x : A) :
    Turns z (x^2*d) (x • M) (x • N) := by
  intro i j
  rw [pow_two, mul_smul, mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, ← smul_sub,
    Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (h i j) _) _

lemma map_eq (f : A →+* B) :
    (M * N - d • (1 : Matrix ι ι A)).map f =
      M.map f * N.map f - f d • (1 : Matrix ι ι B) := by
  rw [← Matrix.map_mul, ← Matrix.map_one f (map_zero _) (map_one _)]
  ext i j
  simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub, map_mul]

lemma map (h : Turns z d M N) (f : A →+* B) :
    Turns (f z) (f d) (M.map f) (N.map f) := by
  intro i j
  rw [← map_eq]
  exact map_dvd f (h i j)

lemma of_pointwise {Ω : Type*} [MeasurableSpace Ω]
    {z d : SimpleFunc Ω A} {M : Matrix ι κ (SimpleFunc Ω A)}
    {N : Matrix κ ι (SimpleFunc Ω A)}
    (h : ∀ x, Turns (z x) (d x)
      (M.map (SimpleFunc.evalRingHom x)) (N.map (SimpleFunc.evalRingHom x))) :
    Turns z d M N := by
  intro i j
  rw [SimpleFunc.dvd_iff]
  intro x
  change _ ∣ (M * N - d • (1 : Matrix ι ι (SimpleFunc Ω A))).map
    (SimpleFunc.evalRingHom x) i j
  rw [map_eq]
  exact h x i j

end Turns
end Surf

namespace MatRep
open Surf

variable {p : Nat.Primes} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {X : LocalRep p ι} (N : ℕ) (b : Module.Basis κ ℚ_[p] X.DC)

private def Wtn (j : ℤ) (k : ℕ)
    (w : Matrix ι κ (AInf p) × Matrix κ ι (AInf p)) : Prop :=
  (∀ i, X.Represents j (X.frame j) N ((p : ℚ_[p])^k • b i) (w.1.col i)) ∧
  Turns (AInf.z p^N) ((p : AInf p)^(2*k)) w.1 w.2 ∧
  Turns (AInf.z p^N) ((p : AInf p)^(2*k)) w.2 w.1

private lemma freq_wtn (hX : X.IsCris) (h : X.IsDR) (j) :
    ∀ᶠ k in atTop, ∃ w, Wtn N b j k w := by
  obtain ⟨k,M,L,m,f,g⟩ := (h.isFrame j).exists_represents_iso hX N b
  change Turns _ _ M L at f
  change Turns _ _ L M at g
  filter_upwards [eventually_ge_atTop k] with k' le
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le le
  let x := (p : AInf p)^u
  rw [add_comm]
  have : (p : AInf p)^(2*(u+k)) = x^2 * (p : AInf p)^(2*k) := by
    rw [mul_add,pow_add,mul_comm 2 u,pow_mul]
  refine ⟨(x • M, x • L), ?_, this.symm ▸ f.scale x, this.symm ▸ g.scale x⟩
  intro i
  rw [pow_add, mul_smul]
  exact (m i).scale u

lemma eventually_shines_basis (hX : X.IsCris) (h : X.IsDR) (c : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∃ (M : Matrix ι κ (Mist p)) (L : Matrix κ ι (Mist p)),
      (∀ i, X.Shines c N ((p : ℚ_[p])^k • b i) (M.col i)) ∧
      Turns (Mist.z p^N) ((p : Mist p)^(2*k)) M L ∧
      Turns (Mist.z p^N) ((p : Mist p)^(2*k)) L M := by
  have hw : ∀ᶠ k in atTop, ∀ θ, ∃ w, Wtn N b (freq p c θ) k w :=
    SimpleFunc.eventually_pointwise (freq p c) (fun j k => ∃ w, Wtn N b j k w)
      fun _ => freq_wtn N b hX h _
  filter_upwards [hw] with k hk
  obtain ⟨g,hg⟩ := SimpleFunc.pointwise_choice
    (fun j => Wtn N b j k) (freq p c) hk
  let Ω := Matrix ι κ (AInf p) × Matrix κ ι (AInf p)
  refine ⟨.of (fun i j => g.map fun w : Ω => w.1 i j),
    .of (fun i j => g.map fun w : Ω => w.2 i j),
    fun i θ => (hg θ).1 i, Turns.of_pointwise fun θ => ?_, Turns.of_pointwise fun θ => ?_⟩
  · simp
    exact (hg θ).2.1
  · simp
    exact (hg θ).2.2

end MatRep
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
