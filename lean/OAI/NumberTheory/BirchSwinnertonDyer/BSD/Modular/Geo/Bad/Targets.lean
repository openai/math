module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Silent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Clean
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Tame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad.Rows

/-!
# Geometry targets for Kummer classes

We aim for clean (everywhere Laurent-unramified) Kummer classes
of exponent m prime to q, on the geometric modular covering tuple.
Coordinates J test outer vertices over the j Gauss valuation.
The I,F statements will take inputs on these vertices (to be supplied
by cusp calculations). No choice of projection coordinate for patching
is mentioned here.

See [Results](../Results.lean) for the detection and inertia theorems
on clean Kummer classes at each of the three levels.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad
open BSD.Common

variable {L : Type} [CommRing L] [Algebra ℂ L]

/-- Target at good level. -/
structure Good (q : Nat.Primes) (J : L) : Prop where
  unique : ∀ {v w : Widget q L}, v.Gauss J → w.Gauss J → v.ker = w.ker → v = w
  detect : ∀ {m : ℕ}, ¬ q.val ∣ m → ∀ {x : Kum m L}, x.Clean ℂ →
    (∀ v : Widget q L, v.Gauss J → v.Silent x) → x = 0

variable {q : Nat.Primes}

/-- A specialization input: inertia acts trivially on every such
vertex and its residue. -/
def ProxInertia (J : L) (gal : Gq q →* (L ≃+* L)) : Prop :=
  ∀ (v : Widget q L), v.Gauss J →
    ∀ σ ∈ Iq q, v.Prox (gal σ) id

def Pins (q : Nat.Primes) (J : L) (a : L ≃ₐ[ℂ] L) : Prop :=
  ∀ v : Widget q L, v.Gauss J → ∀ x, v (a x) = v x

/-- Fourth Frobenius minus q⁴ on Kummer classes. -/
def fast (gal : Gq q →* (L ≃+* L)) {m : ℕ} : Kum m L →+ Kum m L where
  toFun x := Kum.map (gal (Fq q ^ 4)) x - (q.val ^ 4 : ℕ) • x
  map_zero' := by simp
  map_add' x y := by rw [map_add,smul_add]; abel

section I

variable {L₀ : Type} [CommRing L₀] [Algebra ℂ L₀] [IsArtinianRing L₀] {A : Type}

/-- A family of vertices on the I-level bijective with the good ones,
with identical completions. -/
structure Plus (J₀ : L₀) (J : L) (i : L₀ →ₐ[ℂ] L) (P : Widget q L → Prop) : Prop where
  gauss : ∀ v, P v → v.Gauss J
  image : ∀ v, P v → (v.comap i).Gauss J₀
  unique : ∀ v, v.Gauss J₀ → ∃! w : Widget q L, P w ∧ w.comap i = v
  dense : ∀ v, P v → v.Densifies i

/-- Geometric targets at I-level, given inertia proximity. -/
structure IGeo (J₀ : L₀) (J : L) (i : L₀ →ₐ[ℂ] L)
    (gal : Gq q →* (L ≃+* L)) (C : A → (L ≃ₐ[ℂ] L)) : Prop where
  nil : ∀ {m : ℕ}, ¬ q.val ∣ m → ∀ {x : Kum m L}, x.Clean ℂ →
    ∀ σ ∈ Iq q, ∀ τ ∈ Iq q,
      Kum.map (gal σ) (Kum.map (gal τ) x - x) = Kum.map (gal τ) x - x
  graph : ∀ {m : ℕ}, ¬ q.val ∣ m → ∀ {x : Kum m L}, x.Clean ℂ →
    (∀ c, Kum.map (C c) x = x) →
    (∀ v : Widget q L, v.Gauss J → v.Silent x) → fast gal x = 0
  lift : ∀ {P : Widget q L → Prop}, Plus J₀ J i P →
    ∀ {τ : Gq q}, IsTameGen τ → ∀ {a : L ≃ₐ[ℂ] L}, Pins q J a →
    (∀ f, gal τ (a f) = a (gal τ f)) →
    ∀ {m : ℕ}, ¬ q.val ∣ m → ∀ {x : Kum m L}, x.Clean ℂ → Kum.map (gal τ) x = x →
    ∃ y : Kum m L₀, y.Clean ℂ ∧
      ∀ v, P v → v.Silent (Kum.map a x - x - Kum.map i y)

end I

section F

open Auto.GL2 (upper diag)

variable (D : HQ q →* (L ≃ₐ[ℂ] L))

def ProxOuter (J : L) (T : L ≃+* L) (a : (ZMod q)ˣ) : Prop :=
  ∀ (v : Widget q L), v.Gauss J →
    ∃ h : HQ q, v.Prox T (D (h⁻¹ * diag 1 a * h)) ∧
      ∀ u, v.Prox (D (h⁻¹ * upper u * h)) id

def UFixed {m} (x : Kum m L) : Prop :=
  ∀ u, Kum.map (D (upper u)) x = x

def Super {m} (x : Kum m L) : Prop :=
  ∀ h, ∑ u, Kum.map (D (upper u * h)) x = 0

def diamond (T : L ≃+* L) (a : (ZMod q)ˣ) {m : ℕ} : Kum m L →+ Kum m L :=
  (Kum.map T - Kum.map (D (diag a 1))).comp
    (Kum.map T - Kum.map (D (diag 1 a)))

/-- Targets at full level. T is the action of the chosen tame generator,
N a particular Singer element (depending only on that generator).
Assume outer proximity with diagonal specified by a. -/
structure FGeo (D : HQ q →* (L ≃ₐ[ℂ] L)) (T : L ≃+* L)
    (a : (ZMod q)ˣ) (N : HQ q) : Prop where
  square : ∀ {m : ℕ}, ¬ q.val ∣ m → ∀ {x : Kum m L}, x.Clean ℂ → UFixed D x →
    diamond D T a (diamond D T a x) = 0
  sums : ∀ {m : ℕ}, ¬ q.val ∣ m → ∀ {x : Kum m L}, x.Clean ℂ → Super D x →
    Nat.card (HQ q) • (∑ i ∈ Finset.range (q.val + 1), Kum.map (T^((q.val-1)*i)) x) = 0 ∧
    Nat.card (HQ q) •
      (∑ i ∈ Finset.range (q.val ^ 2 - 1), Kum.map (T^i) (Kum.map (D (N^i)) x)) = 0

end F

section Coordinate

variable {s t : L} (e : ∀ v : Widget q L, v.Gauss s ↔ v.Gauss t)
    {gal : Gq q →* (L ≃+* L)}

include e

lemma Good.change (h : Good q s) : Good q t where
  unique hv hw := h.unique ((e _).mpr hv) ((e _).mpr hw)
  detect hm _ hx hy := h.detect hm hx fun v hv => hy v ((e _).mp hv)

lemma ProxInertia.change (h : ProxInertia s gal) : ProxInertia t gal :=
  fun v hv => h v ((e _).mpr hv)

lemma Pins.change {a} (h : Pins q s a) : Pins q t a :=
  fun v hv => h v ((e _).mpr hv)

lemma ProxOuter.change {D : HQ q →* (L ≃ₐ[ℂ] L)} {T a}
    (h : ProxOuter D s T a) : ProxOuter D t T a :=
  fun v hv => h v ((e _).mpr hv)

variable {L₀ : Type} [CommRing L₀] [Algebra ℂ L₀] [IsArtinianRing L₀]
    {i : L₀ →ₐ[ℂ] L}
    {s₀ t₀ : L₀} (e₀ : ∀ v : Widget q L₀, v.Gauss s₀ ↔ v.Gauss t₀)

include e₀

lemma Plus.change {P : Widget q L → Prop} (h : Plus s₀ s i P) : Plus t₀ t i P where
  gauss v hv := (e _).mp (h.gauss v hv)
  image v hv := (e₀ _).mp (h.image v hv)
  unique v hv := h.unique v ((e₀ _).mpr hv)
  dense := h.dense

lemma IGeo.change {A : Type} {C : A → (L ≃ₐ[ℂ] L)}
    (h : IGeo s₀ s i gal C) : IGeo t₀ t i gal C where
  nil := h.nil
  graph hm _ hx hc hy := h.graph hm hx hc fun v hv => hy v ((e _).mp hv)
  lift hP _ ht _ ha :=
    h.lift (hP.change (fun _ => (e _).symm) (fun _ => (e₀ _).symm))
      ht (ha.change fun _ => (e _).symm)

end Coordinate

omit [Algebra ℂ L] in
lemma fast_apply (gal : Gq q →* (L ≃+* L)) {m} (x : Kum m L) :
    fast gal x = Kum.map (gal (Fq q ^ 4)) x - (q.val ^ 4 : ℕ) • x := rfl

lemma diamond_apply (D : HQ q →* (L ≃ₐ[ℂ] L)) (T : L ≃+* L)
    (a : (ZMod q)ˣ) {m} (x : Kum m L) :
    diamond D T a x =
      Kum.map T (Kum.map T x - Kum.map (D (Auto.GL2.diag 1 a)) x) -
        Kum.map (D (Auto.GL2.diag a 1)) (Kum.map T x - Kum.map (D (Auto.GL2.diag 1 a)) x) := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad
