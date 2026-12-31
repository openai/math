module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Law
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Iso
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Bundle.Slots

/-!
# Literal price law helper API
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal

open OC Filter

section Gauge

variable {s : Scale} {F : Type} [CommRing F]

/-- Realizing the scores on a slot by scaling factors. -/
def Budget.Realize (p : Budget s F) {X : Space s} (c : Scores X)
    (m : ∀ k, X.basis k → F) : Prop :=
  p.adm (fun k => Set.range (m k)) ∧
  ∀ ε > 0, ∀ᶠ k in s.U, ∀ i, p.le k (m k i) (c.val k i + ε)

def Budget.Factors (p : Budget s F) {X : Space s} (c : Scores X)
    (m : ∀ k, X.basis k → F) : Prop :=
  p.Realize c m ∧ ∃ n, p.Realize (-c) n ∧ ∀ᶠ k in s.U, ∀ i, m k i * n k i = 1

def Budget.Scalable (p : Budget s F) : Prop :=
  ∀ (X : Space s) (c : Scores X), ∃ m, p.Factors c m

/-- Reconfigurations, also allowing moving slot scores to scalar factors. -/
inductive IsGauge (p : Budget s F) :
    (A B : Bundle s) → (∀ k, B.Row k ≃ A.Row k) → (∀ k, B.Row k → F) → Prop
  | iso {A B} (e : Iso B A) : IsGauge p A B e.row (fun _ _ => 1)
  | trans {A B C e f m n} : IsGauge p A B e m → IsGauge p B C f n →
      IsGauge p A C (fun k => (f k).trans (e k)) (fun k a => m k (f k a) * n k a)
  | pair {A B C D e f m n} : IsGauge p A B e m → IsGauge p C D f n →
      IsGauge p (A ⊗ᵦ C) (B ⊗ᵦ D) (fun k => (e k).prodCongr (f k))
        (fun k a => m k a.1 * n k a.2)
  | clear {X : Space s} {c : Scores X} {m} (t : ℝ) : p.Factors c m →
      IsGauge p (.leaf X t c) (.leaf X t) (fun _ => .refl _) m

structure Gauge (p : Budget s F) (A B : Bundle s) where
  row : ∀ k, B.Row k ≃ A.Row k
  factor : ∀ k, B.Row k → F
  ok : IsGauge p A B row factor

namespace Gauge

variable {p : Budget s F} {A B C D : Bundle s}

def iso (e : Iso B A) : Gauge p A B := ⟨_, _, .iso e⟩

def refl (A : Bundle s) : Gauge p A A := iso (.refl A)

def trans (e : Gauge p A B) (f : Gauge p B C) : Gauge p A C :=
  ⟨_, _, .trans e.ok f.ok⟩

def pair (e : Gauge p A B) (f : Gauge p C D) : Gauge p (A ⊗ᵦ C) (B ⊗ᵦ D) :=
  ⟨_, _, .pair e.ok f.ok⟩

end Gauge

end Gauge

/-- Build break for derived results on literal readers. -/
class Helpers : Prop where
  allowed {s : Scale} {F} [CommRing F] {p : Budget s F} {A B f} :
    Runs p A B f → Allowed p A B f

  gauge_exists {s : Scale} {F} [CommRing F] {p : Budget s F}
    (h : p.Scalable) (A : Bundle s) : ∃ X : Slots s, Nonempty (Gauge p A (.ofSlots X))
  gauge {s F N D} [CommRing F] {r : Reader s F N D} {p} (h : r.Law p)
    {A B T A' B' L} [Finite L] {f : Entries F L A B T}
    (hf : Valid p A B T f) (i : Gauge p A A') (j : Gauge p B B') {g}
    (hg : ∀ l t, ∀ᶠ k in s.U, ∀ b a,
      g l t k b a = j.factor k b * i.factor k a * f l t k (j.row k b) (i.row k a)) :
    Valid p A' B' T g ∧ r.read A' B' T g = r.read A B T f

  iso {s F N D} [CommRing F] {r : Reader s F N D} {p} (h : r.Law p)
    {A B T A' B' U L} [Finite L] {f : Entries F L A B T}
    (hf : Valid p A B T f) (i : Iso A' A) (j : Iso B' B) (t : U.Val ≃ T.Val)
    (fmt : ∀ x u v, U.fmt.eqAt x u v ↔ T.fmt.eqAt x (t u) (t v))
    (score : ∀ u, U.score u = T.score (t u))
    {g : Entries F L A' B' U}
    (hg : ∀ l u, ∀ᶠ k in s.U, ∀ b a, g l u k b a = f l (t u) k (j.row k b) (i.row k a)) :
    Valid p A' B' U g ∧ r.read A' B' U g = r.read A B T f

  split {s F N D} [CommRing F] {r : Reader s F N D} {p} (h : r.Law p)
    {L} [Finite L] (bg : D.Fam L) (w : Finset (Book N)) (T : Tag N) :
    ∃ C : ℝ, ∀ {A B U} {f : Entries F L A B (T ⊗ₜₛ U)},
      Valid p A B (T ⊗ₜₛ U) f → A.On w → B.On w → U.fmt.On w →
      ∀ c : ℝ, (∀ l t, r.price A B U (fun u => f l (t,u)) ≤ c) →
      (r.read A B (T ⊗ₜₛ U) f).eval bg ≤ ↑(C + c)

  seq {s F N D} [CommRing F] {r : Reader s F N D} {p} (h : r.Law p)
    {A B C T U L} [Finite L] {f : Entries F L A B T} {g} (hf : Valid p A B T f)
    (hg : Valid p B.opp C U g) :
    r.read A C (T ⊗ₜₛ U) (fun l t k c a => ∑ᶠ b, g l t.2 k c b * f l t.1 k b a) ≤
      r.read A B T f * r.read B.opp C U g

  control {s F N D} [CommRing F] {r : Reader s F N D} {p} (h : r.Law p)
    {A B T} {L I J K : Type} [Finite L] [Finite I] [Finite J] [Finite K]
    (x : Book N) (key : L → K) (a : I → ℝ) (b : J → ℝ)
    (f : Entries F L A B (.single x a ⊗ₜₛ T)) (hf : Valid p A B (.single x a ⊗ₜₛ T) f)
    (m : K → s.ι → J → I → F)
    (hm : ∀ v j i, p.adm (fun k => {m v k j i}))
    (c : ℝ)
    (cost : ∀ d > c, ∀ v j i, ∀ᶠ k in s.U, p.le k (m v k j i) (d + a i - b j))
    (g : Entries F L A B (.single x b ⊗ₜₛ T))
    (eq : ∀ l j t, ∀ᶠ k in s.U, ∀ y z, g l (j,t) k y z =
      ∑ᶠ i, m (key l) k j i * f l (i,t) k y z) :
    r.record x key * r.read A B (.single x b ⊗ₜₛ T) g ≤
      (r.record x key * r.read A B (.single x a ⊗ₜₛ T) f).shift c

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal
