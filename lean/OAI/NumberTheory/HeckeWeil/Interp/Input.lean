module

public import OAI.NumberTheory.HeckeWeil.Interp.Geo

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Interp

open AR Real Filter
open scoped Topology

variable {K : Type} [Field K] [NumberField K]

/-- Downward restriction (part of the structure from any integral map). -/
structure Restriction (A B : Geo K) where
  send : A.L → B.L
  gap_send (x y) : gap (send x) (send y) ≤ gap x y
  len_send (x) : len (send x) ≤ len x
  map : (v : PrimeOne K) → ℝ → A.Y v → B.Y v
  cap {v t} (ht : 0 ≤ t) {x} : InCap 0 t x → InCap 0 t (map v t x)
  gap_map {v t} (ht : 0 ≤ t) {x y} : InCap 0 t x → InCap 0 t y →
    gap (map v t x) (map v t y) ≤ gap x y
  sup_map {v t} (ht : 0 ≤ t) {x y} : InCap 0 t x → InCap 0 t y →
    map v t (x ⊔ y) = map v t x ⊔ map v t y
  compat {v s t} (hs : 0 ≤ s) (hst : s ≤ t) {x} : InCap 0 s x → map v s x = map v t x
  include_spec (v X) {t} (ht : 0 ≤ t) :
    map v t (A.spec v X t) ≤ B.spec v (send X) t
  determinant (X) (s : Finset (PrimeOne K)) (t : PrimeOne K → ℝ) (ht : ∀ v ∈ s, 0 ≤ t v) :
    B.ht (send X) + ↑(∑ v ∈ s, ponWt K v *
      (t v * len (send X) - len (map v (t v) (A.spec v X (t v))))) ≤ A.ht X

variable (S : System K)

/-- Rectangle and ramp values, indexed by v, interval, width, depth/top. -/
structure Jets (A : Geo K) where
  jet : (v : PrimeOne K) → Band → ℝ → ℝ → A.Y v
  ramp : (v : PrimeOne K) → Band → ℝ → ℝ → A.Y v

/-- Cut compatibility with lower and upper intervals -/
structure Rect {X : Type*} [ShiftLat X] (J : ℝ → X) (r : ℝ) : Prop where
  cap {t} (ht : 0 ≤ t) : InCap 0 t (J t)
  length {t} (ht : 0 ≤ t) : len (J t) = t * r
  lower {s t} (hs : 0 ≤ s) (hst : s ≤ t) : J t ⊓ anchor s = J s
  upper {s t} (hs : 0 ≤ s) (hst : s ≤ t) : J t ⊔ anchor s = shift (J (t - s)) s

/-- Strict window over an interval and width (not necessarily a period). -/
structure Full (D : ℝ) (v : PrimeOne K) (I : Band) (w : ℝ) : Prop where
  prime : S.L ≤ log v.p
  valid : I.Valid
  len : I.len ≤ S.L
  pos : 0 < w
  fits : w * log v.p < ambient K D

variable {A : Geo K}

structure Local (D : ℝ) (J : Jets A) : Prop where
  rect {v I w} : Full S D v I w → Rect (J.jet v I w) (w * I.len)
  mono {v I w I' w' t} : Full S D v I w → Full S D v I' w' →
    I.sub I' → w ≤ w' → 0 ≤ t → J.jet v I w t ≤ J.jet v I' w' t
  split {v I w t} : Full S D v I w → 0 ≤ t →
    ∀ x, I.lo < x → x < I.hi →
      J.jet v I w t = J.jet v ⟨I.lo, x⟩ w t ⊔ J.jet v ⟨x, I.hi⟩ w t
  generation {v I w T} : Full S D v I w → 0 ≤ T →
    IsLUB ((fun z => J.jet v I (w * (1 - z)) (T * z)) '' Set.Ico 0 1) (J.ramp v I w T)
  collide {v I w} : Full S D v I w →
    let T := w * I.u * log v.p
    J.ramp v I w T = J.ramp v (I.shift (log v.p)) w T
  aligned (P : Band) (s : Finset Band) (ks : Band → Finset ℕ) (w : Band → ℕ → ℝ) :
    P.len = S.L →
    (∀ I ∈ s, I.Valid ∧ I.sub P) →
    (s : Set Band).Pairwise Band.Apart →
    (∀ I ∈ s, ∀ i ∈ ks I, 0 < w I i) →
    (∀ I ∈ s, (∑ i ∈ ks I, w I i) * S.L < ambient K D) →
    ∀ ε > (0 : ℝ), ∀ᶠ t in atTop, ∀ y : A.Y S.ref, InCap 0 t y →
      (∀ I ∈ s, ∀ i ∈ ks I,
        J.jet S.ref (I.shift (-(i * S.L))) (w I i) t ≤ y) →
      t * ((∑ I ∈ s, ∑ i ∈ ks I, w I i * I.len) - ε) ≤ len y

/-- Jets on all tile widths -/
structure Tiles where
  geo : ℝ → Geo K
  rank_eq {D} (hD : 0 < D) : total (geo D).L = ambient K D
  jets : ∀ D, Jets (geo D)
  law {D} (hD : 0 < D) : Local S D (jets D)
  narrow {D D'} (hD : 0 < D) (h : D ≤ D') :
    ∃ f : Restriction (geo D') (geo D),
      ∀ I w, Full S D S.ref I w → ∀ t, 0 ≤ t →
        f.map S.ref t ((jets D').jet S.ref I w t) = (jets D).jet S.ref I w t

def CallBound (J : Jets A) (s : Finset (PrimeOne K)) (I : Band) (w T err : ℝ) : Prop :=
  let c := ∑ v ∈ s, ponWt K v
  let z := fun v => J.ramp v I w (T / c)
  let P := hn (aug (ponWt K) A.R A.h s z 0)
  ∀ t : ℝ, 0 ≤ t → t ≤ T →
    (∑ v ∈ s, ponWt K v * call 0 (z v) (t / c)) ≤ call 0 P t + err

def Selection (s : Finset (PrimeOne K)) (C R D : ℝ) (J : Jets A) : Prop :=
  ∀ (slide : Bool) (I : Band) (w : ℝ), I.len = S.L → 0 < w →
    D / w ≤ R ^ (1 / C) →
    (∀ v ∈ s, 2 * w * log v.p ≤ ambient K D) →
    ∃ I' : Band, ∃ w' : ℝ, I'.len = S.L ∧
      (if slide then I'.u ∈ Set.Icc I.u (1.2 * I.u) ∧ w' = w
       else I' = I ∧ w' ∈ Set.Icc w (1.2 * w)) ∧
      CallBound J s I' w' (R * w * I.u)
        (D * w' * I'.mass + I'.u * w' ^ 2 * (log R) ^ C)

variable {S}

/-- Interpolation hypothesis: PF selection, uniform in tile width and slope. -/
def HasPF (T : Tiles S) : Prop :=
  ∀ s : Finset (PrimeOne K), S.ref ∈ s → s.card ≤ 2 → (∀ v ∈ s, S.L ≤ log v.p) →
    ∃ C : ℝ, 100 ≤ C ∧
      ∀ᶠ R : ℝ in atTop, ∀ D, 0 < D → Selection S s C R D (T.jets D)

end OAI.NumberTheory.HeckeWeil.Interp
