module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald.River
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Coat
public import OAI.NumberTheory.Langlands.BlochKato.TP.CapOp

/-!
# Finite Wald interface: stack, naturality and prices

Separate purely lattice properties from changes of patch and seam crossings.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald

open Studio Local CMP

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {F : Warp R (Paint K)}
  {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
  {N : Nominal R} {B : Album N} {T : Staff F I}

/-- Matching parameters for insertion at a fan. -/
def Base (X : Fan) (x : ℕ) (k : Set (Paint K)) : Prop := X.root = x ∧ X.cut K = k

variable (H : River p B T)

structure River.Lattice : Prop where
  strong {X x k} (h : Base X x k) (A C) {V d} (here : Here V d)
    (hp : (rat p).toPlace ∈ V)
    {u : ↥V → Tuner} (hu : ∀ v, (u v).v = v.val) (m) :
    H.Strong X x k A C d V u m
  injective {X x k} (h : Base X x k) (A C d) {u : Tuner} {v} (hv : u.v = v) (m) :
    Function.Injective (H.ins X x k A C d v u m)
  range {X x k} (h : Base X x k) (A C d) {u : Tuner} {v} (hv : u.v = v)
    (off : v ≠ (rat p).toPlace) (m) :
    (H.ins X x k A C d v u m).range = (B.fil _ _).tail v (d v)
  down {X x k} (h : Base X x k) (A C d) {u : Tuner} {v} (hv : u.v = v)
    {m n : ℕ} (i : m ≤ n) (z) :
    H.ins X x k A C d v u m
      ((((T.patch x A C).cap _ _ _).down i).cycles 0 z) =
    (B.map (digits.down p I i) _).loc v (H.ins X x k A C d v u n z)
  up {X x k} (h : Base X x k) (A C) {d e} (i : e ≤ d)
    {u : Tuner} {v} (hv : u.v = v) (m z) :
    H.ins X x k A C e v u m
      ((((T.patch x A C).F m).capUp _ _ (neg_le_neg (drip_mono K x i))).cycles 0 z) =
    H.ins X x k A C d v u m z
  face {X Y} (q : X ≤ Y) {x k j} (h : Base X x k) (h' : Base Y x j) (A C d)
    {u : Tuner} {v} (hv : u.v = v) (m)
    (cov : ((T.patch x A C).F m).Covers j k)
    (i : ((T.patch x A C).F m).CapTo
      [u.trig K x] j (-drip K x d) [u.trig K x] k (-drip K x d))
    (z) :
    H.ins X x k A C d v u m (i.map.cycles 0 z) =
    (B.plain _ (Fan.test_mono q)).loc v (H.ins Y x j A C d v u m z)

structure River.Flows {S : Shader p I} (O : Coat S T)
    (ρ : AbsGal ℚ →* Matrix I I ℤ_[p]) (D : Finset VPlace) : Prop extends H.Lattice where
  raise {X x k} (h : Base X x k) {A C A' C'} (s : S.Step A C A' C') (d)
    {u : Tuner} {v} (hv : u.v = v) (m z) :
    H.ins X x k A' C' d v u m
      (((((T.raise x A C A' C').op m).cut (Set.empty_subset k)).capDiag _ _).cycles 0 z) =
    H.ins X x k A C d v u m z
  move {X Y} (q : X ≤ Y) {x k y j} (h : Base X x k) (h' : Base Y y j)
    {E} (he : turn ((X.win y).run K) = E) (mem : {seam x y E} ⊆ k)
    {A C A' C' l h₀ b d e}
    (price : O.Price D x y E A C A' C' l h₀ b (-drip K x d - -drip K y e))
    {u : Tuner} {v} (hv : u.v = v) (m)
    (cov : ((T.patch y A' C').F m).Covers j k)
    (i : ((T.patch y A' C').F m).CapTo
      [u.trig K y] j (-drip K y e) [u.trig K x] k (-drip K y e))
    (z) :
    H.ins X x k A C d v u m
      (((((T.move x y E A C A' C' (-drip K x d - -drip K y e)).op m).cut mem).capMap _
          (add_sub_cancel _ _).le).cycles 0
        (i.map.cycles 0 z)) =
    (B.switch (fun g => digits.mat m (ρ g)) (Fan.test_mono q)).loc v
      (H.ins Y y j A' C' e v u m z)

end OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald
