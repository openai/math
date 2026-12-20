module
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Card
public import OAI.NumberTheory.BSD.RADCOM.C02.MoneyLse

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter
open OAI.NumberTheory.HeckeWeil.T
open scoped Classical
open OAI.NumberTheory.BSD.RADCOM.Layout

open scoped Topology

namespace OAI.NumberTheory.BSD.RADCOM.Stamp

variable {K : Type} [Field K] [CharZero K] {I : Type 1} {S : Setup K I}
  {τ : Type} {D : Decor τ} {L : Layout τ} {s : Spec S}

def Spec.mkMoney (s : Spec S) (cost : I → ℝ) : Money s.u :=
  Money.mk s.u (fun t => cost t.1)

/-- Ordinary price. -/
def Spec.ordinary (s : Spec S) (D : Decor τ) {L : Layout τ}
    (g : I → Card K D L) : WithBot (Money s.u) :=
  Money.bill s.u (fun t => D.quote t.2 (g t.1))

/-- A price *with extra legs*. Not required to be rotation-invariant,
to be common across different worlds, etc. The support restriction (`Caged`)
is important. -/
structure Hand (s : Spec S) (D : Decor τ) where
  val {L : Layout τ} (g : I → Card K D L) : WithBot (Money s.u)
  ne_bot {L : Layout τ} {g : I → Card K D L} : Caged S.u g → (val g ≠ ⊥ ↔ Live S.u g)
  dominates {L : Layout τ} {g : I → Card K D L} :
    Caged S.u g → s.ordinary D g ≤ val g
  empty {g : I → Card K D Layout.empty} :
    Caged S.u g → val g = s.ordinary D g
  prod {L M : Layout τ} {g : I → Card K D L} {h : I → Card K D M} :
    Caged S.u g → Caged S.u h →
    val (fun i => D.prod (g i) (h i)) = val g + val h
  rename {L M : Layout τ} {g : I → Card K D L} :
    Caged S.u g → ∀ e : Hom L M, val (fun i => D.rename e (g i)) = val g
  cheaper {L : Layout τ} {g h : I → Card K D L} {c : I → ℝ} :
    Caged S.u g → Caged S.u h →
    (∀ᶠ i in S.u, Gen.Cheaper (S.C i) (g i) (h i) (c i)) →
    val g ≤ val h + ↑(s.mkMoney c)

namespace Hand

/-- Unbot with an arbitrary dummy at zero cards. -/
def cash (h : Hand s D) (g : I → Card K D L) : Money s.u :=
  (h.val g).unbotD 0

/-- Price of layout identity. -/
def tax (h : Hand s D) (L : Layout τ) : Money s.u :=
  h.cash (fun _ => D.idCard K L)

/-- Direct sum law at separation `J`.

The branch must be identifiable at *all* sites, including the two ends;
layout sites aren't required. The limiting width can differ from `J`. -/
def Direct (h : Hand s D) (J : ℝ) : Prop :=
  ∀ {L : Layout τ} {g : I → Card K D L}
    {A B : ∀ i, Matrix (D.Let L) (g i).X K} {sites : I → Finset Plane} {w : ℝ},
    Caged S.u g →
    (∀ᶠ i in S.u, 0 ∈ sites i ∧ D.spot J ∈ sites i ∧ (g i).Split (sites i) (A i) (B i)) →
    Tendsto (fun i => width (sites i)) S.u (𝓝 w) →
    h.val g = Money.lse w (fun b : Bool =>
      if b then h.val (fun i => (g i).set (A i)) else h.val (fun i => (g i).set (B i)))

end Hand


section Pairing

/-- Left origin; right origin by specifying `fun i => R i × D.Let L` instead. -/
def origin (K : Type) [Field K] (R : I → Type) [∀ i, Finite (R i)] (i : I) : Gen K (R i) :=
  Gen.wire K _ 0

/-- Price of the row identity at separation `J`. -/
def Spec.rowPrice (s : Spec S) (J : ℝ) (R : I → Type) : Money s.u :=
  s.mkMoney (fun i => J * Real.log (Nat.card (R i)))

variable {R : I → Type} [∀ i, Fintype (R i)]

def Decor.joint (D : Decor τ) (J : ℝ) (x : ∀ i, Gen K (R i))
    (y : ∀ i, Gen K (R i × D.Let L)) : I → Card K D L :=
  fun i => Gen.contract D.dir J (x i) (y i)

/-- Price of a contraction less identity layout price. -/
def Hand.m (h : Hand s D) (J : ℝ) (x : ∀ i, Gen K (R i))
    (y : ∀ i, Gen K (R i × D.Let L)) : WithBot (Money s.u) :=
  h.val (D.joint J x y) + ↑(-h.tax L)

/-- Price also less row identity price, i.e. both subtractions in $q_J$. -/
def Hand.q (h : Hand s D) (J : ℝ) (x : ∀ i, Gen K (R i))
    (y : ∀ i, Gen K (R i × D.Let L)) : WithBot (Money s.u) :=
  h.m J x y + ↑(-s.rowPrice J R)

end Pairing

/-- Speed bound covering shortening and row convergence errors for tensors
mutually convertible with right origin at cost ≤ b at the center. -/
def speed (L : Layout τ) (b : ℝ) : ℝ :=
  5000 * ((Nat.card L.idx : ℝ) + 1) * b^2


/-- Shortening tower, restricted here to its consequences in local
constructions. For separation `J > 0`, use `hand J`. -/
structure Ribbon (s : Spec S) (D : Decor τ) where
  hand : ℝ → Hand s D
  direct {J : ℝ} : 0 < J → (hand J).Direct J
  anti {J H : ℝ} : 0 < J → J ≤ H →
    ∀ {L : Layout τ} {g : I → Card K D L}, Caged S.u g →
      (hand H).val g ≤ (hand J).val g
  tax_eq (J H : ℝ) (L : Layout τ) : (hand J).tax L = (hand H).tax L
  center {J H : ℝ} {L : Layout τ} {R : I → Type} [∀ i, Fintype (R i)] [∀ i, Nonempty (R i)]
    {y : ∀ i, Gen K (R i × D.Let L)} {b : ℝ} :
    0 < J → J ≤ H → 0 ≤ b → SeqClose S y (origin K _) b →
    (hand J).q J (origin K R) y ≤
      (hand H).q H (origin K R) y + ↑(Money.cast s.u (speed L b / J))


end OAI.NumberTheory.BSD.RADCOM.Stamp
