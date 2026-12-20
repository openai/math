module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.RFDefs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

open Sheet Coh

/-- A band charge and its frequency-weighted version. -/
structure Band.Weighted (I : Band) (m mν : Band → ℝ) : Prop where
  nonneg {J} (h : J ≤ I) : 0 ≤ m J
  lo {J} (h : J ≤ I) : m J * J.nuLo ≤ mν J
  hi {J} (h : J ≤ I) : mν J ≤ m J * J.nuHi
  add {J} (h : J ≤ I) {ι : Type} [Fintype ι] {f : ι → Band} (part : J.Subdivision f) :
    ∑ i, m (f i) = m J
  addν {J} (h : J ≤ I) {ι : Type} [Fintype ι] {f : ι → Band} (part : J.Subdivision f) :
    ∑ i, mν (f i) = mν J

/-- Lower and upper masked *co*lengths. In applications: working in the dual
cut lattice decomposed by a mask, `L` is length intersecting with that mask,
`U` length projecting to that mask. -/
structure Sheet.Ob.Colengths {C : Sheet} (X : C.Ob) (L U : C.Cut → ℝ) : Prop where
  le {a} : a ≤ X.full → L a ≤ U a
  anti_L {a b} : a ≤ b → b ≤ X.full → L b ≤ L a
  anti_U {a b} : a ≤ b → b ≤ X.full → U b ≤ U a
  super_L {a b} : a ≤ X.full → b ≤ X.full → L a + L b ≤ L (a ⊔ b) + L (a ⊓ b)
  sub_U {a b} : a ≤ X.full → b ≤ X.full → U (a ⊔ b) + U (a ⊓ b) ≤ U a + U b

namespace Sheet.Table

/-- Vanishing on box B at duration d inside slot M at duration D. -/
def crossKer {W : Coh} [W.Here] (F : W.C.RF) (p : Nat.Primes) (w : ℝ)
    (M : Box) (D : ℝ) (B : Box) (d : ℝ) : W.C.Cut :=
  (F.cross p d M B w ⊚ (W.place p).down D d (F.S M w)).ker

variable {W : Coh} [W.Here]

structure MaxEval (F : W.C.RF) : Prop where
  joint_epi {w : ℝ} {ι : Type} [Fintype ι] {B : ι → Box}
    (disj : Pairwise fun i j ↦ (B i).band.Disj (B j).band)
    (mass : ∑ i, (B i).mass ≤ w) : (W.η.arr (F.joint B w)).Epi
  joint_mono {w : ℝ} {ι : Type} [Fintype ι] {B : ι → Box}
    (disj : Pairwise fun i j ↦ (B i).band.Disj (B j).band)
    (mass : w ≤ ∑ i, (B i).mass) : (W.η.arr (F.joint B w)).Mono
  eval_epi {B : Box} {w : ℝ} (mass : B.mass ≤ w) : (W.η.arr (F.eval B w)).Epi
  eval_mono {B : Box} {w : ℝ} (mass : w ≤ B.mass) : (W.η.arr (F.eval B w)).Mono

/-- Two-band prefix inclusion inside a common slot. -/
def PairOverlap (F : W.C.RF) (p : Nat.Primes) (w : ℝ) : Prop :=
  ∀ {I J : Band} (_ : J = I.translate (logPrime p))
    {M : Box} {D a b : ℝ} (_ : 0 ≤ a) (_ : 0 ≤ b)
    (_ : (a + b) * (logPrime p * I.nuHi) ≤ D)
    (_ : Box.Cross p D M (I.box (a + b))) (_ : Box.Cross p D M (J.box (a + b)))
    {c d : ℝ} (_ : 0 ≤ c) (_ : 0 ≤ d) (_ : d ≤ (a + b - c) * (logPrime p * I.nuLo)),
    F.crossKer p w M D (I.box a) D ⊓ F.crossKer p w M D (J.box b) D ≤
      F.crossKer p w M D (I.box c) d ⊓ F.crossKer p w M D (J.box c) d

/-- Three-band collision lower bound. -/
def ThreeCollision (F : W.C.RF) (p : Nat.Primes) (w : ℝ) : Prop :=
  ∀ {I J K : Band} (_ : J = I.translate (logPrime p)) (_ : K = J.translate (logPrime p))
    {M : Box} {D a b c H : ℝ} (_ : 0 ≤ a) (_ : 0 ≤ b) (_ : 0 ≤ c) (_ : a + b + c ≤ H)
    (_ : H * (logPrime p * J.nuHi) ≤ D)
    (_ : Box.Cross p D M (I.box H)) (_ : Box.Cross p D M (J.box H))
    (_ : Box.Cross p D M (K.box H))
    {m mν : Band → ℝ} (_ : I.Weighted m mν)
    {L U : W.C.Cut → ℝ} (_ : ((W.place p).red D (F.S M w)).Colengths L U)
    (_ : ∀ (j : ℕ), j ≤ 2 → ∀ (I' : Band), I' ≤ I →
           ∀ t ∈ Set.Icc 0 H, ∀ d ∈ Set.Icc 0 D,
           let x := F.crossKer p w M D ((I'.translate (j * logPrime p)).box t) d
           L x = m I' * t * d ∧ U x = m I' * t * d),
    logPrime p * mν I * (a + p.val * b) * c ≤ L
      (F.crossKer p w M D (K.box c) D ⊔
       (F.crossKer p w M D (I.box a) D ⊓ F.crossKer p w M D (J.box b) D))

end Sheet.Table

class SlotTheory : Prop where
  maxEval {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF} (h : F.WeakRF P) : F.MaxEval
  upgrade {W : Coh} [W.Here] [W.TorComplete] {P : GoodSet} {F : W.C.RF}
    (h : F.PeriodRF P)
    (lower : ∀ (B : Box) (p : Nat.Primes), p ∈ P → ∀ u v, u ≤ v →
      ((F.slot B).rad p u v).im ≤ (W.place p).power (B.lowDepth p (v-u)) (F.S B v))
    (slope : ∀ (B : Box) (u v : ℝ), u ≤ v →
      W.d (F.S B v) - W.d (F.S B u) ≤ F.ρ * B.vol * (v-u)) :
    F.SharpRF P
  pairOverlap {W : Coh} [W.Here] [W.TorComplete] {P : GoodSet} {F : W.C.RF}
    (h : F.WeakRF P) {p : Nat.Primes} (hp : p ∈ P) (w : ℝ) : F.PairOverlap p w
  threeCollision {W : Coh} [W.Here] [W.TorComplete] {P : GoodSet} {F : W.C.RF}
    (h : F.WeakRF P) {p : Nat.Primes} (hp : p ∈ P) (w : ℝ) : F.ThreeCollision p w

namespace Sheet.Table.WeakRF

theorem maxEval [SlotTheory] {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF}
    (h : F.WeakRF P) : F.MaxEval :=
  SlotTheory.maxEval h

end Sheet.Table.WeakRF
end OAI.NumberTheory.BSD.RADCOM
