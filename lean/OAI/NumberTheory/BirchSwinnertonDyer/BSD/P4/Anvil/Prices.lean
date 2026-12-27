module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TideGauge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ArchDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Finite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.StarPilot


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Anvil

open _root_.CategoryTheory CategoryTheory BSD.Bound Depth Log P3.Vol Wide

variable {I : Type} {C : Context}

/-- AQ-good family (in particular MWeight 0). -/
abbrev Good {R : P2.Realization} (u : I → ℝ)
    {X Y : I → Raw R.W.AQ} (f : ∀ i, X i ⟶ Y i) : Prop :=
  R.W.plotAQ.Good (.basic u) (fun i => (f i).matrix)

/-- Strong clearance, used in fixed regime. -/
abbrev Strong {R : P2.Realization} (u : I → ℝ)
    {X Y : I → Raw R.W.AQ} (f : ∀ i, X i ⟶ Y i) : Prop :=
  Clearance u (fun i d => (d • f i).over R.W.iAQ)

/-- Computation is over Raw of arch endomorphisms. -/
abbrev archRaw (R : P2.Realization) := Raw.baseChange R.W.actArchA

/-- Archimedean shrink conclusion.
A section at the old cutoff `q` approximates one at the increased
cutoff `r`, after giving extra pole allowance. -/
def Shrink {R : P2.Realization} (c : ℝ) (u : I → ℝ) (T : I → Shore R)
    {q r : I → ℝ} (h : q ≤ r) {a b}
    (ha : XTide.High (fun i => (T i).toXTide) r a)
    (hb : XTide.High (fun i => (T i).toXTide) q b) (e : a ≤ b) : Prop :=
  ∃ f : ∀ i,
    (archRaw R).obj (((T i).X (r i)).E (a i)) ⟶
      (archRaw R).obj (((T i).X (q i)).E (b i)),
    MWeight u (fun i => -(b i (.infinite ()) - a i (.infinite ())) / XTide.budget c (r i))
      (fun i => ((archRaw R).map (((T i).X _).inc (ha i) (e i)) -
        f i ≫ (archRaw R).map ((T i).alpha (h i) (hb i) ((ha i).mono (e i)))).matrix)

/-- Step-price anchor. Sufficiently high for the three cutoffs and
an auxiliary leg twist. -/
def Dock {R : P2.Realization} (u : I → ℝ) {T : I → Shore R}
    (P : ∀ i, (T i).QPilot) (fixed : Prop)
    {q r : I → ℝ} (h : q ≤ r) (t : I → ℝ) (a : I → Pole (Place ℚ)) : Prop :=
  XTide.High (fun i => (T i).toXTide) q a ∧
  ∃ (hr : XTide.High (fun i => (T i).toXTide) r a)
    (ht : XTide.High (fun i => (T i).toXTide) t a)
    (f : ∀ i, ((T i).rational.X (t i)).E (a i) ⟶ ((T i).rational.X (r i)).E (a i)),
    Good u f ∧ (fixed → Strong u f) ∧
    ∀ i, f i ≫ ((P i).read (h i)).atE _ (hr i) = ((P i).read (h i)).atE _ (ht i)

structure Prices (c : ℝ) (u : I → ℝ) {X : I → Ribbon}
    (v : ∀ i, (X i).Valid C) (A : Primary) : Prop where
  shrink {q r : I → ℝ} : Poly u q → Poly u r → ∀ (h : q ≤ r)
    {a b}, SmallPole Place.sizeR u a → SmallPole Place.sizeR u b →
    ∀ ha hb (e : a ≤ b), Shrink c u (fun i => (v i).shore A) h ha hb e
  band {q r : I → ℝ} : Poly u q → Poly u r → ∀ (h : q ≤ r)
    {w : I → Place ℚ}, Moderate u (Place.sizeR ∘ w) → (∀ i, w i ≠ .infinite ()) →
    ∀ {k l}, Moderate u k → Moderate u l →
    Good u (fun i => Tide.Regular.back ((v i).shore A).regular (h i) (w i) (k i) (l i))
  flex {q r t : I → ℝ} : Poly u q → Poly u r → Poly u t → ∀ (h : q ≤ r), r ≤ t →
    ∃ d, Moderate u d ∧ ∀ a, SmallPole Place.sizeR u a → (∀ i, d i ≤ deg (a i)) →
    Dock u (fun i => (v i).pilot A) False h t a
  fixed :
    P2.Controlled 0 (fun i => (X i).base (X i).star.root) →
    ExpLin 0 (fun i => (X i).scale) →
    ExpLin 0 (fun i => (X i).scale⁻¹) →
    ∀ {q r t : ℝ} (h : q ≤ r), r ≤ t →
    ∃ d : ℝ, ∀ a, d ≤ deg a →
    Dock u (fun i => (v i).pilot A) True (fun _ => h) (fun _ => t) (fun _ => a)

/-- Rate adequate for all unary prices, uniformly in family and primary. -/
def Adequate (C : Context) (c : ℝ) : Prop :=
  1 ≤ c ∧
  ∀ {I : Type} {u : I → ℝ} {X : I → Ribbon} (hx : Ribbon.Ctrl C u X),
    (∀ i, (X i).leaves = ∅) → ∀ A : Primary, Prices c u hx.valid A

/-! ## Fixed-place strong denominators -/

private theorem strong_point {X : Ribbon} (v : X.Valid C)
    (A : Primary) {q r : ℝ} (h : q ≤ r) (p : Nat.Primes) (k l) (d : ℕ)
    (hd : (p : ℕ)^(repay p q r (max (l-k) 0) * A.height) ∣ d) :
    (d • Tide.Regular.back (v.shore A).regular h (.finite p) k l).over C.R.W.iAQ := by
  let w : Place ℚ := .finite p
  let T := v.shore A
  let n := (p : ℕ)^(repay p q r (max (l-k) 0) * A.height)
  obtain ⟨g,a⟩ : ∃ g, T.alphaBand h w k l ≫ g = n • 𝟙 _ := by
    obtain ⟨g,a,_⟩ := Ribbon.primary_le_finite v h A p k l
    exact ⟨g,a⟩
  have : IsIso (T.rational.alphaBand h w k l) := T.regular ..
  obtain ⟨m,hm⟩ := hd
  have eq : d • Tide.Regular.back (v.shore A).regular h w k l =
      (Shore.rat C.R).map (m • g) := by
    change d • inv (T.rational.alphaBand h w k l) = _
    rw [← cancel_epi (T.rational.alphaBand h w k l),
      Preadditive.comp_nsmul, IsIso.hom_inv_id]
    rw [Tide.push_alphaBand, ← Functor.map_comp, Preadditive.comp_nsmul,
      a, Functor.map_nsmul, Functor.map_nsmul, CategoryTheory.Functor.map_id, ← mul_smul]
    rw [mul_comm, hm]
    rfl
  rw [eq]
  exact fun _ _ => C.R.W.aAQ_mem _

theorem strong_band {X : I → Ribbon} (v : ∀ i, (X i).Valid C) (A : Primary)
    {u : I → ℝ} {q r : ℝ} (h : q ≤ r) (w : Place ℚ) (hw : w ≠ .infinite ())
    {k l : I → ℝ} (hk : Poly u k) (hl : Poly u l) :
    Strong u (fun i => Tide.Regular.back ((v i).shore A).regular h w (k i) (l i)) := by
  cases w with
  | infinite z => cases z; contradiction
  | finite p =>
    change Nat.Primes at p
    have hk := poly_repay (.const _ q) (.const _ r)
      (((hl.sub hk).max (.const _ 0)).div_const _) (fun _ => p)
    have hc : Clearance u (fun _ d => d = (p : ℕ)) :=
      .const p.2.pos (fun _ => rfl)
    have hk' : Poly u (fun i => ((repay p q r (max (l i - k i) 0) * A.height : ℕ) : ℝ)) :=
      (hk.mul (.const _ A.height)).congr (fun _ => (Nat.cast_mul ..).symm)
    apply hc.power hk'
    rintro i d e he rfl
    exact strong_point (v i) A h p (k i) (l i) e he

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Anvil
