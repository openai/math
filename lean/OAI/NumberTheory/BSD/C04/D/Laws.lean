module

public import OAI.NumberTheory.BSD.C04.D.Triangle
public import OAI.NumberTheory.BSD.C04.B.Complete.Contact
public import OAI.NumberTheory.BSD.C04.Sector
public import OAI.NumberTheory.BSD.AG.Metric.ArithFrob
public import Mathlib.Order.SupIndep

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C04

open RankCircuits RankCircuits.EC HeckeWeil.AR

variable {ι : Type} {pr : Set Nat.Primes} {L : Type*}

/-- Reduction included through a given duration. -/
def TapeIncl [RankLat L] (ov : Sector → ℝ → L → L → ℝ) (s : Sector)
    (D : ℝ) (x y : L) : Prop :=
  ∀ d : ℝ, 0 < d → d ≤ D → ov s d x y = d * len x

/-- Local strengthening of generic independence. The join here is taken
*before* specializing. -/
def TapeIndep [CompleteLattice L] (ov : Sector → ℝ → L → L → ℝ) (s : Sector)
    {α : Type} (x : α → L) : Prop :=
  ∀ d : ℝ, 0 < d → ∀ i, ov s d (x i) (⨆ j, ⨆ (_ : j ≠ i), x j) = 0

/-- Unramified labels pairwise distinct on reduction at every place. To be
used assuming generic distinctness. -/
def TapeSplit (E : Geo) (p : Nat.Primes) {α : Type} (P : α → Pt) : Prop :=
  (∃ (F : ShaFiniteness.Amb) (_ : NumberField F) (_ : IsGalois ℚ F),
    Unram F p ∧ ∀ i, P i ∈ ShaFiniteness.Defined E F) ∧
  ∀ (e : ℂ ≃+* Cp p) (i j : α), contact E (.fin e) (P i) (P j) = 0

/-- Frobenius relabeling consistent throughout the sector. -/
def TapeFrob (E : Geo) (s : Sector) (j : ℤ) (P Q : Dyad) : Prop :=
  ∀ e : ℂ ≃+* Cp s.p, (∀ x : s.F, ‖e x‖ = s.v.abs x) →
    (((dyadFrob E e).toEquiv : Equiv.Perm Dyad) ^ j) P = Q

/-- The family in the mixed independence test. -/
@[simp] def TapeSym.mixed {α κ : Type} (I : Band) (v : Col ι)
    (P : α → Pt) (β : ℝ) (t : α → ℝ)
    (j : κ → ℤ) (a : κ → ℚ) : α ⊕ κ → TapeSym ι pr
| .inl i => .pt I v (P i) β (t i)
| .inr i => .wall (v.wall (j i)) (a i)

variable [Finite ι] [RankLat L]

structure TapeBase (E : Geo) (X : State ι)
    (ov : Sector → ℝ → L → L → ℝ) (g : TapeSym ι pr → L) : Prop where
  invalid (z : TapeSym ι pr) : ¬ z.Valid E X → g z = ⊥
  neg (B : Box) (hu : B.m ≤ X.2) {v : Col ι} (hv : v.Allowed)
    {P : Pt} (hP : P ∈ ShaFiniteness.Algebraic E) {β : ℝ} (hβ : 0 < β) :
    g (.pt B.band (-v) (-P) β B.h) = g (.pt B.band v P β B.h)
  age_parts (B : Box) (hu : B.m ≤ X.2) {r : Finset Band}
    (hr : Band.Parts r B.band.lo B.band.hi) :
    g (.age B.band B.h) = ⨆ I : r, g (.age I B.h)
  pt_parts (B : Box) (hu : B.m ≤ X.2) {v : Col ι} (hv : v.Allowed)
    {P : Pt} (hP : P ∈ ShaFiniteness.Algebraic E) {β : ℝ} (hβ : 0 < β)
    {r : Finset Band} (hr : Band.Parts r B.band.lo B.band.hi) :
    g (.pt B.band v P β B.h) = ⨆ I : r, g (.pt I v P β B.h)
  /-- Independence on a period. -/
  period (s : Sector) (hs : s.p ∈ pr)
    {h : ℝ} (hh : 0 < h) (ha : h * Real.log s.p.val ≤ X.2)
    (r : Finset Band) (hr : (r : Set Band).Pairwise Band.Apart)
    (hfit : ∃ x : ℝ, ∀ I ∈ r, x ≤ I.lo ∧ I.hi ≤ x + Real.log s.p.val) :
    iSupIndep (fun I : r => g (.age I h)) ∧
    TapeIndep ov s (fun I : r => g (.age I h))
  /-- Independence with walls on the same column in the same tape. -/
  mixed_indep {α κ : Type} [Fintype α] [Fintype κ]
    (B : Box) (hu : B.m ≤ X.2) {v : Col ι} (hv : v.Allowed)
    (P : α → Pt) (hP : ∀ i, P i ∈ ShaFiniteness.Algebraic E) (hpi : Function.Injective P)
    {β : ℝ} (hβ : 0 < β) (t : α → ℝ) (ht : ∀ i, t i ∈ Set.Icc 0 B.h)
    (j : κ → ℤ) (hj : Function.Injective j)
    (a : κ → ℚ) (ha : ∀ i, 0 ≤ a i)
    (hspan : (∑ i, t i / β) + (∑ i, (a i : ℝ)) ≤ X.span v) :
    iSupIndep (fun i => g (.mixed B.band v P β t j a i)) ∧
    ∀ s : Sector, s.p ∈ pr → B.h * Real.log s.p.val ≤ X.2 → TapeSplit E s.p P →
      TapeIndep ov s (fun i => g (.mixed B.band v P β t j a i))
  /-- Prime cut incidence. -/
  prime_incl (s : Sector) (hs : s.p ∈ pr) (B : Box)
    {u : ℝ} (hu : B.h * Real.log s.p.val < u) (hw : u < X.2) :
    TapeIncl ov s (B.band.lower * (u - B.h * Real.log s.p.val))
      (g (.box B)) (g (.prime ⟨s.p, hs⟩ u))
  age_cross (s : Sector) (hs : s.p ∈ pr) (j : ℤ) (hj : j ≠ 0) (I I' : Band)
    (hII : I' = I.shift (- (j : ℝ) * Real.log s.p.val))
    {t t' : ℝ} (ht : 0 < t) (htt : t < t') (ha : t' * Real.log s.p.val ≤ X.2) :
    TapeIncl ov s ((t' - t) * Real.log s.p.val * min I.lower I'.lower)
      (g (.age I t)) (g (.age I' t'))
  pt_cross (s : Sector) (hs : s.p ∈ pr) (j : ℤ) (hj : j ≠ 0) (I I' : Band)
    (hII : I' = I.shift (- (j : ℝ) * Real.log s.p.val))
    {v : Col ι} (hv : v.Allowed)
    (P Q : Dyad) (hfrob : TapeFrob E s j P Q)
    {β : ℝ} (hβ : 0 < β)
    {t t' : ℝ} (ht : 0 < t) (htt : t < t') (ha : t' * Real.log s.p.val ≤ X.2) :
    TapeIncl ov s ((t' - t) * Real.log s.p.val * min I.lower I'.lower)
      (g (.pt I v P β t)) (g (.pt I' v Q β t'))
  pt_contact (s : Sector) (hs : s.p ∈ pr) (hun : Unram s.F s.p) (I : Band)
    {v : Col ι} (hv : v.Allowed)
    {P Q : Pt} (hP : P ∈ ShaFiniteness.Defined E s.F) (hQ : Q ∈ ShaFiniteness.Defined E s.F)
    (hc : 0 < contact E s.v.world P Q)
    {t t' : ℝ} (ht : 0 < t) (htt : t < t') (ha : t' * Real.log s.p.val ≤ X.2) :
    TapeIncl ov s ((t' - t) * contact E s.v.world P Q * I.lower)
      (g (.pt I v P 1 t)) (g (.pt I v Q 1 t'))

/-- Tests on the second side after profile transfer and the triangle argument. -/
structure TapeLaws (E : Geo) (C : ℝ) (X : State ι) (ht : L → WithTop ℝ)
    (ov : Sector → ℝ → L → L → ℝ) (g : TapeSym ι pr → L) : Prop
    extends TapeBase E X ov g where
  rank : total L = X.rank
  inc_zero : g (.inc 0) = ⊥
  inc_sup {e e' : TIndex ι pr} (he : 0 ≤ e) (he' : 0 ≤ e') :
    g (.inc (e ⊔ e')) = g (.inc e) ⊔ g (.inc e')
  inc_len {e : TIndex ι pr} (he : 0 ≤ e) :
    len (g (.inc e)) = X.rank - (X - e.deg).rank
  inc_ht {e : TIndex ι pr} (he : 0 ≤ e) :
    ht (g (.inc e)) ≤ 0
  /-- Box cost bound. -/
  age_ht (B : Box) (hu : B.m ≤ X.2) :
    ht (g (.box B)) ≤
      ↑(len (g (.box B)) *
        (B.band.avg * (X.2 + C * B.h * Real.log (2 / B.band.ell))))
  /-- Single-column profile bound (using the whole age box). -/
  pt_ht (B : Box) (hu : B.m ≤ X.2) {v : Col ι} (hv : v.Allowed)
    (F : ShaFiniteness.Amb) [NumberField F] [IsGalois ℚ F]
    {P : Pt} (hP : P ∈ ShaFiniteness.Defined E F) {β : ℝ} (hβ : 0 < β) :
    ht (g (.pt B.band v P β B.h)) ≤
      ↑(len (g (.pt B.band v P β B.h)) *
        ageBound E C X.2 B.band B.h F
          (fun _ : Unit => X.span v) (fun _ => P) (fun _ => X.span v))
  triangle {u v w : Wall ι} (htri : TapeTriangle X.1 u v w)
    {s t : ℚ} (hs : 0 < s) (ht' : 0 < t) (hsum : s+t ≤ 1.03) :
    g (.wall u s) ⊓ g (.wall v t) ≤ g (.wall w (s+t))
  /-- Sum-column incidence. -/
  pt_add (I : Band) {v : Bool → Col ι} (hv : ValidFrame X.1 v)
    (P : Bool → Pt) (hP : ∀ i, P i ∈ ShaFiniteness.Algebraic E)
    {w : Col ι} (hw : w.Allowed) (hsum : ∀ i, w i = v false i + v true i)
    {β : ℝ} (hβ : 0 < β)
    {t t' : ℝ} (ht₁ : 0 < t) (ht₂ : 0 < t') (hu : (t+t') * I.ell ≤ X.2) :
    g (.pt I (v false) (P false) β t) ⊓ g (.pt I (v true) (P true) β t') ≤
      g (.pt I w (P false + P true) β (t+t'))
  /-- Arbitrary finite rank calculations on age restrictions and simplex
  events on a single labeled frame are exactly given by the event algebra. -/
  frame_rank {α : Type} [Fintype α]
    (B : Box) (hu : B.m ≤ X.2) {v : α → Col ι} (hv : ValidFrame X.1 v)
    (P : α → Pt) (hP : ∀ i, P i ∈ ShaFiniteness.Algebraic E)
    (t : TapeTerm (TapeAtom α)) (hok : t.All (TapeAtom.Ok B.h)) :
    len (t.eval fun a => g (a.sym B.band v P)) =
      X.boxRank B * (ageMeasure B.h (fun i => X.span (v i))).real
        (t.eval TapeAtom.event : LowerSet (Age α))

end OAI.NumberTheory.BSD.C04
