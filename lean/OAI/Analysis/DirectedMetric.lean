module

public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Nonexpansive projections on ordered metric spaces

A directed distance vanishes on ordered pairs and recovers the metric by symmetrization.
We extend calibrated edges backwards by contraction and lift the extension along a
comparison of projections. The final lemmas extend a diamond identity to paths.
-/

@[expose] public noncomputable section

namespace OAI.Analysis.DirectedMetric

open Function Set

/-- An asymmetric defect which vanishes on ordered pairs and symmetrizes to the metric. -/
structure OrderedDistance (X : Type*) [MetricSpace X] [SemilatticeInf X] where
  D : X → X → ℝ
  nonneg (x y) : 0 ≤ D x y
  zero_iff {x y} : D x y = 0 ↔ x ≤ y
  chain {x y z} : x ≤ y → y ≤ z → D z x = D z y + D y x
  triangle (x y z) : D x z ≤ D x y + D y z
  symm (x y) : dist x y = D x y + D y x

variable {X : Type*} [MetricSpace X] [SemilatticeInf X]

namespace OrderedDistance

variable (d : OrderedDistance X)

@[simp]
lemma self (x : X) : d.D x x = 0 :=
  d.zero_iff.mpr le_rfl

include d in
lemma isClosed_le : IsClosed {p : X × X | p.1 ≤ p.2} := by
  have h : LipschitzWith 2 (fun p : X × X => d.D p.1 p.2) := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    rw [Real.dist_eq, abs_sub_le_iff]
    push_cast
    have h₁ : dist p.1 q.1 ≤ dist p q := le_max_left _ _
    have h₂ : dist p.2 q.2 ≤ dist p q := le_max_right _ _
    rw [d.symm] at h₁ h₂
    constructor
    · linarith [d.triangle p.1 q.1 p.2, d.triangle q.1 q.2 p.2,
        d.nonneg q.1 p.1, d.nonneg p.2 q.2]
    · linarith [d.triangle q.1 p.1 q.2, d.triangle p.1 p.2 q.2,
        d.nonneg p.1 q.1, d.nonneg q.2 p.2]
  simp only [← d.zero_iff]
  exact isClosed_eq h.continuous continuous_const

include d in
lemma closed_below (y : X) : IsClosed (Iic y) :=
  d.isClosed_le.preimage (continuous_id.prodMk (continuous_const (y := y)))

include d in
lemma closed_above (y : X) : IsClosed (Ici y) :=
  d.isClosed_le.preimage ((continuous_const (y := y)).prodMk continuous_id)

/-- Sum of defects for a pair. -/
def pairDefect (x y : X × X) := d.D x.1 y.1 + d.D x.2 y.2

lemma pairDefect_nonpos_iff (x y) : d.pairDefect x y ≤ 0 ↔ x ≤ y := by
  change d.D x.1 y.1 + d.D x.2 y.2 ≤ 0 ↔ _ ∧ _
  rw [← d.zero_iff, ← d.zero_iff]
  have := d.nonneg x.1 y.1
  have := d.nonneg x.2 y.2
  constructor
  · intro h
    constructor <;> linarith
  · rintro ⟨h,h'⟩
    linarith

lemma pairDefect_chain {x y z} (h : x ≤ y) (g : y ≤ z) :
    d.pairDefect z x = d.pairDefect z y + d.pairDefect y x := by
  unfold pairDefect
  rw [d.chain h.1 g.1, d.chain h.2 g.2]
  abel

lemma pairDefect_antisymm {x y z} (h : x ≤ y) (g : y ≤ z)
    (l : d.pairDefect z x ≤ d.pairDefect z y) : x = y := by
  apply le_antisymm h
  rw [← d.pairDefect_nonpos_iff]
  linarith [d.pairDefect_chain h g]

end OrderedDistance

/-- A directedly nonexpansive idempotent on pairs. -/
structure PairProjection (d : OrderedDistance X) where
  run : X × X → X × X
  idem (x) : run (run x) = run x
  nonexp (x y) : d.pairDefect (run x) (run y) ≤ d.pairDefect x y

variable {d : OrderedDistance X}

namespace PairProjection

variable (Q : PairProjection d)

lemma mono : Monotone Q.run := by
  intro x y h
  rw [← d.pairDefect_nonpos_iff] at *
  exact (Q.nonexp x y).trans h

lemma fixed_inf {x y} (hx : Q.run x = x) (hy : Q.run y = y) :
    Q.run (x ⊓ y) = x ⊓ y := by
  have h : Q.run (x ⊓ y) ≤ x ⊓ y :=
    le_inf ((Q.mono inf_le_left).trans_eq hx) ((Q.mono inf_le_right).trans_eq hy)
  apply d.pairDefect_antisymm h inf_le_left
  simpa only [hx] using Q.nonexp x (x ⊓ y)

/-- Projection preserves the defect from the upper endpoint of a fixed interval. -/
lemma between {x y z} (hx : Q.run x = x) (hz : Q.run z = z) (l : x ≤ y) (u : y ≤ z) :
    d.pairDefect z (Q.run y) = d.pairDefect z y := by
  have h := Q.nonexp z y
  have g := Q.nonexp y x
  rw [hz] at h
  rw [hx] at g
  linarith [d.pairDefect_chain l u, d.pairDefect_chain (hx ▸ Q.mono l) (hz ▸ Q.mono u)]

end PairProjection

/-- Find a fixed point on a closed invariant set by half-contraction. -/
lemma exists_fixed {A : Type*} [MetricSpace A] [CompleteSpace A] {s : Set A} (f : A → A)
    (hc : IsClosed s) (hne : s.Nonempty) (hm : MapsTo f s s)
    (hd : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ dist x y / 2) :
    ∃ x ∈ s, f x = x := by
  obtain ⟨a,ha⟩ := hne
  have h : ContractingWith (1/2) (hm.restrict f s s) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    push_cast
    rw [one_div, ← div_eq_inv_mul]
    exact hd x x.property y y.property
  obtain ⟨x,hx,hf,_⟩ := h.exists_fixedPoint' hc.isComplete hm ha (edist_ne_top _ _)
  exact ⟨x,hx,hf⟩

/-- Fixed edges of a projection with a closed set of calibrated pairs. -/
structure FixedEdges (Q : PairProjection d) where
  /-- Admissible fixed edges -/
  edge : X × X → Prop
  fixed {x} : edge x → Q.run x = x
  edge_inf {x y} : edge x → edge y → edge (x ⊓ y)
  edge_above {x y} : edge x → x ≤ y → Q.run y = y → edge y
  /-- Equality of defects in the two coordinates. -/
  balance {x y} : edge x → edge y → d.D x.1 y.1 = d.D x.2 y.2
  /-- Calibrated pairs -/
  cal : Set (X × X)
  closed : IsClosed cal
  calibrated {x} : edge x → x ∈ cal
  inj {x y} : x ∈ cal → y ∈ cal → x.2 = y.2 → x.1 = y.1
  swing {x y} : x ∈ cal → edge y →
    let s := Q.run (x.1,y.1)
    let t := Q.run (x.2,y.2)
    edge s ∧ edge t ∧ (s.1,t.1) ∈ cal ∧ (s.2,t.2) ∈ cal

namespace FixedEdges

variable {Q : PairProjection d} (G : FixedEdges Q)

lemma shrink {x y} {z : X}
    (hx : G.edge (Q.run (x,z))) (hy : G.edge (Q.run (y,z))) :
    dist (Q.run (x,z)).1 (Q.run (y,z)).1 ≤ dist x y / 2 := by
  have h := Q.nonexp (x,z) (y,z)
  have g := Q.nonexp (y,z) (x,z)
  simp only [OrderedDistance.pairDefect, d.self] at h g
  rw [d.symm, d.symm]
  linarith [G.balance hx hy, G.balance hy hx]

lemma partner {x y z : X} (hx : G.edge (Q.run (x,z))) (hy : G.edge (y,z))
    (h : (Q.run (x,z)).1 = x) : x = y := by
  have g := G.shrink hx (z := z) (y := y) ((G.fixed hy).symm ▸ hy)
  rw [G.fixed hy, h] at g
  exact dist_le_zero.mp (by linarith)

variable [CompleteSpace X]

/-- Extend a fixed edge backwards by coupled contraction. -/
theorem backward {q p} (e : G.edge (q,p)) :
    ∃ a, G.edge (a,q) := by
  -- Solve for a calibrated pair (a,b) with
  -- Q(a,q)=(a,c), Q(b,p)=(b,d)
  let f (x : X × X) := ((Q.run (x.1,q)).1,(Q.run (x.2,p)).1)
  obtain ⟨⟨a,b⟩,hab,hfix⟩ : ∃ x ∈ G.cal, f x = x := by
    apply exists_fixed _ G.closed ⟨_,G.calibrated e⟩ (fun x hx => (G.swing hx e).2.2.1)
    intro x hx y hy
    rw [Prod.dist_eq, Prod.dist_eq]
    apply max_le
    · apply (G.shrink (G.swing hx e).1 (G.swing hy e).1).trans
      exact div_le_div_of_nonneg_right (le_max_left ..) (by norm_num)
    · apply (G.shrink (G.swing hx e).2.1 (G.swing hy e).2.1).trans
      exact div_le_div_of_nonneg_right (le_max_right ..) (by norm_num)
  change ((Q.run (a,q)).1,(Q.run (b,p)).1) = (a,b) at hfix
  -- Uniqueness forces b=q, d=p. Then calibration forces c=q.
  obtain ⟨ea,eb,_,hcd⟩ := G.swing hab e
  have := G.partner eb e (congrArg Prod.snd hfix)
  change b = q at this
  subst b
  have hfst := congrArg Prod.fst hfix
  have hsnd := congrArg Prod.snd (G.fixed e)
  have hc : (Q.run (a,q)).2 = q :=
    G.inj hcd (G.calibrated e) hsnd
  have : Q.run (a,q) = (a,q) := Prod.ext hfst hc
  exact ⟨a, this ▸ ea⟩

/-- Extend to the meet below a given edge. -/
theorem meet {q p} (e : G.edge (q,p)) :
    ∃ a ≤ q, G.edge (a,q ⊓ p) := by
  obtain ⟨a,ha⟩ := G.backward e
  exact ⟨a ⊓ q, inf_le_right, G.edge_inf ha e⟩

end FixedEdges

variable {Y : Type*} [MetricSpace Y] [SemilatticeInf Y]
variable {h : OrderedDistance Y}

/-- Compare two projections along a map preserving the defect on a lower interval. The
invariant closed subsets ensure that iteration preserves `keep`. -/
structure ProjectionComparison (P : PairProjection d) (Q : PairProjection h) where
  κ : X → Y
  nonexp (x y) : h.D (κ x) (κ y) ≤ d.D x y
  compare (x) : Prod.map κ κ (P.run x) ≤ Q.run (Prod.map κ κ x)
  top : X
  exact_below {x y} : x ≤ top → y ≤ top → h.D (κ x) (κ y) = d.D x y
  inf_below {x y} : x ≤ top → y ≤ top → κ (x ⊓ y) = κ x ⊓ κ y
  keep : X → Prop
  keep_inf {x y} : keep x → keep y → keep (x ⊓ y)
  stop {q m} : keep q → keep m → ∃ s : Set X,
    q ∈ s ∧ (∀ x ∈ s, keep x) ∧ IsClosed s ∧ MapsTo (fun x => (P.run (x,m)).1) s s

namespace ProjectionComparison

variable {P : PairProjection d} {Q : PairProjection h}
variable (B : ProjectionComparison P Q) (G : FixedEdges Q)

def pair (x : X × X) := Prod.map B.κ B.κ x

lemma mono : Monotone B.κ := by
  intro x y l
  exact h.zero_iff.mp (le_antisymm ((B.nonexp x y).trans_eq (d.zero_iff.mpr l)) (h.nonneg ..))

lemma continuous : Continuous B.κ := by
  suffices LipschitzWith 1 B.κ from this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul, h.symm, d.symm]
  exact add_le_add (B.nonexp ..) (B.nonexp ..)

lemma iso {x y} (hx : x ≤ B.top) (hy : y ≤ B.top) :
    dist (B.κ x) (B.κ y) = dist x y := by
  rw [h.symm, d.symm, B.exact_below hx hy, B.exact_below hy hx]

lemma pairDefect_exact {x y} (hx : x ≤ (B.top,B.top)) (hy : y ≤ (B.top,B.top)) :
    h.pairDefect (B.pair x) (B.pair y) = d.pairDefect x y :=
  congrArg₂ _ (B.exact_below hx.1 hy.1) (B.exact_below hx.2 hy.2)

/-- A fixed pair in the interval whose image is an admissible edge. -/
structure AdmissibleEdge (u : X × X) : Prop where
  le : u ≤ (B.top,B.top)
  first : B.keep u.1
  second : B.keep u.2
  fixed : P.run u = u
  high : G.edge (B.pair u)

variable {B G}

/-- Between a lower edge in the target and an admissible pair in the source, the projections
commute with restriction. -/
lemma commute {u l x} (hu : B.AdmissibleEdge G u) (hl : G.edge l)
    (xu : x ≤ u) (lx : l ≤ B.pair x) :
    B.pair (P.run x) = Q.run (B.pair x) := by
  have fx := G.fixed hu.high
  have kxu : B.pair x ≤ B.pair u := ⟨B.mono xu.1, B.mono xu.2⟩
  apply h.pairDefect_antisymm (z := B.pair u) (B.compare x) ((Q.mono kxu).trans_eq fx)
  change h.pairDefect (B.pair u) (B.pair (P.run x)) ≤ h.pairDefect (B.pair u) (Q.run (B.pair x))
  rw [Q.between (G.fixed hl) fx lx kxu, B.pairDefect_exact hu.le
    (((P.mono xu).trans_eq hu.fixed).trans hu.le), B.pairDefect_exact hu.le (xu.trans hu.le)]
  simpa only [hu.fixed] using P.nonexp u x

variable [CompleteSpace X]

/-- Lift an edge with prescribed second component. -/
theorem lift {q p m w} (hu : B.AdmissibleEdge G (q,p)) (km : B.keep m)
    (mp : m ≤ p) (wq : w ≤ B.κ q) (lo : G.edge (w,B.κ m)) :
    ∃ a ≤ q, B.κ a = w ∧ B.AdmissibleEdge G (a,m) := by
  obtain ⟨s,hq,keep,hc,hm⟩ := B.stop hu.first km
  -- Iterate x ↦ P(x,m).1 in {x ≤ q | w ≤ κx}.
  -- It contracts there, by commuting with high iteration.
  let t := s ∩ (Iic q ∩ (B.κ ⁻¹' Ici w))
  let f (x : X) := (P.run (x,m)).1
  have full {x} (hx : x ∈ t) : P.run (x,m) ≤ (q,p) :=
    (P.mono (show (x,m) ≤ (q,p) from ⟨hx.2.1,mp⟩)).trans_eq hu.fixed
  have high {x} (hx : x ∈ t) : (w,B.κ m) ≤ Q.run (B.κ x,B.κ m) :=
    (G.fixed lo).symm.trans_le (Q.mono ⟨hx.2.2,le_rfl⟩)
  have co {x} (hx : x ∈ t) : B.pair (P.run (x,m)) = Q.run (B.κ x,B.κ m) :=
    commute hu lo ⟨hx.2.1,mp⟩ ⟨hx.2.2,le_rfl⟩
  have cf {x} (hx : x ∈ t) : B.κ (f x) = (Q.run (B.κ x,B.κ m)).1 := by
    rw [← co hx]; rfl
  have edge {x} (hx : x ∈ t) : G.edge (Q.run (B.κ x,B.κ m)) :=
    G.edge_above lo (high hx) (Q.idem _)
  have bnd {x} (hx : x ∈ t) : x ≤ B.top := le_trans hx.2.1 hu.le.1
  have stable : MapsTo f t t := by
    intro x hx
    exact ⟨hm hx.1,(full hx).1, (high hx).1.trans_eq (cf hx).symm⟩
  obtain ⟨a,ha,fa⟩ : ∃ x ∈ t, f x = x := by
    apply exists_fixed _ (hc.inter ((d.closed_below q).inter
      ((h.closed_above w).preimage B.continuous))) ⟨q,hq,le_rfl,wq⟩ stable
    intro x hx y hy
    rw [← B.iso (bnd hx) (bnd hy), ← B.iso (bnd (stable hx)) (bnd (stable hy)),
      cf hx, cf hy]
    exact G.shrink (edge hx) (edge hy)
  -- Uniqueness recovers w.
  have ka : B.κ a = w := G.partner (edge ha) lo (by rw [← cf ha, fa])
  subst w
  have km' : B.κ (P.run (a,m)).2 = B.κ m := by
    change (B.pair _).2 = _
    rw [co ha, G.fixed lo]
  have hm' : (P.run (a,m)).2 = m := by
    rw [← dist_eq_zero, ← B.iso (((full ha).trans hu.le).2) (mp.trans hu.le.2), km',
      dist_self]
  exact ⟨a,ha.2.1,rfl,⟨bnd ha,mp.trans hu.le.2⟩, keep a ha.1,km,Prod.ext fa hm',lo⟩

variable [CompleteSpace Y]

/-- Extend an admissible edge backwards to the meet. -/
theorem meet {q p} (hu : B.AdmissibleEdge G (q,p)) :
    ∃ a ≤ q, B.AdmissibleEdge G (a,q ⊓ p) := by
  obtain ⟨w,wq,lo⟩ := G.meet hu.high
  obtain ⟨a,aq,-,ha⟩ := lift hu (B.keep_inf hu.first hu.second) inf_le_right wq
    (by rw [B.inf_below hu.le.1 hu.le.2]; exact lo)
  exact ⟨a,aq,ha⟩

end ProjectionComparison

/-! ## Diamond identities -/

section

variable {A : Type*} [Lattice A]

/-- Opposite relations satisfy a diamond rule. -/
structure Diamond (R S : A → A → Prop) : Prop where
  pos {x y} : R x y → x ≤ y
  neg {x y} : S x y → x ≤ y
  cross {x y t} : R x t → S y t →
    x ⊔ y = t ∧ R (x ⊓ y) y ∧ S (x ⊓ y) x

open Relation

variable {R S : A → A → Prop}

lemma Diamond.flip (h : Diamond R S) : Diamond S R where
  pos := h.neg
  neg := h.pos
  cross {x y t} hx hy := by
    obtain ⟨eq,u,v⟩ := h.cross hy hx
    rw [sup_comm,inf_comm]
    exact ⟨eq,v,u⟩

lemma Diamond.close_left (h : Diamond R S) : Diamond (ReflTransGen R) S where
  pos {x y} hxy := by
    induction hxy with
    | refl => exact le_rfl
    | tail _ e ih => exact ih.trans (h.pos e)
  neg := h.neg
  cross {x y t} hx hy := by
    induction hx generalizing y with
    | refl =>
      rw [sup_of_le_left (h.neg hy),inf_of_le_right (h.neg hy)]
      exact ⟨rfl,.refl,hy⟩
    | @tail m t xm mt ih =>
      obtain ⟨top,u,v⟩ := h.cross mt hy
      obtain ⟨mid,l,r⟩ := ih v
      have : x ⊓ (m ⊓ y) = x ⊓ y := by
        rw [← inf_assoc, inf_of_le_left ((le_sup_left (b := m ⊓ y)).trans_eq mid)]
      rw [this] at l r
      rw [← mid,sup_assoc,sup_of_le_right (show m ⊓ y ≤ y from inf_le_right)] at top
      exact ⟨top,l.tail u,r⟩

lemma Diamond.close (h : Diamond R S) : Diamond (ReflTransGen R) (ReflTransGen S) :=
  h.close_left.flip.close_left.flip

/-- Iterating the diamond identity extends the positive steps below the initial meet. -/
theorem Diamond.weave (h : Diamond R S) (edge : A → A → Prop)
    (down : ∀ {q p}, edge q p → ∃ a ≤ q, edge a (q ⊓ p))
    (rise : ∀ {a b q p}, edge a b → edge q p → a ≤ q → R b p → R a q)
    {x y} (seed : edge x y) (left : S (x ⊓ y) x) (right : R (x ⊓ y) y) :
    ∃ f : ℕ → A, f 0 = x ⊓ y ∧ ∀ n, R (f (n+1)) (f n) := by
  -- Repeat the following step:
  --    a    --R-->    q
  --    ^              ^
  --    S              S
  --    |              |
  --    m'   --R-->    m   --R-->  p
  -- (q,p) edge, (a,m) new edge
  let P (m : A) := ∃ q p, m = q ⊓ p ∧ edge q p ∧ S m q ∧ R m p
  have step (m) : P m → ∃ m', P m' ∧ R m' m := by
    rintro ⟨q,p,rfl,e,l,r⟩
    obtain ⟨a,aq,g⟩ := down e
    obtain ⟨_,u,v⟩ := h.cross (rise g e aq r) l
    exact ⟨_,⟨a,_,rfl,g,v,u⟩,u⟩
  choose next lives moves using step
  let f : ℕ → Subtype P := Nat.rec ⟨_,x,y,rfl,seed,left,right⟩
    (fun _ t => ⟨next _ t.property, lives _ t.property⟩)
  exact ⟨fun n => (f n).val, rfl, fun n => moves _ (f n).property⟩

end

end OAI.Analysis.DirectedMetric
