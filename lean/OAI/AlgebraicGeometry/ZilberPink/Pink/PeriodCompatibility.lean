module

import OAI.AlgebraicGeometry.ZilberPink.Period.Size
public import OAI.AlgebraicGeometry.ZilberPink.Pink.AffinePeriodChartTile
public import OAI.AlgebraicGeometry.ZilberPink.Pink.PurityPair
public import OAI.AlgebraicGeometry.ZilberPink.Pink.PurityGrowth
public import OAI.AlgebraicGeometry.ZilberPink.Pink.PeriodRank
public import OAI.AlgebraicGeometry.ZilberPink.Pink.AffinePeriodChartGerm
public import OAI.AlgebraicGeometry.ZilberPink.Pink.PeriodChartLaws
public import OAI.AlgebraicGeometry.ZilberPink.Period.PairGood

/-!
# AffinePeriodChart looks
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Period AG DegreeEstimates Set QGrp AffineSystem QuotientComponent

attribute [local instance 100] LieRing.ofAssociativeRing

variable {s : System} {i j k : FI}

namespace AffinePeriodChart

structure PeriodCompatibility (l : AffinePeriodChart s i) (X : AffineSystem i) : Prop where
  purity : Purity X
  base : X.base = l.base
  tuned : ∃ ρ : l.p.m.P.Rep X.n, Function.Injective ρ ∧
    ∀ t : X.H.Mark, ∃ z x, l.j z = X.place t ∧ l.p.π x = l.e z ∧
    ((l.p.m.h x).map ρ).Realizes (X.V.fiber t)

variable {l : AffinePeriodChart s i} {r : AffinePeriodChart s j} {X : AffineSystem i} {Y : AffineSystem j}

lemma PeriodCompatibility.match_place (a : PeriodCompatibility l X) (t : X.H.Mark) :
    mtRank (X.V.fiber t) = l.amp {X.place t} ∧
    (l.Special {X.place t} ↔ IsMulCommutative (X.V.fiber t).mt) := by
  obtain ⟨ρ,p,e⟩ := a.tuned
  obtain ⟨z,x,b,c,m⟩ := e t
  have rank := (l.closure (zi_singleton (x := z))).2.2
  rw [image_singleton,image_singleton] at rank
  rw [← b,l.singleton,rank,← c]
  exact l.p.tone_match x ρ p m

lemma PeriodCompatibility.pair (a : PeriodCompatibility l X) (b : PeriodCompatibility r Y) (e : k ≃ i ⊕ j) :
    PeriodCompatibility (l.pair r (k := k) e) (X.pair (k := k) Y e) where
  purity := a.purity.pair b.purity e
  base := ext fun _ => by rw [mem_pair,pair_mem_base_iff,a.base,b.base]
  tuned := by
    obtain ⟨ρ,ir,hr⟩ := a.tuned
    obtain ⟨τ,it,ht⟩ := b.tuned
    let d := Period.duo X.H Y.H
    refine ⟨sumRep ρ τ,(taut_inj _).comp (ρ.inj_cross τ ir it), fun t => ?_⟩
    obtain ⟨u,x,zx,ex,mx⟩ := hr (d.left.lift t)
    obtain ⟨v,y,zy,ey,my⟩ := ht (d.right.lift t)
    refine ⟨(u,v),PointedDomain.pairPt x y,?_,Prod.ext ex ey, fun s => ?_⟩
    · change pack e (l.j u,r.j v) = _
      apply cut_ext e
      · rw [pack_left,pair_place_left]; exact zx
      · rw [pack_right,pair_place_right]; exact zy
    · rw [pair_fiber]
      change ((X.V.fiber (d.left.lift t)).sum (Y.V.fiber (d.right.lift t))).action s =
        (sumRep ρ τ).rep (both (l.p.m.h x s⁻¹) (r.p.m.h y s⁻¹))
      rw [MHS.sum_action,mx s,my s,sumRep_both]; rfl

lemma base_zc (a : X.Good) : ZC X.base := by
  obtain ⟨m,h⟩ := a.exists_size
  suffices zcl X.base ⊆ X.base from (subset_antisymm this subset_zcl) ▸ zc_zcl
  intro x hx
  refine h.base_of_test x fun p hp => ?_
  have f : Morph (fun y => MvPolynomial.eval y p) := by
    simp only [← MvPolynomial.aeval_eq_eval]
    exact Morph.aeval (f := id) (fun _ => morph_apply _) _
  refine zcl_minimal ?_ ((zc_singleton (x := 0)).preimage f) hx
  intro y hy
  obtain ⟨t,rfl⟩ := X.mem_base_iff.mp hy
  exact hp.2 t

lemma of_gem {Z} [Var Z] {p : QuotientComponent s Z} {e}
    (gem : PeriodChartLaws p.π X e) (good : X.Good) (pure : Purity X) :
    ∃ l : AffinePeriodChart s i, l.p.m = p.m ∧ PeriodCompatibility l X := by
  have z := base_zc good
  have : Fact (ZLC X.base) := ⟨z.zlc⟩
  let l : AffinePeriodChart s i := {
    Y := Z
    p := p
    M := X.base
    nonempty := X.base_nonempty.to_subtype
    e := e
    emb := gem.emb
    j := Subtype.val
    closed := z.closedImm_val
    cm := by
      intro z h
      obtain ⟨x,e⟩ := p.surj (e z)
      exact gem.cm z x e ((p.cm _).mp (by rw [e]; exact h)) }
  obtain ⟨ρ,h,t⟩ := gem.tuned
  refine ⟨l,rfl,pure,(show X.base = range (Subtype.val : X.base → _) by simp),ρ,h,fun s => ?_⟩
  obtain ⟨x,r,m⟩ := t s
  exact ⟨_,x,rfl,r,m⟩

lemma PeriodCompatibility.row {l : AffinePeriodChart s (keys i 1)} {X} (a : PeriodCompatibility l X) (n) :
    PeriodCompatibility (l.row n) (reprise i X n) := by
  induction n with
  | zero => exact a
  | succ n ih => exact ih.pair a (unzip i (n+1) 1)

lemma PeriodCompatibility.tunes {l : AffinePeriodChart s (keys i 1)} {X} (a : PeriodCompatibility l X) (n) :
    Tuned l.tile (r := n+1) (reprise i X n) where
  base := (a.row n).base.trans (l.base_tile n).symm
  rank t := ((a.row n).match_place t).1
  cm t := ((a.row n).match_place t).2
  germ _ h f hf k := by rw [base_tile]; exact (l.row n).germ h f hf k
  weightCondition := (a.row n).purity.weightCondition
