module

public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Mixed
public import OAI.NumberTheory.Langlands.BlochKato.SheetsBounds
public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Tilt
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Book
public import OAI.NumberTheory.Langlands.BlochKato.Foundations
public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Zoom.Flash
public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Split
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.Splice

/-!
# Economy (in every valid family with corners)

S6, X and B: raw asymptotics; admissible models, ordinary and
exceptional degrees, energies and variance; tilt certificates.
Does not yet include product assertions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Corpus

open Section Sheets Transverse
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}

section

variable (R : Radar F) (M : F.Model)

/-- Final inequality in B:energy, with our convention that the expression
`Trial.variance` has a factor of two compared to 𝓥 in the paper. -/
def Paid {S} (b : Trial F S) (A : b.Panels) (cost : ℝ) {n} (C : FlagChain F.Generic n) :=
  M.chi.toReal - cost +
    (∑ i, ‖M.spectral (C.hi i) - M.spectral (C.lo i)‖^2 / C.mass i) / 2 +
    b.strain R M C / 2 +
    b.variance R M C A / 2 ≤ ∑ i, Price.mixed M (C.le i)

/-- Some useful compositions of the bounds.
`single`: a certificate (at just one polygon panel) gets B:energy.
`many`: an optimized certificate gets also the canopy bound.
`funded`: convert from the single-prime formulas (as obtained for relay
tilts by `Tilt.Laws`) to an optimized certificate. -/
structure Exchange : Prop where
  single {S} (b : Trial F S) (h : Centers R M b) {A : b.Panels} {cost}
      (c : Permit.Certificate R M b A cost)
      {n} {C : FlagChain F.Generic n} (hc : RegularFlag C) :
    b.Bound R M C A cost ∧ Paid R M b A cost C
  many {S} (b : Trial F S) (h : Centers R M b) {cost}
      (c : ∀ A : b.Panels, Permit.Certificate R M b A cost)
      {n} {C : FlagChain F.Generic n} (hc : RegularFlag C) :
    b.Covered R M C cost
  funded {S} (b : Trial F S) {d : S → ℝ}
      (h : ∀ p : S, Permit.Funded R M (b p) (d p)) (A : b.Panels) :
    Permit.Certificate R M b A ((∑ p, d p)/2)

end

/-- The cut-enlargement clause of X1:models; and actual split models
for the local splitting hypothesis of X6. -/
structure Models (F : Fam B.D) : Prop where
  spec {M N : F.Model} (hm : M.Admissible) (hn : N.Admissible) (le : M ≤ N)
    {x} (hx : F.Regular x) : (M.spec N x).Admissible
  split {E : Type} [CompleteLattice E] [Ranked E] (g : Glass F E)
    (S : Stencil E) (h : S.Split) (d) :
    (g.split S h d).Admissible ∧
      ∀ u, twist u (g.split S h d) = g.split S h (fun i => u + d i)

structure Economy (R : Radar F) (c : Corners F) : Prop where
  /- Family validity and foundations -/
  valid : F.Valid
  foundations : F.Foundations
  cells : F.RRFacts
  /- S6 -/
  raw (M : F.Model) : Raw.Recognition M
  joint : Joint.Laws F
  supplement : Joint.Supplement F
  axes : Joint.AxisFormulas F
  /- X+B; resolution contains also `F.Affine`. -/
  models : Models F
  resolution : Resolution R c
  price : Price.Laws F
  admissibility : Match F
  mixed : Mixed.Bound B
  zoom : Zoom.Seal R c
  reads : Zoom.Reads R
  widthRigidity {M : F.Model} : M.Admissible → Zoom.WidthRigidity M
  permit {M : F.Model} : M.Admissible → Permit.Laws R M
  tilt {M : F.Model} : M.Admissible → ∀ p ∈ B.good, Tilt.Laws R M p
  exchange {M : F.Model} : M.Admissible → Exchange R M

theorem exchange {R : Radar F} {M : F.Model} (hm : M.Admissible)
    (f : Fair R M) (c : Coverage R M) (p : Permit.Laws R M) (m : Price.Laws F) :
    Exchange R M := by
  constructor
  · intro S b h A cost cert n C hc
    have lev := p.level h
    have bill := f.bound lev (f.sponsored lev (p.pays h cert)) hc
    refine ⟨bill, ?_⟩
    have pay : (∑ i, (M.chiOn (C.lo i) (C.hi i)).toReal) +
        (∑ i, ‖M.spectral (C.hi i) - M.spectral (C.lo i)‖^2 / C.mass i) / 2 ≤
        ∑ i, Price.mixed M (C.le i) := by
      rw [Finset.sum_div, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      have cell : F.Cell (C.lo i) (C.hi i) := ⟨C.le i, hc.1 _, hc.1 _⟩
      exact (m M hm cell).ordinary
    unfold Paid
    apply le_trans _ pay
    have e := bill.energy
    unfold surplus at e
    linarith
  · intro S b h cost cert n C hc
    have lev := p.level h
    exact c lev (fun A => f.sponsored lev (p.pays h (cert A))) hc
  · intro S b d h
    exact Permit.certificate_funded R M h

open Fam

theorem models [F.Sound] [BasicAPI] [AxisAPI] [RRAPI] [OrdinaryAPI]
    (a : F.AdmFacts) : Models F := by
  constructor
  · exact fun hm hn le _ hx => hm.spec hn le hx
  intro E _ _ g S h d
  refine ⟨?_, g.twist_split S h d⟩
  have adm u : (F.line u).Admissible := by
    have z : (F.line 0).Admissible := F.line_zero.symm ▸ a.free
    simpa only [F.basic.twist_line, add_zero] using a.twist z u
  let T := g.split S h d
  obtain ⟨u,low⟩ := (Set.finite_range d).bddBelow
  have lo i : u ≤ d i := low (Set.mem_range_self _)
  have le : F.line u ≤ T := by
    change (F.line u).val ≤ g.plate S d
    rw [← g.plate_const S u]
    exact g.plate_mono _ lo
  let rowTerm i := (F.line (d i)).val ⊓ g.inc (S.pin i)
  have build (s : Finset S.I) : ∃ M : F.Model, M.Admissible ∧ M ≤ T ∧
      ∀ i ∈ s, rowTerm i ≤ M.val := by
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨_, adm u, le, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨M, m, mt, r⟩ := ih
      let N := (F.line u).spec (F.line (d i)) (F.gen (g.inc (S.pin i)))
      have n : N.Admissible :=
        (adm u).spec (adm _) (F.line_mono (lo i)) (g.regular _)
      have k (P : F.Model) : N ≤ P ↔ F.line u ≤ P ∧ rowTerm i ≤ P.val := by
        unfold N
        rw [Model.spec_le_iff, g.rep]
      have nt : N ≤ T :=
        (k T).mpr ⟨le, le_row rowTerm (Set.mem_univ i)⟩
      refine ⟨_, a.sup m n, sup_le mt nt, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ((k _).mp le_sup_right).2
      · exact (r j hj).trans (show M ≤ M ⊔ N from le_sup_left)
  obtain ⟨M, m, mt, r⟩ := build Finset.univ
  have tm : T ≤ M := by
    change (⨆ i ∈ Set.univ, rowTerm i) ≤ M.val
    exact iSup_le fun i => iSup_le fun _ => r i (Finset.mem_univ _)
  change T.Admissible
  exact (mt.antisymm tm) ▸ m

end OAI.NumberTheory.Langlands.BlochKato.Corpus
