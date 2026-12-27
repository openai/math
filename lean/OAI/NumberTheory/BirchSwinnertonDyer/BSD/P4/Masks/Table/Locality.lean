module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Table.Reindex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Moves
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Fit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sector
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.FitGeo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteAction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.RadicalArith
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Algebra.Group.OpenMapping

/-!
# Locality of the geometric certificates

Since they use Taylor matrices at a fixed finite set of points,
we can transport them to nearby places (small Galois shifts).
This also permits patching an admissible cost to realize a
prescribed local cost.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Table

open P2 Filter Topology

variable {P Q : Pencil} {a b : ℚ} {I I' J : Type} {T : Table P a I}
variable {v : Place ℚ} {x : PlaceOver v} {c : ℝ}

private lemma nearby {p : PlaceOver v → Prop}
    (h : ∀ᶠ g : GQ in 𝓝 1, p (g • x)) : ∀ᶠ y in 𝓝 x, p y := by
  have le := (isOpenMap_smul_of_sigmaCompact x).nhds_le (1 : GQ)
  rw [one_smul] at le
  exact le h

private noncomputable def twist {K : Type} [NormedField K]
    (e : Qbar →+* K) (g : GQ) : Qbar →+* K :=
  e.comp g.symm.toAlgHom.toRingHom

private lemma shift [Finite I] (T : Table P a I) (fit : P.Fit)
    {K : Type} [NormedField K] (e : Qbar →+* K) :
    ∀ᶠ g : GQ in 𝓝 1, ∀ i k,
      JetZero P a (twist e g) k (T.pt i) = JetZero P a e k (T.pt i) := by
  apply eventually_all.mpr
  intro i
  have := fit.toGeom.radical.isArith
  obtain ⟨F,hF⟩ := (P.eventually_goodPoint (T.pt i)).exists
  filter_upwards [F.continuous_res.continuousAt.eventually
    (show ∀ᶠ a in 𝓝 (F.res 1), a = F.res 1 by simp [nhds_discrete])] with g hg k
  rw [map_one] at hg
  funext s z
  unfold JetZero
  congr 2
  ext u v
  apply congrArg e
  suffices ∀ q ∈ F.toIntermediateField, g⁻¹ q = q from this _ (hF.term _ _)
  intro q hq
  simpa [hg] using (Level.coe_res g⁻¹ (F := F) ⟨q,hq⟩).symm

section
variable [Finite I] [Finite I'] [Finite J]

private lemma Affordable.near {S} (h : T.Affordable x.val.abs S c) (fit : P.Fit) :
    ∀ᶠ y in 𝓝 x, T.Affordable y.val.abs S c := by
  induction h with
  | selector e he hc h =>
    apply nearby
    filter_upwards [shift T fit e] with g hg
    refine .selector (twist e g) (fun a => he _) hc ?_
    simp only [SelectorOver, hg]; exact h
  | empty => exact Eventually.of_forall fun _ => .empty
  | mono _ h ih => exact ih.mono fun _ k => k.mono h
  | compl _ ih => exact ih.mono fun _ k => k.compl
  | inter _ _ l r => exact (l.and r).mono fun _ k => k.1.inter k.2
  | union _ _ d l r => exact (l.and r).mono fun _ k => k.1.union k.2 d

variable {T' : Table P a I'}

public lemma Coupled.near {A B d η} (h : T.Coupled T' x.val.abs A B d c η)
    (fit : P.Fit) : ∀ᶠ y in 𝓝 x, T.Coupled T' y.val.abs A B d c η := by
  obtain ⟨K,k,ck,e,he,h⟩ := h
  apply nearby
  filter_upwards [shift T fit e, shift T' fit e] with g l r
  refine ⟨K,k,ck,twist e g,fun a => he _,?_⟩
  simp only [CoupledOver, Suppressed, SmallJet, l, r]; exact h

public lemma Moves.near {EA : I → Table Q b J} {EB : I' → Table Q b J}
    {sA sB d η l} {σ : Qbar →+* ℂ} (h : T.Moves T' l σ σ EA EB sA sB d η)
    (fit : P.Fit) (fit' : Q.Fit) (he : ∀ w, ‖σ w‖ = x.val.abs w) :
    ∀ᶠ y in 𝓝 x, ∃ σ : Qbar →+* ℂ,
      (∀ w, ‖σ w‖ = y.val.abs w) ∧ T.Moves T' l σ σ EA EB sA sB d η := by
  apply nearby
  filter_upwards [shift T fit σ, shift T' fit σ,
    eventually_all.mpr (fun i => shift (EA i) fit' σ),
    eventually_all.mpr (fun j => shift (EB j) fit' σ)] with g u v w z
  refine ⟨twist σ g,fun a => he _,?_⟩
  simp only [Moves, Block, Blocked, NearPair, u, v, w, z]
  exact h

end

private lemma patch [Fintype I] (h : T.FitsAt x.val c) (fit : P.Fit) :
    ∃ p : Pole, T.Admissible p ∧ p x.lab = c := by
  classical
  obtain ⟨⟨p,hp⟩,hc,l⟩ := h
  obtain ⟨s,⟨xs,cs⟩,hs⟩ := (nhds_basis_clopen x).mem_iff.mp
    (((p.locallyConstant_lab v).eventually_eq x).and
      (eventually_all.mpr (fun i => (l i).near fit)))
  let q := p + (c - p x.lab) • Pole.sector v ⟨s,cs⟩
  have eq (y : PlaceOver v) : q y.lab = if y ∈ s then c else p y.lab := by
    simp only [q, Pole.add_apply, Pole.smul_apply, Pole.sector_lab]
    split
    · next h => rw [_root_.ite_eq_left (show y ∈ s from h), (hs h).1, mul_one, add_sub_cancel]
    · next h => rw [_root_.ite_eq_right (show y ∉ s from h), mul_zero, add_zero]
  have off (z) (hz : z ∉ Label.baseSet v) : q z = p z := by
    rw [show q = p + _ from rfl, Pole.add_apply, Pole.smul_apply, Pole.sector_off _ _ hz, mul_zero, add_zero]
  have pin : q.IsPin := fun z => (off _ (by simp)).trans (hp.pin z)
  have full (y : AbsPlace) : T.FullLocal y.abs (q (.inl y)) := by
    by_cases e : y.base = v
    · rw [show (Sum.inl y : Label) = PlaceOver.lab ⟨y,e⟩ from rfl, eq]
      split
      · next h => exact ⟨hc,(hs h).2⟩
      · exact hp.full y
    · rw [off _ (by simpa using e)]
      exact hp.full y
  refine ⟨q,{ hp with pin := pin, full := full, nonneg := ?_ },(eq x).trans (_root_.ite_eq_left xs)⟩
  rintro (y|z)
  · exact (full y).1
  · exact (pin z).ge

public lemma FitsAt.patch [Fintype I] {y : AbsPlace} (h : T.FitsAt y c) (fit : P.Fit) :
    ∃ p : Pole, T.Admissible p ∧ p (.inl y) = c :=
  Table.patch (x := ⟨y,rfl⟩) h fit

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Table
