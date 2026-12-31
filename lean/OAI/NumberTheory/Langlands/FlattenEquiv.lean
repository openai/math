module

public import OAI.NumberTheory.Langlands.ULPlan.Flatten
public import OAI.NumberTheory.Langlands.EquivDefs

/-!
# Criteria for flattening to be an equivalence

In particular, `BoundedFlattening` applies if outer and flat admissibility
are characterized by finite mass, and on outer-almost every row:

* bounded flat weight along the row ensures inner admissibility;
* for inner-admissible rows, the flat weights tend to the outer weight.

This also allows rescaling by positive finite row factors.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Filter
open scoped Ac ENNReal Topology

section

universe u v

variable {I : Type u} {J : I → Type*} {V : ∀ i, UFrame (J i)}

theorem UFrame.bind_tendsto_rows (U : UFrame I) {α : Type*} [TopologicalSpace α]
    {x : Sigma J → α} {y : I → α} {z : α} (h : Tendsto y U.f (𝓝 z))
    (k : ∀ᶠ i in U.f, Tendsto (fun j => x ⟨i, j⟩) (V i).f (𝓝 (y i))) :
    Tendsto x (U.bind V).f (𝓝 z) := by
  intro s hs
  apply U.eventually_bind.mpr
  filter_upwards [h.eventually (eventually_eventually_nhds.mpr hs), k] with i hs' hi
  exact hi.eventually hs'

namespace ULPlan

variable {U : UFrame I} {C : I → Ac.{v}} [∀ i, Abel (C i)] (P : ULPlan U C)

theorem mass_congr {x y : ∀ i, C i} (h : ∀ᶠ i in U.f, x i = y i) : P.mass x = P.mass y :=
  tendsto_nhds_unique ((P.tendsto_mass x).congr' (h.mono fun i e => congrArg (P.weight i) e))
    (P.tendsto_mass y)

variable [Serre.Available.{max u v}]

theorem iso_of_eventually (X Y : P.cat)
    (h : ∀ᶠ i in U.f, Nonempty (IsoA (X.rep i) (Y.rep i))) : Nonempty (IsoA X Y) := by
  have k : ∀ᶠ i in U.f, ∃ f : Mor (X.rep i) (Y.rep i), f.IsIso :=
    h.mono fun _ ⟨e⟩ => ⟨e.hom, e.hom_isIso⟩
  obtain ⟨_, hf⟩ := U.eventually_exists.mp k
  exact ⟨(P.map_isIso X Y hf).iso⟩

theorem iso_of_eventually_eq (X Y : P.cat) (h : ∀ᶠ i in U.f, X.rep i = Y.rep i) :
    Nonempty (IsoA X Y) :=
  P.iso_of_eventually X Y (h.mono fun _ e => ⟨IsoA.ofEq e⟩)

end ULPlan

end

namespace ULPlan

universe u v w

variable {I : Type u} {J : I → Type v} {U : UFrame I} {V : ∀ i, UFrame (J i)}
variable {C : ∀ i, J i → Ac.{w}} [∀ i j, Abel (C i j)]
variable (P : ∀ i, ULPlan (V i) (C i))
variable [Serre.Available.{max v w}]
variable (Q : ULPlan U (fun i => (P i).cat))
variable (S : ULPlan (U.bind V) (fun ij => C ij.1 ij.2))

/-- Rowwise compatibility of flat and outer weights. -/
def RowPass : Prop :=
  ∀ᶠ i in U.f, ∀ X : (P i).cat,
    Tendsto (fun j => S.weight ⟨i, j⟩ (X.rep j)) (V i).f (𝓝 (Q.weight i X))

variable {P Q S} in
theorem RowPass.mass (h : Q.RowPass P S) (x : ∀ i, (P i).cat) :
    S.mass (fun ij => (x ij.1).rep ij.2) = Q.mass x :=
  tendsto_nhds_unique (S.tendsto_mass _)
    (U.bind_tendsto_rows (Q.tendsto_mass x) (h.mono fun i hi => hi (x i)))

structure BoundedFlattening : Prop where
  inner : ∀ᶠ i in U.f, ∀ (x : ∀ j, C i j) (b : ℝ≥0∞), b ≠ ⊤ →
    (∀ᶠ j in (V i).f, S.weight ⟨i, j⟩ (x j) ≤ b) → (P i).ok x
  outer : ∀ x, Q.ok x ↔ Q.mass x ≠ ⊤
  flat : ∀ x, S.ok x ↔ S.mass x ≠ ⊤
  row : Q.RowPass P S

variable [Serre.Available.{max u v w}]

theorem flatten_isEquiv (h : Q.Flattens P S)
    (k : ∀ Y : S.cat, ∃ X : Q.cat, ∀ᶠ ij in (U.bind V).f, (X.rep ij.1).rep ij.2 = Y.rep ij) :
    (Q.flatten P S h).IsEquiv where
  full := Q.flatten_full P S h
  faithful := Q.flatten_faithful P S h
  essSurj Y := (k Y).imp fun X hX => S.iso_of_eventually_eq (Q.flatten P S h X) Y hX

namespace BoundedFlattening

variable {P Q S} (h : Q.BoundedFlattening P S)

include h in
theorem flattens : Q.Flattens P S where
  ok X := by
    rw [h.flat, h.row.mass X.rep, ← h.outer]
    exact Q.ok_rep X
  mass X := h.row.mass X.rep

include h in
theorem lift (Y : S.cat) :
    ∃ X : Q.cat, ∀ᶠ i in U.f, ∀ j, (X.rep i).rep j = Y.rep ⟨i, j⟩ := by
  have hy := (h.flat _).mp (S.ok_rep Y)
  obtain ⟨b, hb, hb'⟩ := (S.mass_ne_top_iff _).mp hy
  have k : ∀ᶠ i in U.f, ∃ X : (P i).cat, ∀ j, X.rep j = Y.rep ⟨i, j⟩ := by
    filter_upwards [h.inner, U.eventually_bind.mp hb'] with i hi hbi
    exact ⟨(P i).obj _ (hi _ b hb hbi), fun _ => rfl⟩
  obtain ⟨x, hx⟩ := U.eventually_exists.mp k
  refine ⟨Q.obj x ?_, hx⟩
  have he : ∀ᶠ ij in (U.bind V).f, (x ij.1).rep ij.2 = Y.rep ij :=
    U.eventually_bind.mpr (hx.mono fun _ hi => Eventually.of_forall hi)
  rwa [h.outer, ← h.row.mass x, S.mass_congr he]

theorem isEquiv : (Q.flatten P S h.flattens).IsEquiv :=
  Q.flatten_isEquiv P S h.flattens fun Y =>
    (h.lift Y).imp fun _ hx => U.eventually_bind.mpr (hx.mono fun _ hi => Eventually.of_forall hi)

end BoundedFlattening
end ULPlan

namespace UFrame

universe u v w

variable {I : Type u} {J : I → Type v} (U : UFrame I) (V : ∀ i, UFrame (J i))
variable {C : ∀ i, J i → Ac.{w}} [∀ i j, Abel (C i j)]
variable (ℓ : ∀ i j, Length (C i j) ℝ≥0∞)
variable [Serre.Available.{max v w}]

section

local notation "P" => fun i => bounded (V i) (ℓ i)
local notation "Q" => U.bounded (fun i => elen (ULPlan.cat (P i)))
local notation "S" => bounded (U.bind V) (fun ij => ℓ (Sigma.fst ij) (Sigma.snd ij))

theorem bounded_flattening : (Q).BoundedFlattening P S where
  inner := Eventually.of_forall fun _ _ b hb hb' => ⟨b, hb, hb'⟩
  outer := bounded_ok_iff _ _
  flat := bounded_ok_iff _ _
  row := Eventually.of_forall fun i X => (P i).tendsto_mass X.rep

end

local notation "P" => fun i => huge (V i) (ℓ i)
local notation "Q" => U.huge (fun i => elen (ULPlan.cat (P i)))
local notation "S" => huge (U.bind V) (fun ij => ℓ (Sigma.fst ij) (Sigma.snd ij))

variable [Serre.Available.{max u v w}]

theorem huge_flattens : (Q).Flattens P S where
  ok _ := trivial
  mass X := (show (Q).RowPass P S from
    Eventually.of_forall fun i X => (P i).tendsto_mass X.rep).mass X.rep

theorem huge_flatten_isEquiv : ((Q).flatten P S (U.huge_flattens V ℓ)).IsEquiv :=
  (Q).flatten_isEquiv P S _ fun Y =>
    ⟨(Q).nestObj P Y.rep { inner := fun _ => trivial, outer := trivial },
      Eventually.of_forall fun _ => rfl⟩

end UFrame
end OAI.NumberTheory.Langlands
