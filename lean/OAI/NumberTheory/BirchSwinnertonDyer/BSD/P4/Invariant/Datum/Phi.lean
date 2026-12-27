module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Analytic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Formation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Action


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Datum

open _root_.CategoryTheory CategoryTheory OpenPort Relative Common P3 Vol Paired
open scoped TensorProduct

variable {B : Basin} (d : Datum B) {S : Finset Nat.Primes} (hs : Guarded S)

section
variable {X : Primary} (hx : Entry S X)
  {b : ℂ ⊗[ℤ] (X.obj ⟶ X.obj)} (hb : tcomp b b = b)

/-- Recurrence on Y. -/
abbrev folio :=
  (analyticY d S hs).obj ⟨X,hx⟩

/-- Projector on recurrence. -/
abbrev blade (b : ℂ ⊗[ℤ] (X.obj ⟶ X.obj)) : d.folio hs hx ⟶ d.folio hs hx :=
  act (analyticY d S hs) ⟨X,hx⟩ ⟨X,hx⟩ b

include hb in
theorem blade_sq : d.blade hs hx b ≫ d.blade hs hx b = d.blade hs hx b :=
  act_sq _ _ hb

/-- Masked recurrence for the projector. -/
abbrev leaf :=
  (d.folio hs hx).mask _ (d.blade_sq hs hx hb)

theorem leaf_strict : Fold.Strict Ban.rank (d.leaf hs hx hb) :=
  (analyticY_ready d S hs).strict_mask (act_mem _ _ _) _

open Classical in
/-- Projected primary potential on Y. Totalize by zero. -/
def phi (X : Primary) (b : ℂ ⊗[ℤ] (X.obj ⟶ X.obj)) (S : Finset Nat.Primes) : ℂ → ℝ :=
  if h : Guarded S ∧ Entry S X ∧ tcomp b b = b then
    potential (d.leaf h.1 h.2.1 h.2.2)
  else 0

theorem phi_eq : d.phi X b S = potential (d.leaf hs hx hb) := by
  rw [phi, dite_eq_left ⟨hs,hx,hb⟩]

/-- Primary potential on Y (no projector). -/
abbrev whole (X : Primary) := d.phi X (1 ⊗ₜ 𝟙 _)

theorem whole_idem (X : Primary) :
    tcomp ((1 : ℂ) ⊗ₜ[ℤ] 𝟙 X.obj) (1 ⊗ₜ 𝟙 X.obj) = 1 ⊗ₜ 𝟙 X.obj := by
  rw [tcomp_tmul, mul_one, Category.id_comp]

theorem blade_one : d.blade hs hx (1 ⊗ₜ 𝟙 _) = 𝟙 _ :=
  act_id _ _

theorem leaf_one : d.leaf hs hx (whole_idem X) = d.folio hs hx := by
  simp only [leaf, blade_one, Pair.mask_id]

private theorem commute {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear ℂ C] [Linear ℂ D]
    (F : Entries S ⥤ C) [F.Additive] (G : C ⥤ D) [G.Additive] [G.Linear ℂ] :
    G.map (act F ⟨X,hx⟩ ⟨X,hx⟩ b) = act (F ⋙ G) ⟨X,hx⟩ ⟨X,hx⟩ b := by
  induction b with
  | add _ _ ih ik => rw [map_add, G.map_add, map_add, ih, ik]
  | tmul => rw [act_tmul, act_tmul, G.map_smul]; rfl

private abbrev masked {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
    (F : Entries S ⥤+ Pair C ℤ) :=
  (F.obj.obj ⟨X,hx⟩).mask _ (act_sq F.obj ⟨X,hx⟩ hb)

private theorem masked_map {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear ℂ C] [Linear ℂ D]
    (F : Entries S ⥤+ Pair C ℤ) (G : C ⥤ D) [G.Additive] [G.Linear ℂ] :
    (masked hx hb F).map G = masked hx hb (pairAdd F G) := by
  unfold masked
  rw [Pair.map_mask]
  congr 1
  exact commute hx F.obj (Pair.mapFunctor ℤ G)

/-- Mask of the W recurrence. -/
abbrev reference (B : Basin) {S : Finset Nat.Primes} (hs : Guarded S)
    {X : Primary} (hx : Entry S X) {b : ℂ ⊗[ℤ] (X.obj ⟶ X.obj)} (hb : tcomp b b = b) :=
  ((analytic B S hs).obj ⟨X,hx⟩).mask _ (act_sq (analytic B S hs) ⟨X,hx⟩ hb)

theorem trivial_leaf : (trivial B).leaf hs hx hb = reference B hs hx hb :=
  congrArg (masked hx hb) (analyticY_trivial B S hs)

theorem lift_leaf : ∃ L : Pair (Depth.EntCat (FlagBan ℂ B.R.P.up)) ℤ,
    L.map (FlagBan.entU ℂ _) = reference B hs hx hb ∧
      L.map (FlagBan.entQ ℂ _) = d.leaf hs hx hb :=
  ⟨masked hx hb (analyticLiftAdd d S hs),
    (masked_map hx hb _ _).trans
      (congrArg (masked hx hb) (analyticLift_U d S hs)), masked_map hx hb _ _⟩

end

/-- Translate group-scheme projector to coefficient one. -/
abbrev gmask {Z : GS ℚ} [Z.IsSplitSemiAV] (b : ℂ ⊗[ℤ] End Z) :
    ℂ ⊗[ℤ] (Z.primary.obj ⟶ Z.primary.obj) :=
  cofTensor (endAsHom b)

/-- Potential for group-scheme entry and projector on Y. -/
abbrev geo (Z : GS ℚ) [Z.IsSplitSemiAV] (b : ℂ ⊗[ℤ] End Z) :=
  d.phi Z.primary (gmask b)

variable {Z : GS ℚ} [Z.IsSplitSemiAV] (hz : Entry S Z.primary)
  {b : ℂ ⊗[ℤ] End Z} (hb : IsIdempotentElem b)

theorem gmask_one : gmask (1 : ℂ ⊗[ℤ] End Z) = 1 ⊗ₜ 𝟙 _ := by
  unfold gmask
  rw [endAsHom_one]
  exact cofTensor_id

include hb in
theorem gmask_idem : tcomp (gmask b) (gmask b) = gmask b := by
  change tcomp (cofTensor _) (cofTensor _) = _
  rw [← cofTensor_comp, ← endAsHom_mul, hb.eq]

theorem geo_one : d.geo Z 1 = d.whole Z.primary := by
  rw [geo, gmask_one, whole]

include hs hz hb in
theorem trivial_geo : (trivial B).geo Z b S = primary B Z b S := by
  rw [geo, phi_eq _ hs hz (gmask_idem hb), primary_eq B hs hz hb]
  rw [trivial_leaf]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Datum
