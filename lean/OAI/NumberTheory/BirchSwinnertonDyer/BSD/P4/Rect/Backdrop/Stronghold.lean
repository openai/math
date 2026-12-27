module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sharp.Keep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.PerformanceStable
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Raw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Venue.Shelter
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Ratio
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Venue.Lines

/-!
# Sharp behavior of performances

The sharp omission criterion comes from coface concentration
for panes plus detection in one-band expansions
(`Valid.sentinels`, `Venue.cofaces_A`, `Venue.rescue`).

In nominal placement we have the Lie object up to iso as
augmentation term on every block, giving the sharpness payloads
(`Venue.payload`).
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Rect.Backdrop
open SharedCat

open Sharp

variable {C : Context} {p : Site} {Y : Primary}
variable {cat : Type*} [Category* cat] [Abelian cat]

open Venue

private lemma sentinels_of_venue [fl : Flooring p.cfg] {D E : Backdrop C} {A : Set ℝ} {y : p.Admits Y}
    {X : Raw p.cfg cat} (g : Venue D E A y X) : Sentinels g.stable.valid A :=
  g.stable.valid.sentinels g.stable g.rescue g.cofaces_A

/-! Any canopy in nominal placement uses, up to isomorphism, the
given packed Lie object for its augmentation. Use a fresh pair of
axes to compare via degree one of a pane. -/

private lemma two {A : Set ℝ} (h : A.Countable) (C : Context) :
    ∃ J : Finset ℝ, ↑J ⊆ C.model.axes ∧ Disjoint A ((nominal C).foot J) ∧ 2 ≤ J.card := by
  obtain ⟨R, r⟩ := Pool.exists_disjoint C h
  let i := (R.axis 0 : ℝ)
  let j := (R.axis 1 : ℝ)
  have ne : i ≠ j := fun e => zero_ne_one (R.axis.injective (Subtype.ext e))
  have sub : (↑({i, j} : Finset ℝ) : Set ℝ) ⊆ R.active := by
    simp [Set.insert_subset_iff, R.axis_mem_active, i, j]
  refine ⟨{i, j}, sub.trans R.active_subset, ?_, by simp [ne]⟩
  rw [nominal_foot]
  exact r.symm.mono_right (sub.trans R.active_subset_supp)

section
attribute [local instance] Abelian.hasFiniteBiproducts

private lemma front (y : p.Admits Y) (hd : (nominal C).Standard)
    (F : QA C ⥤ cat) [F.Additive] (P : Pool C)
    {K} (c : Canopy (full y hd F) K) :
    Nonempty (F.obj ((payQ _).obj (P.J Y)) ≅ c.front.obj) := by
  obtain ⟨Q, hQ⟩ := Pool.exists_disjoint C P.countable_active
  obtain ⟨J, incl, fresh, many⟩ := two ((P.countable_active.union Q.countable_active).union
    (c.P.countable_active.union c.Q.countable_active)) C
  rw [Set.disjoint_union_left, Set.disjoint_union_left, Set.disjoint_union_left] at fresh
  let z : Canopy (full y hd F) J :=
    ⟨incl, P, Q, P.active_subset, Q.active_subset, fresh.1.1, fresh.1.2,
      hQ.mono_left Q.active_subset_supp, P.J Y, truss P Y⟩
  let d : Canopy (full y hd F) J :=
    ⟨incl, c.P, c.Q, c.inclP, c.inclQ, fresh.2.1, fresh.2.2, c.apart, c.H, c.awn⟩
  let a := p.cfg.T + 1
  have h : p.cfg.Broad (fun _ => ⟨0, a⟩) := by
    intro _
    change p.cfg.T < Real.exp a - Real.exp 0
    rw [Real.exp_zero]
    linarith [Real.add_one_le_exp a, show a = p.cfg.T + 1 from rfl]
  have hz := (z.mast le_rfl _ h).iso_unit many
  have := (d.mast le_rfl _ h).iso_unit many
  change Nonempty (z.front.obj ≅ d.front.obj)
  exact ⟨asIso (z.mast le_rfl _ h).unit ≪≫ (asIso (d.mast le_rfl _ h).unit).symm⟩

end

/-! Assembly -/
variable [fl : Flooring p.cfg]

/-- Sharp omission criterion for a full performance. -/
theorem sentinels (D : Backdrop C) (y : p.Admits Y)
    (hd : D.Standard) (F : QA C ⥤ cat) [F.Additive] :
    Sentinels (D.stable y hd F).valid C.model.axes :=
  sentinels_of_venue (full y hd F)

/-- Also for a clipped performance after restriction of support. -/
theorem sentinels_within (D : Backdrop C) (y : p.Admits Y)
    (hd : D.Standard)
    {A S : Set ℝ} (inf : S.Infinite) (incl : S ⊆ C.model.axes) (cl : C.halo S ⊆ S)
    (live : D.live ⊆ S) (axes : A ⊆ S)
    (F : Log.RawOver (C.inBlockQ S) ⥤ cat) [F.Additive] :
    Sentinels (D.stable_within y hd inf incl cl live axes F).valid A :=
  sentinels_of_venue (within y hd inf incl cl live axes (r := 1) (E := D)
    ⟨one_pos, fun _ _ => (one_mul _).symm, fun _ _ => (one_mul _).symm⟩ F)

omit fl in
/-- Top cohomology payloads in nominal placement. -/
theorem payload (B : Basin) (y : p.Admits Y)
    (P : Pool B.toContext)
    (F : QA B.toContext ⥤ cat) [F.Additive] :
    Payload ((nominal B.toContext).stable y (nominal_standard_basin B) F).valid
      B.model.axes (F.obj ((payQ _).obj (P.J Y))) := by
  let g := full y (nominal_standard_basin B) F
  refine g.payload fun K h => ?_
  obtain ⟨c₀⟩ := g.canopy h
  -- Use the nominal truss (for this fresh pool).
  let c : Canopy g K := { c₀ with H := c₀.P.J Y, awn := truss c₀.P Y }
  exact ⟨c, front y (nominal_standard_basin B) F P c⟩

end BSD.P4.Rect.Backdrop

end OAI.NumberTheory.BirchSwinnertonDyer
