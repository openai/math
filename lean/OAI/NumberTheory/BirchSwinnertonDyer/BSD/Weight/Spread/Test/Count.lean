module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Finite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.SpreadTest
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Step
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Complement
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Fr.FrLift

/-!
# Point counts and fixed-model steps

For each Test and QP over its domain, we have:
* point count, interpreted via special fixed points;
* Step on both characteristic-zero and special fibers,
  coming from Step over the valuation ring.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry BSD.Common BSD.Plate

namespace BSD.Weight.Spread.Test

variable {A : Type} [CommRing A] (t : Test A)
variable {X Y Z W : QP A}

abbrev base (X : QP A) : Step (X.bc t.a).space t.f.σR :=
  Step.fixed X.space _ _ t.fix

abbrev symm (X : QP A) : Step (X.bc t.gen).space t.f.σ :=
  Step.fixed X.space _ _ t.gen_fix

theorem base_over (u : X ⟶ Y) :
    (t.base X).Over (t.base Y) (u.bc t.a).hom :=
  Step.fixed_over _ _ _ _

theorem symm_over (u : X ⟶ Y) :
    (t.symm X).Over (t.symm Y) (u.bc t.gen).hom :=
  Step.fixed_over _ _ _ _

abbrev special := t.f.red.comp t.a

theorem special_fix : t.f.σk.comp t.special = t.special := by
  rw [special, ← RingHom.comp_assoc, ← t.f.red_σR, RingHom.comp_assoc, t.fix]

abbrev spr (X : QP A) : Step (X.bc t.special).space t.f.σk :=
  Step.fixed X.space _ _ t.special_fix

abbrev specialMap (X : QP A) : X.space.pt t.spec → X.space.pt t.special :=
  X.space.map t.f.incl t.incl_spec

theorem specialMap_injective (X : QP A) : Function.Injective (t.specialMap X) :=
  X.space.map_injective_ff (ff_field _) _

theorem specialMap_range (X : QP A) :
    Set.range (t.specialMap X) = {x | (t.spr X).run x = x} := by
  ext x
  change _ ↔ X.space.map _ t.special_fix x = x
  constructor
  · rintro ⟨y,rfl⟩
    rw [specialMap, Sch.map_map]
    exact X.space.map_congr t.f.σk_incl _
  · intro h
    obtain ⟨c,hc⟩ := X.space.exists_affChart_contains x
    obtain ⟨i,hi,rfl⟩ := c.exists_lift hc
    rw [Sch.map_map] at h
    have e := c.map_inj h
    let j := i.codRestrict t.f.fixedField (fun z => RingHom.congr_fun e z)
    have hj : j.comp c.a = t.spec := RingHom.ext fun z =>
      t.f.incl.injective (RingHom.congr_fun hi z)
    exact ⟨X.space.map j hj c.pt, X.space.map_map ..⟩

def count (X : QP A) : ℕ := Nat.card (X.space.pt t.spec)

theorem count_iso (e : X ≅ Y) : t.count X = t.count Y :=
  Nat.card_congr (Sch.isoPt ((QP.toSch _).mapIso e) _)

private theorem count_add (u : Y ⟶ X) [Mono u.hom.scheme.left] :
    t.count X = t.count Y + (Set.range (u.hom.app t.spec))ᶜ.ncard := by
  have := X.finite_pt t.spec
  rw [count, ← Set.ncard_add_ncard_compl (Set.range (u.hom.app t.spec))]
  rw [Set.ncard_range_of_injective (u.hom.app_injective_of_mono _)]
  rfl

theorem count_complement {i : Y ⟶ X} {j : Z ⟶ X} (h : QP.Complement i j) :
    t.count X = t.count Y + t.count Z := by
  have := h.closed; have := h.opened
  have e : Set.range (j.hom.app t.spec) = (Set.range (i.hom.app t.spec))ᶜ := Set.ext h.field
  rw [t.count_add i, ← e,
    Set.ncard_range_of_injective (j.hom.app_injective_of_mono _)]
  rfl

theorem count_mv {i : Y ⟶ X} {j : Z ⟶ X} {a : W ⟶ Y} {b : W ⟶ Z}
    (h : QP.PB a b i j)
    (hi : IsOpenImmersion i.hom.scheme.left)
    (hj : IsOpenImmersion j.hom.scheme.left)
    (hc : ∀ x, x ∈ Set.range (i.hom.app t.spec) ∨ x ∈ Set.range (j.hom.app t.spec)) :
    t.count X + t.count W = t.count Y + t.count Z := by
  have := h.prop _ hi
  have bij : Set.BijOn (j.hom.app t.spec)
      (Set.range (b.hom.app t.spec))ᶜ (Set.range (i.hom.app t.spec))ᶜ := by
    refine ⟨fun z hz hzi => hz ((h.range z).mpr hzi),
      (j.hom.app_injective_of_mono _).injOn, fun x hx => ?_⟩
    obtain ⟨z,rfl⟩ := (hc x).resolve_left hx
    exact ⟨z, fun hz => hx ((h.range z).mp hz), rfl⟩
  rw [t.count_add i, t.count_add b, bij.ncard_eq]
  omega

theorem count_fixed (X : QP A) [IsProper X.space.scheme.hom] [Etale X.space.scheme.hom] :
    t.count X = Nat.card {x // (t.symm X).run x = x} := by
  let g := Equiv.ofBijective _ (t.f.gen_bijective X.space (a := t.a) (b := t.gen) rfl)
  let s := Equiv.ofBijective _ (t.f.red_bijective X.space (a := t.a) (c := t.special) rfl)
  have hg (x) : (t.symm X).run (g x) = g ((t.base X).run x) :=
    (t.base X).run_bc_map _ _ t.f.gen_σR _
  have hs (x) : (t.spr X).run (s x) = s ((t.base X).run x) :=
    (t.base X).run_bc_map _ _ t.f.red_σR _
  trans Nat.card {x // (t.spr X).run x = x}
  · change _ = Nat.card {x | (t.spr X).run x = x}
    rw [← specialMap_range]
    exact Nat.card_congr (Equiv.ofInjective _ (t.specialMap_injective X))
  trans Nat.card {x // (t.base X).run x = x}
  · symm
    exact Nat.card_congr (s.subtypeEquiv fun x => by rw [hs, s.injective.eq_iff])
  exact Nat.card_congr (g.subtypeEquiv fun x => by rw [hg, g.injective.eq_iff])

end BSD.Weight.Spread.Test

end OAI.NumberTheory.BirchSwinnertonDyer
