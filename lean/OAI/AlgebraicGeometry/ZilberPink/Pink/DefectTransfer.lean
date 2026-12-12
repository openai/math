module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.SpecialDimensions
public import OAI.AlgebraicGeometry.ZilberPink.AG.FiberLower

/-!
# Gain and defect across wide maps

Zilber–Pink §special closures, `lem:gain`. Measure the kernel via actual
fiber dimension so the inequality argument becomes very short.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix AG Set Module

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QuotientComponent
open PointedDomain
variable {s : System} {Y Z : Type} [Var Y] [Var Z]
    {p : QuotientComponent s Y} {q : QuotientComponent s Z} {n : PointedDomain}

abbrev amp (p : QuotientComponent s Y) := amplitude p.Special

lemma amp_eq (p : QuotientComponent s Y) (A) : p.amp A = dimZ (p.hull A) := rfl
lemma Special.amp {A} (h : p.Special A) : p.amp A = dimZ A :=
  congrArg dimZ h.hull

def width (f : Y → Z) (A : Set Y) := dimZ A - dimZ (f '' A)

namespace Arrow
variable {f : Y → Z} (r : Arrow p q f) {A B : Set Y}

include r

lemma dim_width (A) : dimZ A = dimZ (f '' A) + width f A :=
  (Nat.add_sub_of_le (dimZ_image_le r.morph A)).symm

lemma width_camp {i : n.Hom p.m} (h : i.Emb) (x : n.dom) :
    width f (p.camp i) =
      finrank ℂ (LinearMap.ker ((r.hom.comp i).ray x)) := by
  have s := p.special i
  have e := fun {y} hy => r.dim_camp_fiber h zo_univ (y := y) hy
  rw [inter_univ] at e
  apply add_left_cancel (a := dimZ (f '' p.camp i))
  rw [← r.dim_width]
  exact le_antisymm (r.morph.dimZ_le_add s.zc.zk (subset_refl _) (fun _ hy => (e hy x).le))
    (r.morph.dimZ_add_le (s.zi.nonempty.image _) (subset_refl _) (fun _ hy => (e hy x).ge))

lemma dim_fiber_inter (h : p.Special A) {U} (o : ZO U) {y} (hy : y ∈ f '' (A ∩ U)) :
    dimZ (A ∩ U ∩ f ⁻¹' {y}) = width f A := by
  obtain ⟨n,i,e,rfl⟩ := h.emb
  exact (r.dim_camp_fiber e o hy n.pt).trans (r.width_camp e n.pt).symm

lemma dim_fiber (h : p.Special A) {y} (hy : y ∈ f '' A) :
    dimZ (A ∩ f ⁻¹' {y}) = width f A := by
  simpa using r.dim_fiber_inter h zo_univ (y := y) (by simpa)

lemma width_le (h : p.Special B) (i : A ⊆ B) : width f A ≤ width f B := by
  rw [← add_le_add_iff_left (dimZ (f '' A)), ← r.dim_width]
  exact r.morph.dimZ_le_add h.zc.zk i fun _ hy => (r.dim_fiber h (image_mono i hy)).le

lemma amp_width (h : ZI A) : p.amp A = q.amp (f '' A) + width f (p.hull A) := by
  rw [amp_eq,amp_eq, ← r.image_hull h, ← r.dim_width]

/-- The gain inequality. -/
lemma gain (a : ZI A) (b : ZI B) (i : A ⊆ B) :
    (q.amp (f '' B) : ℤ) - q.amp (f '' A) ≤ (p.amp B : ℤ) - p.amp A := by
  have : width f (p.hull A) ≤ width f (p.hull B) :=
    r.width_le (p.special_hull b) (specialClosure_mono _ i)
  rw [r.amp_width a, r.amp_width b]
  omega

lemma amp_eq_of_zero (a : ZI A) (b : p.Special B) (i : A ⊆ B) (w : width f B = 0) :
    p.amp A = q.amp (f '' A) := by
  rw [r.amp_width a, Nat.eq_zero_of_le_zero ((r.width_le b (b.min i)).trans w.le),add_zero]

lemma defect_le (a : ZI A) :
    defect q.Special (f '' A) ≤ defect p.Special A := by
  change q.amp _ - _ ≤ p.amp _ - _
  have := r.width_le (p.special_hull a) (subset_specialClosure (Z := A) _)
  rw [r.amp_width a,r.dim_width A]
  omega

/-- Irreducible lift attaining equality of defects.
Can restrict a special to any open, as long as target stays covered. -/
lemma lift_eq (h : p.Special A) {U} (o : ZO U)
    {V} (v : ZI V) (t : V ⊆ f '' (A ∩ U)) :
    ∃ W, ZI W ∧ W ⊆ A ∩ U ∧ zcl (f '' W) = zcl V ∧
      defect p.Special W = defect q.Special V := by
  let B := A ∩ U ∩ f ⁻¹' V
  have s : f '' B = V := by rw [show B = _ from rfl, image_inter_preimage,inter_eq_right.mpr t]
  have low : dimZ V + width f A ≤ dimZ B :=
    r.morph.dimZ_add_le v.nonempty s.ge fun y hy =>
      (r.dim_fiber_inter h o (t hy)).ge.trans <| dimZ_mono (by rintro _ ⟨i,rfl⟩; exact ⟨⟨i,hy⟩,rfl⟩)
  obtain ⟨W,c,e⟩ := exists_comp_dimZ (show B.Nonempty from (v.nonempty.mono s.ge).of_image)
  have u := c.subset.trans inter_subset_left
  have i := u.trans inter_subset_left
  have j : f '' W ⊆ V := (image_mono c.subset).trans s.le
  have dim := r.dim_width W
  have a := r.width_le h i
  have k := v.zcl_eq_zcl_of_dimZ (c.zi.nonempty.image f) (j.trans subset_zcl) (by omega)
  refine ⟨W,c.zi,u,k,?_⟩
  rw [← defect_zcl q.Special, ← k, defect_zcl]
  apply le_antisymm _ (r.defect_le c.zi)
  change p.amp _ - _ ≤ q.amp _ - _
  have b := r.width_le h (h.min i)
  have d := dimZ_mono j
  rw [r.amp_width c.zi]
  omega
