module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Pure.IdentityPath
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Trace.Intersection

/-!
# Arithmetic Hecke pairs

A fork between two arithmetized venues, above a rational Hecke element `t`.
The first level inclusion must have finite index. For elliptic Hecke
elements we will also request matching sections.

* `inter`: preserves a Hecke test in twisting by any arithmetic loop;
  uses matching.
* `agree`: compatibility of arithmetic systems, via centralizer
  uniqueness.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.Pure

open PurePeriod Trace

variable {s : PureDomain} {V U : PeriodQuotient s}

/-- The maps on marking spaces. -/
structure Fork (u : GeometricSystem U) (v : GeometricSystem V) (t : s.H) where
  l : LoopMarking.Map u.loopMarking v.loopMarking
  r : LoopMarking.Map u.loopMarking v.loopMarking
  l_act (x) : l.lift x = x
  r_act (x) : r.lift x = t.val • x
  sub : U.Γ ≤ V.Γ
  finite : (U.Γ.subgroupOf V.Γ).FiniteIndex
  conj (g : U.Γ) : t.val * g.val * t.val⁻¹ ∈ V.Γ

/-- Deck inclusion into the rational group. -/
abbrev deck (V : PeriodQuotient s) : V.Γ →* s.H := Subgroup.inclusion V.rat

namespace Fork

variable {u : GeometricSystem U} {v : GeometricSystem V} {t : s.H} (f : Fork u v t)

def Matching : Prop :=
  ∀ a : v.loopMarking.A, ∃ b : u.loopMarking.A,
    u.loopMarking.χ b = v.loopMarking.χ a ∧ f.l.hom b = f.r.hom b

def left : U.Γ →* V.Γ := Subgroup.inclusion f.sub

def right (g : U.Γ) : V.Γ := ⟨_,f.conj g⟩

lemma deck_right (g) :
    deck V (f.right g) = t * deck V (f.left g) * t⁻¹ := rfl

lemma index : f.left.range.FiniteIndex := by
  rw [left,Subgroup.inclusion_range]
  exact f.finite

def geom (h : LoopMarking.Map u.loopMarking v.loopMarking) : u.loopMarking.N →* v.loopMarking.N :=
  (h.hom.comp u.loopMarking.N.subtype).codRestrict _ fun n => (h.color _).trans n.property

lemma continuous_geom (h : LoopMarking.Map u.loopMarking v.loopMarking) : Continuous (geom h) :=
  (h.continuous.comp continuous_subtype_val).subtype_mk _

lemma geom_conj (h : LoopMarking.Map u.loopMarking v.loopMarking) (a : u.loopMarking.A) (n : u.loopMarking.N) :
    geom h (MulAut.conjNormal a n) = MulAut.conjNormal (h.hom a) (geom h n) :=
  Subtype.ext (show h.hom (a * n.val * a⁻¹) = _ by rw [map_mul,map_mul,map_inv];rfl)

lemma geom_l (g) : geom f.l (u.gap g) = v.gap (f.left g) :=
  Subtype.ext (u.gap_map v f.l g (f.left g) (by intro x; rw [l_act,l_act]; rfl))

lemma geom_r (g) : geom f.r (u.gap g) = v.gap (f.right g) :=
  Subtype.ext (u.gap_map v f.r g (f.right g) (by
    intro x; rw [r_act,r_act]
    change (t.val * g.val * t.val⁻¹) • (t.val • x) = _
    rw [mul_smul, inv_smul_smul,mul_smul];rfl))

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [T2Space D]
variable (i : s.H →* D)

section

variable (r : v.loopMarking.N →* D) (rc : Continuous r)
variable (gap : ∀ g, r (v.gap g) = i (deck V g))
include rc gap

lemma geom_compat (n : u.loopMarking.N) :
    r (geom f.r n) = i t * r (geom f.l n) * (i t)⁻¹ := by
  refine u.gap_dense.induction_on n
    (isClosed_eq (rc.comp (continuous_geom _))
      ((continuous_const.mul (rc.comp (continuous_geom _))).mul continuous_const)) ?_
  intro g
  rw [geom_l,geom_r,gap,gap,deck_right,map_mul,map_mul,map_inv]

lemma geom_compat_conj (b : u.loopMarking.A) (g) :
    r (MulAut.conjNormal (f.r.hom b) (v.gap (f.right g))) =
      i t * r (MulAut.conjNormal (f.l.hom b) (v.gap (f.left g))) * (i t)⁻¹ := by
  rw [← geom_r, ← geom_l, ← geom_conj, ← geom_conj]
  exact f.geom_compat i r rc gap _

/-- Twisting. -/
lemma inter (match_ : f.Matching) (a : v.loopMarking.A) (ρ : V.Γ →* D)
    (e : ∀ g, ρ g = r (MulAut.conjNormal a (v.gap g))) :
    ∃ d, Inter (deck V) ρ t (d * i t * d⁻¹) := by
  obtain ⟨b,hχ,he⟩ := match_ a
  let n : v.loopMarking.N := ⟨a * (f.l.hom b)⁻¹, by
    change v.loopMarking.χ _ = 1
    rw [map_mul,map_inv, f.l.color,hχ,mul_inv_cancel]⟩
  have ρeq (g) : ρ g = r n * r (MulAut.conjNormal (f.l.hom b) (v.gap g)) * (r n)⁻¹ := by
    have h : a = n.val * f.l.hom b := (inv_mul_cancel_right ..).symm
    rw [e,h,map_mul,MulAut.mul_apply, ← map_inv, ← map_mul, ← map_mul]
    rfl
  refine ⟨r n,_,f.index,?_⟩
  rintro _ ⟨g,rfl⟩
  refine ⟨_,f.deck_right _,?_⟩
  rw [ρeq,he,f.geom_compat_conj i r rc gap,ρeq]
  group

end

/-- Arithmetic compatibility by the uniqueness argument. -/
lemma agree (full : Full (i.comp (deck V)))
    (r : v.loopMarking.A →* D) (rc : Continuous r)
    (gap : ∀ g, r (v.gap g).val = i (deck V g))
    (b : u.loopMarking.A) :
    r (f.r.hom b) = i t * r (f.l.hom b) * (i t)⁻¹ := by
  have h (g : U.Γ) := f.geom_compat_conj i (r.comp v.loopMarking.N.subtype)
    (rc.comp continuous_subtype_val) gap b g
  rw [← mul_inv_eq_iff_eq_mul, inv_inv, eq_comm, ← inv_mul_eq_one]
  apply full _ f.index
  rintro _ ⟨g,rfl⟩
  specialize h g
  have rule (a : v.loopMarking.A) g :
      (r.comp v.loopMarking.N.subtype) (MulAut.conjNormal a (v.gap g)) =
      r a * i (deck V g) * (r a)⁻¹ := by
    change r (a * _ * a⁻¹) = _
    rw [map_mul,map_mul,map_inv,gap]
  rw [rule,rule,deck_right,map_mul,map_mul,map_inv] at h
  generalize r (f.r.hom b) = R, r (f.l.hom b) = L, i t = T at *
  unfold Commute SemiconjBy
  rw [MonoidHom.comp_apply]
  generalize i (deck V (f.left g)) = x at *
  calc
    _ = (T*L)⁻¹ * (R * (T * x * T⁻¹) * R⁻¹) * R * T := by group
    _ = _ := by rw [h]; group

end Fork

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.Pure
