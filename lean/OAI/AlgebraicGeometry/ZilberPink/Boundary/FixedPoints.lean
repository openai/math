module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.RationalSubgroups
import OAI.NumberTheory.Transcendence.MixedTate.Jets.Shimura.Adjoint

/-!
# Fixed points across an isogeny

Wrapper around MixedTate.Jets.Shimura.Adjoint.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Boundary
open OAI.NumberTheory.Transcendence Groups
open Pink Matrix Set

variable {G H : QGrp}

/-- Twist the real structure. -/
def invol (g : G) : G →* G where
  toFun x := g * G.gal cc x * g⁻¹
  map_one' := by
    have e : G.gal cc 1 = 1 := Subtype.ext (twist_one cc)
    rw [e,mul_one,mul_inv_cancel]
  map_mul' x y := by
    have e : G.gal cc (x*y) = G.gal cc x * G.gal cc y := Subtype.ext (twist_mul cc _ _)
    rw [e]; simp [mul_assoc]

lemma gal_cc_cont (G : QGrp) : Continuous (G.gal cc) :=
  (OAI.NumberTheory.Transcendence.MixedTate.Jets.Shimura.continuous_twist_conj.comp continuous_subtype_val).subtype_mk _

lemma invol_cont (g : G) : Continuous (invol g) :=
  (continuous_const.mul (gal_cc_cont _)).mul continuous_const

lemma invol_map (f : G.Hom H) (g x) :
    f (invol g x) = invol (f g) (f x) := by
  change f (g * _ * _) = _
  rw [map_mul,map_mul,f.gal,map_inv]
  rfl

lemma proper (f : G.Hom H) (hk : (f.hom.ker : Set G).Finite) :
    IsProperMap f := by
  apply isProperMap_of_comp_of_t2 f.continuous continuous_subtype_val
  refine OAI.NumberTheory.Transcendence.MixedTate.Jets.Shimura.isProperMap_of_regular_finite_ker G.closed f.regular_rep (hk.subset ?_)
  exact fun _ hx => Subtype.ext hx

/-- Compactness of twisted real points. -/
def Compact (g : G) : Prop := IsCompact {x | invol g x = x}

lemma compact_iff (f : G.Hom H) (hk : (f.hom.ker : Set G).Finite)
    (hs : Function.Surjective f) (g : G) :
    Compact g ↔ Compact (f g) := by
  simpa [Compact, hs.range_eq] using OAI.NumberTheory.Transcendence.MixedTate.Jets.Shimura.isCompact_fixedPoints_iff
    f.hom (proper f hk) hk (invol g) (invol_cont g) _ (invol_map f g)

lemma pts_real_iff (x : G) : x ∈ G.pts ℝ ↔ G.gal cc x = x :=
  by
    rw [Subtype.ext_iff]
    exact mem_subpoints.trans OAI.NumberTheory.Transcendence.MixedTate.Jets.real_point

lemma compact_one (G : QGrp) : Compact (1:G) ↔ G.CompactType := by
  have e : (G.pts ℝ : Set G) = {x | invol (1:G) x = x} := by
    ext x
    change x ∈ G.pts ℝ ↔ 1 * G.gal cc x * _ = x
    rw [one_mul, inv_one, mul_one, pts_real_iff]
  rw [QGrp.CompactType,e]
  rfl

lemma compactType_iff (f : G.Hom H) (hk : (f.hom.ker : Set G).Finite)
    (hs : Function.Surjective f) :
    G.CompactType ↔ H.CompactType := by
  rw [← compact_one, compact_iff f hk hs, map_one, compact_one]

end OAI.AlgebraicGeometry.ZilberPink.Boundary
