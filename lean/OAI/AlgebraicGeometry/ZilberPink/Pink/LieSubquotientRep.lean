module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.LieSubquotient
public import OAI.AlgebraicGeometry.ZilberPink.Pink.RationalAction

/-!
# Representation on a plate
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QGrp.LieSubquotient
variable {G H : QGrp} {T S : G.QSub} {T' S' : H.QSub}
variable (p : LieSubquotient T S) (q : LieSubquotient T' S')

abbrev V := p.n → ℂ

lemma π_zero {X} (hX : X ∈ S.skin) : p.π X = 0 :=
  (p.ker (QSub.skin_mono p.le hX)).mpr hX

lemma lift_sub {X} (hX : X ∈ T.skin) : p.lift (p.π X) - X ∈ S.skin :=
  (p.ker (sub_mem (p.mem _) hX)).mp (by rw [map_sub,p.π_lift,sub_self])

lemma surj (v : p.V) : ∃ X ∈ T.skin, p.π X = v :=
  ⟨_,p.mem _,p.π_lift _⟩

lemma image_all : T.skin.map p.π = ⊤ :=
  top_unique fun v _ => p.surj v

lemma map_lift (f : G.lie →ₗ[ℂ] H.lie)
    (hf : ∀ X ∈ S.skin, f X ∈ S'.skin) {X} (hX : X ∈ T.skin) :
    q.π (f (p.lift (p.π X))) = q.π (f X) := by
  rw [← sub_eq_zero,← map_sub,← map_sub]
  exact q.π_zero (hf _ (p.lift_sub hX))

def action : Representation ℂ G p.V where
  toFun g := p.π ∘ₗ G.ad g ∘ₗ p.lift
  map_one' := LinearMap.ext fun v => by
    simp only [LinearMap.comp_apply,map_one,Module.End.one_apply,p.π_lift]
  map_mul' g h := LinearMap.ext fun v => by
    simp only [LinearMap.comp_apply,map_mul,Module.End.mul_apply]
    exact (p.map_lift p (G.ad g) (fun X => (p.lower.ad_skin g X).mpr)
      ((p.normal.ad_skin h _).mpr (p.mem v))).symm

lemma action_regular : CoeffRegular p.action :=
  coeffRegular_iff.mpr fun v => (coeffRegular_adjointRep.orbit (p.lift v)).map p.π

lemma action_gal (σ g v) :
    p.action (G.gal σ g) (twist σ v) = twist σ (p.action g v) := by
  change p.π (G.ad _ (p.lift _)) = twist σ (p.π (G.ad _ (p.lift _)))
  rw [p.lift_gal,← lieGal_ad,p.π_gal]

def rep : G.Rep p.n := ofAction p.action p.action_regular p.action_gal

lemma stdOp_rep (g v) : stdOp (p.rep g) v = p.π (G.ad g (p.lift v)) :=
  stdOp_ofAction p.action p.action_regular p.action_gal g v

lemma π_ad (g) {X} (hX : X ∈ T.skin) :
    p.π (G.ad g X) = stdOp (p.rep g) (p.π X) :=
  (p.stdOp_rep g _).trans
    (p.map_lift p (G.ad g) (fun X => (p.lower.ad_skin g X).mpr) hX) |>.symm

lemma rep_eq_one (g) :
    p.rep g = 1 ↔ ∀ X ∈ T.skin, p.π (G.ad g X) = p.π X := by
  constructor
  · intro h X hX
    rw [p.π_ad g hX,h,map_one,Module.End.one_apply]
  · intro h
    exact stdOp_ext fun v => by rw [p.stdOp_rep,h _ (p.mem v),p.π_lift,map_one,Module.End.one_apply]

variable (f : G.Hom H)

/-- Map of plates, natural if compatible with the subgroups. -/
def map : p.V →ₗ[ℂ] q.V := q.π ∘ₗ f.d ∘ₗ p.lift

lemma map_gal (σ v) :
    p.map q f (twist σ v) = twist σ (p.map q f v) := by
  change q.π (f.d (p.lift _)) = _
  rw [p.lift_gal,f.d_gal,q.π_gal]; rfl

lemma map_π (hs : S ≤ f.pull S') {X} (hX : X ∈ T.skin) :
    p.map q f (p.π X) = q.π (f.d X) := by
  apply p.map_lift q f.d.toLinearMap _ hX
  have le := QSub.skin_mono hs
  rw [f.skin_pull] at le
  exact fun _ hx => le hx

lemma map_intertwines (ht : T ≤ f.pull T') (hs : S ≤ f.pull S') (g v) :
    p.map q f (stdOp (p.rep g) v) = stdOp (q.rep (f g)) (p.map q f v) := by
  have le := QSub.skin_mono ht
  rw [f.skin_pull] at le
  rw [p.stdOp_rep,p.map_π q f hs ((p.normal.ad_skin ..).mpr (p.mem v)),f.d_ad]
  exact q.π_ad _ (le (p.mem v))

lemma map_inj (ht : T ≤ f.pull T') (hs : T ⊓ f.pull S' ≤ S) :
    Function.Injective (p.map q f) := by
  have le := QSub.skin_mono ht
  rw [f.skin_pull] at le
  have le' := QSub.skin_mono hs
  rw [QSub.skin_inf,f.skin_pull] at le'
  refine (injective_iff_map_eq_zero _).mpr fun v h => ?_
  rw [← p.π_lift v]
  exact p.π_zero (le' ⟨p.mem v,(q.ker (le (p.mem v))).mp h⟩)
