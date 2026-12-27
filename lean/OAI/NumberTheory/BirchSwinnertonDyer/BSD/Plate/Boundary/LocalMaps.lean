module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Boundary.Maps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.AlgebraicGlass

/-!
# Open comparisons of sheaves

* Adding boundaries.
* Open immersions.
* Comparison on a point.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter Topology
open BSD.Common

namespace BSD.Plate

open scoped BSD.Common.Analytic

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y Z : QP R}


namespace Boundary

variable {D B : Boundary X} {v : View R} {x : v.site X}

/-! ## Adding boundary -/

section
variable (D B v)
variable (h : D.MapsTo B (𝟙 X))

lemma formsIncl_injective : (D.formsIncl B v h).Injective := by
  intro x a b e
  obtain ⟨_,p,rfl⟩ := B.exists_germ v a
  obtain ⟨_,q,rfl⟩ := B.exists_germ v b
  have k := D.actsIncl B v h
  rw [k.germ p, k.germ q,
    (k.valid p).germ_eq (k.valid q)] at e
  exact (p.germ_eq q).mpr (p.match_of_match q e)

variable {D B v} in
lemma Valid.mem_range_formsIncl {α} (ha : D.Valid v α x) :
    D.germ v x α ∈ Set.range (D.formsIncl B v h x) ↔
    ∃ β, B.Valid v β x ∧ X.Match (D.punct v x) α β := by
  have k := D.actsIncl B v h
  constructor
  · rintro ⟨b,e⟩
    obtain ⟨β,hb,rfl⟩ := B.exists_germ v b
    exact ⟨β,hb,(ha.germ_eq (k.valid hb)).mp (e.symm.trans (k.germ hb))⟩
  · rintro ⟨_,hb,e⟩
    exact ⟨_,(k.germ hb).trans (D.germ_congr v e.symm)⟩

lemma formsIncl_bijective_at (k : B.Reaches D (𝟙 X) (v.atPt x)) :
    Function.Bijective (D.formsIncl B v h x) := by
  refine ⟨D.formsIncl_injective B v h x, fun a => ?_⟩
  obtain ⟨_,p,rfl⟩ := D.exists_germ v a
  exact ⟨_,(D.actsIncl B v h).germ (p.reaches k)⟩

lemma formsIncl_mem_W (k : B.Reaches D (𝟙 X) (v.atPt x)) (m a) :
    D.formsIncl B v h x a ∈ D.W v m x ↔ a ∈ B.W v m x := by
  obtain ⟨_,p,rfl⟩ := B.exists_germ v a
  have l := D.actsIncl B v h
  rw [l.germ p, (l.valid p).mem_W, p.mem_W]
  exact ⟨fun s => s.reaches k, fun s => l.weighs s⟩

lemma formsIncl_bijective_inner (hx : v.atPt x ∈ D.Inner) :
    Function.Bijective (D.formsIncl B v h x) :=
  D.formsIncl_bijective_at B v h (.of_inner hx)

lemma formsIncl_comp (F : Boundary X) (k : B.MapsTo F (𝟙 X)) :
    (D.formsIncl B v h).comp (B.formsIncl F v k) = D.formsIncl F v (h.comp k) :=
  ((B.actsIncl ..).trans (D.actsIncl ..)).eq (D.actsIncl ..) (fun _ => rfl)

lemma W_zero :
    D.W v 0 = (D.formsIncl (none X) v (D.mapsTo_none _)).range := by
  ext x a
  obtain ⟨_,p,rfl⟩ := D.exists_germ v a
  refine (p.mem_W _).trans (Iff.trans ?_ (p.mem_range_formsIncl (D.mapsTo_none _)).symm)
  exact ⟨fun k => k.to_none le_rfl, fun ⟨_,q,e⟩ => (Weighs.of_none q le_rfl).congr e⟩

lemma W_zero_inner (hx : v.atPt x ∈ D.Inner) : D.W v 0 x = ⊤ := by
  rw [W_zero, Sheaf.Map.range_apply]
  exact DG.Hom.range_eq_top.mpr (D.formsIncl_bijective_inner _ v _ hx).surjective

lemma W_zero_none : (none X).W v 0 = ⊤ :=
  Sheaf.Sub.ext fun _ => W_zero_inner _ v (mem_inner_none _)

end

/-! ## Open immersions -/

section
variable (D) (E : Boundary Y) (v : View R) (u : X ⟶ Y)
variable [IsOpenImmersion u.hom.scheme.left] (h : D.MapsTo E u)

lemma formsPull_bijective_at {x : v.site X} (k : D.Mirrors E u (v.atPt x)) :
    Function.Bijective (D.formsPull E v u h x) := by
  have l := D.actsPull E v u h
  constructor
  · intro a b
    obtain ⟨_,p,rfl⟩ := E.exists_germ v a
    obtain ⟨_,q,rfl⟩ := E.exists_germ v b
    rw [l.germ p, l.germ q, (l.valid p).germ_eq (l.valid q), p.germ_eq q]
    exact (k.raw_match ..).mp
  · intro a
    obtain ⟨α,p,rfl⟩ := D.exists_germ v a
    obtain ⟨β,rfl⟩ := u.raw_surjective α
    exact ⟨_,l.germ ((k.valid _).mp p)⟩

lemma formsPull_mem_W {x : v.site X} (k : D.Mirrors E u (v.atPt x)) (m a) :
    D.formsPull E v u h x a ∈ D.W v m x ↔ a ∈ E.W v m (v.map u x) := by
  obtain ⟨_,p,rfl⟩ := E.exists_germ v a
  have l := D.actsPull E v u h
  rw [l.germ p, (l.valid p).mem_W, p.mem_W]
  exact k.weighs _ _

lemma formsPull_bijective_none :
    ((none X).formsPull (none Y) v u ((none X).mapsTo_none u)).Bijective :=
  fun _ => formsPull_bijective_at _ _ _ _ _ (mirrors_none u _)

end

lemma Complement.formsPull_bijective {u : Y ⟶ X} (h : D.Complement u) (w : View R) :
    ((none Y).formsPull D w u h.mapsTo).Bijective := by
  have := h.isOpen
  exact fun _ => formsPull_bijective_at _ _ _ _ _ (h.mirrors _)

/-! ## Comparison on a point -/

/-- Sending scalars to scalars times 1 is bijective if regular germs are
constants and evaluation is faithful on scalars. -/
lemma scalar_stalk_none
    (reg : ∀ f, v.Reg f x → ∃ c, f =ᶠ[v.nh x] v.val X c)
    (inj : Function.Injective (fun c => v.val X c (v.atPt x))) :
    Function.Bijective (fun c : v.K => c • (none X).one v x) := by
  constructor
  · intro c b e
    replace e := congrArg ((none X).value v (x := x) (mem_inner_none _)) e
    rw [value_smul, value_smul, value_one] at e
    exact inj ((smul_left_inj one_ne_zero).mp e)
  · change ∀ a, ∃ c : v.K, c • (none X).one v x = a
    apply ordinary_induct
    · intro f hf
      obtain ⟨c,e⟩ := reg _ hf
      refine ⟨c, ?_⟩
      rw [one_apply, ← Valid.one.germ_smul]
      refine (none X).germ_congr v ?_
      rw [punct_none, ← QP.fn_mul, mul_one]
      exact QP.Match.fn e.symm
    · rintro _ _ ⟨c,rfl⟩ ⟨b,rfl⟩
      exact ⟨_,add_smul c b _⟩
    · rintro _ _ ⟨c,rfl⟩ ⟨b,rfl⟩
      refine ⟨c*b, ?_⟩
      rw [((none X).mul_bilinear v).smul_left, one_left, mul_smul]
    · rintro _ ⟨c,rfl⟩
      refine ⟨0, ?_⟩
      rw [zero_smul, DG.d_smul, one_apply, Valid.one.d_germ, QP.d_one, germ_zero, smul_zero]

lemma scalar_stalk_trivial_alg (x : (QP.trivial ℂ).space.pt (.id ℂ)) :
    Function.Bijective
      (fun c : ℂ => c • (none (QP.trivial ℂ)).one .alg ⟨.id ℂ,x⟩) := by
  refine scalar_stalk_none (X := QP.trivial ℂ) (v := .alg) (x := ⟨_,x⟩)
    ?_ (fun _ _ h => h)
  intro f hf
  exact ⟨f ⟨_,x⟩,Eventually.of_forall (fun y => Sch.AlgAt.allMap y.r hf)⟩

lemma scalar_stalk_trivial_hol (r : R →+* ℂ) (x : (QP.trivial R).space.pt r) :
    Function.Bijective
      (fun c : ℂ => c • (none (QP.trivial R)).one (.hol r) x) := by
  refine scalar_stalk_none (X := QP.trivial R) (v := .hol r) (x := x)
    (fun f _ => ⟨f ⟨_,x⟩, ?_⟩) (fun _ _ h => h)
  exact (View.eventually_nh _).mpr (Eventually.of_forall fun _ => rfl)

lemma formsHol_bijective_trivial :
    ((none (QP.trivial ℂ)).formsHol (.id ℂ)).Bijective := by
  intro x
  let D := none (QP.trivial ℂ)
  let r := RingHom.id ℂ
  rw [← (scalar_stalk_trivial_alg x).of_comp_iff]
  have e : (D.formsHol r x) ∘ (fun c : ℂ => c • D.one .alg ⟨r,x⟩) =
      fun c => c • D.one (.hol r) x := by
    funext c
    exact ((D.formsHol_semilinear r).map_smul x c _).trans
      (congrArg (c • ·) ((D.actsHol r).one_stalk x))
  exact (congrArg Function.Bijective e).mpr (scalar_stalk_trivial_hol r x)

end Boundary
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
