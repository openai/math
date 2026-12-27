module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Screen.Compare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Screen.Slit.Limit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Rho
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.CompactProper
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Unit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Sections
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.HCohom

/-! # The representation on the fiber -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.Moon.Screen

open Box Plate Land

variable {k : Type} [Field k] [Countable k]

local instance acCount : Countable (AlgebraicClosure k) :=
  (Pin.std k).root.injective.countable

/-- Base over the algebraic closure, with its structural map `cover`. -/
abbrev top (k : Type) [Field k] [Countable k] := spec (AlgebraicClosure k)

abbrev cover : top k ⟶ spec k :=
  specMap (algebraMap k (AlgebraicClosure k))

abbrev move (σ : Gabs k) : top k ⟶ top k :=
  specMap σ.toRingEquiv.toRingHom

theorem move_cover (σ : Gabs k) : move σ ≫ cover = cover := by
  rw [move, cover, ← specMap_comp]
  exact congrArg specMap (RingHom.ext σ.commutes)

variable {g : top k ⟶ spec k}

/-- Pin under a point. Parameterize by g (an expression for the structural map)
to handle dependent types when composing with a Galois action. -/
abbrev mark (hg : g = cover) (x : (top k).Pt) : Pin k where
  pt := g x
  root := x.ring
  over := by rw [pt_ring_map, hg, cover, specMap_ring]

/-- Lift the jet for σ through `cover`. -/
theorem path_move (σ : Gabs k) (x : (top k).Pt) :
    ∃ t : Jet x (move σ x),
      t.map cover = (mark rfl x).jet (mark (move_cover σ) x) σ :=
  Jet.over _ (𝟙 _)
    (by rw [Category.id_comp]; exact specMap_scm _)
    (by rw [Category.comp_id]; exact pt_ring_scm x)
    (by
      rw [Category.comp_id]
      refine Eq.trans ?_ (pt_ring_scm (move σ x))
      have h : (move σ).ring = _ := specMap_ring _
      rw [pt_ring_map, h]
      rfl)

variable {A : Box (spec k)}

theorem edge_move (σ : Gabs k) (x : (top k).Pt)
    (s : constant _ ℤ ⟶ pull cover A) :
    (A.fly ((mark rfl x).jet (mark (move_cover σ) x) σ)).H (globalAt x s)
      = globalAt (move σ x) s := by
  obtain ⟨t,ht⟩ := path_move σ x
  rw [← ht, fly_map, ← fly_H]
  exact fly_gl (globalEdge s).gl t

variable {p : Nat.Primes} {X P : Land} {f : X ⟶ spec k}
  {e : pull f A ⟶ U p X}
  {a a' : P ⟶ X} {b : P ⟶ top k}

/-- Equivariance from cartesian base change. Two squares over the same f,
related by σ. -/
theorem square_move
    {w : a ≫ f = b ≫ cover} (c : Cart b (shiftCart w e))
    {w' : a' ≫ f = b ≫ g} (c' : Cart b (shiftCart w' e)) (hg : g = cover)
    (σ : Gabs k) (s : P ⟶ P)
    (hb : s ≫ b = b ≫ move σ) (ha : s ≫ a = a') (hm : move σ ≫ cover = g)
    (x : (top k).Pt) (z : constant _ ℤ ⟶ U p P) :
    globalAt x (c'.lift (pb s z))
      = (A.fly ((mark rfl x).jet (mark hg x) σ)).H (globalAt x (c.lift z)) := by
  subst a'
  cases hm
  let t : constant _ ℤ ⟶ pull cover A := c.lift z
  have key : c'.lift (C := constant _ ℤ) (pb s z) = pb (move σ) t := by
    rw [c'.lift_eq_iff, shiftCart_horiz hb w]
    refine Eq.trans ?_ (shiftCart_pb hb t (shiftCart w e))
    rw [show pb b t ≫ shiftCart w e = z from c.lift_fac _]
    exact (Category.id_comp _).symm
  rw [key]
  exact (globalAt_pb _ t x).trans (edge_move σ x t).symm

/-- For cartesian pushforward to the AC point, identify derived global sections
with stalk cohomology. -/
theorem on_slices {B : Box (top k)} {C : Box P} {d : pull b B ⟶ C} (c : Cart b d)
    (x : (top k).Pt) (n : ℤ) :
    ∃ i : ((constant _ ℤ).D C).slice n ≃+ (B.stalk x).H.slice n,
      ∀ z, (i z).val = globalAt x (c.lift z.val) := by
  let i : ((constant _ ℤ).D C) →ₗ[ℤ] (B.stalk x).H :=
    ((globalAt x).comp c.lift).toIntLinearMap
  have gr : ((constant _ ℤ).D C).Graded (B.stalk x).H i :=
    fun _ z hz => (c.deg_lift₀ (C := constant _ ℤ) (u := z) hz).globalAt x
  have bi : Function.Bijective i := (ac_globalAt B x).comp c.equiv.bijective
  exact ⟨(LinearEquiv.ofBijective _ (gr.slice_bijective n bi)).toAddEquiv, fun _ => rfl⟩

open AlgebraicGeometry BSDSpec.Moon
open BSDSpec.Abelian.Etale (base)

theorem gal_iso (f : X ⟶ spec k) (σ : Gabs k) : IsIso (Coh.galois f.scm σ) := by
  have : IsIso (CommRingCat.ofHom σ.toAlgHom.toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr σ.bijective
  unfold Coh.galois
  infer_instance

/-- Identify cohomology of the geometric fiber (big site, unit coefficients)
with stalk cohomology of the pushforward. -/
theorem slit (he : Cart f e) (v : (spec k).Inv p) (hf : Proper f)
    (x : (top k).Pt) (n : ℕ) :
    ∃ i : Slit.C p (Coh.geo f.scm) n ≃+ (A.stalk (cover x)).H.slice n,
      ∀ σ z, i (Slit.act p (Coh.galois f.scm σ) z)
        = (A.gal (mark rfl x) σ).H.slice n (i z) := by
  let P := (top k).over (pullback.snd f.scm (base k))
  let a : P ⟶ X := arrow (pullback.fst f.scm (base k))
  let b : P ⟶ top k := arrow (pullback.snd f.scm (base k))
  have sq : PB a b f cover := PB.of_scm (by
    rw [show cover.scm = base k from specMap_scm _]
    unfold a b
    rw [arrow_scm, arrow_scm]
    exact IsPullback.of_hasPullback _ _)
  have c := he.pbc v hf (primary_U _ _) sq
  obtain ⟨i,hi⟩ := comparison P (Slit.D p) n
  obtain ⟨j,hj⟩ := on_slices c x n
  refine ⟨i.trans j, fun σ z => Subtype.ext ?_⟩
  let s : P ⟶ P := arrow (Coh.galois f.scm σ)
  have eq : s.scm = _ := arrow_scm _
  have hs : Et s := by rw [Et, eq]; have := gal_iso f σ; infer_instance
  have ha : s ≫ a = a := arrow_ext (by
    unfold a
    rw [comp_scm, eq, arrow_scm, Coh.galois,
      pullback.map, pullback.lift_fst, Category.comp_id])
  have hb : s ≫ b = b ≫ move σ := arrow_ext (by
    unfold b move
    rw [comp_scm, eq, comp_scm, arrow_scm, specMap_scm, Coh.galois,
      pullback.map, pullback.lift_snd]
    rfl)
  rw [← eq]
  have h : (i (Slit.act p s.scm z)).val = pb s (i z).val := hi hs z
  change (j (i (Slit.act p s.scm z))).val = (A.gal (mark rfl x) σ).H (j (i z)).val
  rw [hj, hj, h]
  exact square_move c c rfl σ s hb ha (move_cover σ) x _

open scoped BSDSpec.Abelian TensorProduct

variable [Algebra ℚ_[p] ℂ]

theorem bridge (he : Cart f e) (v : (spec k).Inv p) (hf : Proper f)
    (s : Pin k) (h : Adic p A) (w : ℕ) :
    Computes f.scm w p (rho s h w) := by
  let x : (top k).Pt := (Pin.std _).pt
  let t := mark rfl x
  refine Computes.of_iso ?_ (rho_pin t s h w)
  let H := (A.stalk t.pt).H
  choose u hu using slit he v hf x
  have : IsScalarTower ℤ_[p] ℚ_[p] ℂ :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let j := Vdg.slice p H w
  refine Slit.via_model (M := fun n => H.slice n)
    (fun n => (h.cofin t.pt).subgroup _)
    (fun σ => (A.gal t σ).H.slice w)
    u (hu w)
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange _ ℚ_[p] _ _ _).symm.trans
      (LinearEquiv.baseChange _ ℂ _ _ j.symm))
    ?_
  intro σ z
  simp only [LinearEquiv.trans_apply,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul, LinearEquiv.baseChange_tmul]
  rw [Representation.baseChange_tmul]
  congr 1
  apply j.injective
  rw [LinearEquiv.apply_symm_apply, slice_vgal, LinearEquiv.apply_symm_apply, Vrat.map_tmul]

end BSD.Moon.Screen

end OAI.NumberTheory.BirchSwinnertonDyer
