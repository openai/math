module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.PlusJet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Inertia
public import Mathlib.Topology.LocallyConstant.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Full
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Motion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.LisseCover
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.LandGalois

/-!
# Realizing representations on a normal affine
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon.Box

open Plate

variable (R : Type) {K M : Type} [CommRing R] [Countable R] [IsNoetherianRing R]
  [Field K] [Countable K] [AddCommGroup M]

omit [Countable K] in
private theorem orbit (r : Gabs K →* AddMonoid.End M)
    (lc : ∀ m, IsLocallyConstant (fun σ => r σ m)) (m : M) :
    ∃ (S : Set M), m ∈ S ∧ S.Finite ∧ ∃ ρ : Gabs K →* Equiv.Perm S,
      (∀ i, IsLocallyConstant (fun σ => ρ σ i)) ∧ ∀ σ i, (ρ σ i).val = r σ i.val := by
  let S := Set.range (fun σ => r σ m)
  let f (σ) (i : S) : S := ⟨r σ i, by
    obtain ⟨_, τ, rfl⟩ := i
    exact ⟨σ * τ, by dsimp; rw [map_mul]; rfl⟩⟩
  have one i : f 1 i = i := Subtype.ext (by change r 1 _ = _; rw [map_one]; rfl)
  have mul σ τ i : f (σ * τ) i = f σ (f τ i) :=
    Subtype.ext (by change r (_ * _) _ = _; rw [map_mul]; rfl)
  let ρ : Gabs K →* Equiv.Perm S := {
    toFun σ := ⟨f σ, f σ⁻¹, fun i => by rw [← mul, inv_mul_cancel, one],
      fun i => by rw [← mul, mul_inv_cancel, one]⟩
    map_one' := Equiv.ext one
    map_mul' σ τ := Equiv.ext (mul σ τ)
  }
  have := compact_galois K (AlgebraicClosure K)
  refine ⟨S, ⟨1, by dsimp; rw [map_one]; rfl⟩, (lc m).range_finite, ρ, fun i => ?_, fun _ _ => rfl⟩
  rw [IsLocallyConstant.iff_exists_open]
  intro σ
  obtain ⟨U, a, b, c⟩ := (IsLocallyConstant.iff_exists_open _).mp (lc i) σ
  exact ⟨U, a, b, fun τ h => Subtype.ext (c τ h)⟩

variable [IsIntegrallyClosed R] [Algebra R K] [IsFractionRing R K]

theorem normal_rep (p : Pin K) (r : Gabs K →* AddMonoid.End M)
    (lc : ∀ m, IsLocallyConstant (fun σ => r σ m))
    (h : ∀ σ, Inertial R σ → ∀ m, r σ m = m) :
    ∃ A : Box (spec R), A.Lives ∧ A.RawSingle 0 ∧
      ∃ c : (A.stalk (germPt R K p.pt)) ≃+ M,
        ∀ σ α, c ((pull (germPt R K) A).gal p σ α) = r σ (c α) := by
  have mul σ τ m : r (σ*τ) m = r σ (r τ m) := by rw [map_mul]; rfl
  have bij σ : Function.Bijective (r σ) :=
    Function.bijective_iff_has_inverse.mpr
      ⟨r σ⁻¹, fun m => by rw [← mul, inv_mul_cancel, map_one]; rfl,
        fun m => by rw [← mul, mul_inv_cancel, map_one]; rfl⟩
  -- Compatible framing over each branch (possible since no inertia).
  have cx (x : (spec R).Pt) :
      ∃ c : Branch K x → (M ≃+ M), ∀ u σ m, c (u.act σ) m = c u (r σ m) := by
    obtain ⟨b⟩ := (inferInstance : Nonempty (Branch K x))
    have eq (σ τ) (e : b.act σ = b.act τ) (m) : r σ m = r τ m := by
      have : Inertial R (σ * τ⁻¹) :=
        ⟨x, b, by rw [b.act_mul, e, ← b.act_mul, mul_inv_cancel, b.act_one]⟩
      simpa only [← mul, inv_mul_cancel_right] using h _ this (r τ m)
    choose g e using b.transitive
    exact ⟨fun u => AddEquiv.ofBijective _ (bij (g u)), fun u σ m =>
      (eq (g (u.act σ)) (g u * σ) (by rw [b.act_mul, e, e]) m).trans (mul ..)⟩
  choose c ce using cx
  let v {x y : (spec R).Pt} (t : Jet x y) : JetBranch K t := Classical.ofNonempty
  -- Transport by matching framings over any lift of the jet.
  let μ : Motion (fun _ : (spec R).Pt => DG.single M) :=
    fun _ _ t => DG.singleMap 0
      ((c _ (v t).left).symm.trans (c _ (v t).right)).toAddMonoidHom
  have mv {x y} {t : Jet x y} (w : JetBranch K t) (m) :
      μ t (c x w.left m) = c y w.right m := by
    obtain ⟨σ, rfl⟩ := (v t).transitive w
    rw [JetBranch.left_act, JetBranch.right_act, ce, ce]
    exact congrArg (c y (v t).right) ((c x (v t).left).symm_apply_apply _)
  have good : μ.Works := by
    refine ⟨⟨0, fun _ => (DG.single_single M 0).ge⟩,
      fun x y t => ((c x (v t).left).symm.trans (c y (v t).right)).bijective, ?_⟩
    intro P k x a
    let b : Branch K x := Classical.ofNonempty
    obtain ⟨m, rfl⟩ := (c x b).surjective a
    -- Realize m on a cover labeled by its finite orbit.
    obtain ⟨S, ms, fin, ρ, loc, mul⟩ := orbit r lc m
    have := fin.to_subtype
    obtain ⟨Y, f, ⟨d⟩⟩ := normal_cover R ρ loc fun σ i j =>
      Subtype.ext ((mul σ j).trans (h σ i j))
    obtain ⟨⟨y, e⟩, ym⟩ := (d.label b).surjective ⟨m, ms⟩
    -- Our section on Y takes value given, in any branch frame,
    -- by the label of the point in that frame.
    have lifts (z : Y.Pt) : ∃ a, ∀ u : Branch K (f z), c _ u (d.label u ⟨z, rfl⟩) = a := by
      let u : Branch K (f z) := Classical.ofNonempty
      refine ⟨c _ u (d.label u ⟨z, rfl⟩), fun v' => ?_⟩
      obtain ⟨σ, rfl⟩ := u.transitive v'
      rw [ce, ← mul, d.act]
    subst x
    choose s es using lifts
    have st : μ.Stable f s := by
      intro z w t
      let i := v (t.map f)
      rw [← es z i.left, mv, d.jet, es]
    have sy := es y b
    rw [ym] at sy
    exact (show c _ b m = s y from sy).symm ▸ k f d.et s st y
  let b := Branch.germ R p
  refine ⟨good.box, good.lives, fun _ => DG.single_single M 0, (c _ b).symm, fun σ a => ?_⟩
  rw [gal, ← good.box.fly_map, good.fly]
  apply (c _ b).injective
  obtain ⟨m, rfl⟩ := (c _ b).surjective a
  erw [(c _ b).apply_symm_apply, (c _ b).symm_apply_apply, ← ce]
  exact mv (JetBranch.pin p p _ _ (plus_to_germ R) σ) m

theorem field_rep (p : Pin K) (r : Gabs K →* AddMonoid.End M)
    (lc : ∀ m, IsLocallyConstant (fun σ => r σ m)) :
    ∃ A : Box (spec K), A.RawSingle 0 ∧
      ∃ c : (A.stalk p.pt) ≃+ M, ∀ σ α, c (A.gal p σ α) = r σ (c α) := by
  have n := normal_rep K p r lc (fun σ i m => by rw [inertial_field σ i, map_one]; rfl)
  rw [show germPt K K = 𝟙 _ from specMap_id] at n
  exact n.imp (fun _ => And.right)

end BSD.Moon.Box

end OAI.NumberTheory.BirchSwinnertonDyer
