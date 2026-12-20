module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Projection
public import OAI.NumberTheory.Transcendence.Geo.Scheme.FlatRank
public import OAI.NumberTheory.Transcendence.Geo.Proj.Bertini

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD


namespace Deformation

open Scheme Filter Plane BFlag

variable {k : Type} [Field k] {d : ℕ} {X : Scheme.{0}}

theorem IsCover.sections [IsAlgClosed k] {p : X ⟶ Sp k}
    (h : IsCover d p) (e : Etale p) :
    ∃ σ : Fin d → (Sp k ⟶ X), Function.Injective σ ∧ ∀ i, σ i ≫ p = 𝟙 _ := by
  have := h.finite
  have := h.flat
  let y : (Sp k).pt k := ⟨𝟙 _⟩
  have := p.finite_pointsFiber y
  have c := p.finrank_eq_card_pointsFiber y (fun _ _ => p.etaleAt _)
  rw [h.rank] at c
  obtain ⟨a⟩ := (Finite.card_eq.mp ((Nat.card_fin d).trans c))
  exact ⟨fun i => (a i).val.hom, fun _ _ e => a.injective (Subtype.ext (pt.ext e)),
    fun i => congrArg pt.hom (a i).property⟩

theorem separate [Infinite k] {f : X ⟶ Sp k} {L : X.Line}
    (h : L.IsVeryAmple f) {I : Type} [Finite I] {σ : I → (Sp k ⟶ X)}
    (sec : ∀ i, σ i ≫ f = 𝟙 _) :
    ∃ s, L.Reg s ∧ ∀ i j, σ i ≠ σ j → (σ i).rawMap s ≠ (σ j).rawMap s := by
  obtain ⟨τ,_,t,g,m⟩ := LineBundle.isVeryAmple_iff.mp h
  let := Fintype.ofFinite τ
  let s (c : τ → k) := ∑ i, f.spCoord (c i) * t i
  suffices ∀ᶠ c in generalCoefficients τ k,
      ∀ i j, σ i ≠ σ j → (σ i).rawMap (s c) ≠ (σ j).rawMap (s c) by
    obtain ⟨c,hc⟩ := this.exists
    exact ⟨s c, f.reg_sum_spCoord g.reg c, hc⟩
  simp only [eventually_all]
  intro i j hne
  have ne : ∃ a, (σ i).rawMap (t a) - (σ j).rawMap (t a) ≠ 0 := by
    contrapose! hne
    simp only [sub_eq_zero] at hne
    rw [← cancel_mono (prod.lift f g.hom), prod.hom_ext_iff]
    simp only [Category.assoc, prod.lift_fst, prod.lift_snd, sec, true_and]
    apply PSpace.HasCoords.unique (g.hasCoords.comp _)
    simp_rw [hne]
    exact g.hasCoords.comp _
  let := (Hom.spCoord (𝟙 (Sp k))).toAlgebra
  filter_upwards [eventually_sum_ne_zero k 0 ne] with c hc
  rw [← sub_ne_zero]
  simp only [s, map_sum, map_mul, ← Hom.comp_spCoord, sec, ← Finset.sum_sub_distrib,
    ← mul_sub]
  rw [zero_add] at hc
  exact hc

theorem IsCover.separating [IsAlgClosed k] {p : X ⟶ Plane (Sp k)}
    (h : IsCover d p) (hv : (flag p).H.IsVeryAmple (p ≫ π (Sp k)))
    (et : ∀ b, Etale ((flag p).κι b 1 1 ≫ (flag p).ι 1 ≫ p ≫ π (Sp k))) :
    ∃ u : X.Raw, (flag p).H.Reg u ∧
      ∃ a : Side → Fin d → k, (∀ b, Function.Injective (a b)) ∧
        ∀ b i, ∃ σ, σ ≫ p = Plane.corner (Sp k) b ∧ σ.rawMap u = Sp.raw (a b i) := by
  choose t inj he using fun b => (h.corner b).sections (et b)
  let σ (z : Side × Fin d) :=
    t z.1 z.2 ≫ (flag p).κι z.1 1 1 ≫ (flag p).ι 1
  have over (b i) : σ (b,i) ≫ p = Plane.corner (Sp k) b := by
    simp only [σ]
    rw [Category.assoc, (sq_corner p b).w, ← Category.assoc, he, Category.id_comp]
  have sec (z) : σ z ≫ p ≫ π (Sp k) = 𝟙 _ := by
    rcases z with ⟨_,_⟩
    rw [← Category.assoc, over, corner_π]
  obtain ⟨u,hu,sep⟩ := separate hv sec
  have ex (b i) : ∃ v, Sp.raw v = (σ (b,i)).rawMap u := by
    have := hu.pull (σ (b,i))
    rw [flag, pull_H, ← MonoidHom.comp_apply, ← Hom.comp_lineMap, over, corner_H] at this
    exact Sp.exists_raw _ fun x _ => (this x).scheme
  choose a ha using ex
  refine ⟨u,hu,a,?_,fun b i => ⟨_,over b i,(ha b i).symm⟩⟩
  intro b i j e
  have he : σ (b,i) = σ (b,j) := by
    by_contra ne
    exact sep _ _ ne (by rw [← ha, ← ha, e])
  simp only [σ] at he
  exact inj b ((cancel_mono _).mp he)

end Deformation
end OAI.AlgebraicGeometry.FunctionFieldBSD
