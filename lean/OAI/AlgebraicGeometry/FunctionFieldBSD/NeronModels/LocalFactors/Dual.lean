module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.DualSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Tate
import OAI.NumberTheory.Transcendence.Geo.Scheme.FlatRank
import OAI.NumberTheory.Transcendence.MixedTate.AV.Rational

/-! # Isogeny invariance, duality, Tate module of Pic -/

@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.LocalPoly

open AGp OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods

variable {K Ω : Type} [Field K] [Field Ω] [IsAlgClosed Ω]
  {A D : AGp (Sp K)} (s : (Sp K).pt Ω)
  (ℓ : ℕ) [Fact ℓ.Prime]

private lemma finite_kernel {f : A ⟶ D} (hf : Isogeny f) : Finite (f.pt s).ker := by
  have := hf.finite
  have := f.alg.finite_pointsFiber (D.rawEquiv s 0)
  let j (x : (f.pt s).ker) : {a // f.alg.pt a = D.rawEquiv s 0} :=
    ⟨A.rawEquiv s x, by rw [alg_pt, Equiv.symm_apply_apply, show f.pt s x = 0 from x.property]⟩
  refine Finite.of_injective j fun _ _ e => ?_
  have h := congrArg Subtype.val e
  exact Subtype.ext ((A.rawEquiv s).injective h)

lemma isogeny_bijective {f : A ⟶ D} (hf : Isogeny f) :
    Function.Bijective (Tate.map ℓ (f.pt s)) := by
  have := finite_kernel s hf
  have := hf.surj
  exact Tate.map_bijective_of_bounded _ _ (m := Nat.card (f.pt s).ker)
    Nat.card_pos.ne' (n := 1) one_ne_zero
    (fun x hx => congrArg Subtype.val
      (show _ • (⟨x, hx⟩ : (f.pt s).ker) = 0 from card_nsmul_eq_zero'))
    (fun y => f.ac_surjective s _)

variable [DualTheory]

lemma ab_finite (hA : A.AbVar) : Module.Finite ℚ_[ℓ] (Tate.V (A.pt s) ℓ) := by
  apply Tate.finiteV
  have h := finite_kernel s (DualTheory.mul hA ℓ (Fact.out : ℓ.Prime).ne_zero)
  rw [nsmul_pt] at h
  exact h

variable {s} {P : Bi A D} {A' : AGp (Sp Ω)} (a : Cart s.hom A' A)

omit [IsAlgClosed Ω] in
private def row (h : IsDual A D P) : D.pt s →+ A'.alg.X.Pic :=
  (h.bi.rightHom (Sec.cart a rfl (Sec.identity A'))).comp
    ((Sec.pull A'.alg.π rfl).comp Sec.ofPt.toAddMonoidHom)

omit [IsAlgClosed Ω] in
private lemma row_apply (h : IsDual A D P) (y : D.pt s) :
    row a h y = P.eval (Sec.cart a rfl (Sec.identity A'))
      (Sec.pull A'.alg.π rfl (Sec.ofPt y)) := rfl

omit [IsAlgClosed Ω] in
private lemma row_natural (h : IsDual A D P) (σ : Ω →+* Ω) (hσ : s.map σ = s)
    (g : A'.alg.X ⟶ A'.alg.X)
    (hg : g ≫ A'.alg.π = A'.alg.π ≫ Sp.map σ)
    (ha : g ≫ a.alg.hom = a.alg.hom) (y : D.pt s) :
    g.picMap (row a h y) = row a h (D.map σ hσ y) := by
  have e : g ≫ A'.alg.π ≫ s.hom = A'.alg.π ≫ s.hom := by
    rw [← Category.assoc, hg, Category.assoc]
    exact congrArg _ (congrArg Scheme.pt.hom hσ)
  rw [row_apply, row_apply, Bi.picMap_eval _ _ _ _ e]
  congr 1
  · ext1
    simp [ha]
  · ext1
    rw [Sec.pull_hom, Sec.pull_hom, ← Category.assoc, hg, Category.assoc]
    rfl

private lemma dual_bijective (h : IsDual A D P) :
    Function.Bijective (Tate.map ℓ h.bi.rowHom) := by
  apply Tate.map_bijective_of_tor
  intro n
  constructor
  · intro x y e
    have := congrArg Subtype.val e
    exact Subtype.ext (h.row_injective this)
  · intro L
    have hn := pow_ne_zero n (Fact.out : ℓ.Prime).ne_zero
    obtain ⟨y, hy, e⟩ := h.torsion hn L.val L.property
    exact ⟨⟨y, hy⟩, Subtype.ext e⟩

omit [IsAlgClosed Ω] in
private lemma row_bijective (h : IsDual A D P) :
    Function.Bijective (Tate.map ℓ (row a h)) := by
  let d := D.cart s.hom
  let c := Sec.cart d (Category.id_comp _)
  let e : D.pt s ≃+ _ := Sec.ofPt.trans c.symm
  have h' := h.base a d
  have hr : row a h = h'.bi.rowHom.comp e.toAddMonoidHom := by
    refine AddMonoidHom.ext fun y => ?_
    change _ = (P.base a d).row (e y)
    rw [row_apply, Bi.row, Bi.eval_base _ _ _ rfl]
    congr 1
    rw [show Sec.ofPt y = c (e y) from (c.apply_symm_apply _).symm]
    exact Sec.pull_cart A'.alg.π (Category.comp_id _) rfl _ _ _
  rw [hr, Tate.map_comp]
  exact (dual_bijective ℓ h').comp (Tate.map_bijective ℓ e.bijective)

lemma exists_tate_pic (hA : A.AbVar) :
    ∃ e : Tate.V (A.pt s) ℓ ≃ₗ[ℚ_[ℓ]] Tate.V A'.alg.X.Pic ℓ,
      ∀ (σ : Ω →+* Ω) (hσ : s.map σ = s) (g : A'.alg.X ⟶ A'.alg.X),
      g ≫ A'.alg.π = A'.alg.π ≫ Sp.map σ →
      g ≫ a.alg.hom = a.alg.hom →
      ∀ x, Tate.map ℓ g.picMap (e x) = e (Tate.map ℓ (A.map σ hσ) x) := by
  obtain ⟨D, P, h⟩ := DualTheory.exists_dual hA
  obtain ⟨f, hf⟩ := h.isogenous
  let p := (row a h).comp (f.pt s)
  have hp : Function.Bijective (Tate.map ℓ p) := by
    rw [Tate.map_comp]
    exact (row_bijective ℓ a h).comp (isogeny_bijective s ℓ hf)
  refine ⟨.ofBijective _ hp, fun σ hσ g hg ha => Tate.map_comm ℓ (f := p) (g' := p) ?_⟩
  intro x
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, f.naturality]
  exact row_natural a h σ hσ g hg ha _

end OAI.AlgebraicGeometry.FunctionFieldBSD.LocalPoly
