module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.FinitelyGeneratedFields.Sequence
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FinitelyGeneratedFields.FrobPull
public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Finiteness

/-!
# Gysin LES after passing to rational coefficients

Use the seed LES for cohomology with supports, transporting along the
purity isomorphism in the Gysin file.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Fld.Gysin

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function
open OAI.NumberTheory.Transcendence.PeriodRelations OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass OAI.NumberTheory.Transcendence.PeriodRelations.EtaleSupport OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization Deep

section

variable {k : Type} [Field k] [IsAlgClosed k]
  {ℓ : ℕ} [Fact ℓ.Prime] {c : ℕ} {X Y U : Scheme.{0}}
  {π : X ⟶ Sp k} [LocallyOfFiniteType π]
  {t : Y ⟶ X} [IsClosedImmersion t]
  [EtaleBundleFormula] [EtHomotopy] [EtIntegralBC.{0}]
  (h : EtaleSupport.Regular c π t.ker)
  (z : EtBasis ℓ k) (j : U ⟶ X) [IsOpenImmersion j]
  (hj : Set.range j = (Set.range t)ᶜ)
  {i i' : ℤ}

abbrev res (n : ℕ) (i : ℤ) :=
  residue h (z.atLevel n) (sub_add_cancel i (2*c))

lemma res_map {m n : ℕ} (e : m ≤ n) (x) :
    res h z m i (post (ZMod.castHom (pow_dvd_pow ℓ e) (ZMod (ℓ^m))) x) =
      (Et.tower Y ℓ (i-2*c)).map e (res h z n i x) := by
  unfold res
  rw [← z.compat e]
  exact natural_post ..

def boundary (e : i+1=i') :
    (Et.tower U ℓ i).Hom (Et.tower Y ℓ (i'-2*c)) where
  f n := by
    change Et.cohom (ZMod (ℓ^n)) U i →+ Et.cohom (ZMod (ℓ^n)) Y _
    exact (res h z n i').toAddMonoidHom.comp (δ j hj e).toAddMonoidHom
  comm {m n} d x := by
    change (Et.tower Y ℓ _).map d (res h z n i' (δ j hj e x)) = _
    rw [← res_map, post_δ]
    rfl

def push (i : ℤ) :
    (Et.tower Y ℓ (i-2*c)).Hom (Et.tower X ℓ i) where
  f n := by
    change Et.cohom (ZMod (ℓ^n)) Y _ →+ Et.cohom (ZMod (ℓ^n)) X _
    exact EtaleSupport.forget.toAddMonoidHom.comp (res h z n i).symm.toAddMonoidHom
  comm {m n} d x := by
    obtain ⟨x,rfl⟩ := (res h z n i).surjective x
    change (Et.tower X ℓ _).map d
      (EtaleSupport.forget ((res h z n i).symm (res h z n i x))) =
      EtaleSupport.forget ((res h z m i).symm _)
    rw [← res_map, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, forget_post]

lemma left (fin : OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.IsFinite U ℓ) (e : i+1=i') :
    Function.Exact (boundary h z j hj e).rat (push h z i').rat := by
  have := fin.tower i
  refine ATower.Hom.rat_exact _ _ fun n x => ?_
  change EtaleSupport.forget ((res h z n i').symm x) = 0 ↔ ∃ y, res h z n i' (δ j hj e y) = x
  rw [EtaleSupport.exact_left j hj e]
  exact exists_congr fun y => (res h z n i').eq_symm_apply

include hj in
lemma middle (fin : OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.IsFinite Y ℓ) (i : ℤ) :
    Function.Exact (push h z i).rat (Et.pullQ ℓ i j) := by
  have := fin.tower (i-2*c)
  refine ATower.Hom.rat_exact _ _ fun n x => ?_
  change Et.pullH (ZMod (ℓ^n)) j i x = 0 ↔ ∃ y, EtaleSupport.forget ((res h z n i).symm y) = x
  rw [EtaleSupport.exact_mid j hj]
  exact (res h z n i).symm.surjective.exists

lemma right (fin : OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.IsFinite X ℓ) (e : i+1=i') :
    Function.Exact (Et.pullQ ℓ i j) (boundary h z j hj e).rat := by
  have := fin.tower i
  refine ATower.Hom.rat_exact _ _ fun n x => ?_
  change res h z n i' (δ j hj e x) = 0 ↔ _
  rw [map_eq_zero_iff _ (res h z n i').injective]
  exact EtaleSupport.exact_right j hj e x

variable {q : ℕ} (hq : Nat.Coprime q ℓ)

include hq in
omit [EtaleBundleFormula] [EtHomotopy] [EtIntegralBC.{0}] in
lemma scale_square
    {A B C D : ATower ℓ}
    (a : A.Hom B) (b : B.Hom D) (u : A.Hom C) (v : C.Hom D)
    (s : ∀ n x, b.f n (a.f n x) = q^c • v.f n (u.f n x))
    (x) :
    ((q : ℚ_[ℓ])⁻¹ ^ c) • b.rat (a.rat x) = v.rat (u.rat x) := by
  have hq0 : q ≠ 0 := by
    rintro rfl
    have : ℓ = 1 := by simpa using hq
    exact (Fact.out : ℓ.Prime).ne_one this
  have : (q : ℚ_[ℓ]) ^ c ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hq0)
  rw [inv_pow, inv_smul_eq_iff₀ this, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  have comm : b.comp a = q^c • v.comp u := ATower.Hom.ext s
  rw [← LinearMap.comp_apply, ← ATower.Hom.comp_rat, comm,
    ATower.Hom.nsmul_rat, ATower.Hom.comp_rat, LinearMap.smul_apply, LinearMap.comp_apply]

variable {Fx : X ⟶ X} {Fy : Y ⟶ Y} [IsIso Fx] {Fu : U ⟶ U}
  (sq : IsPullback t Fy Fx t) (hf : Fx ⁻¹' Set.range t ⊆ Set.range t)
  (σ : k →+* k) (hs : ∀ x, σ x = x^q)
  (w : Fx ≫ π = π ≫ Sp.map σ)

section

include hq sq hf σ hs w

lemma push_sq (i : ℤ) (x) :
    Et.pullQ ℓ i Fx ((push h z i).rat x) =
      (push h z i).rat (((q : ℚ_[ℓ])⁻¹ ^ c) • Et.pullQ ℓ _ Fy x) := by
  rw [map_smul]
  symm
  refine scale_square hq (Et.pullTower ℓ _ Fy) _ _ (Et.pullTower ℓ i Fx) ?_ x
  intro n y
  obtain ⟨y,rfl⟩ := (res h z n i).surjective y
  change EtaleSupport.forget ((res h z n i).symm (Et.pullH _ Fy _ (res h z n i y))) =
    q^c • Et.pullH _ Fx _ (EtaleSupport.forget ((res h z n i).symm (res h z n i y)))
  have nat : _ = Et.pullH _ Fy _ (res h z n i y) :=
    natural_q h h _ sq hf (hq.pow_right n) σ hs w _ y
  rw [AddEquiv.symm_apply_apply, ← nat, map_nsmul]
  unfold res
  rw [AddEquiv.symm_apply_apply, map_nsmul, forget_pull]

lemma boundary_sq (wu : j ≫ Fx = Fu ≫ j) (e : i+1=i') (x) :
    ((q : ℚ_[ℓ])⁻¹ ^ c) • Et.pullQ ℓ _ Fy ((boundary h z j hj e).rat x) =
      (boundary h z j hj e).rat (Et.pullQ ℓ i Fu x) := by
  refine scale_square hq _ (Et.pullTower ℓ _ Fy) (Et.pullTower ℓ _ Fu) _ ?_ x
  intro n y
  change Et.pullH _ Fy _ (res h z n i' (δ j hj e y)) =
    q^c • res h z n i' (δ j hj e (Et.pullH _ Fu _ y))
  rw [← pull_δ Fx Fu j j wu hj hj hf]
  exact (natural_q h h _ sq hf (hq.pow_right n) σ hs w _ _).symm

end

end

public instance assembly [EtaleBundleFormula] [EtHomotopy] [EtIntegralBC.{0}] [Finiteness] : Available where
  exists_sequence {k} _ _ ℓ _ hl c q hq {X Y U} π _ _ t _ _ hc j _ hj
      Fx _ Fy _ Fu wy wu σ hs w := by
    have h : EtaleSupport.Regular c π t.ker := EtaleSupport.Regular.ker t hc
    obtain ⟨z⟩ := EtBasis.nonempty hl
    have sq : IsPullback t Fy Fx t := .of_vert_isIso ⟨wy⟩
    have hf : Fx ⁻¹' Set.range t ⊆ Set.range t := by
      intro x hx
      by_contra hn
      obtain ⟨u,rfl⟩ := hj.ge hn
      change (j ≫ Fx) u ∈ Set.range t at hx
      rw [wu] at hx
      exact hj.le ⟨Fu u, rfl⟩ hx
    have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian π
    have : IsSFT t := ⟨⟩
    have : IsSFT j := ⟨⟩
    exact ⟨{
      push := fun i => (push h z i).rat
      boundary := fun e => (boundary h z j hj e).rat
      left := fun e => left h z j hj (Finiteness.smooth (j ≫ π) hl) e
      middle := middle h z j hj (Finiteness.smooth (t ≫ π) hl)
      right := fun e => right h z j hj (Finiteness.smooth π hl) e
      equiv_push := push_sq h z hq sq hf σ hs w
      equiv_boundary := fun e => boundary_sq h z j hj hq sq hf σ hs w wu e
    }⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Fld.Gysin
