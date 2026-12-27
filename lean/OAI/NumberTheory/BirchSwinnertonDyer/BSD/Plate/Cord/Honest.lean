module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Criteria
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Stable

/-!
# Honest Cords

Real structure; arbitrary subquotients are honest.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord
open scoped TensorProduct
open ExtQ Mesh Function

variable {X Y Z : Cord meshQ}

theorem inj_bc (k : Type) [Field k] [CharZero k] {V W : Type}
    [AddCommGroup V] [AddCommGroup W] [Module ℚ V] [Module ℚ W] :
    Injective (fun f : V →ₗ[ℚ] W => f.baseChange k) := by
  intro f g h
  refine LinearMap.ext fun x => emb_injective k ?_
  simpa using DFunLike.congr_fun h (emb k x)

theorem RealOp.unique {c d} (hc : X.RealOp c) (hd : X.RealOp d) : c = d :=
  inj_bc _ ((hc.gal default).trans (hd.gal default).symm)

theorem RealOp.eq {c} (hc : X.RealOp c) : X.real = c := hc.chosen.unique hc

theorem Honest.real_sq (hx : X.Honest) : X.real * X.real = 1 := by
  let ℓ : Nat.Primes := default
  apply inj_bc ℚ_[ℓ.val]
  dsimp only
  rw [LinearMap.baseChange_mul, LinearMap.baseChange_one, hx.real.gal,
    ← hx.mul, qbarConj_mul_qbarConj, hx.one]

theorem Honest.real_inv (hx : X.Honest) : Involutive X.real :=
  fun x => DFunLike.congr_fun hx.real_sq x

theorem Honest.flight_conj (hx : X.Honest) (ℓ) :
    X.Flight () () ℓ qbarConj (X.real.baseChange _) :=
  hx.real.gal ℓ ▸ hx.flight _ _

theorem Honest.fly_conj (hx : X.Honest) (ℓ) (x) :
    X.fly (.gal ℓ qbarConj (joinsQ _)) x = X.real.baseChange ℂ x := by
  rw [(hx.flight_conj ℓ).gal_apply, changeL_baseChange]

theorem Hom.real {f} (hf : X.HomQ Y f) (hx : X.Honest) (hy : Y.Honest) (x) :
    f (X.real x) = Y.real (f x) := by
  apply emb_injective ℂ
  simpa [hx.fly_conj, hy.fly_conj] using
    hf.comm (.gal default qbarConj (joinsQ _)) (emb ℂ x)

theorem Pair.real {f} (hf : X.PairQ Y Z f) (hx : X.Honest) (hy : Y.Honest)
    (hz : Z.Honest) (x y) : f (X.real x) (Y.real y) = Z.real (f x y) := by
  apply emb_injective ℂ
  simpa [hx.fly_conj, hy.fly_conj, hz.fly_conj] using
    hf.comm (.gal default qbarConj (joinsQ _)) (emb ℂ x) (emb ℂ y)

theorem Stable.real {p} (hp : X.StableQ p) (hx : X.Honest) (x) :
    X.real x ∈ p ↔ x ∈ p := by
  simpa [hx.fly_conj, emb_mem] using hp.mem (.gal default qbarConj (joinsQ _)) (emb ℂ x)

/-- Any subobject in rational graph systems inherits honesty. -/
theorem Honest.of_injective (hy : Y.Honest) {f} (hf : X.HomQ Y f)
    (hi : Injective f) : X.Honest := by
  obtain ⟨r,hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have h ℓ g := (hy.flight ℓ g).retract hf r hr
  have m ℓ g := hf.flight (h ℓ g) (hy.flight ℓ g)
  let c := r ∘ₗ Y.real ∘ₗ f
  refine honest_mk (hy.mh.comap hf hi) h c ?_ ?_ ?_ ?_ ?_ ?_
  · apply (Y.hodge.reflects_comap (f.baseChange ℂ)).swap.cancel
    exact (hy.bar.comp (Y.hodge.reflects_comap _).into).congr (changeV_baseChange _ f)
  · intro ℓ
    rw [hy.one, Module.End.one_eq_id, LinearMap.id_comp,
      ← LinearMap.baseChange_comp, hr, LinearMap.baseChange_id]
    rfl
  · intro ℓ g k
    refine LinearMap.ext fun x => (BC.injective_bc _).mpr hi ?_
    rw [Module.End.mul_apply, m, m, m, hy.mul, Module.End.mul_apply]
  · intro ℓ x e
    exact hy.cont ℓ (f.baseChange _ x) (e ∘ₗ r.baseChange _)
  · intro ℓ
    rw [← hy.real.gal, ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]
  · let ℓ : Nat.Primes := default
    have hc : X.Flight () () ℓ qbarConj (c.baseChange _) := by
      rw [show c = _ ∘ₗ _ from rfl, LinearMap.baseChange_comp, LinearMap.baseChange_comp,
        hy.real.gal]
      exact h ℓ _
    intro i x hx
    change f.baseChange ℂ _ ∈ Y.hodge.F i
    rw [← changeL_baseChange (padArch ℓ) c, ← hc.gal_apply,
      hf.comm, hy.fly_conj, ← changeV_baseChange]
    exact hy.real.filtration i hx

/-- Likewise for any quotient. -/
theorem Honest.of_surjective (hx : X.Honest) {f} (hf : X.HomQ Y f)
    (hs : Surjective f) : Y.Honest := by
  obtain ⟨s,hf'⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  have h ℓ g := (hx.flight ℓ g).section hf s hf'
  have m ℓ g := hf.flight (hx.flight ℓ g) (h ℓ g)
  let c := f ∘ₗ X.real ∘ₗ s
  refine honest_mk (hx.mh.map hf hs) h c ?_ ?_ ?_ ?_ ?_ ?_
  · apply (X.hodge.strict_map (f.baseChange ℂ)).cancel ((BC.surjective_bc _).mpr hs)
    apply ((X.hodge.filtered_map (f.baseChange ℂ)).swap.into.comp hx.bar).congr
    exact fun x => (changeV_baseChange _ f x).symm
  · intro ℓ
    rw [hx.one, Module.End.one_eq_id, LinearMap.id_comp,
      ← LinearMap.baseChange_comp, hf', LinearMap.baseChange_id]
    rfl
  · intro ℓ g k
    refine LinearMap.ext fun y => ?_
    obtain ⟨x,rfl⟩ := (BC.surjective_bc _).mpr hs y
    rw [Module.End.mul_apply, ← m, ← m, ← m, hx.mul, Module.End.mul_apply]
  · intro ℓ y e
    exact hx.cont ℓ (s.baseChange _ y) (e ∘ₗ f.baseChange _)
  · intro ℓ
    rw [← hx.real.gal, ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]
  · let ℓ : Nat.Primes := default
    have hc : Y.Flight () () ℓ qbarConj (c.baseChange _) := by
      rw [show c = _ ∘ₗ _ from rfl, LinearMap.baseChange_comp, LinearMap.baseChange_comp,
        hx.real.gal]
      exact h ℓ _
    rintro i _ ⟨x,hm,rfl⟩
    rw [changeV_baseChange, ← changeL_baseChange (padArch ℓ) c, ← hc.gal_apply,
      ← hf.comm, hx.fly_conj]
    exact ⟨_,hx.real.filtration i hm,rfl⟩

theorem Honest.over (hx : X.Honest) {f} (hf : X.OverQ Y f) : Y.Honest :=
  hx.of_surjective hf f.surjective

theorem Honest.sub (hx : X.Honest) {p} (hp : X.Stable p) :
    (X.sub p hp).Honest :=
  hx.of_injective hp.subtype (p ()).subtype_injective

theorem Honest.quot (hx : X.Honest) {p} (hp : X.Stable p) :
    (X.quot p hp).Honest :=
  hx.of_surjective hp.mkQ (p ()).mkQ_surjective

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord
