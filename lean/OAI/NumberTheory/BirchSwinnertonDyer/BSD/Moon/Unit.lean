module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Line
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.ExtractGalois
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Unit

/-! Realization of the tensor unit and scalars. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Function

namespace BSD.Moon

open Common Plate
open scoped TensorProduct

theorem Cofin.cohom {p : Nat.Primes} {A : DG} (h : Cofin p A) : Cofin p A.H :=
  (h.subgroup A.cycles.toAddSubgroup).of_surjective A.surjective_classMap

namespace Box

open CategoryTheory

variable (p : Nat.Primes) {X : Land} (x : X.Pt)

/-- Unit identification via the distinguished generator of the Tate module of ℚp/ℤp. -/
def vunitEquiv : V p x (U p X) ≃ₗ[ℚ_[p]] ℚ_[p] :=
  (Vdg.line p).symm

/-- Rational generator. -/
def vunit : V p x (U p X) :=
  Vdg.line p 1

@[simp] theorem vunitEquiv_vunit : vunitEquiv p x (vunit p x) = 1 :=
  LinearEquiv.symm_apply_apply (Vdg.line p) 1

theorem vunit_apply (a) : vunitEquiv p x a • vunit p x = a :=
  (vunitEquiv p x).injective (by simp)

theorem vunit_ne_zero : vunit p x ≠ 0 := by
  intro e
  have := vunitEquiv_vunit p x
  rw [e,map_zero] at this
  exact zero_ne_one this

theorem V_unit_single : (V p x (U p X)).Single 0 :=
  Vdg.single_H p (rawSingle_U p X x)

theorem deg_vunit : (V p x (U p X)).Deg 0 (vunit p x) :=
  V_unit_single p x _

variable {x} {y : X.Pt}

theorem vfly_unit (t : Jet x y) : vfly p t (U p X) = LinearMap.id := by
  have : (U p X).fly t = ((U p X).stalk x).id :=
    DFunLike.ext _ _ (fun a => fly_gl (gl_U p _ a) t)
  simp [vfly,this]

@[simp] theorem vfly_vunit (t : Jet x y) :
    vfly p t (U p X) (vunit p x) = vunit p y := by
  rw [vfly_unit]; rfl

theorem unit_cofin (x : X.Pt) : Cofin p ((U p X).stalk x).H :=
  Cofin.cohom cofin_pmod

variable {k : Type} [Field k] [Countable k]

theorem vgal_unit (s : Pin k) (σ : Gabs k) : vgal p s (U p _) σ = 1 :=
  vfly_unit ..

@[simp] theorem vgal_vunit (s : Pin k) (σ : Gabs k) :
    vgal p s (U p _) σ (vunit p s.pt) = vunit p s.pt :=
  vfly_vunit ..

end Box

variable {p : Nat.Primes} {A B : Type} [AddCommGroup A] [AddCommGroup B]

theorem tate_map_scale (f : ℤ_[p] →+ (A →+ B)) (z) (t : Tate p A) :
    Tate.map (f z) t = z • Tate.map (f 1) t := by
  ext n
  let m := (PadicInt.toZModPow n z).val
  have : (p.val : ℤ_[p]) ^ n ∣ z - m • (1 : ℤ_[p]) := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
    simp [m]
  obtain ⟨y,hy⟩ := this
  rw [← Nat.cast_pow, ← nsmul_eq_mul] at hy
  rw [Tate.map_apply,Tate.smul_apply,Tate.map_apply,← sub_eq_zero,← AddMonoidHom.nsmul_apply,
    ← map_nsmul, ← AddMonoidHom.sub_apply, ← map_sub,hy,map_nsmul,
    AddMonoidHom.nsmul_apply, ← map_nsmul, Tate.pow_smul,map_zero]

theorem Vrat.map_scale (f : ℤ_[p] →+ (A →+ B)) (z) (x) :
    map p (f z) x = (z : ℚ_[p]) • map p (f 1) x := by
  obtain ⟨a,t,_,rfl⟩ := exists_incl p x
  rw [map_smul,map_smul,map_incl,map_incl,tate_map_scale,map_smul,smul_comm]
  change _ = algebraMap ℤ_[p] ℚ_[p] z • _
  rw [IsScalarTower.algebraMap_smul]

theorem Vdg.map_scale {A B : DG} (f : ℤ_[p] →+ (A.iHom B)) (z) (x) :
    map p (f z) x = (z : ℚ_[p]) • map p (f 1) x := by
  apply val_injective p
  rw [val_map,map_smul,val_map]
  exact Vrat.map_scale (AddMonoidHom.mk' (fun a => (f a).val)
    (fun _ _ => congrArg _ (map_add f _ _))) z _


open CategoryTheory AlgebraicGeometry

/-- Reduce paths through an AC field to paths *on* that field. -/
theorem reduce_field_jet {X : Land} {k : Type} [Field k] [Countable k] [IsAlgClosed k]
    (P : ∀ x y : X.Pt, Jet x y → Prop)
    (h : ∀ (f : spec k ⟶ X) (x y) (t : Jet x y), P _ _ (t.map f))
    (x y : X.Pt) (s a b hl hr) :
    P x y (Jet.ofField k s a b hl hr) := by
  obtain ⟨c,x⟩ := x; obtain ⟨d,y⟩ := y
  change _ = x.scm at hl
  change _ = y.scm at hr
  change k →+* Ω c at a
  change k →+* Ω d at b
  obtain ⟨f,rfl⟩ := Land.exists_arrow (X:=spec k) s
  have lx : specMap a ≫ f = x := Land.arrow_ext (by rwa [Land.comp_scm,specMap_scm])
  have ly : specMap b ≫ f = y := Land.arrow_ext (by rwa [Land.comp_scm,specMap_scm])
  subst x; subst y
  let x' : (spec k).Pt := ⟨c,specMap a⟩
  let y' : (spec k).Pt := ⟨d,specMap b⟩
  let t : Jet (f x') (f y') := Jet.ofField k f.scm a b hl hr
  obtain ⟨u,hu⟩ := t.over (𝟙 _) (Category.id_comp _)
    (by rw [Category.comp_id]; exact (specMap_scm a).symm)
    (by rw [Category.comp_id]; exact (specMap_scm b).symm)
  change P _ _ t; rw [← hu]; exact h ..

end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
