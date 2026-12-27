module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Chi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Pair

/-! Trace multiplicativity and normalization. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate.DG

variable {K : Type} [Field K] {A : DG} [Module K A] [A.Linear K]

theorem trace_line {W : Type} [AddCommGroup W] [Module K W]
    (e : W ≃ₗ[K] K) (x : W) (hx : e x = 1)
    (f : Module.End K W) :
    LinearMap.trace K W f = e (f x) := by
  rw [trace_inter e (g := e (f x) • LinearMap.id)]
  · simp
  · intro y
    have hy : e y • x = y := e.injective (by simp [hx])
    nth_rw 1 [← hy]
    rw [map_smul,map_smul]
    exact mul_comm ..

theorem supertrace_line (e : A ≃ₗ[K] K) (x : A) (hx : e x = 1)
    (h : A.Single 0) (f : Module.End K A) :
    A.supertrace K f = e (f x) := by
  rw [supertrace_single h,tw_zero_apply,trace_line e x hx]

theorem supertrace_of_odd [Module.Finite K A] [CharZero K] {f : Module.End K A} {i}
    (d : A.OfDeg A i f) (h : ¬ Even i) :
    A.supertrace K f = 0 := by
  have s := supertrace_cycle d LinearMap.id
  simp [tw,h] at s
  apply (mul_eq_zero.mp ((two_mul _).trans (eq_neg_iff_add_eq_zero.mp s))).resolve_left two_ne_zero

end BSD.Plate.DG

namespace BSD.Moon.Box

open Plate CategoryTheory
open scoped TensorProduct

variable {p : Nat.Primes}

section

variable {X : Land} {A B : Box X}

theorem schi_unit (x : X.Pt) (f : U p X ⟶ U p X) :
    schi p x f = vunitEquiv p x (enter x f) :=
  DG.supertrace_line (vunitEquiv p x) _ (vunitEquiv_vunit ..) (V_unit_single p x) (vm p x f)

theorem schi_scale (x : X.Pt) (ha : Primary p A) (z) (f : A ⟶ A) :
    schi p x (f ≫ scale ha z) = (z : ℚ_[p]) * schi p x f := by
  rw [schi_eq,schi_eq,← smul_eq_mul,← map_smul]
  congr 1
  ext a
  rw [vm_comp_apply,vm_scale]
  rfl

variable {x : X.Pt}

theorem schi_tensorHom (ha : Cofin p (A.stalk x).H) (hb : Cofin p (B.stalk x).H)
    (f : A ⟶ A) (g : B ⟶ B) :
    schi p x (tensorHom p f g) = schi p x f * schi p x g := by
  have := ha.v_finite
  have := hb.v_finite
  induction g using hom_induction with
  | add g h hg hh =>
    rw [map_add,mul_add,← hg,← hh]
    simp [tensorHom]
  | deg i g dg =>
    let t : Module.End ℚ_[p] (V p x A) :=
      ⟨(V p x A).par i,(V p x A).par_smul i⟩
    rw [schi_eq,schi_eq,schi_eq,DG.supertrace_tensor (vpair p x A B)
      (fun _ _ _ _ da db => vpair_deg ha hb.primary da db)
      (vpair_bijective ha hb.primary) (f := vm p x f ∘ₗ t) (g := vm p x g)]
    · by_cases h : Even i
      · have : t = LinearMap.id := by
          refine LinearMap.ext (fun a => ?_)
          change (V p x A).par i a = a
          simp [DG.par,h]
        rw [this,LinearMap.comp_id]
      · rw [DG.supertrace_of_odd (dg.vm p x) h,mul_zero,mul_zero]
    · intro a b
      rw [tensorHom,vm_comp_apply,vpair_right ha hb.primary hb.primary dg,vpair_left ha hb.primary ha]
      rfl

theorem vpair_ext (ha : Cofin p (A.stalk x).H) (hb : primary p (B.stalk x).H)
    {Z : Type} [AddCommGroup Z] [Module ℚ_[p] Z]
    {f g : V p x (A ⊙[p] B) →ₗ[ℚ_[p]] Z}
    (e : ∀ a b, f (vpair p x A B a b) = g (vpair p x A B a b)) :
    f = g := by
  apply LinearMap.ext; intro x
  obtain ⟨x,rfl⟩ := (vpair_bijective ha hb).2 x
  induction x using _root_.TensorProduct.inductionOn with
  | tmul => rw [TensorProduct.lift.tmul,e]
  | add x y h k => simp [h,k]

end

variable {k : Type} [Field k] [Finite k] {A B : Box (spec k)} (x : (spec k).Pt)

theorem chi_unit (f : U p (spec k) ⟶ U p _) :
    chi p f = vunitEquiv p x (enter x f) := by
  rw [chi_eq p x,phi_unit]
  exact schi_unit ..

theorem chi_unit_id (p : Nat.Primes) :
    chi p (𝟙 (U p (spec k))) = 1 := by rw [chi_unit (pt k),enter_id,vunitEquiv_vunit]

theorem chi_scale (ha : Primary p A) (z) (f : A ⟶ A) :
    chi p (f ≫ scale ha z) = (z : ℚ_[p]) * chi p f := by
  rw [chi_schi p (pt k),Category.assoc,← frEnd_nat, ← Category.assoc,schi_scale]; rfl

variable {x}

theorem phi_vpair (ha : Cofin p (A.stalk x).H) (hb : primary p (B.stalk x).H) (a b) :
    phi p x (A ⊙[p] B) (vpair p x A B a b) =
      vpair p x A B (phi p x A a) (phi p x B b) :=
  vgal_vpair (Pin.onPt x) (fr k) ha hb a b

theorem chi_tensorHom (ha : Cofin p (A.stalk x).H) (hb : Cofin p (B.stalk x).H)
    (f : A ⟶ A) (g : B ⟶ B) :
    chi p (tensorHom p f g) = chi p f * chi p g := by
  have e : phi p x (A ⊙[p] B) = vm p x (tensorHom p (frEnd A) (frEnd B)) := by
    refine vpair_ext ha hb.primary fun a b => ?_
    rw [phi_vpair ha hb.primary,phi_eq,phi_eq,
      vpair_tensorHom ha hb.primary ha hb.primary _ (deg_frEnd B)]
  rw [chi_eq p x,e,← vm_comp,tensorHom_comp_right f (frEnd A) g (deg_frEnd B),
    ← schi_eq,schi_tensorHom ha hb,← chi_schi,← chi_schi]

theorem chi_tensor_id (ha : Cofin p (A.stalk x).H) (hb : Cofin p (B.stalk x).H) :
    chi p (𝟙 (A ⊙[p] B)) = chi p (𝟙 A) * chi p (𝟙 B) := by
  rw [← chi_tensorHom ha hb,tensorHom_id,whiskerRight_id]

end BSD.Moon.Box

end OAI.NumberTheory.BirchSwinnertonDyer
