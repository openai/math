module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Height.Torsors

/-! More cap API. -/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Port

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open scoped TensorProduct

variable {E : IntermediateField ℚ ℂ} {P : Plane E}
  {p : Port P} {d : ℕ+} {G : Type} [Group G] {F : Torsor P.A G}

variable {R : Type} [CommRing R]

variable (p d F) in
def take : F →+* p.T d F :=
  Algebra.TensorProduct.includeRight.toRingHom

lemma take_map (a) :
    p.take d F (algebraMap P.A F a) = algebraMap _ _ (p.α d a) :=
  (Algebra.TensorProduct.includeRight.commutes a).trans
    (IsScalarTower.algebraMap_apply P.A (p.O d) (p.T d F) a)

open Polynomial in
lemma induction_B {C : p.B d → Prop} (b : ∀ a, C (p.b d a)) (u : C (p.u d))
    (add : ∀ a b, C a → C b → C (a+b)) (mul : ∀ a b, C a → C b → C (a*b))
    (x) : C x := by
  refine AdjoinRoot.induction_on _ x fun z => ?_
  induction z using Polynomial.induction_on with
  | C a => exact b _
  | add _ _ i j => rw [map_add]; exact add _ _ i j
  | monomial _ _ i =>
    rw [pow_succ, ← mul_assoc, map_mul]
    exact mul _ _ i u

variable (p d F) in
lemma contain (f : p.T d F →+* R) (S : Subring R)
    (hf : ∀ a, f (p.take d F a) ∈ S)
    (u : S) (hu : ↑u = f (algebraMap _ _ (p.u d)))
    (key : IsUnit (if p.cusp then u else (1 : S))) (x) :
    f x ∈ S := by
  let g := f.comp (algebraMap (p.B d) _)
  have gp (a) : g (p.b d a) ∈ S := by
    rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply _ (p.O d) _, ← α_i, ← take_map]
    exact hf _

  have ok (a) : g a ∈ S := by
    refine induction_B (C := fun a => g a ∈ S) gp (hu ▸ u.property) ?_ ?_ a
    · simp only [map_add]; exact fun _ _ => S.add_mem
    · simp only [map_mul]; exact fun _ _ => S.mul_mem
  have hk : (S.subtype (key.unit : S)) = g (p.key d) := by
    rw [key.unit_spec,Port.key]
    split; exact hu; simp
  have ok' (a : p.O d) : f (algebraMap _ _ a) ∈ S := by
    obtain ⟨n,z,e⟩ := IsLocalization.Away.surj (p.key d) a
    let v : S := (key.unit⁻¹:Sˣ)
    have h : g (p.key d) * ↑v = 1 := by rw [←hk]; exact congrArg S.subtype key.unit.mul_inv
    have e' := congrArg (f.comp (algebraMap _ _)) e
    simp only [map_mul,map_pow,RingHom.comp_apply,← IsScalarTower.algebraMap_apply] at e'

    change _ * g _ ^ n = g z at e'
    have := S.mul_mem (ok z) (S.pow_mem v.property n)
    rwa [← e',mul_assoc,← mul_pow,h,one_pow,mul_one] at this
  induction x using TensorProduct.inductionOn with
  | add _ _ i j => rw [map_add]; exact S.add_mem i j
  | tmul a b =>
    rw [show a ⊗ₜ[P.A] b = (a ⊗ₜ 1) * (1 ⊗ₜ b) by rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul],
      map_mul]
    exact S.mul_mem (ok' a) (hf b)

namespace Cap

variable (c : p.Cap d F)

abbrev a := algebraMap (p.B d) c.J
abbrev j := algebraMap c.J (p.T d F)

def extend (f : c.J →+* R) (h : IsUnit (f (c.a (p.key d)))) : p.T d F →+* R :=
  IsLocalization.Away.lift _ h

lemma extend_j (f : c.J →+* R) (h) (x) : c.extend f h (c.j x) = f x :=
  IsLocalization.Away.lift_eq ..

lemma extend_a (f : c.J →+* R) (h) (x) :
    c.extend f h (algebraMap (p.B d) _ x) = f (c.a x) := by
  rw [IsScalarTower.algebraMap_apply _ c.J _,extend_j]

lemma ext {f g : p.T d F →+* R} (h : ∀ x, f (c.j x) = g (c.j x)) : f = g :=
  IsLocalization.ringHom_ext (Submonoid.powers (c.a (p.key d))) (RingHom.ext h)

def restrict (g : p.O d →+* R) (y : Sol g (p.T d F)) : Sol (g.comp (p.o d)) c.J :=
  ⟨y.toRingHom.comp c.j, fun x => by
    rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply _ (p.O d) _]
    exact y.commutes _⟩

lemma bijective_restrict (g : p.O d →+* R) : Function.Bijective (c.restrict g) := by
  constructor
  · intro x y e
    suffices x.toRingHom = y.toRingHom from Sol.ext fun a => RingHom.congr_fun this a
    exact c.ext fun a => DFunLike.congr_fun e a
  · intro x
    have h : IsUnit (x.toRingHom (c.a (p.key d))) := by
      rw [show x.toRingHom _ = g _ from x.commutes _]
      exact (IsLocalization.Away.algebraMap_isUnit _).map g
    have eq : (c.extend x.toRingHom h).comp (algebraMap (p.O d) _) = g := by
      apply IsLocalization.ringHom_ext (Submonoid.powers (p.key d))
      refine RingHom.ext fun a => ?_
      rw [RingHom.comp_apply,RingHom.comp_apply,← IsScalarTower.algebraMap_apply,c.extend_a]
      exact x.commutes _
    exact ⟨⟨c.extend x.toRingHom h,RingHom.congr_fun eq⟩, Sol.ext fun a => c.extend_j _ h a⟩

lemma card [FiniteDimensional ℚ E] {K : Type} [Field K] [IsAlgClosed K]
    (f : p.B d →+* K) (h : IsUnit (f (p.key d))) :
    Nat.card (Sol f c.J) = Nat.card G := by
  let g : p.O d →+* K := IsLocalization.Away.lift _ h
  rw [← show g.comp (p.o d) = f from RingHom.ext (IsLocalization.Away.lift_eq (S := p.O d) _ h),
    ← Nat.card_congr (Equiv.ofBijective _ (c.bijective_restrict g)), Nat.card_congr Sol.tensorEquiv]
  have := plainCountable P
  obtain ⟨x⟩ := F.nonempty_sol (g.comp (p.α d))
  exact (Nat.card_congr (Equiv.ofBijective (fun k => F.pushSol k x)
    ⟨fun _ _ h => (F.unique_pushSol _ x _).unique h rfl,fun y => (F.unique_pushSol _ x y).exists⟩)).symm

end Cap
end OAI.AlgebraicGeometry.ZilberPink.Transport.Port
