module

public import OAI.NumberTheory.Langlands.BlochKato.Poly.Polar
public import OAI.NumberTheory.Langlands.CompactURep
import OAI.NumberTheory.Langlands.FRep.SimpleBase

/-!
# Real form criterion
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Poly
open Function
open scoped ComplexConjugate InnerProductSpace

variable {G : Type} [Group G]

private structure Metric (X : FRep ℂ G) where
  b : X →ₗ⋆[ℂ] X →ₗ[ℂ] ℂ
  pos : ∀ x ≠ 0, ∃ t : ℝ, 0 < t ∧ b x x = ↑t
  swap : ∀ x y, b x y = conj (b y x)
  move : ∀ g x y, b (X.ρ g x) (X.ρ g y) = b x y

variable {X : FRep ℂ G}

private lemma metric [TopologicalSpace G] (h : X.UNITARY) : Nonempty (Metric X) := by
  obtain ⟨Y,⟨e⟩⟩ := h
  let i : X →ₗ[ℂ] Y.Space := e.toLinearEquiv.toLinearMap
  let b : X →ₗ⋆[ℂ] X →ₗ[ℂ] ℂ := i.dualMap.comp ((innerₛₗ ℂ).comp i)
  refine ⟨⟨b,
    fun x ne => ?_, fun x y => (inner_conj_symm (𝕜 := ℂ) (i x) (i y)).symm,
    fun g x y => ?_⟩⟩
  · have : i x ≠ 0 := (map_ne_zero_iff i e.injective).mpr ne
    exact ⟨‖i x‖ ^ 2, by positivity,
      by change ⟪i x,i x⟫_ℂ = _; rw [inner_self_eq_norm_sq_to_K]; norm_cast⟩
  · change ⟪i _,i _⟫_ℂ = _
    have eq (x) : i (X.ρ g x) = Y.act g (i x) := e.comm g x
    rw [eq,eq,Y.inner_act_act]
    rfl

private lemma positive (m : Metric X) (s : X.Simple)
    (j : X →ₗ⋆[ℂ] X) (nz : ∃ x, j x ≠ 0)
    (comm : ∀ g x, j (X.ρ g x) = X.ρ g (j x))
    (symm : ∀ x, m.b x (j (j x)) = m.b (j x) (j x)) :
    ∃ t : ℝ, 0 < t ∧ ∀ y, j (j y) = (t:ℂ) • y := by
  let f : X.Hom X := FRep.Hom.mk' _ _ (j.comp j) fun g x => by
    change j (j _) = _
    rw [comm,comm]; rfl
  obtain ⟨a,h⟩ := s.exists_smul f
  have hy (y) : j (j y) = a • y := by
    change f y = _
    rw [h]; rfl
  obtain ⟨x,hx⟩ := nz
  obtain ⟨u,hu,eu⟩ := m.pos x (by rintro rfl; exact hx (map_zero _))
  obtain ⟨v,hv,ev⟩ := m.pos (j x) hx
  have eq := symm x
  rw [hy,map_smul,eu,ev,smul_eq_mul] at eq
  refine ⟨v/u,by positivity,fun y => ?_⟩
  rw [hy,Complex.ofReal_div,← eq,mul_div_cancel_right₀ _ (by exact_mod_cast hu.ne')]

variable [TopologicalSpace G]

/-- Symmetric unitary implies real. -/
lemma Polarizable.real (pol : Polarizable X 1 1) (s : X.Simple) (u : X.UNITARY) :
    ∃ j : X →ₗ⋆[ℂ] X, Involutive j ∧ ∀ g x, j (X.ρ g x) = X.ρ g (j x) := by
  obtain ⟨m⟩ := metric u
  obtain ⟨p,h⟩ := pol
  let e := LinearEquiv.ofBijective p.b ⟨h,h.surjective⟩
  let j : X →ₗ⋆[ℂ] X := e.symm.toLinearMap.comp m.b
  have eq (x y) : p.b (j x) y = m.b x y := LinearMap.congr_fun (e.apply_symm_apply _) _
  have nz : ∃ x, j x ≠ 0 := by
    have := s.nontrivial
    obtain ⟨x,hx⟩ := exists_ne (0:X)
    obtain ⟨t,ht,b⟩ := m.pos x hx
    refine ⟨x,fun z => ht.ne ?_⟩
    rw [← eq,z,map_zero,LinearMap.zero_apply] at b
    exact_mod_cast b
  have comm (g x) : j (X.ρ g x) = X.ρ g (j x) := by
    apply h
    apply LinearMap.ext
    intro y
    have ey : y = X.ρ g (X.ρ g⁻¹ y) := by
      rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,_root_.map_one]; rfl
    rw [ey,p.move,eq,eq,m.move,MonoidHom.one_apply,one_mul]
  obtain ⟨t,ht,r⟩ := positive m s j nz comm <| fun x => by
    rw [← eq,p.swap,eq,one_mul]
  let c := (Real.sqrt t)⁻¹
  have k : (c:ℂ)*c*t = 1 := by
    suffices c*c*t = 1 by exact_mod_cast this
    rw [← sq,show c = (Real.sqrt t)⁻¹ from rfl, inv_pow,Real.sq_sqrt ht.le, inv_mul_cancel₀ ht.ne']
  refine ⟨(c:ℂ) • j,fun x => ?_, fun g x => ?_⟩
  · rw [LinearMap.smul_apply,LinearMap.smul_apply,j.map_smulₛₗ,r,Complex.conj_ofReal,
      smul_smul,smul_smul,k,one_smul]
  · rw [LinearMap.smul_apply,LinearMap.smul_apply,map_smul,comm]

lemma positive_of_no_alt (s : X.Simple) (u : X.UNITARY) (no : ¬ HasAlt X 1)
    (j : X →ₗ⋆[ℂ] X) (nz : ∃ x, j x ≠ 0)
    (comm : ∀ g x, j (X.ρ g x) = X.ρ g (j x)) :
    ∃ t : ℝ, 0 < t ∧ ∀ y, j (j y) = (t:ℂ) • y := by
  obtain ⟨m⟩ := metric u
  let b : X →ₗ[ℂ] X →ₗ[ℂ] ℂ := m.b.comp j
  have move (g x y) : b (X.ρ g x) (X.ρ g y) = b x y := by
    change m.b (j _) _ = _
    rw [comm]; exact m.move ..
  let p : Polar X 1 (-1) :=
    ⟨b - b.flip, fun x y => by
      change b x y - b y x = -1 * (b y x - b x y); ring,
      fun g x y => by
        change b _ _ - b _ _ = 1 * _
        rw [move,move,one_mul]; rfl⟩
  have zero : p.hom = 0 := by
    by_contra ne
    exact no (Polarizable.toAlt ⟨p,s.injective ne⟩)
  apply positive m s j nz comm
  intro x
  have eq : b (j x) x = b x (j x) := sub_eq_zero.mp (by
    change p.b (j x) x = 0
    have h : p.b (j x) = 0 := by
      change p.hom (j x) = _
      rw [zero]; rfl
    rw [h]; rfl)
  rw [m.swap,m.swap (j x)]
  exact congrArg _ eq

end OAI.NumberTheory.Langlands.BlochKato.Poly
