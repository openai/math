module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds.FunctionAlgebras
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Cost

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection

/-!
# Program depth bounds in coordinate rings with unit inversion
-/

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GrowthBounds

/-- At stage `k`, the arithmetic depth and the cost of constants are at most `k`. -/
def stage (H : Hall) (S : Set H.A) : ℕ → Set H.A
  | 0 => S
  | k+1 =>
    let s := stage H S k
    {x | x ∈ s ∨
      (∃ a : H.E, ReturnEstimates.Cost k k a ∧ x = algebraMap H.E H.A a) ∨
      (∃ a ∈ s, ∃ b ∈ s, x = a+b) ∨
      (∃ a ∈ s, ∃ b ∈ s, x = a*b) ∨
      (∃ a ∈ s, a*x = 1)}

variable {H : Hall} {S : Set H.A}

lemma mono_stage : Monotone (stage H S) :=
  monotone_nat_of_le_succ fun k x hx => by
    rw [stage]
    exact Or.inl hx

def Reached (H : Hall) (S : Set H.A) (x : H.A) := ∃ k, x ∈ stage H S k

namespace Reached

variable {x y : H.A}

lemma input (hx : x ∈ S) : Reached H S x := ⟨0,by rwa [stage]⟩

lemma const (a : H.E) : Reached H S (algebraMap H.E H.A a) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max ((minpoly ℚ (a:ℂ)).natDegree : ℝ) (Arith.height (a:ℂ)))
  refine ⟨k+1,?_⟩
  rw [stage]
  right; left
  have alg : (a:ℂ) ∈ qbar := mem_algebraicClosure_iff.mpr
    ((Algebra.IsAlgebraic.isAlgebraic a).algHom H.E.val)
  exact ⟨a,⟨alg, (max_le_iff.mp hk.le).1,(max_le_iff.mp hk.le).2⟩,rfl⟩

lemma add (h : Reached H S x) (g : Reached H S y) : Reached H S (x+y) := by
  obtain ⟨k,h⟩ := h
  obtain ⟨l,g⟩ := g
  refine ⟨max k l+1,?_⟩
  rw [stage]
  right; right; left
  exact ⟨_,mono_stage (le_max_left ..) h, _,mono_stage (le_max_right ..) g,rfl⟩

lemma mul (h : Reached H S x) (g : Reached H S y) : Reached H S (x*y) := by
  obtain ⟨k,h⟩ := h
  obtain ⟨l,g⟩ := g
  refine ⟨max k l+1,?_⟩
  rw [stage]
  right; right; right; left
  exact ⟨_,mono_stage (le_max_left ..) h, _,mono_stage (le_max_right ..) g,rfl⟩

lemma inv (h : Reached H S x) (e : x * y = 1) : Reached H S y := by
  obtain ⟨k,h⟩ := h
  refine ⟨k+1,?_⟩
  rw [stage]
  right; right; right; right
  exact ⟨_,h,e⟩

end Reached

def Reachable (H : Hall) (S : Set H.A) := ∀ x, Reached H S x

private lemma market (R : Type) [CommRing R] [Algebra ℚ R] [HeightBound R] [BoundedArithmetic R]
    (inv : ∀ t : GrowthTerm, BoundExists fun u => ∀ {r} {x y : R},
      WithinBound r x t → x*y = 1 → WithinBound r y u) : BoundedScalars R where
  rat := by
    apply Cheap.intro; start_ticket; intro r x hx
    have e : (x.den : R) * algebraMap ℚ R ((x.den : ℚ)⁻¹) = 1 := by
      rw [← map_natCast (algebraMap ℚ R), ← map_mul, mul_inv_cancel₀ (by simp), map_one]
    have ex : x = x.num * ((x.den : ℚ)⁻¹) := by rw [← div_eq_mul_inv,Rat.num_div_den]
    rw [ex,map_mul,map_intCast]
    exact hx.numerator.castInt.mul ((inv _).pay hx.denominator.castNat e)

private lemma step (t : GrowthTerm) :
    BoundExists fun u => ∀ r : ThermalInput, stage H S (t.eval r.m + 1) ⊆ stage H S (u.eval r.m) := by
  start_ticket
  intro r
  exact mono_stage (WithinBound.le (WithinBound.add (r:=r) (s:=t) (le_refl (t.eval r.m)) WithinBound.num))

theorem Reachable.convert (h : Reachable H S) (t : GrowthTerm) :
    BoundExists fun u => ∀ {r} {x : H.A}, WithinBound r x t → x ∈ stage H S (u.eval r.m) := by
  let p : HeightBound H.A :=
    { withinBound := fun _ n a => a ∈ stage H S n
      extend := fun h _ e => mono_stage e h
      exists_height := h }
  have sh : @BoundedArithmetic H.A _ p := by
    constructor
    · apply Cheap.intro; start_ticket; intro r x hx
      apply (step (H:=H) (S:=S) .base).pay r
      rw [stage]
      right; right; left; exact ⟨_,hx.1,_,hx.2,rfl⟩
    · apply Cheap.intro; start_ticket; intro r x hx
      apply (step (H:=H) (S:=S) .base).pay r
      rw [stage]
      right; right; right; left; exact ⟨_,hx.1,_,hx.2,rfl⟩
  have mk : @BoundedScalars H.A _ _ p := by
    refine @market _ _ _ p sh ?_
    intro t
    start_ticket; intro r x y hx e
    apply (step (H:=H) (S:=S) t).pay r
    rw [stage]; right; right; right; right; exact ⟨_,hx,e⟩
  have f := @farm_sale H.A H.A _ _ _ _ p mk sh (instHeightBoundA H) (instBoundedGeneratorsA H) (.id _)
  obtain ⟨u,g⟩ := f
  refine ⟨u.chain t,?_⟩
  intro r x hx
  rw [GrowthTerm.eval]
  exact g hx
