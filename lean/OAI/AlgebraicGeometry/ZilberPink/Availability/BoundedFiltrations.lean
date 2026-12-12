module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Grading
public import OAI.AlgebraicGeometry.ZilberPink.Availability.FlagSplit

/-!
# Picking filtered splittings with size control

Assume on two vector spaces we have gradings whose cocharacters at 2 are
small. Given a mono/epi intertwining those values which has some small
left/right inverse, "average" that to a small *filtered* left/right inverse.
Useful for §L8 to get reasonably conditioned adapted frames.

We axiomatize the needed smallness as stability under the cocharacter
action at 2 and rational affine combinations.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker
open Function OAI.NumberTheory.Transcendence.PeriodBounds
open MarkedSystems.FormalFlags FlagInterpolation

variable {K : Type} [Field K] [CharZero K]
variable {i j : Type} [Fintype i] [Fintype j] [DecidableEq i] [DecidableEq j]

variable {X g : GL i K} {Y h : GL j K}
variable {p : i → ℤ} {q : j → ℤ} {m n : ℕ}

def stir (X : GL i K) (Y : GL j K) (f : Matrix j i K) (a : ℚ) : Matrix j i K :=
  f + (a : K) • (Y.val * f * X⁻¹.val - f)

def BoundedSplitting (X : GL i K) (Y : GL j K) (P : Matrix j i K → Prop) : Prop :=
  ∀ ⦃f⦄, P f → ∀ a : ℚ, P (stir X Y f a)

lemma Casts.maps_some (hx : Casts X m) (hy : Casts Y n)
    {P : Matrix j i K → Prop} (hP : BoundedSplitting X Y P) (h : ∃ f, P f) :
    ∃ f, P f ∧ Maps (quiescent X) (quiescent Y) f := by
  obtain ⟨g,p,hx,_⟩ := hx
  obtain ⟨u,q,hy,_⟩ := hy
  let z (f : Matrix j i K) := u⁻¹.val * f * g.val
  suffices step : ∀ s : Finset (j × i), (∀ r ∈ s, q r.1 - p r.2 < 0) →
      ∃ f, P f ∧ ∀ r ∈ s, z f r.1 r.2 = 0 by
    obtain ⟨f,hf,hs⟩ := step (Finset.univ.filter fun r => q r.1 - p r.2 < 0) (by simp)
    refine ⟨f,hf,?_⟩
    rw [hx.read,hy.read,(shows_framed ..).maps_iff (shows_framed ..),← Matrix.coe_units_inv]
    exact fun r c hr => hs (r,c) (by simpa using hr)
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using h
  | @insert r s _ ih =>
    rw [Finset.forall_mem_insert]
    rintro ⟨hr,hs⟩
    obtain ⟨f,hf,hs⟩ := ih hs
    let e (r : j × i) : ℚ := 2 ^ (q r.1 - p r.2)
    have hl : e r < 1 := by simpa [e] using zpow_right_strictMono₀ (by decide : (1:ℚ) < 2) hr
    let a := (1 - e r)⁻¹
    refine ⟨stir X Y f a,hP hf a,fun t ht => ?_⟩
    unfold z stir
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sub,
      Matrix.add_mul, Matrix.smul_mul, Matrix.sub_mul,
      Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, hx.zoom hy]
    set x := z f t.1 t.2
    change x + ↑a * (↑(e t) * x - x) = 0
    rcases Finset.mem_insert.mp ht with rfl|ht
    · have : (a : K) * (1 - ↑(e t)) = 1 := by
        exact_mod_cast inv_mul_cancel₀ (sub_ne_zero.mpr hl.ne')
      linear_combination -x * this
    · simp [x,hs t ht]

namespace Casts

lemma split_left (hx : Casts X m) (hy : Casts Y n)
    {f : Matrix j i K} (e : f * X.val = Y.val * f)
    {P : Matrix i j K → Prop} (hP : BoundedSplitting Y X P)
    {g} (hg : P g) (hl : g * f = 1) :
    ∃ r, P r ∧ Split (quiescent X) (quiescent Y) f r := by
  have h : BoundedSplitting Y X (fun r => P r ∧ r * f = 1) := by
    rintro r ⟨hr,h⟩ a
    refine ⟨hP hr a,?_⟩
    rw [stir, Matrix.add_mul, Matrix.smul_mul, Matrix.sub_mul, h,
      Matrix.mul_assoc, ← msq_inv e, Matrix.mul_assoc, ← Matrix.mul_assoc r, h,
      Matrix.one_mul, X.mul_inv, sub_self, smul_zero, add_zero]
  obtain ⟨r, ⟨hr,he⟩,hm⟩ := hy.maps_some hx h ⟨g,hg,hl⟩
  exact ⟨r,hr, he,hx.maps hy e,hm⟩

lemma split_right (hx : Casts X m) (hy : Casts Y n)
    {f : Matrix j i K} (e : f * X.val = Y.val * f)
    {P : Matrix i j K → Prop} (hP : BoundedSplitting Y X P)
    {g} (hg : P g) (hl : f * g = 1) :
    ∃ r, P r ∧ Split (quiescent Y) (quiescent X) r f := by
  have h : BoundedSplitting Y X (fun r => P r ∧ f * r = 1) := by
    rintro r ⟨hr,h⟩ a
    refine ⟨hP hr a,?_⟩
    rw [stir, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sub, h,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, e, Matrix.mul_assoc Y.val, h,
      Matrix.mul_one, Y.mul_inv, sub_self, smul_zero, add_zero]
  obtain ⟨r, ⟨hr,he⟩,hm⟩ := hy.maps_some hx h ⟨g,hg,hl⟩
  exact ⟨r,hr, he,hm,hx.maps hy e⟩

end Casts
end OAI.AlgebraicGeometry.ZilberPink.Availability
