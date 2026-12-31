module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.RAct.Frame
public import OAI.NumberTheory.Langlands.Arena.Crystal
public import OAI.NumberTheory.Langlands.HeckeLFunctions.RAct.Panels
public import OAI.NumberTheory.Langlands.CGrade.Fixed
public import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Invariant polarizations with unitary coefficients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Arena

open PTensor HeckeLFunctions RAct
open scoped InnerProductSpace ComplexConjugate ComplexOrder

variable (A : Arena) (Γ : Type) [Group Γ]

structure Camp (j : JHom A) (tr : A →L[ℂ] ℂ) where
  pull : Γ → A.Hom A
  start (x) : pull 1 x = x
  step (g k x) : pull (g*k) x = pull k (pull g x)
  flip (g x) : j (pull g x) = pull g (j x)
  sq (x) : j (j x) = A.gr.scale (-1) x
  vol (g x) : tr (pull g x) = tr x
  tight (x) : Tight (fun g => pull g x)

namespace Camp

variable {A Γ} {j : JHom A} {tr : A →L[ℂ] ℂ} (c : Camp A Γ j tr)
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  (r : RAct Γ E)

def core : RAct Γ A :=
  ⟨fun g => (c.pull g).L, c.start, c.step⟩

abbrev part (d : ℤ) : Submodule ℂ (E ⊗π[ℂ] A) :=
  (A.gr.twist E).fixedPiece (r.tensor c.core) d

lemma pres (g) : (A.gr.twist E).Pres (A.gr.twist E) (r.tensor c.core g) :=
  (c.pull g).pres.twist _

variable (tr) in
/-- Pairing with dual coefficients. -/
def pair :
    E ⊗π[ℂ] A →L[ℂ] (E →L[ℂ] ℂ) ⊗π[ℂ] A →L[ℂ] ℂ :=
  (ContinuousLinearMap.compL ℂ _ _ _ (tr.comp (leftSlice (.id ℂ ℂ)))).comp
    (A.prodTwist (ContinuousLinearMap.apply ℂ ℂ))

variable (tr) in
lemma pair_tmul (u : E) (x l y) :
    pair tr (u ⊗πₜ[ℂ] x) (l ⊗πₜ[ℂ] y) = l u * tr (x*y) := by
  simp [pair]

lemma pair_run (g x y) :
    pair tr (r.tensor c.core g x) (r.dual.tensor c.core g y) = pair tr x y := by
  induction x with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | add _ _ hx hy => simp [hx,hy]
  | tmul =>
    induction y with
    | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | add _ _ hx hy => simp [hx,hy]
    | tmul =>
      simp [tensor_run,pair_tmul,dual_run,core,r.back,← map_mul,c.vol]

variable (tr) in
lemma pair_left (x : E ⊗π[ℂ] A) (l y) :
    pair tr x (l ⊗πₜ[ℂ] y) = tr (leftSlice l x * y) := by
  induction x with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | tmul => simp [pair_tmul]
  | add _ _ hx hy => simp [add_mul,hx,hy]

variable (tr) in
lemma pair_right (u : E) (x y) :
    pair tr (u ⊗πₜ[ℂ] x) y = tr (x * leftSlice (ContinuousLinearMap.apply ℂ ℂ u) y) := by
  induction y with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | tmul => simp [pair_tmul]
  | add _ _ hx hy => simp [mul_add,hx,hy]

variable {d : ℤ} {r}

section

variable (j) (t : r.Frame)

def turnOut : E ⊗π[ℂ] A →SL[starRingEnd ℂ] (E →L[ℂ] ℂ) ⊗π[ℂ] A :=
  map t.riesz.toContinuousLinearMap j.L

def turnIn : (E →L[ℂ] ℂ) ⊗π[ℂ] A →SL[starRingEnd ℂ] E ⊗π[ℂ] A :=
  map t.riesz.symm.toContinuousLinearMap j.L

variable {j}

lemma turnOut_part {x} (hx : x ∈ c.part r d) :
    turnOut j t x ∈ c.part r.dual d := by
  refine ⟨j.pres.twist _ hx.1,fun g => ?_⟩
  conv_rhs => rw [← hx.2 g]
  clear hx
  induction x with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | add _ _ hx hy => simp [hx,hy]
  | tmul => simp [tensor_run,turnOut, core,c.flip,t.riesz_run]

lemma turnIn_part {x} (hx : x ∈ c.part r.dual d) :
    turnIn j t x ∈ c.part r d := by
  refine ⟨j.pres.twist _ hx.1,fun g => ?_⟩
  conv_rhs => rw [← hx.2 g]
  clear hx
  induction x with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | add _ _ hx hy => simp [hx,hy]
  | tmul => simp [tensor_run,turnIn, core,c.flip,t.riesz_symm_run]

include c

lemma turnIn_out (x) :
    turnIn j t (turnOut j t x) = (A.gr.twist E).scale (-1) x := by
  induction x with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | add _ _ hx hy => simp [hx,hy]
  | tmul => simp [turnOut,turnIn,CGrade.scale_twist,c.sq]

lemma turnOut_in (x) :
    turnOut j t (turnIn j t x) = (A.gr.twist (E →L[ℂ] ℂ)).scale (-1) x := by
  induction x with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | add _ _ hx hy => simp [hx,hy]
  | tmul => simp [turnOut,turnIn,CGrade.scale_twist,c.sq]

end

variable (r)

/-- Cup on the left. -/
def cup (a : A) : E ⊗π[ℂ] A →L[ℂ] E ⊗π[ℂ] A := map (.id _ _) (A.mul a)

lemma slice_cup (a : A) (l) (x : E ⊗π[ℂ] A) :
    leftSlice l (cup a x) = a * leftSlice l x := leftSlice_map ..

lemma cup_run (a : A) (g x) :
    r.tensor c.core g (cup a x) =
    cup (c.pull g a) (r.tensor c.core g x) := by
  induction x with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | add _ _ hx hy => simp [hx,hy]
  | tmul => simp [tensor_run,cup,core]

variable {a : A} {n : ℤ} {k : ℕ}

/-- Lefschetz on invariants. -/
theorem lef (h : A.Positive j tr n a)
    (ha : ∀ g, c.pull g a = a) (hk : d+k=n) :
    ∃ f : c.part r d ≃L[ℂ] c.part r (2*n-d),
      ∀ x, (f x).val = cup (a^k) x.val := by
  obtain ⟨e,he⟩ := h.lef hk
  let V := (A.gr.twist E).piece d
  let F := (A.gr.twistPiece E d).symm.trans
    ((PTensor.congr (.refl _ _) e).trans (A.gr.twistPiece E _))
  have eq (x : V) : (F x).val = cup (a^k) x.val := by
    obtain ⟨x,rfl⟩ := (A.gr.twistPiece E d).surjective x
    simp only [F,ContinuousLinearEquiv.trans_apply,ContinuousLinearEquiv.symm_apply_apply,
      CGrade.twistPiece_val]
    induction x with
    | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | add _ _ hx hy => simp [hx,hy]
    | tmul => simp [cup,he]
  have inv (x : V) (g) : r.tensor c.core g (F x) = F x ↔ r.tensor c.core g x = x := by
    rw [eq,cup_run,map_pow,ha]
    let z : V := ⟨_, c.pres r g x.prop⟩
    change cup (a^k) z.val = cup (a^k) x.val ↔ z.val = x.val
    rw [← eq,← eq,Subtype.val_inj,F.injective.eq_iff,Subtype.val_inj]
  let up : c.part r d →L[ℂ] V := (c.part r d).subtypeL.codRestrict _ (fun x => x.prop.1)
  let q : c.part r d →L[ℂ] c.part r (2*n-d) :=
    ((Submodule.subtypeL _).comp (F.toContinuousLinearMap.comp up)).codRestrict _
      (fun x => ⟨(F (up x)).prop,fun g => (inv (up x) g).mpr (x.prop.2 g)⟩)
  refine ⟨ContinuousLinearEquiv.ofBijective q (LinearMap.ker_eq_bot.mpr ?_)
    (LinearMap.range_eq_top.mpr ?_), fun x => eq (up x)⟩
  · intro x y he
    have h : up x = up y :=
      F.injective (Subtype.ext (by have hval := congrArg Subtype.val he; exact hval))
    exact Subtype.ext (by have hval := congrArg Subtype.val h; exact hval)
  · intro y
    obtain ⟨x,hx⟩ := F.surjective ⟨y, y.prop.1⟩
    refine ⟨⟨x,x.prop,fun g => (inv x g).mp ?_⟩, Subtype.ext (by have hval := congrArg Subtype.val hx; exact hval)⟩
    rw [hx]
    exact y.prop.2 g

variable {r} [FiniteDimensional ℂ E] (t : r.Frame)

/-- Strict positivity with coefficients, in particular on invariants. -/
theorem pos (h : A.Positive j tr n a) (hk : d+k=n)
    {x} (hx : (A.gr.twist E).Homog d x) (hne : x ≠ 0) (hp : cup (a^(k+1)) x = 0) :
    0 < turn d * pair tr (cup (a^k) x) (turnOut j t x) := by
  let y i := leftSlice (coeff t.basis i) x
  have e (i) : t.riesz (t.basis i) = coeff t.basis i :=
    ContinuousLinearMap.ext (t.riesz_basis i)
  have k₁ : turnOut j t x = ∑ i, coeff t.basis i ⊗πₜ[ℂ] j (y i) := by
    conv_lhs => rw [← sum_leftSlice t.basis x,map_sum]
    simp [turnOut,y,e]
  rw [k₁,map_sum,Finset.mul_sum]
  simp only [pair_left,slice_cup]
  change 0 < ∑ i, turn d * tr (a^k * y i * j (y i))
  have good (i) (hi : y i ≠ 0) : 0 < turn d * tr (a^k * y i * j (y i)) := by
    refine h.pos hk (CGrade.pres_leftSlice _ hx) hi ?_
    rw [← slice_cup,hp,map_zero]
  obtain ⟨i,hi⟩ : ∃ i, y i ≠ 0 := by
    by_contra! he
    apply hne
    rw [← sum_leftSlice t.basis x]
    change ∑ i, t.basis i ⊗πₜ[ℂ] y i = 0
    simp [he]
  refine Finset.sum_pos' (fun m _ => ?_) ⟨i, Finset.mem_univ _,good i hi⟩
  by_cases hm : y m = 0
  · simp [hm]
  · exact (good m hm).le

end Camp
end OAI.NumberTheory.Langlands.Arena
