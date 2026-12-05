module

public import OAI.AlgebraicTopology.AugmentedComplex.Basic
public import Mathlib.Algebra.FiveLemma
public import Mathlib.Tactic.Abel

namespace OAI

@[expose] public section

/-!
Connecting homomorphisms and the long exact sequence of a short exact sequence of chain
complexes.
-/
set_option autoImplicit false
noncomputable section
namespace AlgebraicTopology.AugmentedComplex
open Function LinearMap
universe u v₁ v₂ v₃ w₁ w₂ w₃
variable {k : Type u} [CommRing k]
variable {A : AugmentedComplex.{u, v₁} k} {B : AugmentedComplex.{u, v₂} k} {C : AugmentedComplex.{u, v₃} k}
variable {n : ℕ} {f : A.Hom B} {g : B.Hom C}

structure ShortExact (f : A.Hom B) (g : B.Hom C) : Prop where
  inj : ∀ n, Injective (@f.f n)
  surj : ∀ n, Surjective (@g.f n)
  ker : ∀ n, Function.Exact (@f.f n) (@g.f n)
namespace ShortExact
variable (S : ShortExact f g)
variable {x x' : A.M n} {y y' : B.M (n+1)} {z z' : C.M (n+1)}
include S
local notation:3 x" ⇶ "y => Function.Exact x y
lemma compose_eq_zero : f.compose g = .zero := Hom.ext _ _ fun m => (S.ker m).apply_apply_eq_zero
lemma mem_ker_iff (y : B.M n) : g.f y = 0 ↔ ∃ x, f.f x = y := S.ker _ _
lemma reflects_cycles (h : B.Cycle (f.f x)) : A.Cycle x := by
  cases n with
  | zero => exact Cycle.degree_zero _
  | succ n =>
    replace h : B.d (f.f x) = 0 := h; apply (Cycle.iff_d_eq_zero x).2; apply S.inj _; rw [← f.comm, h, map_zero]

lemma lift_isCycle (e : C.Cycle z) : ∃ (x : _) (_ : A.Cycle (n := n) x)
    (y : B.M (n+1)), g.f y = z ∧ B.d y = f.f x := by
  obtain ⟨y, rfl⟩ := S.surj (n+1) z
  obtain ⟨x, hx⟩ := (S.ker n (B.d y)).mp (by rw [← g.comm, (Cycle.iff_d_eq_zero _).mp e])
  exact ⟨x, S.reflects_cycles (by rw [hx]; exact Cycle.d _), y, rfl, hx.symm⟩
-- for computing δ from a cycle and arbitrary witness; only well-defined mod boundary cosets.
def connectingClass (z : C.M (n+1)) (e : C.Cycle z) : A.H n :=
  homologyClass (S.lift_isCycle e).choose ((S.lift_isCycle e).choose_spec.choose)
lemma lifts_differ_by_boundary (a : g.f y = z) (a' : g.f y'= z') (b : B.d y = f.f x)
    (b' : B.d y'= f.f x')
    (w : C.IsBoundary (z-z')) : A.IsBoundary (x-x') := by
  obtain ⟨d, hd⟩ := w
  obtain ⟨d, rfl⟩ := S.surj _ d
  obtain ⟨s, hs⟩ := (S.ker _ (y-y'-B.d d)).mp (by rw [map_sub, map_sub,← g.comm, hd, a, a', sub_self])
  exact ⟨s, (S.inj n) (by rw [← f.comm, hs, map_sub, B.sq, sub_zero, map_sub, b, b', map_sub])⟩
lemma connectingClass_eq (a : g.f y = z) (b : B.d y = f.f x) (e : C.Cycle z) (E : A.Cycle x) :
    S.connectingClass z e = homologyClass x E := by
  obtain ⟨l, hl, W⟩ := (S.lift_isCycle e).choose_spec.choose_spec
  exact (class_eq ..).mpr (S.lifts_differ_by_boundary hl a W b (by rw [sub_self]; exact IsBoundary.zero))
def connectingOnCycles : C.Z (n+1) →ₗ[k] A.H n where
  toFun z := S.connectingClass z z.2
  map_add' := by
    rintro ⟨z, hz⟩ ⟨q, hq⟩; obtain ⟨x, e, y, ey, b⟩ := S.lift_isCycle (n := n) hz; obtain ⟨r, E, u, eu, B⟩ := S.lift_isCycle (n := n) hq
    refine (S.connectingClass_eq (x := x+r) (y := y+u) ?_ ?_ _ (e.add E)).trans ?_
    · rw [map_add, eu, ey]; rfl
    · rw [map_add, b, B, map_add]
    exact (class_add e E).trans (congrArg₂ (·+·) (S.connectingClass_eq ey b hz e).symm (S.connectingClass_eq eu B hq E).symm)
  map_smul' := by
    rintro a ⟨z, hz⟩; obtain ⟨x, e, y, ey, b⟩ := S.lift_isCycle (n := n) hz
    change S.connectingClass (_ : C.M (n+1)) _ = a • _
    refine (S.connectingClass_eq (x := a • x) (y := a • y) ?_ ?_ _ (e.smul a)).trans ?_
    · rw [map_smul, ey]; rfl
    · rw [map_smul, b, map_smul]
    exact (class_smul a e).trans (congrArg (a •·) (S.connectingClass_eq ey b hz e).symm)

def δ (n : ℕ) : C.H (n+1) →ₗ[k] A.H n :=
  (C.boundary _).liftQ S.connectingOnCycles (by
    rintro ⟨z, hz⟩ (e : C.IsBoundary z); change S.connectingClass z hz = 0
    obtain ⟨t, rfl⟩ := e; obtain ⟨l, rfl⟩ := S.surj _ t
    exact (S.connectingClass_eq (x := 0) (y := B.d l) (g.comm _).symm ((B.sq _).trans (map_zero _).symm) _ Cycle.zero).trans ((class_zero ..).mpr IsBoundary.zero))

theorem connecting_class (e : C.Cycle z) (E : A.Cycle x) (a : g.f y = z) (b : B.d y = f.f x) :
    S.δ n (homologyClass z e) = homologyClass x E :=
  S.connectingClass_eq a b e E

theorem exact_middle : f.homologyMap n ⇶ g.homologyMap n := by
  apply exact_of_comp_of_mem_range
  · rw [← Hom.homologyMap_comp, S.compose_eq_zero, Hom.homologyMap_zero]
  intro x h; obtain ⟨z, e, rfl⟩ := eq_class x
  obtain ⟨t, W⟩ := (class_zero ..).mp (show homologyClass _ (g.cycle e) = 0 from h)
  obtain ⟨t, rfl⟩ := S.surj _ t
  obtain ⟨x, hx⟩ := (S.ker _ (z-B.d t)).mp (by rw [map_sub, ← g.comm, W, sub_self])
  have hx' : A.Cycle x := S.reflects_cycles (by rw [hx]; exact e.sub (Cycle.d _))
  refine ⟨homologyClass x hx', (class_eq (f.cycle hx') e).mpr ?_⟩; rw [hx]; exact ⟨-t, by rw [map_neg]; abel⟩

theorem exact_right : g.homologyMap (n+1) ⇶ S.δ n := by
  apply exact_of_comp_of_mem_range
  · apply LinearMap.ext; intro x; obtain ⟨z, e, rfl⟩ := eq_class x
    exact (S.connecting_class (g.cycle e) Cycle.zero rfl (((Cycle.iff_d_eq_zero _).mp e).trans f.f.map_zero.symm)).trans ((class_zero ..).mpr IsBoundary.zero)
  intro x h; obtain ⟨z, e, rfl⟩ := eq_class x; obtain ⟨x, E, y, W, I⟩ := S.lift_isCycle e
  obtain ⟨x, rfl⟩ := (class_zero E).mp ((S.connecting_class e E W I).symm.trans h)
  have V : B.Cycle (y-f.f x) := (Cycle.iff_d_eq_zero _).2 (by rw [map_sub, f.comm, I, sub_self])
  have M : g.f (y-f.f x) = z := by rw [map_sub, W, (S.ker _).apply_apply_eq_zero, sub_zero]
  refine ⟨homologyClass _ V, (class_eq (g.cycle V) e).mpr ?_⟩; rw [M, sub_self]; exact IsBoundary.zero

theorem exact_left : S.δ n ⇶ f.homologyMap n := by
  apply exact_of_comp_of_mem_range
  · apply LinearMap.ext; intro x; obtain ⟨z, e, rfl⟩ := eq_class x; obtain ⟨x, E, y, W, I⟩ := S.lift_isCycle e
    change f.homologyMap n (S.δ n (homologyClass z e)) = 0
    rw [S.connecting_class e E W I]; exact (class_zero ..).mpr (show B.IsBoundary (f.f x) from ⟨y, I⟩)
  intro x h; obtain ⟨x, e, rfl⟩ := eq_class x
  obtain ⟨t, H⟩ := (class_zero ..).mp (show homologyClass _ (f.cycle e) = 0 from h)
  have W : C.Cycle (g.f t) := (Cycle.iff_d_eq_zero _).mpr (by rw [g.comm, H, (S.ker _).apply_apply_eq_zero])
  exact ⟨homologyClass _ W, S.connecting_class W e rfl H⟩

theorem surjective_degree_zero : Surjective (g.homologyMap 0) := g.surjective_iff.mpr fun z _ => by
  obtain ⟨y, rfl⟩ := S.surj 0 z; exact ⟨y, Cycle.degree_zero _, by rw [sub_self]; exact IsBoundary.zero⟩

theorem bij_of_vanishes (e : ∀ n, Vanishes B n) : Bijective (S.δ n) := by
  refine ⟨(injective_iff_eq_zero_of_exact S.exact_right).mpr (LinearMap.ext ?_),
    (surjective_iff_eq_zero_of_exact S.exact_left).mpr (LinearMap.ext ?_)⟩
  · intro x; rw [vanishes_iff_zero.mp (e _) x, map_zero]; rfl
  intro x; exact vanishes_iff_zero.mp (e _) _

variable {D : AugmentedComplex.{u, w₁} k} {E : AugmentedComplex.{u, w₂} k} {F : AugmentedComplex.{u, w₃} k}
 {f' : D.Hom E} {g' : E.Hom F} (L : ShortExact f' g')
 {p : A.Hom D} {q : B.Hom E} {r : C.Hom F}
 (a : p.compose f' = f.compose q) (b : q.compose g'= g.compose r)
include L a b

theorem connecting_natural : (L.δ n) ∘ₗ (r.homologyMap (n+1))=(p.homologyMap n) ∘ₗ (S.δ n) := by
  apply LinearMap.ext; intro x; obtain ⟨x, hx, rfl⟩ := eq_class x; obtain ⟨z, E, y, W, I⟩ := S.lift_isCycle hx
  change L.δ n (r.homologyMap (n+1) (homologyClass x _)) = p.homologyMap n (S.δ n (homologyClass x _))
  rw [S.connecting_class hx E W I]
  apply L.connecting_class (r.cycle hx) (p.cycle E) (y := q.f y)
  · exact (show g'.f (q.f y) = r.f (g.f y) from congrArg (fun (R : B.Hom F) => R.f y) b).trans (congrArg _ W)
  rw [q.comm, I]; exact congrArg (fun (R : A.Hom _) => R.f z) a.symm

theorem quasiIso_of_ladder (P : p.QuasiIso) (Q : q.QuasiIso) : r.QuasiIso := by
  have J (n) : (f'.homologyMap n) ∘ₗ (p.homologyMap n) = (q.homologyMap n) ∘ₗ (f.homologyMap n) := by rw [← Hom.homologyMap_comp,← Hom.homologyMap_comp, a]
  have K (n) : (g'.homologyMap n) ∘ₗ (q.homologyMap n) = (r.homologyMap n) ∘ₗ (g.homologyMap n) := by rw [← Hom.homologyMap_comp,← Hom.homologyMap_comp,b]
  rintro (_|n); exacts [bijective_of_surjective_of_bijective_of_right_exact _ _ _ _ _ _ _
    (J _) (K _) S.exact_middle L.exact_middle (P _).2 (Q _) S.surjective_degree_zero L.surjective_degree_zero,
    bijective_of_surjective_of_bijective_of_bijective_of_injective _ _ _ _ _ _ _ _ _ _ _ _ _
      (J (n+1)) (K _) (S.connecting_natural L a b) (J _) S.exact_middle S.exact_right S.exact_left L.exact_middle L.exact_right L.exact_left
      (P _).2 (Q _) (P _) (Q _).1]
end ShortExact
end AlgebraicTopology.AugmentedComplex

end

end

end OAI
