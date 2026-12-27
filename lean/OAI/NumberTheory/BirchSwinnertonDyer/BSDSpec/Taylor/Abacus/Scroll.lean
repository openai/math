module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.TaylorEffective
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.Total
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.Computable
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Ell.Equation.Abacus
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Fresh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Minimal

/-!
# Getting the conductor and counts
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Abacus
open FP
open scoped Classical

/-- A page assignment with conductor and minimal counts recursive.
A sanitized equation lets us talk about a genuine page for all inputs. -/
public structure Scroll where
  safe : Coeffs → Coeffs
  page : Coeffs → Page
  counts : Coeffs × ℕ → ℕ
  rs : R safe
  rn : R (fun w => (page w).N)
  rc : R counts
  keep {w} : (equation w).IsElliptic → safe w = w
  records (w) : Records (equation (safe w)) (page w)
  model (w) : ∃ W : WeierstrassCurve ℤ,
    Records (W.baseChange ℚ) (page w) ∧ Elliptic.Minimal (W.baseChange ℚ) ∧
    ∀ p : Nat.Primes, counts (w,p) = Page.count W p

open Recovery.Ell.Equation
open WeierstrassCurve

def safe (w : Coeffs) :=
  if (equation w).Δ = 0 then (0,0,0,0,1) else w

lemma safe_r : R safe := by
  unfold safe Δ b₂ b₈ b₄ b₆ equation
  dsimp only
  with_reducible_and_instances fun_prop

lemma safe_keep {w} (h : (equation w).IsElliptic) : safe w = w :=
  _root_.ite_eq_right (isUnit_Δ _).ne_zero

lemma safe_ell (w) : (equation (safe w)).IsElliptic := by
  rw [isElliptic_iff,isUnit_iff_ne_zero,safe]
  split
  · norm_num [Δ,b₂,b₄,b₆,b₈,equation]
  · assumption

abbrev Subst := ℚ × ℚ × ℚ × ℚ
def scale (x : ℚ) := if x = 0 then 1 else x
def subst (c : Subst) : VariableChange ℚ :=
  ⟨Units.mk0 (scale c.1) (by unfold scale; split <;> simp_all), c.2.1,c.2.2.1,c.2.2.2⟩

lemma surjective : Function.Surjective subst := by
  rintro ⟨u,r,s,t⟩
  refine ⟨(u,r,s,t),?_⟩
  simp [subst,scale]

def Moves (w : Coeffs) (c : Subst) (z : Coefficients) :=
  curve z = subst c • equation w

@[local fun_prop] lemma moves_r {α : Type} [Code α]
    {w : α → Coeffs} {c : α → Subst} {z : α → Coefficients}
    (hw : R w) (hc : R c) (hz : R z) :
    R (fun i => Moves (w i) (c i) (z i)) := by
  simp only [Moves,curve,baseChange,map,model,variableChange_def,equation,subst,
    Units.val_inv_eq_inv_val,Units.val_mk0,scale,WeierstrassCurve.mk.injEq,
    eq_intCast (algebraMap ℤ ℚ)]
  with_reducible_and_instances fun_prop

open BSD.Comparator.Elliptic

lemma reach (w) : ∃ z, Valid z ∧ ∃ c, Moves (safe w) c z := by
  have := safe_ell w
  obtain ⟨t,h⟩ := exists_minimal (equation (safe w))
  obtain ⟨c,rfl⟩ := surjective t
  obtain ⟨W,e⟩ := integral_model _ h
  refine ⟨(W.a₁,W.a₂,W.a₃,W.a₄,W.a₆),?_,c,e⟩
  change (W.baseChange ℚ).IsElliptic ∧ Elliptic.Minimal (W.baseChange ℚ)
  rw [e]
  exact ⟨inferInstance,h⟩

lemma carry {w c z P} (m : Moves (safe w) c z) (h : Records (curve z) P) :
    Records (equation (safe w)) P := by
  have := safe_ell w
  refine ⟨this,h.positive,h.entire,h.central,h.reflection,?_⟩
  intro s hs
  rw [h.matchesL _ hs,show curve z = _ from m]
  exact (invariant _ _ _ hs).symm

public lemma scroll : Nonempty Scroll := by
  obtain ⟨N,rn,v,info⟩ := abacus
  obtain ⟨count,rc,hc⟩ := abacus_count
  have := safe_r
  obtain ⟨z,rz,hz⟩ := RE.skolemCR
    (p:=fun w z => 0 < N z ∧ ∃ c, Moves (safe w) c z)
    (by with_reducible_and_instances fun_prop (maxTransitionDepth := 2))
    (fun w => by simp only [v]; exact reach w)
  have valid w := (v _).mp (hz w).1
  choose P hP n using fun w => info _ (valid w)
  exact ⟨{
    safe := safe
    page := P
    counts := fun i => count (z i.1,i.2)
    rs := safe_r
    rn := by simp only [n]; fun_prop
    rc := by fun_prop
    keep := safe_keep
    records := fun w => carry (hz w).2.choose_spec (hP w)
    model := fun w => ⟨model (z w),hP w,(valid w).2,hc (z w)⟩
  }⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Abacus
