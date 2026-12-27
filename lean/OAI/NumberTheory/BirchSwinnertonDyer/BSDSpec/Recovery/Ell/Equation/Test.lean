module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Ell.Equation
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Ell.Equation.Fricke
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Target.Bridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Target.Level
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Level
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.CouplerChart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Minimal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Fresh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Change.Change
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CubicShort

/-!
# Searching equations against a packet

Forwards/backwards between validity and Targets; testing the
comparison primes; soundness and termination.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Ell.Equation

open BSD FP Common

open Polynomial in
private lemma tone (U : Target) (E : EC ℚ) (e : U.av.av = E.toAV)
    (p : Nat.Primes) :
    U.t p 1 = E.ap p := by
  have m := newton (U.constant p) 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at m
  simp [U.constant] at m
  rw [← U.t_cast, ← coeff_toC, U.toC_eq, e, ← E.map_eulerPoly] at m
  simp [EC.eulerPoly, coeff_one] at m
  apply sub_eq_zero.mp
  rw [sub_eq_add_neg]; exact_mod_cast m

variable {w : Coefficients} {T U : Target}

private lemma associate (h : Valid w) :
    ∃ U, Models w U ∧ Curve U (level w) ∧
      ∀ p : Nat.Primes, U.t p 1 = ap w p := by
  obtain ⟨U,u⟩ := exists_target _ h.ec.spec_isAV
  have a : U.av.av = h.ec.toAV := by
    generalize_proofs av
    revert av; rw [u]; intro; rfl
  let := h.1
  refine ⟨U, ⟨h, u.symm ▸ Cubic.chart_exists (curve w)⟩, ⟨?_,?_⟩,
    fun p => (tone U _ a p).trans (ap_p _ h p).symm⟩
  · rw [U.g_av,a,h.ec.dim_eq_one]
  rw [u,level,dite_eq_left h]
  exact ⟨_, BSD.Sonar.completion_page h.ec⟩

private lemma valid_target (h : Valid w) : ∃ U, Models w U := by
  obtain ⟨U,hm,-⟩ := associate h; exact ⟨U,hm⟩

private lemma agreement (ht : Models w T) :
    Curve T (level w) ∧ ∀ p : Nat.Primes, T.t p 1 = ap w p := by
  obtain ⟨U,hu,cu,tu⟩ := associate ht.1
  have i : T.A.Isogenous U.A := by
    let := ht.1.1
    obtain ⟨a⟩ := (Cubic.chart_iff T.av.av _).mp ht.2
    obtain ⟨b⟩ := (Cubic.chart_iff U.av.av _).mp hu.2
    exact (T.isogenous_iff U).mpr (GS.Isogenous.of_iso (a.symm.trans b))
  rw [Curve, T.g_congr U i, T.level_congr U i, T.t_congr U i]
  exact ⟨cu,tu⟩

private lemma candidate (hg : T.g = 1) : ∃ w, Models w T := by
  let E : EC ℚ := ⟨T.av.av,T.g_av.symm.trans hg⟩
  obtain ⟨W,_,_,⟨e⟩⟩ := E.exists_short
  obtain ⟨c,h⟩ := Comparator.Elliptic.exists_minimal W
  obtain ⟨V,v⟩ := Comparator.Elliptic.integral_model _ h
  let w : Coefficients := (V.a₁,V.a₂,V.a₃,V.a₄,V.a₆)
  change curve w = c • W at v
  refine ⟨w, ?_⟩
  rw [Models,Valid,v]
  exact ⟨⟨inferInstance,h⟩,(Cubic.chart_iff E.toAV _).mpr
    ⟨(Cubic.Change.iso c rfl).trans e.symm⟩⟩

/-- Also for an abstract elliptic target: the quoted conductor bound. -/
private lemma quoted {N m : ℕ} (ct : Curve T N) (b : T.Bound m) :
    N ≤ 2^8 * 3^5 * m^2 := by
  let E : EC ℚ := ⟨T.av.av,T.g_av.symm.trans ct.1⟩
  have : N = E.conductor :=
    Nat.cast_injective (T.level_unique ct.2 ⟨_, BSD.Sonar.completion_page E⟩)
  rw [this]
  apply E.conductor_bounds _ b.1
  intro p hp
  have a := b.2 p p.prop hp
  rw [ct.1, mul_one, T.degree_av] at a
  exact a

private def compare (q : Packet) (w : Coefficients) :=
  AllLt q.2.length fun p => Imp (p.Prime ∧ ¬ p ∣ level w) (q.2[p]?.getD 0 = ap w p)

private def test : Packet × Coefficients → ℕ × Prop :=
  fun x => (level x.2, Valid x.2 ∧ (level x.2 : ℤ) ≤ x.1.1 ∧ compare x.1 x.2)

attribute [local fun_prop] ap_R valid_R level_R

private lemma search : R test := by
  unfold test compare
  fun_prop

private lemma condition (q : Packet) (h : Models w T) :
    compare q w ↔ ∀ p : ℕ, p.Prime → ¬ p ∣ level w →
        ∀ l : p < q.2.length, q.2[p] = T.t p 1 := by
  have eq (p : ℕ) (hp : p.Prime) : T.t p 1 = ap w p := (agreement h).2 ⟨p,hp⟩
  constructor
  · intro c p hp nd l
    simpa [l,eq p hp] using c p l ⟨hp,nd⟩
  · rintro a p l ⟨hp,nd⟩
    simp [l,a p hp nd,eq p hp]

private lemma result : Test test where
  search := by
    obtain ⟨v,hv,f⟩ := search
    exact ⟨v,hv,fun x y => f (x,y)⟩
  valid _ w := level_valid w
  level _ _ h := by
    obtain ⟨U,m⟩ := valid_target h
    exact ⟨U,m,(agreement m).1⟩
  criterion q _ := by
    constructor
    · rintro ⟨h,l,c⟩
      exact ⟨h,l,fun _ m => (condition q m).mp c⟩
    · rintro ⟨h,l,e⟩
      obtain ⟨U,m⟩ := valid_target h
      exact ⟨h,l,(condition q m).mpr (e U m)⟩
  answer q T N ct j := by
    constructor
    · obtain ⟨w,m⟩ := candidate ct.1
      have : N = level w := Nat.cast_injective (T.level_unique ct.2 (agreement m).1.2)
      subst N
      exact ⟨w,m.1,j.level,(condition q m).mpr fun p hp _ => j.traces p hp⟩
    · rintro w ⟨h,l,c⟩
      obtain ⟨U,m⟩ := valid_target h
      have cu := (agreement m).1
      obtain ⟨i,rfl⟩ := j.verify U _ cu l ((condition q m).mp c)
      exact ⟨rfl,U,m,cu,i⟩

public lemma conclusion : Equations where
  test := ⟨_,result⟩
  bound _ _ _ := quoted

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Ell.Equation
