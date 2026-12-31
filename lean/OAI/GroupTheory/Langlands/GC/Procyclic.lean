module

public import OAI.GroupTheory.Langlands.GC.GMod.Low
public import OAI.NumberTheory.Langlands.ZHatBasic
import OAI.GroupTheory.Langlands.GC.Fields

/-!
# Vanishing for the unramified group

Integrate locally constant differences to kill H².
-/

public section

namespace OAI.GroupTheory.Langlands.GC

open NumberTheory.Langlands

open Filter Topology Multiplicative

private abbrev G := Multiplicative ZHat

private noncomputable abbrev z (n : ℕ) : G := ofAdd (n : ZHat)

private theorem zero : z 0 = 1 := by simp [z]
private theorem plus (m n) : z (m+n) = z m * z n := by simp [z]

private theorem dense : DenseRange z :=
  ZHat.denseRange_natCast

variable (A : GMod (Multiplicative ZHat)) [DiscreteTopology A]
  (tor : ∀ x : A, ∃ n : ℕ, n ≠ 0 ∧ n • x = 0)

private theorem period {f : G → A} (h : Continuous f) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ x, f (x * z n) = f x := by
  have c : Continuous (fun g ↦ g * z 1) := continuous_id.mul continuous_const
  have e := c.tendsto (z 1)⁻¹
  rw [inv_mul_cancel] at e
  obtain ⟨_,hk,k,rfl⟩ := mem_closure_iff_nhds.mp (dense _) _ (e (uniform_translate h))
  exact ⟨k+1,k.succ_ne_zero,by rw [plus]; exact hk⟩

include tor

private theorem integrate {f : G → A} (h : Continuous f) :
    ∃ y : G → A, Continuous y ∧ ∀ g, y (g * z 1) = y g + f g := by
  obtain ⟨n,hn,hp⟩ := period A h
  let s (m : ℕ) := ∑ i ∈ Finset.range m, f (z i)
  have sn (m) : s (n+m) = s n + s m := by
    unfold s
    rw [Finset.sum_range_add]
    simp only [plus,mul_comm (z n),hp]
  have sk (m k : ℕ) : s (m + n*k) = k • s n + s m := by
    induction k with
    | zero => rw [mul_zero,add_zero,zero_smul,zero_add]
    | succ k ih =>
      rw [Nat.mul_succ,← add_assoc,add_comm _ n,sn,ih,succ_nsmul]
      abel
  obtain ⟨k,hk,he⟩ := tor (s n)
  have : NeZero (n*k) := ⟨mul_ne_zero hn hk⟩
  let y (g : G) := s (ZHat.toZMod (n*k) g.toAdd).val
  have c : Continuous y :=
    (continuous_of_discreteTopology (f := fun a : ZMod (n*k) ↦ s a.val)).comp
      ((ZHat.continuous_toZMod _).comp (show Continuous (fun g : G ↦ g.toAdd) from continuous_id))
  have yz (m) : y (z m) = s m := by
    change s (ZHat.toZMod _ (m:ZHat)).val = _
    rw [map_natCast,ZMod.val_natCast]
    have e := sk (m % (n*k)) (k * (m/(n*k)))
    rw [← mul_assoc,Nat.mod_add_div,mul_comm k,mul_smul,he,smul_zero,zero_add] at e
    exact e.symm
  refine ⟨y,c,fun g ↦ dense.induction_on g
    (isClosed_eq (c.comp (continuous_id.mul continuous_const)) (c.add h)) ?_⟩
  intro m
  rw [← plus,yz,yz]
  exact Finset.sum_range_succ _ _

theorem procyclic (x : A.H 2) : x = 0 := by
  obtain ⟨x,hx,rfl⟩ := A.cx.exists_cls x
  have c := A.continuous_eval2 x
  have e := (A.d2_zero x).mp hx
  obtain ⟨y,cy,dy⟩ := integrate A tor (f := fun g ↦ - A.eval2 x g (z 1))
    ((c.comp (continuous_id.prodMk continuous_const)).neg)
  let f g := y g - y 1 + A.eval2 x 1 (z 1)
  have cf : Continuous f := (cy.sub continuous_const).add continuous_const
  have df (g) : f (g * z 1) = f g - A.eval2 x g (z 1) := by
    unfold f
    rw [dy]
    abel
  refine (A.cls2_eq_zero hx).mpr ⟨f,cf,fun g h ↦ dense.induction_on h
    (isClosed_eq ((A.continuous_act_comp continuous_const cf).sub
      ((cf.comp (continuous_const.mul continuous_id)).sub continuous_const))
      (c.comp (continuous_const.prodMk continuous_id))) ?_⟩
  intro m
  change A.ρ g (f (z m)) - (f (g*z m) - f g) = A.eval2 x g (z m)
  induction m with
  | zero =>
    have f1 : f 1 = A.eval2 x 1 (z 1) := by simp [f]
    rw [zero,f1,e,mul_one,one_mul]
    abel
  | succ m ih =>
    rw [plus,df,map_sub,e,← mul_assoc,df,← ih]
    abel

end OAI.GroupTheory.Langlands.GC
