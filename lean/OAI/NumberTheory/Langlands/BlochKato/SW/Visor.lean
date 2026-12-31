module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Circuit
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Abel

/-!
# Two-line gates

We require a gate whose first output is a prescribed possibly
noninvertible operation on the first input plus another operation on
the second. No projection assumption physically, just circuit
operations.

* Visor: after applying d to each input, dividing second by h,
  subtract t times second from first, output p times new first plus
  second as output one, then subtract t times this from new first
  to get output two.
* Relay: simply take u = m x − y, v = x − l u.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open Cal Matrix

structure Valve (V : Type) [AddCommGroup V] where
  run : V × V → V × V
  add (x y) : run (x+y) = run x + run y
  inj : Function.Injective run

def Valve.id (V : Type) [AddCommGroup V] : Valve V :=
  ⟨_root_.id, fun _ _ => rfl, Function.injective_id⟩

structure Visor (ι R : Type) [CommRing R] where
  p : Matrix ι ι R
  t : Matrix ι ι R
  d : Rˣ
  h : Rˣ

namespace Visor

variable {ι R : Type} [Fintype ι] [CommRing R] (A : Visor ι R)

def v (x : ι → R) := (A.h⁻¹).val • (A.d.val • x)

def u₀ (x y : ι → R) := A.d.val • x - A.t *ᵥ A.v y

def u (x y : ι → R) := A.p *ᵥ A.u₀ x y + A.v y

omit [Fintype ι] in
private lemma scale (a : Rˣ) : Function.Injective (fun x : ι → R => (a : R) • x) :=
  Function.LeftInverse.injective (g:=fun x => (a⁻¹).val • x)
    (fun x => by dsimp only; rw [smul_smul,Units.inv_mul,one_smul])

def valve : Valve (ι → R) where
  run x := (A.u x.1 x.2, A.u₀ x.1 x.2 - A.t *ᵥ A.u x.1 x.2)
  add x y := by
    apply Prod.ext <;>
      simp only [u,u₀,v,Prod.fst_add,Prod.snd_add,smul_add,mulVec_sub,mulVec_add] <;> abel
  inj := by
    rintro ⟨x,y⟩ ⟨z,w⟩ eq
    simp only [Prod.mk.injEq] at eq
    obtain ⟨e,f⟩ := eq
    rw [e, sub_left_inj] at f
    rw [u,u,f,add_right_inj] at e
    rw [u₀,u₀,e,sub_left_inj] at f
    exact Prod.ext (scale _ f) (scale _ (scale _ e))

variable [DecidableEq ι]

def j := 1 - A.p * A.t

def x := A.d.val • A.p

def y := A.d.val • (A.h⁻¹).val • A.j

def a := (A.d⁻¹).val • (A.t + A.t * A.j)

def b := (A.d⁻¹).val • A.h.val • A.j

lemma row (x y) :
    (A.valve.run (x,y)).1 = A.x *ᵥ x + A.y *ᵥ y := by
  change A.u x y = _
  simp only [u,u₀,v,Visor.x,Visor.y,j,mulVec_sub,mulVec_smul,
    smul_mulVec, sub_mulVec, one_mulVec,mulVec_mulVec]
  rw [smul_comm A.d.val, smul_sub, smul_sub]
  abel

lemma col (x) :
    A.valve.run (A.a *ᵥ x, A.b *ᵥ x) = (x,0) := by
  have hv : A.v (A.b *ᵥ x) = A.j *ᵥ x := by
    rw [b,v,smul_mulVec,smul_mulVec,smul_smul A.d.val,Units.mul_inv,one_smul,
      smul_smul,Units.inv_mul,one_smul]
  have ht : A.u₀ (A.a *ᵥ x) (A.b *ᵥ x) = A.t *ᵥ x := by
    rw [u₀,hv,a,smul_mulVec,smul_smul,Units.mul_inv,one_smul,add_mulVec,
      mulVec_mulVec, add_sub_cancel_right]
  have hu : A.u (A.a *ᵥ x) (A.b *ᵥ x) = x := by
    rw [u,ht,hv,j,sub_mulVec,one_mulVec,mulVec_mulVec]; abel
  simp [valve,ht,hu]

end Visor

section

variable {I κ ι : Type} {q : Filter I} {R : I → Type} [∀ i, CommRing (R i)]
  {E : κ → Type} (C : Circuit q R E)
  [Fintype ι] [DecidableEq ι] (S T : Stack E ι)

lemma unit_reverse {u : ∀ i, (R i)ˣ} {z : ℂˣ}
    (h : C S T (fun i => (u i).val • 1) (z.val • 1)) :
    C T S (fun i => ((u i)⁻¹).val • 1) ((z⁻¹).val • 1) := by
  refine C.inv h (.of_forall fun _ => ⟨?_,?_⟩) ?_ ?_
  all_goals rw [Matrix.smul_mul,Matrix.one_mul,smul_smul]
  all_goals first |rw [Units.inv_mul,one_smul] |rw [Units.mul_inv,one_smul]

namespace Visor

structure Wired (A : ∀ i, Visor ι (R i)) (B : Visor ι ℂ) : Prop where
  p : C T T (fun i => (A i).p) B.p
  t : C T T (fun i => (A i).t) B.t
  d : C S T (fun i => (A i).d.val • 1) (B.d.val • 1)
  h : C T T (fun i => (A i).h.val • 1) (B.h.val • 1)

namespace Wired
variable {C S T} {A : ∀ i, Visor ι (R i)} {B : Visor ι ℂ}
  (w : Wired C S T A B)
include w

lemma j : C T T (fun i => (A i).j) B.j :=
  C.sub (C.id _) (C.mul w.p w.t)

lemma x : C S T (fun i => (A i).x) B.x := by
  simpa only [Matrix.mul_smul,Matrix.mul_one] using! C.mul w.p w.d

lemma y : C S T (fun i => (A i).y) B.y := by
  simpa only [Matrix.mul_smul,Matrix.mul_one] using!
    C.mul (C.mul w.j (unit_reverse _ _ _ w.h)) w.d

lemma a : C T S (fun i => (A i).a) B.a := by
  simpa only [Matrix.smul_mul,Matrix.one_mul] using!
    C.mul (unit_reverse _ _ _ w.d) (C.add w.t (C.mul w.t w.j))

lemma b : C T S (fun i => (A i).b) B.b := by
  simpa only [Matrix.smul_mul,Matrix.one_mul] using!
    C.mul (unit_reverse _ _ _ w.d) (C.mul w.h w.j)

end Wired
end Visor

end

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

def relayValve (m : ℕ) (l : R) : Valve V where
  run x := (m • x.1 - x.2, x.1 - l • (m • x.1 - x.2))
  inj := by
    rintro ⟨x,y⟩ ⟨z,w⟩ e
    simp only [Prod.mk.injEq] at e
    obtain ⟨e,f⟩ := e
    rw [e,sub_left_inj] at f
    rw [f,sub_right_inj] at e
    rw [e,f]
  add x y := by
    apply Prod.ext <;>
      simp only [Prod.fst_add,Prod.snd_add,smul_add,smul_sub] <;> abel

end OAI.NumberTheory.Langlands.BlochKato.SW
