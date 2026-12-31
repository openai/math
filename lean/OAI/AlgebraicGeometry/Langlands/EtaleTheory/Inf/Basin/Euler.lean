module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Basin.Tangent
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms.VectorField.Contract
import Mathlib.Tactic.Abel

/-!
# A Poincaré lemma via Euler vector field
-/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Basin

open Forms

abbrev base (P : Basin) := P.c.comp P.f

/-- Poincaré property, i.e. inclusion of base is a quasi-isomorphism. -/
structure Poincare (P : Basin) : Prop where
  injective : Function.Injective P.base
  closed (x) : x ∈ P.bit 0 → P.slope x = 0 → ∃ b, P.base b = x
  exact (i x) : x ∈ P.bit (i+1) → P.slope x = 0 → ∃ y ∈ P.bit i, P.slope y = x

/-- Vector field vanishing on reduction. -/
structure Euler (P : Basin) extends VectorField P.f where
  ideal (a) : v a ∈ P.I

namespace Euler

variable {P : Basin} (V : P.Euler)

lemma weight_contract {k x} (h : P.Weight k x) : P.Weight k (V.contract x) := by
  induction h with
  | any => exact .any _
  | zero => rw [map_zero]; exact .zero
  | add _ _ i j => rw [map_add]; exact i.add j
  | cmul h _ i => rw [C_mul,map_smul, ← C_mul]; exact i.cmul h
  | dmul _ h i =>
    rw [VectorField.contract_D_mul,sub_eq_add_neg,← C_mul]
    exact (h.cmul (V.ideal _)).add (i.dmul _).neg

def interior : P.FormsQ →+ P.FormsQ :=
  P.liftAdd (P.q.toAddMonoidHom.comp V.contract.toAddMonoidHom)
    (fun _ h ↦ (P.q_zero _).mpr (V.weight_contract h))

lemma interior_q (x) : V.interior (P.q x) = P.q (V.contract x) := rfl

lemma interior_bit {i x} (h : x ∈ P.bit (i+1)) : V.interior x ∈ P.bit i := by
  obtain ⟨x,hx,rfl⟩ := bit_iff.mp h
  exact bit_iff.mpr ⟨V.contract x,
    by simpa only [Nat.add_sub_cancel] using V.contract_mem hx, (V.interior_q _).symm⟩

lemma interior_c (a) : V.interior (P.c a) = 0 := by
  rw [← q_C,interior_q,VectorField.contract_C,map_zero]

lemma interior_c_mul (a x) :
    V.interior (P.c a * x) = P.c a * V.interior x := by
  obtain ⟨x,rfl⟩ := P.surj x
  rw [← q_C,← map_mul,interior_q,C_mul,map_smul, ← C_mul,map_mul,interior_q]

lemma interior_head (a x) :
    V.interior (P.slope (P.c a) * x) =
      P.c (V.v a) * x - P.slope (P.c a) * V.interior x := by
  obtain ⟨x,rfl⟩ := P.surj x
  rw [slope_c,← map_mul,interior_q,VectorField.contract_D_mul, ← C_mul,
    map_sub,map_mul,map_mul,q_C,interior_q]

def lie : P.FormsQ →+ P.FormsQ :=
  P.slope.comp V.interior + V.interior.comp P.slope

lemma lie_def (x) : V.lie x = P.slope (V.interior x) + V.interior (P.slope x) := rfl

lemma lie_c (a) : V.lie (P.c a) = P.c (V.v a) := by
  rw [lie_def,interior_c,map_zero,zero_add,slope_c,interior_q,VectorField.contract_D,q_C]

lemma lie_base (b) : V.lie (P.base b) = 0 := by
  rw [base,RingHom.comp_apply,lie_c,VectorField.const,map_zero]

lemma lie_slope (x) : V.lie (P.slope x) = P.slope (V.lie x) := by
  rw [lie_def,lie_def,map_add,slope_slope,slope_slope,map_zero,zero_add,add_zero]

lemma lie_head (a x) :
    V.lie (P.slope (P.c a) * x) =
      P.slope (P.c (V.v a)) * x + P.slope (P.c a) * V.lie x := by
  rw [lie_def,lie_def,slope_head,interior_head,map_sub,slope_c_mul,slope_head,
    map_neg,interior_head,mul_add]
  abel

lemma lie_mul (x y) : V.lie (x*y) = V.lie x * y + x * V.lie y := by
  induction x using Basin.induction with
  | add _ _ i j =>
    rw [add_mul,map_add,i,j,map_add,add_mul,add_mul,add_add_add_comm]
  | base =>
    rw [lie_c,lie_def,lie_def,interior_c_mul,slope_c_mul,slope_c_mul,
      map_add,interior_head,interior_c_mul,mul_add]
    abel
  | head _ _ i =>
    rw [mul_assoc,lie_head,lie_head,i,mul_add,add_mul,mul_assoc,mul_assoc,mul_assoc,add_assoc]

/-- Generated additively by constants and eigenvectors of positive integer weight.
Flag `pure` disallows the former. -/
inductive Paint (pure : Prop) : P.FormsQ → Prop
  | base (h : ¬ pure) (b) : Paint pure (P.base b)
  | pos {x} (n : ℕ) : 0 < n → V.lie x = n • x → Paint pure x
  | add {x y} : Paint pure x → Paint pure y → Paint pure (x+y)

variable {V} {p q : Prop} {x y : P.FormsQ}

lemma Paint.mul (h : V.Paint p x) (g : V.Paint q y)
    {s : Prop} (hs : s → p ∨ q) : V.Paint s (x*y) := by
  induction h with
  | add _ _ i j => rw [add_mul]; exact i.add j
  | base hp _ =>
    induction g with
    | add _ _ i j => rw [mul_add]; exact i.add j
    | base hq _ => rw [← map_mul]; exact .base (by tauto) _
    | pos n hn e =>
      exact .pos n hn (by rw [lie_mul,e,lie_base,zero_mul,zero_add,mul_smul_comm])
  | pos m hm d =>
    induction g with
    | add _ _ i j => rw [mul_add]; exact i.add j
    | base =>
      exact .pos m hm (by rw [lie_mul,d,lie_base,mul_zero,add_zero,smul_mul_assoc])
    | pos n hn e =>
      exact .pos (m+n) (by omega) (by rw [lie_mul,d,e,smul_mul_assoc,mul_smul_comm,add_smul])

lemma Paint.slope (h : V.Paint p x) : V.Paint q (P.slope x) := by
  induction h with
  | base =>
    rw [Basin.base,RingHom.comp_apply,slope_const]
    exact .pos 1 (by omega) (by simp)
  | add _ _ i j => rw [map_add]; exact i.add j
  | pos n hn e => exact .pos n hn (by rw [lie_slope,e,map_nsmul])

variable (V)

lemma bit_paint (h : ∀ a, V.Paint (0 < 0) (P.c a)) {i}
    (hx : x ∈ P.bit i) : V.Paint (0 < i) x := by
  induction i,x,hx using bit_induction with
  | base => exact h _
  | head _ _ _ _ i => exact ((h _).slope (q:=True)).mul i (fun _ ↦ .inl trivial)
  | add _ _ _ _ _ i j => exact i.add j

variable (inv : ℕ → P.B)

/-- Polynomial `∏ (1 − E/j)`. -/
def project : ℕ → P.FormsQ →+ P.FormsQ
  | 0 => .id _
  | n+1 => AddMonoidHom.mk'
      (fun x ↦ project n x - P.base (inv n) * V.lie (project n x))
      (by intros; rw [map_add,map_add,mul_add,add_sub_add_comm])

lemma project_zero (x) : V.project inv 0 x = x := rfl

lemma project_succ (n x) : V.project inv (n+1) x =
    V.project inv n x - P.base (inv n) * V.lie (V.project inv n x) := rfl

lemma project_lie (n x) : V.project inv n (V.lie x) = V.lie (V.project inv n x) := by
  induction n with
  | zero => rfl
  | succ _ ih =>
    rw [project_succ,project_succ,ih,map_sub,lie_mul,lie_base,zero_mul,zero_add]

lemma project_fix (n) (h : V.lie x = 0) : V.project inv n x = x := by
  induction n with
  | zero => rfl
  | succ _ ih => rw [project_succ,ih,h,mul_zero,sub_zero]

lemma project_paint (hi : ∀ n, inv n * (n+1 : ℕ) = 1) (h : V.Paint p x) :
    ∃ k, ∀ l ≥ k, ∃ b, P.base b = V.project inv l x ∧ (p → b = 0) := by
  induction h with
  | base hp b =>
    exact ⟨0,fun _ _ ↦ ⟨b,(V.project_fix _ _ (V.lie_base _)).symm,by tauto⟩⟩
  | add _ _ i j =>
    obtain ⟨k,hk⟩ := i
    obtain ⟨m,hm⟩ := j
    refine ⟨max k m,fun l e ↦ ?_⟩
    obtain ⟨a,ha,za⟩ := hk l ((le_max_left ..).trans e)
    obtain ⟨b,hb,zb⟩ := hm l ((le_max_right ..).trans e)
    exact ⟨a+b,by rw [map_add,map_add,ha,hb],fun p ↦ by rw [za p,zb p,add_zero]⟩
  | @pos x n hn e =>
    refine ⟨n,fun l hl ↦ ⟨0,?_,fun _ ↦ rfl⟩⟩
    rw [map_zero]
    cases n with
    | zero => omega
    | succ n =>
      symm
      induction l,hl using Nat.le_induction with
      | base =>
        have r := congrArg P.base (hi n)
        rw [map_mul,map_natCast,map_one] at r
        rw [project_succ, ← project_lie,e,map_nsmul,nsmul_eq_mul,
          ← mul_assoc,r,one_mul,sub_self]
      | succ _ _ ih => rw [project_succ,ih,map_zero,mul_zero,sub_zero]

lemma correct {i} (hx : x ∈ P.bit (i+1)) (dx : P.slope x = 0) (n) :
    ∃ y ∈ P.bit i, V.project inv n x = x - P.slope y := by
  induction n with
  | zero => exact ⟨0,(P.bit _).zero_mem,by rw [project_zero,map_zero,sub_zero]⟩
  | succ n ih =>
    obtain ⟨y,hy,e⟩ := ih
    let z := V.interior (x - P.slope y)
    refine ⟨y + P.c (P.f (inv n)) * z,(P.bit _).add_mem hy ?_,?_⟩
    · exact (P.bit _).smul_mem _ (V.interior_bit ((P.bit _).sub_mem hx (slope_bit hy)))
    · rw [project_succ,e,lie_def,map_add,slope_c_mul,slope_const,zero_mul,zero_add]
      have dz : P.slope (x - P.slope y) = 0 := by rw [map_sub,slope_slope,dx,sub_self]
      rw [dz,map_zero,add_zero,sub_add_eq_sub_sub]
      rfl

lemma poincare (h : ∀ a, V.Paint (0 < 0) (P.c a))
    (inj : Function.Injective P.base)
    (rat : ∀ n : ℕ, 0 < n → IsUnit (n : P.B)) : P.Poincare := by
  have u (n : ℕ) := rat (n+1) (Nat.succ_pos n)
  let inv (n) := (↑((u n).unit⁻¹) : P.B)
  have hi (n) : inv n * (n+1 : ℕ) = 1 := (u n).unit.inv_mul
  refine ⟨inj,fun x hx dx ↦ ?_,fun i x hx dx ↦ ?_⟩
  · obtain ⟨k,e⟩ := V.project_paint inv hi (V.bit_paint h hx)
    obtain ⟨b,g,_⟩ := e k le_rfl
    refine ⟨b,g.trans (V.project_fix _ _ ?_)⟩
    obtain ⟨a,rfl⟩ := bit_zero hx
    rw [lie_def,interior_c,dx,map_zero,map_zero,add_zero]
  · obtain ⟨k,e⟩ := V.project_paint inv hi (V.bit_paint h hx)
    obtain ⟨b,g,z⟩ := e k le_rfl
    obtain ⟨y,hy,ey⟩ := V.correct inv hx dx k
    rw [z (Nat.succ_pos i),map_zero,ey] at g
    exact ⟨y,hy,(sub_eq_zero.mp g.symm).symm⟩

end Euler
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Basin
