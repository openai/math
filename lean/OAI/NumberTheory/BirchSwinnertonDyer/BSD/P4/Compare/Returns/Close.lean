module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Compare.Returns.Power
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.LiteralCat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Category Preadditive
open BSD.Depth BSD.Bound BSD.P3.Vol

namespace BSD.P4.Compare.Returns

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]

/-- Support sufficient to get a gap: first steps (as long as
the exponential hasn't risen past the threshold) unrestricted;
afterwards seek support at or above that exponential. -/
lemma Gap.of_high {X Y : ℤ → PropCat C} (hx : Nonneg X)
    {F G : ∀ i : Slot, X i.1 ⟶ Y i.1} {a : ℝ} (ha : 0 < a)
    {H : ℤ → ℝ} (hH : Moderate lane H)
    (h : ∀ i : Slot, H i.1 ≤ Real.exp (a * i.2) →
      ((F i - G i).mat.Allows 0 ⌈Real.exp (a * i.2)⌉)) :
    Gap X Y F G := by
  obtain ⟨p,hp⟩ := hH
  refine ⟨p * Growth.const a⁻¹,a,ha,fun i y x hi g => ?_⟩
  rw [Growth.mul_apply,Growth.const_apply,abs_of_pos (inv_pos.mpr ha),← div_eq_mul_inv,
    div_le_iff₀' ha] at hi
  refine Int.ceil_le.mp (h i ?_ (sub_ne_zero.mpr g) (hx _ x))
  have := Real.exp_le_exp.mpr ((le_abs_self _).trans ((hp _).trans hi))
  rw [exp_ell] at this
  linarith [le_abs_self (H i.1)]

section

variable {X Y : PropCat C} {A : Type} [Fintype A]

/-- Tail splitting at one lane, stated on the *ambient* streams L.
`cut` gives the minimum depth of the positive tail. -/
structure TailTest (A : Type) [Fintype A] (S : End X) (f : X ⟶ Y) (g : Y ⟶ X)
    (d : ℝ) where
  L : A → PropCat C
  cut : A → ℤ
  pos i : 1 ≤ cut i
  proj (i) : L i ⟶ X
  op (i) : End (L i)
  move i : op i ≫ proj i = proj i ≫ S
  double i {k} : cut i ≤ k → (op i).mat.Allows k (2*k)
  drop i : (proj i).mat.Drop d
  zero i m : (proj i ≫ f).mat.Allows (cut i) m
  span : ∃ u : ∀ i, X ⟶ L i,
    (∀ i, (u i).mat.Allows 0 (cut i)) ∧ (∑ i, u i ≫ proj i) = 𝟙 _ - f ≫ g

namespace TailTest
attribute [reassoc] move

variable {S : End X} {f : X ⟶ Y} {g : Y ⟶ X} {d : ℝ}
    (T : TailTest A S f g d)

@[reassoc]
lemma pow_move (i) (n : ℕ) :
    (T.op i ^ n) ≫ T.proj i = T.proj i ≫ S ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,End.mul_def,End.mul_def,assoc,ih,move_assoc]


lemma iter {i} {u : X ⟶ T.L i} (h : u.mat.Allows 0 (T.cut i)) (n : ℕ) :
    (u ≫ T.op i ^ n).mat.Allows 0 (2^n*T.cut i) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ',End.mul_def,← assoc,pow_succ',mul_assoc]
    exact ih.comp (T.double i (le_mul_of_one_le_left
      (zero_le_one.trans (T.pos _)) (one_le_pow₀ (by norm_num))))

include T

lemma descend (hx : X.seq.toShape.Nonneg) :
    S ≫ f = f ≫ g ≫ S ≫ f := by
  suffices (𝟙 _ - f ≫ g) ≫ S ≫ f = 0 by simpa using! sub_eq_zero.mp ((sub_comp ..).symm.trans this)
  obtain ⟨u,hu,e⟩ := T.span
  rw [← e,sum_comp]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [assoc,← T.move_assoc,← assoc (u i)]
  have h : (u i ≫ T.op i).mat.Allows 0 (T.cut i) :=
    ((hu i).comp (T.double i le_rfl)).mono le_rfl (by linarith [T.pos i])
  ext y x
  exact (h.comp (T.zero i _)).eq_zero (hx x) (lt_add_one _)


lemma high (n : ℕ) (h : d ≤ Real.exp (Real.log 2 * n)) :
    ((S ^ (n+1)).asHom - f ≫ g ≫ S ^ (n+1)).mat.Allows
      0 ⌈Real.exp (Real.log 2 * n)⌉ := by
  rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<2)] at h ⊢
  rw [show ⌈(2:ℝ)^n⌉ = (2:ℤ)^n by rw [show (2:ℝ)^n = ↑((2:ℤ)^n) by norm_cast,Int.ceil_intCast]]
  obtain ⟨u,hu,e⟩ := T.span
  rw [← assoc, ← id_comp (S ^ (n+1)).asHom]
  rw [← sub_comp, ← e,sum_comp, MatSystem.mat_sum]
  refine Mat.Allows.of_zero fun y x hx hy => ?_
  rw [Mat.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [assoc, ← T.pow_move, ← assoc]
  refine ((T.iter (hu i) _).comp ((T.drop i).allows ?_)).eq_zero hx hy
  push_cast
  have h1 : (1:ℝ) ≤ T.cut i := by exact_mod_cast T.pos i
  have h2 : (0:ℝ) ≤ 2^n := by positivity
  rw [pow_succ]
  nlinarith


end TailTest
end

variable {X Y Z : ℤ → PropCat C}
    {S : ∀ i, End (X i)}
    {f : ∀ i, X i ⟶ Y i} {g : ∀ i, Y i ⟶ X i}

/-- Operator on the compact port. -/
abbrev closed (S : ∀ i, End (X i)) (f : ∀ i, X i ⟶ Y i) (g : ∀ i, Y i ⟶ X i)
    (i : ℤ) : End (Y i) :=
  g i ≫ S i ≫ f i

lemma ticket_of_tail
    (A : ℤ → Type) [∀ i, Fintype (A i)]
    (h : Fast X S) (hy : Nonneg Y)
    (hf : Clear X Y lane (fun _ => 0) f)
    (hg : Clear Y X lane (fun _ => 0) g)
    (ret : ∀ i, g i ≫ f i = 𝟙 _)
    {d} (hd : Moderate lane d)
    (tail : ∀ i, TailTest (A i) (S i) (f i) (g i) (d i)) :
    Ticket X Y S (closed S f g) f := by
  obtain ⟨a,ha,hs⟩ := h.fast
  have ht := hg.comp (hs.comp hf (by simpa using ha.le)) (by simp)
  have hl : Link X Y S (closed S f g) f :=
    ⟨h,⟨hy,a,ha,by simpa using ht⟩,hf,fun i => (tail i).descend (h.nonneg i)⟩
  exact hl.ticket (hl.test_section hg ret
    (.of_high h.nonneg (Real.log_pos (by norm_num)) hd fun i => (tail i.1).high i.2))


/-! Now suppose there is a comparison β after closing, and that
R is recovery through exponential depth on all β inputs and on Z-powers.
Then the composite has coherent returns.

Only intertwining the composite is needed. -/

variable {T : ∀ i, End (Z i)} {β : ∀ i, Y i ⟶ Z i}

/-- Return arrows for depth at least `exp (b*k)`, when this
exceeds a threshold H. -/
def Recover (T : ∀ i, End (Z i)) (β : ∀ i, Y i ⟶ Z i) (a : ℝ) : Prop :=
  ∃ (R : ∀ i : Slot, Z i.1 ⟶ Y i.1) (b : ℝ) (H : ℤ → ℝ), 0 < b ∧ Moderate lane H ∧
    Fuel (slot Z) (slot Y) cost (fun _ => 0) (gain a) R ∧
    ∀ i : Slot, H i.1 ≤ Real.exp (b*i.2) →
      (𝟙 _ - β i.1 ≫ R i).mat.Allows 0 ⌈Real.exp (b*i.2)⌉ ∧
      (steps Z T i - steps Z T i ≫ R i ≫ β i.1).mat.Allows 0 ⌈Real.exp (b*i.2)⌉

lemma Link.test_of_recover {U : ∀ i, End (Y i)}
    (hl : Link Y Z U T β)
    (recov : ∀ a : ℝ, 0 < a → Recover T β a) :
    Test Y Z U T β := by
  obtain ⟨a,ha,hT⟩ := hl.target.fast
  obtain ⟨R,b,H,hb,hH,hR,h⟩ := recov a ha
  refine hl.test_recover ha hT hR ?_
    (.of_high hl.target.nonneg hb hH fun i hi => (h i hi).2)
  refine Gap.of_high hl.source.nonneg hb hH fun i hi => ?_
  rw [← comp_id (steps Y U i),assoc,id_comp,← comp_sub]
  have h0 : (steps Y U i).mat.Allows 0 0 := fun _ _ _ _ => hl.source.nonneg _ _
  exact h0.comp (h i hi).1

lemma Ticket.closed_comp (h : Ticket X Y S (closed S f g) f)
    (ret : ∀ i, g i ≫ f i = 𝟙 _)
    (hT : Fast Z T)
    (hb : Clear Y Z lane (fun _ => 0) β)
    (move : ∀ i, S i ≫ f i ≫ β i = f i ≫ β i ≫ T i)
    (recov : ∀ a : ℝ, 0 < a → Recover T β a) :
    Ticket X Z S T (fun i => f i ≫ β i) := by
  have hl : Link Y Z (closed S f g) T β :=
    ⟨h.target,hT,hb,fun i => by rw [closed,assoc,assoc,move, ← assoc,ret,id_comp]⟩
  exact h.comp (hl.ticket (hl.test_of_recover recov))

end BSD.P4.Compare.Returns

end OAI.NumberTheory.BirchSwinnertonDyer
