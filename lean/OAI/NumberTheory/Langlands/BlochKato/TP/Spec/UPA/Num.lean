module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.UPA.Trial
import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Reduced

/-!
# Trials: estimates for numerators

They have bounded upper frequency and fit a controlled box.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.UPA

variable {ι T σ X : Type} [CommRing X]

theorem Positive.bounded {B : Spectrum X} {x} (hx : Positive B x) : Bounded B x := by
  obtain ⟨I,_,hx⟩ := hx
  exact ⟨_,I.hi_pos,B.below_of_mem_part hx⟩

@[expose] def Estimate (B : Budget X (Plain ι)) (p : Plain ι) (x : X) :=
  Bounded B.toSpectrum x ∧ x ∈ B.box p

namespace Estimate

variable {B : Budget X (Plain ι)} {p q : Plain ι} {x y : X}

private theorem mul (hx : Estimate B p x) (hy : Estimate B q y) :
    Estimate B (p+q) (x*y) := by
  obtain ⟨a,pa,lo⟩ := hx.1
  obtain ⟨b,pb,lo'⟩ := hy.1
  exact ⟨⟨a+b,add_pos pa pb,lo.mul lo'⟩,B.mul_mem hx.2 hy.2⟩

private theorem add (hx : Estimate B p x) (hy : Estimate B q y) :
    Estimate B (p ⊔ q) (x+y) := by
  obtain ⟨a,pa,lo⟩ := hx.1
  obtain ⟨b,pb,lo'⟩ := hy.1
  exact ⟨⟨max a b,lt_sup_of_lt_left pa,add_low (lo.mono le_sup_left) (lo'.mono le_sup_right)⟩,
    add_mem (B.box_mono le_sup_left hx.2) (B.box_mono le_sup_right hy.2)⟩

private theorem cut (hx : Estimate B p x) (b : ℝ) :
    Estimate B p (B.cut b x) :=
  ⟨⟨max b 1,lt_sup_of_lt_right one_pos,(B.below_cut ..).mono le_sup_left⟩,B.cut_mem b hx.2⟩

private theorem pow (hx : Estimate B p x) (n : ℕ) : Estimate B (n • p) (x^n) := by
  induction n with
  | zero =>
    rw [pow_zero,zero_smul]
    exact ⟨⟨1,one_pos,B.cut_one one_pos⟩, B.one_mem⟩
  | succ n ih => rw [pow_succ,succ_nsmul]; exact ih.mul hx

private theorem int (B : Budget X (Plain ι)) (n : ℤ) : Estimate B 0 (n : X) := by
  have s := B.mem_static.mp (intCast_mem B.static n)
  exact ⟨⟨1,one_pos,s.below one_pos⟩,by simpa using zsmul_mem B.one_mem n⟩

end Estimate

section

variable (b : T → Plain ι) (p : σ → Plain ι) (r : Plain ι)

private def bill : Term T σ → Plain ι
  | .atom t => b t + r
  | .var i => p i
  | .int _ => r + 0
  | .add t u => (u.weight • r + bill t) ⊔ (t.weight • r + bill u)
  | .mul t u => bill t + bill u
  | .cut _ t => bill t

def charge (t : Term T σ) (k : ℕ) : Plain ι := k • r + bill b p r t

end

abbrev Pre (b : T → Plain ι) [Fintype ι] (eqs : Set (Word T)) :=
  Output (Frame.plain ι) b eqs False

variable [Fintype ι] {b : T → Plain ι} {eqs : Set (Word T)}
    (O : Pre b eqs) {d : O.X} {x : σ → O.X}

theorem estimate_num {p : σ → Plain ι} {r}
    (hd : Estimate O.M.B r d) (hx : ∀ i, Estimate O.M.B (p i) (x i))
    (t : Term T σ) (k) :
    Estimate O.M.B (charge b p r t k) (num O.M d x t k) := by
  apply (hd.pow _).mul
  induction t with
  | atom t =>
    exact Estimate.mul ⟨⟨1,one_pos,(O.valid.static t).below one_pos⟩,
      O.valid.actor_mem t⟩ hd
  | int => exact hd.mul (Estimate.int ..)
  | var => exact hx _
  | add t u ih jh => exact ((hd.pow u.weight).mul ih).add ((hd.pow t.weight).mul jh)
  | mul _ _ ih jh => exact ih.mul jh
  | cut _ _ ih => exact ih.cut _

theorem num_zero {t : Term T σ} {k l} (h : num O.M d x t k = 0)
    (hl : 0 < l) : num O.M d x t l = 0 := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  rw [num,pow_succ,mul_assoc,reduced_cancel O.valid.reduced h,mul_zero]

variable (m : O.E.M)

theorem pow_smul (y : O.X) (n : ℕ) : (m • y)^n = m • y^n := by
  induction n with
  | zero => simp only [pow_zero,O.one]
  | succ n ih => rw [pow_succ,pow_succ,O.mul,ih]

theorem num_smul (t : Term T σ) (k) :
    num O.M (m • d) (m • x) t k = m • num O.M d x t k := by
  rw [num,num,O.mul,pow_smul]
  congr 1
  induction t with
  | atom => rw [Term.numer,Term.numer,O.mul,O.actor_fixed]
  | int n =>
    have i : m • (n : O.X) = (n : O.X) := by
      simpa [O.one] using smul_comm m n (1 : O.X)
    rw [Term.numer,Term.numer,O.mul,i]
  | var => rfl
  | add _ _ ih jh => simp only [Term.numer,ih,jh,smul_add,O.mul,pow_smul]
  | mul _ _ ih jh => rw [Term.numer,Term.numer,O.mul,ih,jh]
  | cut _ _ ih => rw [Term.numer,Term.numer,ih,O.cut_equivar _ m]

/-- Coarse box estimate for trial variables. -/
@[expose] def bound : Kind ι True → Plain ι
  | .rect P => P.box
  | .bit _ v => v.q + pad (1/2)

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.UPA
