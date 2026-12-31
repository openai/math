module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Mask.MaskIdentity

/-!
# Clearing a mask power through either leg of the square pencil

Given basis rows p and another row u, project coordinates onto u,
relative to the positive width defined by the basis, splitting off
a unary factor. Künneth and unary generation by the two pencil sections
allow a high power of the mask to be written in the pencil ideal.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ED ED.Torsion ED.Code
open scoped Ac

variable [Division] [TorsionData] [Phases]
  {d : Type} [Fintype d] {G : Ac.{0}} {T : Target G} {A : Diagram d G}

namespace Mask
open Matrix hiding row

variable {I : Type} [Fintype I]

section
omit [Division] [TorsionData] [Phases]

omit [Fintype d] in
private lemma project [DecidableEq I] (p : Module.Basis I P (d → P)) {u} (hu : u ≠ 0) :
    ∃ (r : ℚ) (a : Matrix I Unit P) (b : Matrix I d P),
      0 < r ∧ a * row u + b = of p ∧
      (1 : Width I).pull (fromCols a b) = (r • (1 : Width Unit)).sum ((1 : Width I).pull b) := by
  let c : I → P := p.repr u
  have ep : row c * of p = row u := by
    ext i j : 1
    simpa [mul_apply,row,c] using congrFun (p.sum_repr u) j
  let w := ∑ i, ((c i).re^2 + (c i).im^2)
  have hw : 0 < w := by
    have he : c ≠ 0 := by
      intro he
      exact hu (p.repr.injective (by rw [map_zero]; ext i : 1; exact congrFun he i))
    obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    refine Finset.sum_pos' (fun _ _ => by positivity) ⟨i,Finset.mem_univ _,?_⟩
    by_cases h : (c i).re = 0
    · have : (c i).im ≠ 0 := fun h' => hi (by ext <;> simp [h,h'])
      positivity
    positivity
  have e : row c * (row c)ᴴ = w • (1 : Matrix Unit Unit P) := by
    ext _ _ : 1
    simp [mul_apply, row, Rat.smul_def, w]
    apply Finset.sum_congr rfl
    intro i _
    ext <;> simp [pow_two]
    ring
  let a := w⁻¹ • (row c)ᴴ
  let b := of p - a * row u
  have ea : aᴴ = w⁻¹ • row c := by simp [a]
  have e' : row c * a = 1 := by
    rw [show a = w⁻¹ • (row c)ᴴ from rfl, Matrix.mul_smul, e, inv_smul_smul₀ hw.ne']
  have aa : aᴴ * a = w⁻¹ • (1 : Matrix Unit Unit P) := by
    rw [ea, Matrix.smul_mul, e']
  have ab : aᴴ * b = 0 := by
    unfold b
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, aa, ea,
      Matrix.smul_mul, ep, Matrix.smul_mul, Matrix.one_mul, sub_self]
  have ba : bᴴ * a = 0 := by simpa using congrArg conjTranspose ab
  refine ⟨w⁻¹,a,b,by positivity,add_sub_cancel ..,?_⟩
  apply Subtype.ext
  rw [Width.pull_val, show (fromCols a b)ᴴ = fromRows aᴴ bᴴ from by
    ext (i|j) k : 1 <;> rfl, Width.sum_val, Width.pull_val]
  simp [aa,ab,ba]
private lemma diag_c [DecidableEq I] (n : ℕ) :
    Width.diag (fun _ : I => (n : ℚ)) = (n : ℚ) • (1 : Width I) := by
  rw [show (fun _ : I => (n : ℚ)) = (n : ℚ) • (1 : I → ℚ) by ext; simp,
    Width.diag_smul,Width.diag_one]

omit [Fintype d] in
private lemma pull_row (r : ℚ) (u : d → P) :
    (r • (1 : Width Unit)).pull (row u) = r • Width.sq u := by
  rw [Width.smul_pull]
  congr 1
  ext i j : 2
  simp [Width.pull_val,mul_apply,row]

end

def Splits (W : Width d) (u : d → P) (f : (d → P) → K0) : Prop :=
  ∃ g ∈ gamma (W - twice u), ∃ h ∈ gamma (W - twice u),
    f = charS u * g + charT u * h

lemma Splits.add {W : Width d} {u f g} (hf : Splits W u f) (hg : Splits W u g) :
    Splits W u (f + g) := by
  obtain ⟨_,ha,_,hb,rfl⟩ := hf
  obtain ⟨_,ha',_,hb',rfl⟩ := hg
  exact ⟨_, (gamma _).add_mem ha ha', _, (gamma _).add_mem hb hb', by ring⟩

variable [TorsionLaws] [Division.Laws] [PhaseLaws] [InfiniteLaws] [UnaryLaws]

private lemma split_box {Y : Width d} {r : ℚ} (hr : 4 < r) {f}
    (hf : f ∈ gamma ((r • (1 : Width Unit)).sum Y))
    (u : d → P) :
    Splits (r • Width.sq u + Y) u
      (fun x => f (Sum.elim (fun _ => u ⬝ᵥ x) x)) := by
  refine gamma_box_induction hf (motive := fun f =>
    Splits _ u (fun x => f (Sum.elim (fun _ => u ⬝ᵥ x) x)))
    ?_ (fun _ _ h h' => h.add h')
  intro g hg k hk
  have m : (fun t => g (fun _ => t)) ∈ unary r := (mem_unary ..).mpr hg
  obtain ⟨a,ha,b,hb,e⟩ := split_unary hr m
  have eq : r • Width.sq u + Y - twice u = (r-2) • Width.sq u + Y := by
    rw [twice, sub_smul]; abel
  unfold Splits
  rw [eq]
  refine ⟨_,gamma_mul (gamma_of_unary ha u) hk,
    _,gamma_mul (gamma_of_unary hb u) hk,?_⟩
  funext x
  have h := congrFun e (u ⬝ᵥ x)
  change g _ = charS u x * _ + charT u x * _ at h
  simp only [Pi.add_apply,Pi.mul_apply]
  exact ((congrArg (· * k x) h).trans (by ring))

lemma split_mask (p : Module.Basis I P (d → P)) (u : d → P) :
    ∃ k, Splits (boxWidth p k) u (mask p k) := by
  classical
  by_cases hu : u = 0
  · subst u
    refine ⟨0, ?_⟩
    rw [boxWidth_zero,mask_zero,Splits, show twice (0 : d → P) = 0 by simp [twice], sub_zero]
    exact ⟨0, (gamma _).zero_mem, _, (gamma _).smul_mem (thetaX 0)⁻¹ gamma_one,
      by funext x; simp [charT, X0]⟩
  obtain ⟨r,a,b,hr,he,h⟩ := project p hu
  obtain ⟨n,hn⟩ := exists_nat_gt (4 / r)
  let k : I → ℕ := fun _ => n
  let W := (n : ℚ) • (1 : Width I)
  let Y := (n : ℚ) • (1 : Width I).pull b
  have e : W.pull (fromCols a b) = (((n : ℚ)*r) • (1 : Width Unit)).sum Y := by
    rw [show W = (n : ℚ) • _ from rfl, Width.smul_pull,h,
      ← Width.sum_smul, mul_smul]
  have hw : boxWidth p k = ((n : ℚ)*r) • Width.sq u + Y := by
    have eb : fromCols a b * fromRows (row u) (1 : Matrix d d P) = of p := by
      rw [fromCols_mul_fromRows, Matrix.mul_one, he]
    rw [← boxWidth_pull,diag_c,← eb,Width.pull_mul,e,Width.sum_pull_fromRows,
      Width.pull_one,pull_row]
  have m := mask_mem (fun i => Pi.single i 1) k
  rw [boxWidth_axes,diag_c] at m
  have m' := gamma_pull m (fromCols a b)
  rw [e] at m'
  refine ⟨k,?_⟩
  rw [hw]
  convert split_box ((div_lt_iff₀ hr).mp hn) m' u using 1
  funext x
  rw [fromCols_mulVec]
  change _ = mask _ k (a *ᵥ row u *ᵥ x + b *ᵥ x)
  rw [mulVec_mulVec, ← add_mulVec, he]
  simp [mask,Finset.prod_apply,thetaAlong]
  rfl

end Mask
end OAI.NumberTheory.Langlands.FundamentalCurve.Down
