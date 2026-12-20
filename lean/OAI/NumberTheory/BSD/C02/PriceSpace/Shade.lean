module

public import OAI.NumberTheory.BSD.C02.PriceSpace.Presentation
public import OAI.NumberTheory.BSD.C02.PriceSpace.More
public import OAI.NumberTheory.BSD.C02.PriceSpace.Overlap

/-!
# Two-axis grading, projected generators and lax left grading

This file establishes the algebraic ingredients to revaluation. We prove grading
identities/inequalities along the two axes of a product row space, show closure and
valuation properties of projected generators (`Shade`), and derive precise
inequalities for grading the ordered product on the left.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02

open HeckeWeil.AR

universe u
variable {I : Type u} {K S : Type} [Field K]
variable {a : Atmos I K} {c : Catalog S} {P : Panel a c}
variable {A B C D : Row I} {R T : Rack c}

/-! ### Grid identities/inequalities -/

namespace Mat

variable (a A B C)

private theorem crossUnit (i : I) (j k : (A*B) i) :
    (1 : Mat a (A*B) (A*B)) i j k =
    kron (1 : Mat a A A) (1 : Mat a B B) i j k := by rw [kron_one]

theorem grid_sumProd_fst :
    fst a (A*C) (B*C) * perm a (Row.sumProd A B C) =
    kron (fst a A B) (1 : Mat a C C) := by
  ext i j k
  rw [mul_perm_apply]
  rcases k with ⟨k|k,l⟩
  · exact crossUnit a A C i j (k,l)
  · exact (MulZeroClass.zero_mul (_ : K)).symm

theorem grid_prodSum_fst :
    fst a (A*B) (A*C) * perm a (Row.prodSum A B C) =
    kron (1 : Mat a A A) (fst a B C) := by
  ext i j k
  rw [mul_perm_apply]
  rcases k with ⟨k,l|l⟩
  · exact crossUnit a A B i j (k,l)
  · exact (MulZeroClass.mul_zero (_ : K)).symm

theorem grid_sumProd_inr :
    perm a (Row.sumProd A B C).symm * inr a (A*C) (B*C) =
    kron (inr a A B) (1 : Mat a C C) := by
  ext i j k
  rw [perm_mul_apply]
  rcases j with ⟨j|j,l⟩
  · exact (MulZeroClass.zero_mul (_ : K)).symm
  · exact crossUnit a B C i (j,l) k

theorem grid_prodSum_inr :
    perm a (Row.prodSum A B C).symm * inr a (A*B) (A*C) =
    kron (1 : Mat a A A) (inr a B C) := by
  ext i j k
  rw [perm_mul_apply]
  rcases j with ⟨j,l|l⟩
  · exact (MulZeroClass.mul_zero (_ : K)).symm
  · exact crossUnit a A C i (j,l) k

variable {a A B C}

theorem grid_comm (m : Mat a A B) (n : Mat a C D) :
    m.kron (1 : Mat a C C) * kron (1 : Mat a B B) n =
    kron (1 : Mat a A A) n * m.kron (1 : Mat a D D) := by
  rw [kron_mul_kron, kron_mul_kron, one_mul, one_mul, mul_one, mul_one]

end Mat

variable [CharZero K] [a.Air]

namespace WOps
variable (W : WOps a c)

abbrev lpr (h : Row.Match a.U A B) (x : W R ((A+B)*C)) : W R (A*C) :=
  W.pr (h.mul_right C) (W.perm (Row.sumProd A B C) x)

abbrev lres (h : Row.Match a.U A B) (x : W R ((A+B)*C)) : W R (B*C) :=
  W.res (h.mul_right C) (W.perm (Row.sumProd A B C) x)

abbrev rpr (k : Row.Match a.U C D) (x : W R (A*(C+D))) : W R (A*C) :=
  W.pr (k.mul_left A) (W.perm (Row.prodSum A C D) x)

abbrev rres (k : Row.Match a.U C D) (x : W R (A*(C+D))) : W R (A*D) :=
  W.res (k.mul_left A) (W.perm (Row.prodSum A C D) x)

variable (h : Row.Match a.U A B) (k : Row.Match a.U C D)

namespace Realizer.Rel

variable {W} {M : W.Realizer R}

theorem lpr {x : W R ((A+B)*C)} {X} (hx : M.Rel x X) :
    M.Rel (W.lpr h x) (M.F.im (Mat.kron (.fst a A B) (1 : Mat a C C)) X) := by
  rw [← Mat.grid_sumProd_fst, M.F.im_mul]
  exact (hx.perm _).pr _

theorem rpr {x : W R (A*(C+D))} {X} (hx : M.Rel x X) :
    M.Rel (W.rpr k x) (M.F.im (Mat.kron (1 : Mat a A A) (.fst a C D)) X) := by
  rw [← Mat.grid_prodSum_fst, M.F.im_mul]
  exact (hx.perm _).pr _

theorem lres {x : W R ((A+B)*C)} {X} (hx : M.Rel x X) :
    M.Rel (W.lres h x) (M.F.pre (Mat.kron (.inr a A B) (1 : Mat a C C)) X) := by
  rw [← Mat.grid_sumProd_inr, M.F.pre_mul, ← Change.perm_inv, ← M.F.act_eq_pre]
  exact (hx.perm _).res _

theorem rres {x : W R (A*(C+D))} {X} (hx : M.Rel x X) :
    M.Rel (W.rres k x) (M.F.pre (Mat.kron (1 : Mat a A A) (.inr a C D)) X) := by
  rw [← Mat.grid_prodSum_inr, M.F.pre_mul, ← Change.perm_inv, ← M.F.act_eq_pre]
  exact (hx.perm _).res _

end Realizer.Rel

variable [WAlgebra W]

section
variable (x : W R ((A+B)*(C+D)))

theorem lpr_rpr : W.lpr h (W.rpr k x) = W.rpr k (W.lpr h x) := by
  let M := W.model R
  apply M.eq (((M.r x).rpr k).lpr h) (((M.r x).lpr h).rpr k)
  rw [← M.F.im_mul, ← M.F.im_mul, Mat.grid_comm]

theorem lres_rres : W.lres h (W.rres k x) = W.rres k (W.lres h x) := by
  let M := W.model R
  apply M.eq (((M.r x).rres k).lres h) (((M.r x).lres h).rres k)
  rw [← M.F.pre_mul, ← M.F.pre_mul, Mat.grid_comm]

theorem lpr_rres : W.lpr h (W.rres k x) ≤ W.rres k (W.lpr h x) := by
  let M := W.model R
  exact M.sep (((M.r x).rres k).lpr h) (((M.r x).lpr h).rres k)
    (M.F.im_pre_le (Mat.grid_comm _ _).symm _)

theorem rpr_lres : W.rpr k (W.lres h x) ≤ W.lres h (W.rpr k x) := by
  let M := W.model R
  exact M.sep (((M.r x).lres h).rpr k) (((M.r x).rpr k).lres h)
    (M.F.im_pre_le (Mat.grid_comm _ _) _)

end

theorem rpr_mono : Monotone (W.rpr (A := A) (R := R) k) :=
  (W.pr_mono _).comp (W.perm_mono _)

theorem rres_mono : Monotone (W.rres (A := A) (R := R) k) :=
  (W.res_mono _).comp (W.perm_mono _)

theorem ten_pr' (x : W R A) (y : W T (C+D)) :
    W.ten x (W.pr k y) = W.rpr k (W.ten x y) :=
  WAlgebra.ten_pr _ _ _

theorem ten_res' (x : W R A) (y : W T (C+D)) :
    W.ten x (W.res k y) = W.rres k (W.ten x y) :=
  WAlgebra.ten_res _ _ _

end WOps

/-! ### Projected generators -/

namespace Paint.Presentation

variable {p : Paint P} {W : WOps a c}
variable (d : p.Presentation W)

/-- Representative of a generator. -/
def Seed (x : W R A) : Prop :=
  ∃ u : P.T R A, p.Gen u ∧ x = d.rep u

/-- Project a generator together with its representative. -/
def Shade (x : W R A) (u : P.T R A) : Prop :=
  ∃ (B : Row I) (h : Row.Match a.U A B) (z : P.T R (A+B)), p.Gen z ∧
    x = W.pr h (d.rep z) ∧ u = P.post (Mat.fst a A B) z

def Lit (x : W R A) : Prop :=
  ∃ u, d.Shade x u

theorem seed {u : P.T R A} (hu : p.Gen u) : d.Seed (d.rep u) := ⟨u, hu, rfl⟩

theorem cover (x : W R A) :
    ∃ (E : Row I) (h : Row.Match a.U E A) (y : W R (E+A)), d.Lit y ∧ x = W.res h y := by
  obtain ⟨E, D, h, k, z, hz, rfl⟩ := d.normal x
  exact ⟨_, h, _, ⟨_, D, k, z, hz, rfl, rfl⟩, rfl⟩

theorem Lit.seed_pr {d : p.Presentation W} {x : W R A} (hx : d.Lit x) :
    ∃ (B : Row I) (h : Row.Match a.U A B) (y : W R (A+B)), d.Seed y ∧ x = W.pr h y := by
  obtain ⟨_, B, h, z, hz, rfl, _⟩ := hx
  exact ⟨_, h, _, d.seed hz, rfl⟩

variable {d}

theorem Shade.calib {x : W R A} {u : P.T R A} (hx : d.Shade x u) :
    d.init.v x = p.v u := by
  obtain ⟨_, h, _, hz, rfl, rfl⟩ := hx
  exact d.calib h hz

theorem Shade.lit {x : W R A} {u : P.T R A} (hx : d.Shade x u) : d.Lit x := ⟨u, hx⟩

theorem Seed.opten_left {x : W R A} (hx : d.Seed x) (y : W T B) :
    W.opten x y = W.ten x y := by
  obtain ⟨_, hu, rfl⟩ := hx
  exact d.central hu y

section
variable [WAlgebra W]

theorem Seed.opten_right {y : W T B} (hy : d.Seed y) (x : W R A) :
    W.opten x y = W.ten x y := by
  apply W.swap_inj
  rw [W.swap_opten]
  exact (hy.opten_left x).symm

theorem Seed.lpr_ten {y : W T C} (hy : d.Seed y) (h : Row.Match a.U A B) (x : W R (A+B)) :
    W.lpr h (W.ten x y) = W.ten (W.pr h x) y := by
  rw [← hy.opten_right, ← hy.opten_right]
  exact (W.pr_opten h x y).symm

theorem Seed.lres_ten {y : W T C} (hy : d.Seed y) (h : Row.Match a.U A B) (x : W R (A+B)) :
    W.lres h (W.ten x y) = W.ten (W.res h x) y := by
  rw [← hy.opten_right, ← hy.opten_right]
  exact (W.res_opten h x y).symm

/-! ### Lax left grading -/

theorem Lit.lpr_ten {y : W T C} (hy : d.Lit y) (h : Row.Match a.U A B) (x : W R (A+B)) :
    W.lpr h (W.ten x y) = W.ten (W.pr h x) y := by
  obtain ⟨_, _, _, hz, rfl⟩ := hy.seed_pr
  rw [W.ten_pr', W.ten_pr', W.lpr_rpr, hz.lpr_ten]

theorem Lit.le_lres_ten {y : W T C} (hy : d.Lit y) (h : Row.Match a.U A B) (x : W R (A+B)) :
    W.ten (W.res h x) y ≤ W.lres h (W.ten x y) := by
  obtain ⟨_, _, _, hz, rfl⟩ := hy.seed_pr
  rw [W.ten_pr', W.ten_pr', ← hz.lres_ten]
  exact W.rpr_lres _ _ _

variable (d)
include d

theorem lpr_ten_le (h : Row.Match a.U A B) (x : W R (A+B)) (y : W T C) :
    W.lpr h (W.ten x y) ≤ W.ten (W.pr h x) y := by
  obtain ⟨_, _, _, hz, rfl⟩ := d.cover y
  rw [W.ten_res', W.ten_res', ← hz.lpr_ten]
  exact W.lpr_rres _ _ _

theorem le_lres_ten (h : Row.Match a.U A B) (x : W R (A+B)) (y : W T C) :
    W.ten (W.res h x) y ≤ W.lres h (W.ten x y) := by
  obtain ⟨_, _, _, hz, rfl⟩ := d.cover y
  rw [W.ten_res', W.ten_res', W.lres_rres]
  exact W.rres_mono _ (hz.le_lres_ten _ _)

end

/-! ### Closure and calibration -/

variable [p.Valid]

theorem Shade.good {x : W R A} {u : P.T R A} (hx : d.Shade x u) : p.Good u := by
  obtain ⟨_, h, _, hz, _, rfl⟩ := hx
  exact p.good_fst h (p.good_of_gen hz)

theorem Seed.ten {x : W R A} {y : W T B} (hx : d.Seed x) (hy : d.Seed y) :
    d.Seed (W.ten x y) := by
  obtain ⟨_, hu, rfl⟩ := hx
  obtain ⟨_, hv, rfl⟩ := hy
  exact ⟨_, p.gen_ten hu hv, (d.rep_ten hu hv).symm⟩

theorem Seed.act {x : W R A} (hx : d.Seed x) (g : Change a A B) :
    d.Seed (W.act g x) := by
  obtain ⟨_, hu, rfl⟩ := hx
  exact ⟨_, p.gen_act g hu, (d.rep_act g hu).symm⟩

variable (d)

theorem seed_zero (R A) : d.Seed (0 : W R A) := ⟨_, p.gen_o _ _, (d.rep_o _ _).symm⟩

theorem shade_push {m : Mat a B A} (h : m.Cover) {u : P.T R A} (hu : p.Gen u) :
    d.Shade (W.push h (d.rep u)) (P.post m u) := by
  have h₁ := p.gen_o R B
  have h₂ := p.gen_sum h.frac h₁ hu
  refine ⟨_, h.frac, _, p.gen_act (.complete m h.sec) h₂, ?_, ?_⟩
  · rw [d.rep_act _ h₂, d.rep_sum h.frac h₁ hu, d.rep_o]
    rfl
  · exact (P.post_fst_complete _ _ h.section_eq _ _).symm

variable [WAlgebra W]

theorem shade {u : P.T R A} (hu : p.Gen u) : d.Shade (d.rep u) u := by
  have r := d.shade_push Mat.cover_one hu
  rwa [W.push_one, P.post_one] at r

theorem calib_rep {u : P.T R A} (hu : p.Gen u) : d.init.v (d.rep u) = p.v u :=
  (d.shade hu).calib

variable {d}

theorem Seed.lit {x : W R A} (hx : d.Seed x) : d.Lit x := by
  obtain ⟨_, hu, rfl⟩ := hx
  exact (d.shade hu).lit

namespace Shade

theorem push {x : W R A} {u : P.T R A} (hx : d.Shade x u) {m : Mat a B A} (h : m.Cover) :
    d.Shade (W.push h x) (P.post m u) := by
  obtain ⟨_, k, z, hz, rfl, rfl⟩ := hx
  have r := d.shade_push (h.mul (Mat.cover_fst k)) hz
  rwa [W.push_mul h (Mat.cover_fst k), W.push_fst, P.post_mul] at r

theorem act {x : W R A} {u : P.T R A} (hx : d.Shade x u) (g : Change a A B) :
    d.Shade (W.act g x) (P.act g u) := by
  rw [← W.push_hom]
  exact hx.push _

theorem pr {x : W R (A+B)} {u : P.T R (A+B)} (hx : d.Shade x u) (h : Row.Match a.U A B) :
    d.Shade (W.pr h x) (P.post (Mat.fst a A B) u) := by
  rw [← W.push_fst]
  exact hx.push _

theorem shift {x : W R A} {u : P.T R A} (hx : d.Shade x u) (s : ℝ) :
    d.Shade (HeckeWeil.AR.shift x s) (P.shift u s) := by
  rw [← WAlgebra.act_token]
  exact hx.act _

theorem perm {x : W R A} {u : P.T R A} (hx : d.Shade x u) (e : Row.Iso A B) :
    d.Shade (W.perm e x) (P.post (Mat.perm a e) u) :=
  hx.act _

theorem sum {x : W R A} {y : W R B} {u : P.T R A} {v : P.T R B}
    (hx : d.Shade x u) (hy : d.Shade y v) (h : Row.Match a.U A B) :
    d.Shade (W.sum h x y) (P.sum u v) := by
  obtain ⟨_, j, _, hz, rfl, rfl⟩ := hx
  obtain ⟨_, k, _, hz', rfl, rfl⟩ := hy
  have l := j.left.symm.trans (h.trans k.left)
  have r := d.shade_push ((Mat.cover_fst j).block (Mat.cover_fst k) l) (p.gen_sum l hz hz')
  rwa [d.rep_sum l hz hz', W.push_block (Mat.cover_fst j) (Mat.cover_fst k) l h,
    W.push_fst, W.push_fst, P.post_block_sum] at r

theorem overlap {x : W R (A+C)} {y : W R (B+C)} {u : P.T R (A+C)} {v : P.T R (B+C)}
    (hx : d.Shade x u) (hy : d.Shade y v) (h : Row.Match a.U A C) (k : Row.Match a.U B C) :
    d.Shade (W.overlap h k x y) (P.overlap u v) := by
  rw [← P.post_overlap_sum]
  exact (hx.sum hy _).push _

theorem sup {x y : W R A} {u v : P.T R A} (hx : d.Shade x u) (hy : d.Shade y v) :
    d.Shade (x ⊔ y) (u ⊔ v) := by
  have r := ((hx.sum hy (.refl _)).act (.shear 1)).pr (.refl _)
  rwa [W.pr_shear, Panel.act, ← P.post_mul, Change.shear_hom, Mat.fst_mul_pair,
    P.post_copair_sum, P.post_one, P.post_one] at r

private theorem ten_gen {x : W R A} {u : P.T R A} (hx : d.Shade x u)
    {v : P.T T B} (hv : p.Gen v) : d.Shade (W.ten x (d.rep v)) (P.ten u v) := by
  obtain ⟨D, h, z, hz, rfl, rfl⟩ := hx
  rw [← (d.seed hv).lpr_ten, P.ten_post_left, ← Mat.grid_sumProd_fst,
    P.post_mul, ← d.rep_ten hz hv]
  exact ((d.shade (p.gen_ten hz hv)).perm _).pr _

theorem ten {x : W R A} {y : W T B} {u : P.T R A} {v : P.T T B}
    (hx : d.Shade x u) (hy : d.Shade y v) : d.Shade (W.ten x y) (P.ten u v) := by
  obtain ⟨_, _, _, hz, rfl, rfl⟩ := hy
  rw [W.ten_pr', P.ten_post_right, ← Mat.grid_prodSum_fst, P.post_mul]
  exact ((hx.ten_gen hz).perm _).pr _

end Shade

theorem Lit.pr {x : W R (A+B)} (hx : d.Lit x) (h : Row.Match a.U A B) :
    d.Lit (W.pr h x) := by
  obtain ⟨_, hxu⟩ := hx
  exact (hxu.pr h).lit

theorem Lit.sup {x y : W R A} (hx : d.Lit x) (hy : d.Lit y) : d.Lit (x ⊔ y) := by
  obtain ⟨_, hxu⟩ := hx
  obtain ⟨_, hyv⟩ := hy
  exact (hxu.sup hyv).lit

theorem Lit.init_ten {x : W R A} {y : W T B} (hx : d.Lit x) (hy : d.Lit y) :
    d.init.v (W.ten x y) = d.init.v x + d.init.v y := by
  obtain ⟨_, hxu⟩ := hx
  obtain ⟨_, hyv⟩ := hy
  rw [(hxu.ten hyv).calib, hxu.calib, hyv.calib]
  exact p.v_ten hxu.good hyv.good

end Paint.Presentation

end OAI.NumberTheory.BSD.C02
