module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.SmoothPage.Bind

/-!
## Patching high-cusp primitives

For D ≥ 4: if each marking admits a periodic primitive that is compatible with
the basic upper shear by D, the class comes from compact supports.

-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate Matrix Module Function Set Metric Filter
open scoped Topology ContDiff

noncomputable section

namespace BSD.P6.Esis
namespace SmoothPage

open Pennant Edge

variable {D t : ℕ} {X : Type} [TopologicalSpace X] {B : Scene X}
variable (b : Book D t B) {α β : B.Form} {M N : Label D} {x : Plane t}
variable {f g : (flat t).Form} {z : ℂ}

open Sector

def spire (a : ℝ) : Set ℂ := {z | a < z.im}

lemma spire_pos (hz : z ∈ spire 1) : 0 < z.im := lt_trans zero_lt_one hz

lemma spire_three (hz : z ∈ spire 3) : z ∈ spire 1 :=
  lt_trans (show (1:ℝ) < 3 by norm_num) hz

lemma spire_upper {γ : Mob} (hz : z ∈ spire 1) (hm : mz γ z ∈ spire 1) :
    γ 1 0 = 0 := by
  by_contra hc
  have hc2 : (1:ℝ) ≤ (γ 1 0 : ℝ)^2 := by
    have low : 1 ≤ |γ 1 0| := Int.add_one_le_iff.mpr (abs_pos.mpr hc)
    rw [← sq_abs]
    exact one_le_pow₀ (by exact_mod_cast low)
  exact (action_bound (spire_pos hz) γ).not_gt
    (one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le hm hz.le) hc2)

lemma upper_im {γ : Mob} (hc : γ 1 0 = 0) (z) :
    (mz γ z).im = z.im := by
  simp [mz_upper hc]


lemma upper_tag_self (hD : 4 ≤ D) {γ : Mob} (hc : γ 1 0 = 0) (he : tag γ M = M) :
    ∃ k : ℤ, γ = up (D * k) := by
  simp [tag] at he
  have r := congrArg Units.val he
  have w (i j : Fin 2) := congrArg (fun A => A i j) r
  have hd : (D : ℤ) ∣ γ 0 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by
    simpa using w 0 1)
  rcases upper hc with ⟨ha,hδ⟩ | ⟨ha,hδ⟩
  · obtain ⟨k,hk⟩ := hd
    refine ⟨k,?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [up,ha,hδ,hc,hk]
  · have hm : (-1 : ZMod D) = 1 := by simpa [ha] using w 0 0
    have h2 : (D : ℤ) ∣ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by
      push_cast
      linear_combination -hm)
    have := Int.le_of_dvd (by decide : (0:ℤ) < 2) h2
    omega

lemma tag_big (M : Label D) (k : ℤ) : tag (up (D*k)) M = M := by
  have e : red D (up (D*k)) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [up]
  simp [tag,e]

lemma region_overlap {a : ℝ} (h : (region b M (spire 1) ∩ region b N (spire 1)).Nonempty)
    (ha : 1 ≤ a) :
    region b M (spire a) ⊆ region b N (spire a) := by
  obtain ⟨_,⟨x,hx,rfl⟩,y,hy,e⟩ := h
  obtain ⟨γ,n,rfl,rfl⟩ := b.trans (spire_pos hx) (spire_pos hy) e.symm
  have hc : γ 1 0 = 0 := spire_upper hx hy
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨move γ z,?_,b.switch γ M z (spire_pos (lt_of_le_of_lt ha hz))⟩
  change a < (mz γ z.1).im
  rwa [upper_im hc]

private def strip (D : ℕ) : Set ℂ :=
  {z | 0 ≤ z.re ∧ z.re ≤ D ∧ 2 ≤ z.im}

private lemma strip_sub : strip D ⊆ spire 1 :=
  fun _ hz => lt_of_lt_of_le (by norm_num) hz.2.2

private lemma strip_reduce [NeZero D] (M : Label D) (hx : 2 ≤ x.1.im) :
    b.ch M x ∈ region b M (strip D) := by
  have hp : (0:ℝ) < D := by exact_mod_cast NeZero.pos D
  obtain ⟨k,hk⟩ := existsUnique_sub_zsmul_mem_Ico hp x.1.re 0
  have he := b.switch (up (D * -k)) M x (by linarith)
  rw [tag_big] at he
  refine ⟨_,?_,he⟩
  change mz (up (D * -k)) x.1 ∈ strip D
  have h := hk.1
  simp only [zsmul_eq_mul, zero_add] at h
  simp [strip,mz_up,mul_comm (D : ℝ),← sub_eq_add_neg, h.1, h.2.le, hx]

open Complex in
private lemma closed_strip (M) : IsClosed (region b M (strip D)) := by
  refine closed_region b M (fun z hz => spire_pos (strip_sub hz)) (fun H => ?_)
  have e : strip D ∩ {z | z.im ≤ H} = (Icc 0 D ×ℂ Icc 2 H) := by
    ext; simp [strip,mem_reProdIm,and_assoc]
  rw [e]
  exact isCompact_Icc.reProdIm isCompact_Icc

/-! Invariance under one shear gives invariance under its powers. -/

def Keeps (f : (flat t).Form) (γ : Mob) : Prop :=
  ∀ x, 0 < x.1.im → (flat t).pull (flat t) (move γ) f x = f x

lemma keeps_one (f : (flat t).Form) : Keeps f 1 := fun _ _ => by
  rw [show move 1 = (fun x : Plane t => x) from funext move_one,Stage.pull_id]

lemma Keeps.mul {γ δ} (h : Keeps f γ) (k : Keeps f δ) : Keeps f (γ*δ) := by
  intro x hx
  have e : move (γ*δ) =ᶠ[𝓝 x] (fun y => move γ (move δ y)) :=
    (near_high hx).mono fun _ h => move_mul _ _ h
  rw [Stage.pull_congr _ _ e,
    ← (move_smoothAt δ hx).pull_pull (move_smoothAt γ (move_pos δ hx)),
    Stage.pull_eq _ _ (h _ (move_pos δ hx)), k _ hx]

lemma Keeps.inv {γ} (h : Keeps f γ) : Keeps f γ⁻¹ := by
  intro x hx
  rw [← Stage.pull_eq (flat t) (flat t) (h _ (move_pos γ⁻¹ hx))]
  simpa only [inv_inv] using (move_iso γ⁻¹ hx).pull_left f

lemma up_add (a k : ℤ) : up (a+k) = up a * up k := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [up,Matrix.mul_apply, Fin.sum_univ_two,add_comm]

lemma Keeps.big (h : Keeps f (up D)) (k : ℤ) : Keeps f (up (D*k)) := by
  induction k using Int.induction_on with
  | zero =>
    rw [mul_zero,show up 0 = 1 by
      ext i j; fin_cases i <;> fin_cases j <;> simp [up]]
    exact keeps_one _
  | succ k ih => rw [mul_add,mul_one,up_add]; exact ih.mul h
  | pred k ih =>
    rw [sub_eq_add_neg,mul_add,mul_neg_one,up_add,← inv_up]
    exact ih.mul h.inv

lemma bind_spire [NeZero D] (hD : 4 ≤ D)
    (hn : Nice f) (per : Periodic f) (keep : Keeps f (up D))
    (df : ∀ x, 0 < x.1.im → (flat t).d f x = b.pull M α x) :
    ∃ β, (∀ q, B.Good β q) ∧ B.supp β ⊆ region b M (spire 1) ∧
      ∀ q ∈ region b M (spire 3), B.d β q = α q := by
  let u (z : ℂ) := Real.smoothTransition (z.im-2)
  have hu : ContDiff ℝ ∞ u := Real.smoothTransition.contDiff.comp
    (Complex.imCLM.contDiff.sub contDiff_const)
  obtain ⟨β,hβ,supp,eqn,_⟩ := bind_cut b (M := M) (fun _ => spire_pos)
    (isOpen_lt continuous_const Complex.continuous_im) hn per hu (by
      intro γ e x hx hm
      have hc := spire_upper hx hm
      refine ⟨by simp [u,upper_im hc], ?_⟩
      obtain ⟨k,rfl⟩ := upper_tag_self hD hc e
      exact keep.big k x (spire_pos hx)) (closed_strip b M) (region_mono b M strip_sub)
    (fun x _ h => Real.smoothTransition.zero_of_nonpos
      (sub_nonpos.mpr (le_of_not_ge fun hx => h (strip_reduce b M hx))))
  refine ⟨β,hβ,supp,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have hp := spire_pos (spire_three hx)
  rw [← b.pull_eq_iff M hp, eqn x (spire_three hx), df x hp]
  filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hx)] with z hz
  exact Real.smoothTransition.one_of_one_le (by linarith)

lemma compact_of_spires [NeZero D] (hD : 4 ≤ D)
    (prim : ∀ M, ∃ f, Nice f ∧ Periodic f ∧ Keeps f (up D) ∧
      ∀ x, 0 < x.1.im → (flat t).d f x = b.pull M α x) :
    ∃ β : B.Form, (∀ q, B.Good β q) ∧ IsCompact (B.supp (α - B.d β)) := by
  classical
  have patches (M) := (prim M).elim fun _ h =>
    bind_spire b hD h.1 h.2.1 h.2.2.1 h.2.2.2
  choose β hβ supp d using patches
  let areas := range (fun M => region b M (spire 1))
  let : Fintype areas := (finite_range _).fintype
  choose rep hrep using fun R : areas => R.prop
  refine ⟨∑ R, β (rep R), fun q => B.good_sum (fun _ _ => hβ _ q), ?_⟩
  rw [b.compact_iff]
  intro M
  let R : areas := ⟨_,M,rfl⟩
  filter_upwards [tendsto_comap.eventually (eventually_gt_atTop 3)] with z hz v
  let q := b.ch M (z,v)
  have qR : q ∈ R.val := mem_region b M (x := (z,v)) (spire_three hz)
  rw [b.pull_eq_zero _ (x := (z,v)) (spire_pos (spire_three hz)),
    Pi.sub_apply, map_sum, Finset.sum_apply, Finset.sum_eq_single R]
  · rw [d, sub_self]
    have overlap : (region b M (spire 1) ∩ region b (rep R) (spire 1)).Nonempty :=
      ⟨q,qR, (hrep R).ge qR⟩
    exact region_overlap b overlap (by norm_num) (mem_region b M hz)
  · intro S _ ne
    apply B.eq_zero_of_notMem_supp
    intro h
    have qS := supp (rep S) (B.supp_d _ h)
    apply ne
    apply Subtype.ext
    rw [← hrep S]
    change region b (rep S) (spire 1) = region b M (spire 1)
    exact Subset.antisymm (region_overlap b ⟨q,qS,qR⟩ le_rfl)
      (region_overlap b ⟨q,qR,qS⟩ le_rfl)
  · simp

end SmoothPage
end BSD.P6.Esis

end
end OAI.NumberTheory.BirchSwinnertonDyer
