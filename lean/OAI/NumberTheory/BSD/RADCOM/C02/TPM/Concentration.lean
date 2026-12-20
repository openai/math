module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Combinatorics.Hall.Finite

/-!
# A finite concentration argument

For TPM symmetrization we will average over random frames.
Use finite averages for ease of commuting with a mean.
-/

noncomputable section
open Finset
open scoped BigOperators

namespace OAI.NumberTheory.BSD.RADCOM.TPM

variable {E I : Type}

section Net

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A finite set of rotations (orthogonal transformations). Invariant
under right multiplication up to small operator norm error. -/
structure Mesh (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ε : ℝ) where
  I : Type
  [fin : Fintype I]
  [ne : Nonempty I]
  r : I → E →ₗᵢ[ℝ] E
  close (f : E →ₗᵢ[ℝ] E) :
    ∃ e : Equiv.Perm I, ∀ i x, dist (r i (f x)) (r (e i) x) ≤ ε * ‖x‖

def Packed (ε : ℝ) (r : I → E →ₗᵢ[ℝ] E) : Prop :=
  ∀ i j, (∀ x, dist (r i x) (r j x) ≤ ε * ‖x‖) → i = j

variable (E) [FiniteDimensional ℝ E] {ε : ℝ}

lemma max_packed (hε : 0 < ε) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (r : I → E →ₗᵢ[ℝ] E),
      Packed ε r ∧
        ∀ {J : Type} [Fintype J] (s : J → E →ₗᵢ[ℝ] E),
          Packed ε s → Fintype.card J ≤ Fintype.card I := by
  let S : Set ℕ := {n | ∃ (I : Type) (_ : Fintype I) (r : I → E →ₗᵢ[ℝ] E),
    Packed ε r ∧ n = Fintype.card I}
  have one : 1 ∈ S := ⟨Unit, inferInstance, fun _ => .id .., fun _ _ _ => rfl, by simp⟩
  suffices b : BddAbove S by
    obtain ⟨I,t,r,p,e⟩ := Nat.sSup_mem ⟨1,one⟩ b
    exact ⟨I,t,Fintype.card_pos_iff.mp (e ▸ le_csSup b one),
      r, p, fun {J} t s p => e ▸ le_csSup b ⟨J,t,s,p,rfl⟩⟩
  obtain ⟨N,hN,cov⟩ := Metric.totallyBounded_iff.mp
    (isCompact_closedBall (0 : E →L[ℝ] E) 1).totallyBounded _ (half_pos hε)
  let := hN.fintype
  use Fintype.card N
  rintro _ ⟨I,t,r,p,rfl⟩
  let f i := (r i).toContinuousLinearMap
  have h (i : I) : ∃ x : N, dist (f i) x.val ≤ ε / 2 := by
    have m : f i ∈ Metric.closedBall 0 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (r i).norm_toContinuousLinearMap_le
    obtain ⟨x,hx,d⟩ := Set.mem_iUnion₂.mp (cov m)
    exact ⟨⟨x,hx⟩, (Metric.mem_ball.mp d).le⟩
  choose g hg using h
  refine Fintype.card_le_of_injective g (fun i j e => p i j (fun x => ?_))
  have d : dist (f i) (f j) ≤ ε := by
    refine (dist_triangle_right _ _ (g i).val).trans ?_
    exact (add_le_add (hg i) (e.symm ▸ hg j)).trans_eq (add_halves _)
  rw [dist_eq_norm] at d ⊢
  exact ((f i - f j).le_opNorm x).trans (mul_le_mul_of_nonneg_right d (norm_nonneg _))

lemma Mesh.exists_mesh (hε : 0 < ε) : Nonempty (Mesh E ε) := by
  classical
  obtain ⟨I,t,n,r,p,m⟩ := max_packed E hε
  refine ⟨{ I := I, r := r, close := fun f => ?_ }⟩
  have surj : Function.Surjective f :=
    LinearMap.surjective_of_injective (f := f.toLinearMap) f.injective
  let F (i : I) := univ.filter fun j => ∀ x, dist (r i (f x)) (r j x) ≤ ε * ‖x‖
  suffices hall : ∀ s : Finset I, #s ≤ #(s.biUnion F) by
    obtain ⟨e,inj,h⟩ := (all_card_le_biUnion_card_iff_existsInjective' F).mp hall
    exact ⟨Equiv.ofBijective e (Finite.injective_iff_bijective.mp inj),
      fun i => (mem_filter.mp (h i)).2⟩
  intro s
  let c := (s.biUnion F)ᶜ
  have a (i : s) (j : c) : ¬ (∀ x, dist (r i (f x)) (r j x) ≤ ε * ‖x‖) :=
    fun h => mem_compl.mp j.property
      (mem_biUnion.mpr ⟨i, i.property, mem_filter.mpr ⟨mem_univ _, h⟩⟩)
  let r' : s ⊕ c → E →ₗᵢ[ℝ] E := Sum.elim (fun i => (r i).comp f) (fun j => r j)
  have p' : Packed ε r' := by
    rintro (i|i) (j|j) h
    · refine congrArg _ (Subtype.ext (p i j (fun x => ?_)))
      obtain ⟨y,rfl⟩ := surj x
      rw [f.norm_map]
      exact h y
    · exact (a i j h).elim
    · exact (a j i (fun x => by rw [dist_comm]; exact h x)).elim
    · exact congrArg _ (Subtype.ext (p i j h))
  have := m r' p'
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, card_compl] at this
  omega

end Net

attribute [local instance] Mesh.fin Mesh.ne

open scoped Classical

variable {m : ℕ}

def mismatch (x y : Fin m → I) : ℝ :=
  ∑ i, if x i = y i then 0 else 1

lemma mismatch_nonneg (x y : Fin m → I) : 0 ≤ mismatch x y :=
  sum_nonneg (fun i _ => by split <;> norm_num)

lemma mismatch_self (x : Fin m → I) : mismatch x x = 0 := by simp [mismatch]

lemma mismatch_tri (x y z : Fin m → I) :
    mismatch x z ≤ mismatch x y + mismatch y z := by
  rw [mismatch, mismatch, mismatch, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  split_ifs with a b c <;> first | contradiction | norm_num
  grind

abbrev cons (a : I) (x : Fin m → I) : Fin (m+1) → I := Fin.cons a x

lemma mismatch_cons (a b : I) (x y : Fin m → I) :
    mismatch (cons a x) (cons b y) = (if a = b then 0 else 1) + mismatch x y := by
  simp [mismatch, cons, Fin.sum_univ_succ]

variable [Fintype I]

lemma cons_expect (g : (Fin (m+1) → I) → ℝ) :
    𝔼 x, g x = 𝔼 a, 𝔼 y, g (cons a y) := by
  rw [← expect_product', univ_product_univ]
  exact (Fintype.expect_equiv (Fin.consEquiv (fun _ => I)) _ _ (fun _ => rfl)).symm

variable [Nonempty I]

lemma sq_dev (g : I → ℝ) :
    (𝔼 x, g x ^ 2) = (𝔼 x, g x)^2 + 𝔼 x, (g x - 𝔼 y, g y)^2 := by
  simp only [sub_sq, expect_add_distrib, expect_sub_distrib, ← expect_mul, ← mul_expect,
    Fintype.expect_const]
  ring

lemma var_unit (g : I → ℝ) {L : ℝ} (h : ∀ x y, g x - g y ≤ L) :
    (𝔼 x, g x ^ 2) ≤ (𝔼 x, g x)^2 + L^2 := by
  rw [sq_dev g]
  refine add_le_add le_rfl (expect_le univ_nonempty (fun x _ => sq_le_sq' ?_ ?_))
  · rw [neg_le_sub_iff_le_add]
    exact expect_le univ_nonempty fun y _ => sub_le_iff_le_add'.mp (h y x)
  · rw [sub_le_comm]
    exact le_expect univ_nonempty fun y _ => sub_le_comm.mp (h x y)

variable {L : ℝ}

lemma var_power (hL : 0 ≤ L) (g : (Fin m → I) → ℝ)
    (h : ∀ x y, g x - g y ≤ L * mismatch x y) :
    (𝔼 x, g x ^ 2) ≤ (𝔼 x, g x)^2 + m * L^2 := by
  induction m with
  | zero =>
    have e : g = (fun _ => g Fin.elim0) := funext fun _ => congrArg g (Subsingleton.elim ..)
    rw [e, Fintype.expect_const, Fintype.expect_const]
    simp
  | succ m ih =>
    let a i := 𝔼 x, g (cons i x)
    have ha : ∀ i j, a i - a j ≤ L := by
      intro i j
      rw [show a i - a j = _ from (expect_sub_distrib ..).symm]
      refine expect_le univ_nonempty fun x _ => (h ..).trans ?_
      rw [mismatch_cons, mismatch_self, add_zero]
      split <;> simp [hL]
    rw [cons_expect, cons_expect]
    calc
      _ ≤ 𝔼 i, (a i ^ 2 + m * L^2) := by
        refine expect_le_expect fun i _ => ih (fun x => g (cons i x)) fun x y => ?_
        simpa [mismatch_cons] using h (cons i x) (cons i y)
      _ ≤ _ := by
        rw [expect_add_distrib, Fintype.expect_const]
        refine (add_le_add (var_unit a ha) le_rfl).trans_eq ?_
        change _ = (𝔼 i, a i)^2 + _
        push_cast; ring

lemma smooth (hL : 0 ≤ L) {D : ℝ} (f : (Fin m → I) → ℝ)
    (h : ∀ x y, f x - f y ≤ L * mismatch x y + D) :
    ∃ g : (Fin m → I) → ℝ, (∀ x y, g x - g y ≤ L * mismatch x y) ∧ ∀ x, |f x - g x| ≤ D := by
  let g x := ⨅ z, f z + L * mismatch x z
  have le (x z) : g x ≤ f z + L * mismatch x z :=
    ciInf_le (Set.finite_range _).bddBelow z
  refine ⟨g, fun x y => sub_le_comm.mp (le_ciInf (fun z => ?_)), fun x => ?_⟩
  · rw [sub_le_iff_le_add]
    refine (le x z).trans ?_
    rw [add_assoc, add_comm (L * _), ← mul_add]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mismatch_tri ..) hL)
  · have nonneg : g x ≤ f x := by simpa [mismatch_self] using le x x
    rw [abs_of_nonneg (sub_nonneg.mpr nonneg), sub_le_comm]
    exact le_ciInf (fun y => by linarith [h x y])

lemma sq_expect (a : I → ℝ) : (𝔼 i, a i)^2 ≤ 𝔼 i, (a i)^2 := by
  simpa using expect_mul_sq_le_sq_mul_sq univ a (fun _ => 1)

/-- Bounded differences concentration for functions that are Hölder
with respect to normalized Hamming distance. -/
lemma center_power {n C : ℝ} (hn : 0 < n) (hm : (m:ℝ) = n^4)
    (hC : 0 ≤ C) (f : (Fin m → I) → ℝ)
    (h : ∀ x y, |f x - f y| ≤ C * (Real.sqrt (mismatch x y) / n^2)) :
    ∃ a, (𝔼 x, |f x - a|) ≤ C / n + C / n := by
  let L := C / n^3
  have hL : 0 ≤ L := by unfold L; positivity
  have h' (x y) : f x - f y ≤ L * mismatch x y + C / n := by
    refine ((le_abs_self _).trans (h x y)).trans ?_
    calc
      _ = L * (Real.sqrt (mismatch x y) * n) := by unfold L; field_simp
      _ ≤ L * (mismatch x y + n^2) := by
        refine mul_le_mul_of_nonneg_left ?_ hL
        nlinarith [sq_nonneg (Real.sqrt (mismatch x y) - n),
          Real.sq_sqrt (mismatch_nonneg x y)]
      _ = _ := by rw [mul_add]; congr 1; unfold L; field_simp
  obtain ⟨g,hg,dev⟩ := smooth hL f h'
  let a := 𝔼 x, g x
  use a
  refine (expect_le_expect (fun x _ => abs_sub_le _ (g x) a)).trans ?_
  rw [expect_add_distrib]
  refine add_le_add (expect_le univ_nonempty (fun x _ => dev x)) ?_
  refine le_of_sq_le_sq ((sq_expect _).trans ?_) (by positivity)
  simp only [sq_abs]
  have v := var_power hL g hg
  rw [sq_dev, add_le_add_iff_left, hm] at v
  exact v.trans_eq (by unfold L; field_simp)

public section

/-- Finite distribution on isometric frames in a high dimensional space.
Rotating a random frame makes little difference to any fixed test. -/
structure FrameLot (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ε : ℝ) where
  F : Type
  [group : NormedAddCommGroup F]
  [inner : InnerProductSpace ℝ F]
  [fin : FiniteDimensional ℝ F]
  J : Type
  [fintype : Fintype J]
  [ne : Nonempty J]
  frame : J → E →ₗᵢ[ℝ] F
  estimate (f : E →ₗᵢ[ℝ] E) (g : (E →ₗᵢ[ℝ] F) → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ r s δ, 0 ≤ δ → (∀ x, dist (r x) (s x) ≤ δ * ‖x‖) → |g r - g s| ≤ δ * C) :
    (𝔼 j, |g ((frame j).comp f) - g (frame j)|) ≤ ε * C

attribute [instance] FrameLot.group FrameLot.inner FrameLot.fin FrameLot.fintype FrameLot.ne

end

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Mesh

variable {n : ℝ} (M : Mesh E (1/n)) (hn : 0 < n) (hm : (m:ℝ) = n^4)

def frame (a : Fin m → M.I) :
    E →ₗᵢ[ℝ] PiLp 2 (fun _ : Fin m => E) where
  toFun x := WithLp.toLp 2 (fun i => (n^2)⁻¹ • M.r (a i) x)
  map_add' x y := PiLp.ext fun i => by simp [smul_add]
  map_smul' r x := PiLp.ext fun i => by simp; exact smul_comm ..
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
    simp [norm_smul, hm]
    field_simp

lemma frame_dist (a b) (x y : E) :
    dist (M.frame hn hm a x) (M.frame hn hm b y) ^ 2 =
      (n^4)⁻¹ * ∑ i, dist (M.r (a i) x) (M.r (b i) y) ^ 2 := by
  rw [PiLp.dist_sq_eq_of_L2, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  change dist ((n^2)⁻¹ • _) ((n^2)⁻¹ • _) ^ 2 = _
  rw [dist_smul₀, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, ← pow_mul]

lemma frame_near (f : E →ₗᵢ[ℝ] E) : ∃ e : Equiv.Perm (Fin m → M.I), ∀ a x,
    dist ((M.frame hn hm a).comp f x) (M.frame hn hm (e a) x) ≤ 1 / n * ‖x‖ := by
  obtain ⟨e,h⟩ := M.close f
  refine ⟨Equiv.piCongrRight (fun _ => e), fun a x => le_of_sq_le_sq ?_ (by positivity)⟩
  change dist (M.frame hn hm a (f x)) _ ^ 2 ≤ _
  rw [frame_dist]
  refine (mul_le_mul_of_nonneg_left
    (sum_le_sum (fun i _ => pow_le_pow_left₀ dist_nonneg (h (a i) x) _))
    (by positivity)).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hm, inv_mul_cancel_left₀]
  positivity

lemma frame_mismatch (a b) (x) :
    dist (M.frame hn hm a x) (M.frame hn hm b x) ≤
      (Real.sqrt (mismatch a b) / n^2 * 2) * ‖x‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [frame_dist, mul_assoc, mul_pow, div_pow, Real.sq_sqrt (mismatch_nonneg a b),
    ← pow_mul, div_eq_inv_mul (mismatch _ _), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mismatch, sum_mul]
  refine sum_le_sum fun i _ => ?_
  split
  · rename_i h; simp [h]
  rw [one_mul, two_mul]
  exact pow_le_pow_left₀ dist_nonneg ((dist_le_norm_add_norm ..).trans_eq (by simp)) _

include M hn hm in
lemma lot [FiniteDimensional ℝ E] {ε : ℝ} (h : 9 / n ≤ ε) : Nonempty (FrameLot E ε) := by
  let r := M.frame hn hm
  refine ⟨{ F := _, J := _, frame := r, estimate := ?_ }⟩
  intro f g C hC hg
  obtain ⟨e, he⟩ := M.frame_near hn hm f
  obtain ⟨c, hc⟩ := center_power hn hm (C := 2 * C) (by positivity) (g ∘ r)
    (fun a b => (hg _ _ _ (by positivity) (M.frame_mismatch hn hm a b)).trans_eq (by ring))
  calc
    _ ≤ 𝔼 i, (1/n * C + (|g (r (e i)) - c| + |g (r i) - c|)) := by
      refine expect_le_expect fun i _ => (abs_sub_le ..).trans
        (add_le_add (hg _ _ _ (by positivity) (he i)) ?_)
      rw [abs_sub_comm (g (r i)) c]
      exact abs_sub_le ..
    _ ≤ 9 / n * C := by
      rw [expect_add_distrib, Fintype.expect_const, expect_add_distrib,
        Fintype.expect_equiv e _ (fun i => |g (r i) - c|) (fun _ => rfl)]
      exact (add_le_add le_rfl (add_le_add hc hc)).trans_eq (by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_right h hC

end Mesh

public lemma FrameLot.exists_lot (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ε : ℝ} (h : 0 < ε) : Nonempty (FrameLot E ε) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (9 / ε)
  have hn' : 0 < (n:ℝ) := lt_trans (by positivity) hn
  obtain ⟨M⟩ := Mesh.exists_mesh E (one_div_pos.mpr hn')
  exact M.lot (m := n^4) hn' (by push_cast; rfl)
    ((div_lt_iff₀' hn').mpr ((div_lt_iff₀ h).mp hn)).le

end OAI.NumberTheory.BSD.RADCOM.TPM
