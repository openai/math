module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Series.Exact.Bessel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Series.Outcomes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Series.Double

/-!
# Detection at nearly full rank
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

open SharedCat Filter
attribute [local instance] Abelian.hasFiniteBiproducts

variable {I : Type} {R : Type*} [Ring R] {σ : Supports I R}
variable {C : Type*} [Category* C] [Abelian C]
variable {X Y Z : C} {A : Act σ X} {B : Act σ Y}

namespace Series

open Polar
open scoped BigOperators Topology

/-- Detection on a sequence of cuts approaching full rank. -/
def Near (S : Series σ) {t : Stats C} (w : Bank t X) (A : Act σ X) (j : ℤ) : Prop :=
  ∃ (δ M : ℝ), 0 < δ ∧ ∃ (U : ℕ → Subobject X),
    Tendsto (fun l => t.r.size (U l)) atTop (𝓝 (t.r X)) ∧
    ∀ l, A.Inv ∅ (U l) ∧ w.h.one (U l) ≤ M ∧ δ ≤ S.f t.e (A.quot (U l)) j

/-! ### Markov -/

section
variable {Ω : Type} [Fintype Ω]
open scoped Classical

private def chance (P : Ω → Prop) : ℝ := 𝔼 x, if P x then 1 else 0

private lemma roll {P : Ω → Prop} {g : Ω → ℝ} (ng : ∀ x, 0 ≤ g x)
    {c : ℝ} (h : 𝔼 x, g x < c * chance P) : ∃ x, P x ∧ g x < c := by
  by_contra! k
  refine h.not_ge ?_
  rw [chance, Finset.mul_expect]
  exact Finset.expect_le_expect fun x _ => by split <;> simp [*]

private lemma retain {u M : ℝ} (pos : 0 < u) (m : 0 < M) (K : ℝ) :
    ∃ H δ : ℝ, 0 < δ ∧ ∀ {Ω : Type} [Fintype Ω] [Nonempty Ω] (f g : Ω → ℝ),
      (∀ x, f x ≤ M) → (∀ x, 0 ≤ g x) → (u ≤ 𝔼 x, f x) → (𝔼 x, g x) ≤ K →
        δ ≤ chance (fun x => u/2 ≤ f x ∧ g x ≤ H) := by
  obtain ⟨a,p,e⟩ : ∃ a : ℝ, 0 < a ∧ a * K ≤ u/4 := by
    obtain ⟨c,-,cp,l⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
    obtain ⟨n,b⟩ := ((l.mul_const K).eventually
      (ge_mem_nhds (show 0 * K < u/4 by rw [zero_mul]; positivity))).exists
    exact ⟨_, cp n, b⟩
  refine ⟨M/a, (u/4)/M, by positivity, ?_⟩
  intro Ω _ _ f g mf ng low high
  let P : Ω → Prop := fun x => u/2 ≤ f x ∧ g x ≤ M/a
  have b x : f x ≤ u/2 + a*g x + M * (@ite ℝ (P x) (Classical.propDecidable _) 1 0) := by
    have := mul_nonneg p.le (ng x)
    unfold P; split
    · linarith [mf x]
    · rename_i h; push Not at h
      by_cases e : u/2 ≤ f x
      · linarith [mf x, (div_lt_iff₀ p).mp (h e)]
      · linarith
  have v := low.trans (Finset.expect_le_expect fun x _ => b x)
  rw [Finset.expect_add_distrib,Finset.expect_add_distrib,Fintype.expect_const,
    ← Finset.mul_expect, ← Finset.mul_expect] at v
  change u ≤ _ + M * chance P at v
  change _ ≤ chance P
  rw [div_le_iff₀ m]
  linarith [mul_le_mul_of_nonneg_left high p.le]

end

/-! ### Grades near full rank -/

namespace Exact

variable {S : Series σ} {t : Stats C} [Uncountable I] [S.Bond C]

section

variable (ex : S.Exact t.r A) (one : t.r X = 1) (w : Bank t X)
include ex one

private lemma close (i j : ℤ) (a : Profile) (p : 0 < (a.n : ℝ)) {u K : ℝ}
    (pos : 0 < u)
    (freq : ∃ᶠ b in fresh I, S.profile b i = a ∧
      a.n * u ≤ S.f t.e (S.co b A i) j ∧
      ∀ c, w.h.val (S.row b X i) (S.probe b A i c) ≤ a.n * K) :
    ∃ H : ℝ, ∀ ε : ℝ, 0 < ε →
      ∃ U V, A.Inv ∅ U ∧ A.Inv ∅ V ∧ U ≤ V ∧
        t.r.size U = t.r.size V ∧ 1 - t.r.size V < ε ∧
        w.h.one U ≤ H ∧ w.h.one V ≤ H ∧ u/2 ≤ S.f t.e (A.grade U V) j := by
  obtain ⟨L,l,bessel⟩ := ex.bessel_one w j (u/4) (by positivity)
  obtain ⟨H,δ,dp,h⟩ := retain pos (show 0 < u/4 + L by positivity)
    (2 * (K + 10 + w.h.offset))
  let ρ := (u/4)/(L+1)
  have rp : 0 < ρ := by unfold ρ; positivity
  refine ⟨H,fun ε ep => ?_⟩
  obtain ⟨d,hd⟩ := (Polar.decay.eventually (gt_mem_nhds
    (show 0 < ρ * ε * δ by positivity))).exists
  obtain ⟨G,data⟩ := ex.sample (one.symm ▸ zero_lt_one) freq d
  have common : G.Common i a := fun l => (data l).1
  have := common.nonempty p
  let U := G.graded i .bd
  let V := G.graded i .cyc
  let r x := t.r.size (V x)
  let f x := S.f t.e (A.grade (U x) (V x)) j
  let g x := (w.h.one (U x) + w.h.offset) + (w.h.one (V x) + w.h.offset)
  have nr x : 0 ≤ r x := t.r.size_nonneg _
  have mr x : r x ≤ 1 := (t.size_le _).trans_eq one
  have b x : f x ≤ u/4 + L * r x :=
    bessel (w.self (.unit C)) (A.eqv_id _) (G.graded_inv ..) (G.graded_inv ..)
      (G.graded_le i x)
  have pr : δ ≤ chance fun x => u/2 ≤ f x ∧ g x ≤ H := by
    apply h
    · intro x; linarith [b x,mul_le_mul_of_nonneg_left (mr x) l]
    · intro x; unfold g; linarith [w.h.one_bound (U x),w.h.one_bound (V x)]
    · exact common.gain p j (fun l => (data l).2.1)
    · unfold g
      simp only [Finset.expect_add_distrib,Fintype.expect_const]
      have k c := common.height p one w.h c (fun l => (data l).2.2 c)
      linarith [k .bd,k .cyc]
  obtain ⟨x,⟨fx,gx⟩,tx⟩ := roll (fun x => mul_nonneg (nr x) (sub_nonneg.mpr (mr x)))
    (((common.tilt p one .cyc).trans_lt hd).trans_le
      (mul_le_mul_of_nonneg_left pr (by positivity)))
  have k : ρ ≤ r x := (div_le_iff₀ (by positivity : 0 < L+1)).mpr (by linarith [b x,nr x])
  have e : 1 - r x < ε := lt_of_mul_lt_mul_left
    (tx.trans_le (mul_le_mul_of_nonneg_right k ep.le)) (nr x)
  refine ⟨U x,V x,G.graded_inv ..,G.graded_inv ..,G.graded_le ..,
    common.equal_size x, e, ?_, ?_, fx⟩ <;>
    unfold g at gx <;>
    linarith [w.h.offset_nonneg,w.h.one_bound (U x),w.h.one_bound (V x)]

lemma near_of_inner (i j) {u : ℝ} (pos : 0 < u)
    (freq : ∃ᶠ b in fresh I, u ≤ S.f t.e (S.co b A i) j) :
    S.Near w A j ∨ S.Near w A (j-1) := by
  let h b c := w.h.val (S.row b X i) (S.probe b A i c)
  obtain ⟨⟨a,N⟩,fq⟩ : ∃ z : Profile × ℕ, ∃ᶠ b in fresh I,
      S.profile b i = z.1 ∧ u ≤ S.f t.e (S.co b A i) j ∧ ∀ c, h b c ≤ z.2 := by
    refine frequently_countable (freq.mono fun b k => ?_)
    obtain ⟨N,n⟩ := exists_nat_gt (max (h b .bd) (h b .cyc))
    exact ⟨(_,N),rfl,k,fun | .bd => (max_le_iff.mp n.le).1 | .cyc => (max_le_iff.mp n.le).2⟩
  dsimp only at fq
  have p : 0 < (a.n : ℝ) := by
    rw [Nat.cast_pos]
    obtain ⟨b,⟨e,g,-⟩,v⟩ := (fq.and_eventually ex.valid.often).exists
    rw [← e]
    apply Nat.pos_of_ne_zero
    intro z
    have l := S.fExt_le t.e v i
    rw [show S.n b i = 0 from z, Nat.cast_zero, zero_mul,S.fExt_piece t.e v] at l
    exact (pos.trans_le g).ne (S.f_zero t.e (ex.co v i).valid (nonpos_iff_eq_zero.mp l) j).symm
  obtain ⟨H,k⟩ := ex.close one w i j a p (div_pos pos p) (K := N / (a.n : ℝ)) (by
    simpa only [mul_div_cancel₀ _ p.ne'] using fq)
  obtain ⟨ε,-,ep,g⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose U V iu iv le eq lt hu hv gain using fun n => k _ (ep n)
  have rv : Tendsto (fun n => t.r.size (V n)) atTop (𝓝 (t.r X)) := by
    have low := g.const_sub (t.r X)
    rw [sub_zero] at low
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds
      (fun n => by linarith [lt n]) (fun n => t.size_le _)
  have ru : Tendsto (fun n => t.r.size (U n)) atTop (𝓝 (t.r X)) := by simp_rw [eq]; exact rv
  let δ := u / (a.n : ℝ) / 4
  have dp : 0 < δ := by unfold δ; positivity
  have or : ∃ᶠ n in atTop,
      δ ≤ S.f t.e (A.quot (U n)) j ∨ δ ≤ S.f t.e (A.quot (V n)) (j-1) := by
    refine (Eventually.of_forall fun n => ?_).frequently
    by_contra! bad
    unfold δ at bad
    linarith [(ex.grade_quot (iu n) (iv n) (le n)).left j, gain n]
  rcases frequently_or_distrib.mp or with f|f
  · obtain ⟨φ,m,s⟩ := extraction_of_frequently_atTop f
    exact Or.inl ⟨δ,H,dp,U ∘ φ, ru.comp m.tendsto_atTop,fun n => ⟨iu _,hu _,s n⟩⟩
  · obtain ⟨φ,m,s⟩ := extraction_of_frequently_atTop f
    exact Or.inr ⟨δ,H,dp,V ∘ φ, rv.comp m.tendsto_atTop,fun n => ⟨iv _,hv _,s n⟩⟩

end

omit [Uncountable I] [S.Bond C] in
private lemma f_pos (ex : S.Exact t.r A) (j) (h : ¬ IsZero (S.coh A j)) :
    0 < S.f t.e A j := by
  contrapose! h
  apply t.faithful
  rwa [← (ex.finite j).ofReal, ENNReal.ofReal_eq_zero]

lemma near_of_double {W : RObj R C}
    (ex : S.Exact t.r (Act.full σ W)) (one : t.r W.X = 1) (w : Bank t W.X)
    (a b) (d : Disjoint a.s b.s) (i j) (h : ¬ IsZero (S.double W a b d i j)) :
    S.Near w (Act.full σ W) j ∨ S.Near w (Act.full σ W) (j-1) := by
  have v := ex.co (Act.valid_full _ _ a.s) i
  have pos := v.f_pos j (fun z => h (z.of_iso (S.doubleIso W a b d i j)))
  refine ex.near_of_inner one w i j pos (Eventually.frequently ?_)
  filter_upwards [fresh_avoid a.countable] with c dis
  obtain ⟨_,e⟩ := S.inner_compare W a c dis i
  exact (S.f_iso v.valid e j).le

lemma near_of_full (ex : S.Exact t.r A) (w : Bank t X)
    {U} (u : A.Inv ∅ U) (zero : t.r U.quot = 0)
    (j) (h : ¬ IsZero (S.coh (A.quot U) j)) : S.Near w A j :=
  ⟨_,_,(ex.quot u).f_pos j h, fun _ => U,
    (t.full_iff U).mp zero ▸ tendsto_const_nhds,
    fun _ => ⟨u,le_rfl,le_rfl⟩⟩

end Exact
end Series
end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
