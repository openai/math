module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Limits

/-!
# Maximizing over full-rank cuts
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

open scoped Topology

namespace Series

variable {S : Series σ} {t : Stats C}

lemma Exact.bounded_quot [Uncountable I] [S.Bond C] (ex : S.Exact t.r A)
    (w : Bank t X) (j) :
    ∃ K, ∀ U, A.Inv ∅ U → S.f t.e (A.quot U) j ≤ K := by
  obtain ⟨K,-,b⟩ := ex.bessel_one w j 1 zero_lt_one
  refine ⟨1 + K * t.r.size (⊤ : Subobject X), fun U u => ?_⟩
  rw [← S.f_grade_top t.e ex.valid u]
  exact b (w.self (.unit C)) (A.eqv_id _) u .top le_top

structure Peak (S : Series σ) (w : Bank t X) (A : Act σ X) (j : ℤ) (c : ℝ) : Prop where
  ex : S.Exact t.r A
  one : t.r X = 1
  pos : 0 < c
  small : c ≤ 1

namespace Peak

variable {w : Bank t X} {j : ℤ} {c : ℝ} {U V : Subobject X}
variable (p : S.Peak w A j c)

def gain (_p : S.Peak w A j c) (U) := S.f t.e (A.quot U) j - c * w.h.one U

def Guard (b d : ℝ) : Prop :=
  ∀ U, A.Inv ∅ U → t.r U.quot ≤ d → p.gain U ≤ b

def high := {b | ∃ d : ℝ, 0 < d ∧ p.Guard b d}

/-- Limiting supremum. -/
def M : ℝ := sInf p.high

lemma lower : BddBelow p.high := by
  use p.gain ⊤
  rintro _ ⟨d,h,g⟩
  exact g ⊤ .top (by rw [t.r_quot,t.r.size_top,sub_self]; exact h.le)

lemma approx {d ε : ℝ} (hd : 0 < d) (he : 0 < ε) :
    ∃ U, A.Inv ∅ U ∧ t.r U.quot ≤ d ∧ p.M - ε ≤ p.gain U := by
  by_contra! h
  exact (sub_lt_self p.M he).not_ge (csInf_le p.lower ⟨d,hd,fun U u k => (h U u k).le⟩)

variable [Uncountable I] [S.Bond C]

lemma bounded : p.high.Nonempty := by
  obtain ⟨K,m⟩ := p.ex.bounded_quot w j
  refine ⟨K + c * w.h.offset, 1, zero_lt_one, fun U u _ => ?_⟩
  unfold gain
  linarith [m U u,mul_le_mul_of_nonneg_left (w.h.one_bound U) p.pos.le]

lemma le_M (u : A.Inv ∅ U) (full : t.r U.quot = 0) : p.gain U ≤ p.M := by
  apply le_csInf p.bounded
  rintro b ⟨d,h,g⟩
  exact g U u (full.trans_le h.le)

private def e (n : ℕ) : ℝ := (1/2)^n

private lemma e_pos (n) : 0 < e n := by unfold e; positivity

private lemma e_le (n) : e n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

private lemma vanish : Tendsto e atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private structure Small (n : ℕ) (d : ℝ) : Prop where
  pos : 0 < d
  bound : d ≤ (e n / 2)^2
  guard : p.Guard (p.M + e n) (2*d)

private lemma widths : ∃ d, StrictAnti d ∧ ∀ n, p.Small n (d n) := by
  let P := {x : ℝ // 0 < x}
  have step (n : ℕ) (x : P) : ∃ y : P, y.val < x.val ∧ p.Small n y.val := by
    obtain ⟨b,⟨t,h,g⟩,le⟩ := exists_lt_of_csInf_lt p.bounded (lt_add_of_pos_right p.M (e_pos n))
    let r := min (x.val / 2) (min (t/2) ((e n / 2)^2))
    have k : 0 < r := by have := x.property; have := e_pos n; unfold r; positivity
    have ht : r ≤ t/2 := (min_le_right ..).trans (min_le_left ..)
    exact ⟨⟨r,k⟩,(min_le_left ..).trans_lt (half_lt_self x.property),
      k,(min_le_right ..).trans (min_le_right ..),fun U u hr =>
        (g U u (hr.trans (by change 2*r ≤ t; linarith))).trans le.le⟩
  choose next less ok using step
  let d : ℕ → P := Nat.rec ⟨1,zero_lt_one⟩ next
  exact ⟨fun n => (d (n+1)).val, strictAnti_nat_of_succ_lt fun n => less (n+1) (d (n+1)),
    fun n => ok n (d n)⟩

private lemma pair {n d} (k : p.Small n d)
    (u : A.Inv ∅ U) (v : A.Inv ∅ V)
    (du : t.r U.quot ≤ d) (dv : t.r V.quot ≤ d) :
    p.gain U + p.gain V ≤ p.M + e n + p.gain (U ⊔ V) + e n := by
  have g := k.guard _ (u.inf v)
    (by linarith [t.r_quot_add U V,t.r.nonneg (U ⊔ V).quot])
  have s : Real.sqrt d ≤ e n / 2 := Real.sqrt_le_iff.mpr ⟨(half_pos (e_pos n)).le,k.bound⟩
  have high := w.h.smooth (.unit X) U V (Real.sqrt_nonneg d) (by linarith [e_le n])
    (by
      rw [Real.sq_sqrt k.pos.le,p.one,mul_one]
      rw [t.r_quot] at dv
      linarith [(t.fin _).size_modular U V,t.size_le (U ⊔ V)])
  rw [p.one,mul_one] at high
  unfold gain Height.one at g ⊢
  linarith only [g,p.ex.quot_pair u v j,mul_le_mul_of_nonneg_left high p.pos.le,
    mul_le_mul p.small s (Real.sqrt_nonneg d) zero_le_one]

lemma height_bound {F : ℕ → Subobject X}
    (u : ∀ n, A.Inv ∅ (F n)) {L : ℝ} (k : ∀ n, L ≤ p.gain (F n)) :
    ∃ K : ℝ, ∀ n, w.h.one (F n) ≤ K := by
  obtain ⟨B,b⟩ := p.ex.bounded_quot w j
  exact ⟨(B-L)/c, fun n => (le_div_iff₀' p.pos).mpr (by
    unfold gain at k
    linarith [k n,b _ (u n)])⟩

private lemma tail {d} (ad : StrictAnti d) (k : ∀ n, p.Small n (d n))
    {F : ℕ → Subobject X}
    (u : ∀ n, A.Inv ∅ (F n)) (r : ∀ n, t.r (F n).quot ≤ d n)
    (b : ∀ n, p.M - e n ≤ p.gain (F n)) (l : ℕ) :
    ∃ V, (∀ Z, V ≤ Z ↔ ∀ i, F (l+i) ≤ Z) ∧ A.Inv ∅ V ∧
      t.r.size V = t.r X ∧ p.M - 7 * e l ≤ p.gain V := by
  let Y : ℕ → Subobject X := Nat.rec (F l) fun i Q => Q ⊔ F (l+i+1)
  have next i : Y (i+1) = Y i ⊔ F (l+i+1) := rfl
  have uy i : A.Inv ∅ (Y i) := by
    induction i with
    | zero => exact u l
    | succ i ih => exact ih.sup (u _)
  have mono : Monotone Y := monotone_nat_of_le_succ fun _ => le_sup_left
  have le i : F (l+i) ≤ Y i := by cases i with
    | zero => exact le_rfl
    | succ i => exact le_sup_right
  have ry i : t.r (Y i).quot ≤ d (l+i) := (t.r_quot_anti (le i)).trans (r _)
  have low i : p.M - 7 * e l + 6 * e (l+i) ≤ p.gain (Y i) := by
    induction i with
    | zero =>
      rw [add_zero]; exact le_trans (by linarith) (b l)
    | succ i ih =>
      have pe := p.pair (k (l+i)) (uy i) (u (l+i+1)) (ry i)
        ((r _).trans (ad (Nat.lt_succ_self _)).le)
      rw [next, ← Nat.add_assoc]
      have eq : e (l+i+1) = e (l+i) * (1/2) := pow_succ ..
      linarith [b (l+i+1), e_pos (l+i)]
  have y i : p.M - 7 * e l ≤ p.gain (Y i) := by linarith [low i,e_pos (l+i)]
  have hr : Tendsto (fun i => t.r.size (Y i)) atTop (𝓝 (t.r X)) := by
    have g : Tendsto (fun i => e (l+i)) atTop (𝓝 0) :=
      vanish.comp (tendsto_atTop_mono (fun i => Nat.le_add_left i l) tendsto_id)
    have h := (g.div_const 2).pow 2
    rw [zero_div,sq,zero_mul] at h
    have z := squeeze_zero (fun i => t.r.nonneg _) (fun i => (ry i).trans (k _).bound) h
    simpa [t.r_quot] using z.const_sub (t.r X)
  obtain ⟨V,s⟩ := w.complete Y mono (p.height_bound uy y) hr
  refine ⟨V,?_, s.inv uy,s.full, ?_⟩
  · intro Z
    refine ⟨fun hi i => (le i).trans ((s.le i).trans hi), fun hi => s.least (fun i => ?_)⟩
    induction i with
    | zero => exact hi 0
    | succ i ih => exact sup_le ih (hi (i+1))
  · apply le_of_forall_pos_le_add
    intro ε he
    refine ge_of_tendsto (((p.ex.up_f w s mono uy hr j).sub_const (c * w.h.one V)).add_const ε) ?_
    filter_upwards [s.height _ (div_pos he p.pos)] with i hi
    apply (y i).trans
    unfold gain
    linarith [(le_div_iff₀' p.pos).mp (sub_le_iff_le_add'.mpr hi)]

/-- The full-rank score achieves M. Take joins on tails of
a maximizing sequence, then intersection of these. -/
lemma attain :
    ∃ U, A.Inv ∅ U ∧ t.r U.quot = 0 ∧ p.gain U = p.M := by
  obtain ⟨d,ad,k⟩ := p.widths
  choose F u r b using fun n => p.approx (k n).pos (e_pos n)
  choose V lub v rv low using p.tail ad k u r b
  have anti : Antitone V := by
    refine antitone_nat_of_succ_le fun i => (lub _ _).mpr fun n => ?_
    rw [Nat.succ_add_eq_add_succ]
    exact (lub i _).mp le_rfl _
  obtain ⟨U,s⟩ := w.intersect V anti (p.height_bound v
    (L := p.M - 7) (fun i => by linarith [low i,e_le i])) rv
  have full := (t.full_iff U).mpr s.full
  refine ⟨U,s.inv v,full,le_antisymm (p.le_M (s.inv v) full) ?_⟩
  have g := (vanish.const_mul 7).const_sub p.M
  rw [mul_zero,sub_zero] at g
  exact le_of_tendsto_of_tendsto' g
    ((p.ex.down_f s v j).sub (s.height.const_mul c)) low

/-- On a positive sequence the limiting maximum is positive for
all sufficiently small penalty rates. -/
lemma of_near (near : S.Near w A j) :
    ∃ d : ℝ, 0 < d ∧ ∀ c : ℝ, c ≤ d → ∀ p : S.Peak w A j c, 0 < p.M := by
  obtain ⟨δ,H,dp,F,g,h⟩ := near
  have hp : 0 < max H 1 := lt_max_of_lt_right zero_lt_one
  refine ⟨(δ/2) / max H 1, div_pos (half_pos dp) hp,fun c hc p => ?_⟩
  refine (half_pos dp).trans_le (le_csInf p.bounded ?_)
  rintro b ⟨a,ha,k⟩
  obtain ⟨i,hi⟩ := ((g.const_sub (t.r X)).eventually
    (ge_mem_nhds (show t.r X - t.r X < a by simpa))).exists
  obtain ⟨u,v,fee⟩ := h i
  refine le_trans ?_ (k _ u (by rw [t.r_quot]; exact hi))
  have b := mul_le_mul_of_nonneg_left (v.trans (le_max_left H 1)) p.pos.le
  unfold gain
  linarith [(le_div_iff₀ hp).mp hc]

end Peak
end Series
end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
