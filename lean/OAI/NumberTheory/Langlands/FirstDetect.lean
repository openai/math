module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Machine
public import OAI.NumberTheory.Langlands.AR.Determinant
import OAI.NumberTheory.Langlands.Win.WinLaw

/-!
# Detection using finite height

Used to recognize ordinary slots and their joints.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.AR

variable {I : Type} {n : I → ℝ} (R : AR n)
    {X Y : R.C} {U V : Sb (R.gen X)} {W : Sb (R.gen Y)}

lemma exists_loss_cap (v : I) (f : Mor X Y)
    (hu : R.d X U ≠ ⊥) (hw : R.d Y W ≠ ⊥) :
    ∃ c : ℝ, ∀ a b, R.loss v f U W a b ≤ c := by
  obtain ⟨x,hx⟩ := R.d_bdd X
  obtain ⟨y,hy⟩ := R.d_bdd Y
  refine ⟨(y+x-((R.d X U).toReal + (R.d Y W).toReal)) / n v, fun a b => ?_⟩
  rw [le_div_iff₀' (R.n_pos v), le_sub_iff_add_le']
  apply EReal.coe_le_coe_iff.mp
  rw [EReal.coe_add, EReal.coe_add, EReal.coe_toReal (R.d_ne_top _ _) hu,
    EReal.coe_toReal (R.d_ne_top _ _) hw, EReal.coe_add]
  have h := R.angle_map f U W {v} (fun _ => a) (fun _ => b)
  rw [Finset.sum_singleton] at h
  exact h.trans (add_le_add (hy _) (hx _))

lemma detect_send (v : I) (f : Mor X Y)
    (hu : R.d X U ≠ ⊥) (hw : R.d Y W ≠ ⊥)
    (h : ∀ ⦃a b⦄, a ≤ b → ((R.winAt v a b).map f).push (R.sp v U a b) ≤ R.sp v W a b) :
    (R.gen.map f).push U ≤ W := by
  obtain ⟨c,hc⟩ := R.exists_loss_cap v f hu hw
  apply gap_eq_zero.mp
  apply le_antisymm _ (gap_nonneg _ _)
  by_contra! hp
  obtain ⟨k,hk⟩ := exists_nat_gt (c / gap ((R.gen.map f).push U) W)
  have h0 : (0:ℝ) ≤ k := by positivity
  specialize hc 0 k
  rw [loss, gap_eq_zero.mpr (h h0), sub_zero, sub_zero, max_eq_left h0] at hc
  exact hk.not_ge ((le_div_iff₀ hp).mpr hc)

lemma detect_order (v : I)
    (hu : R.d X U ≠ ⊥) (hv : R.d X V ≠ ⊥)
    (h : ∀ ⦃a b⦄, a ≤ b → R.sp v U a b ≤ R.sp v V a b) :
    U ≤ V := by
  simpa using R.detect_send v (aid X) hu hv (fun a b hab => by simpa using h hab)

end OAI.NumberTheory.Langlands.AR

namespace OAI.NumberTheory.Langlands.Win

variable {C : Ac} [Abel C] [Measured C] {X : Win C}
  {A B : ∀ a b, Sb (X a b)} {r s : ℝ}

lemma strict_gap_super (hX : Exact X) (hA : Strict X A r) (hB : Strict X B s)
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    gap (A a b) (B a b) + gap (A b c) (B b c) ≤ gap (A a c) (B a c) := by
  have h := (len C).sb_push_add (X.ch a c b c) (A a c ⊓ B a c)
  rw [← (hX.cut hab hbc).exact.range, ← Mor.push_pull, Mor.pull_inf,
    hA.pull hab hbc, hB.pull hab hbc, (len C).sb_push_monic (hX.cut hab hbc).monic] at h
  have k : (X.ch a c b c).push (A a c ⊓ B a c) ≤ A b c ⊓ B b c :=
    le_inf
      ((Mor.push_mono _ inf_le_left).trans_eq (hA.push hab hbc))
      ((Mor.push_mono _ inf_le_right).trans_eq (hB.push hab hbc))
  have k' := rk_mono k
  unfold gap
  simp only [Sb.rk_eq] at k' ⊢
  rw [hA.len hab, hA.len hbc, hA.len (hab.trans hbc), ← h]
  linarith only [k']

def Clock.Carries (K : Clock X) (P : ∀ a b, Sb (X a b)) : Prop :=
  ∀ ⦃a b : ℝ⦄, a ≤ b → ∀ t, K.move t (P a b) = P (a+t) (b+t)

lemma strict_gap_zero (K : Clock X) (hX : Exact X)
    (hA : Strict X A r) (hB : Strict X B s) (kA : K.Carries A) (kB : K.Carries B)
    (hb : ∃ t, ∀ ⦃a b⦄, a ≤ b → gap (A a b) (B a b) ≤ t) {a b} (hab : a ≤ b) :
    A a b ≤ B a b := by
  have shift (c d : ℝ) (h : c ≤ d) (t : ℝ) :
      gap (A (c+t) (d+t)) (B (c+t) (d+t)) ≤ gap (A c d) (B c d) := by
    rw [← kA h, ← kB h]
    simp only [gap, Sb.rk_eq, K.len_move]
    refine sub_le_sub_left ((K.len_move t _).symm.trans_le ?_) _
    exact rk_mono (le_inf (K.mono t inf_le_left) (K.mono t inf_le_right))
  have grow (m : ℕ) :
      ∃ c, a ≤ c ∧ m * gap (A a b) (B a b) ≤ gap (A a c) (B a c) := by
    induction m with
    | zero => simpa using (show ∃ c, a ≤ c ∧ 0 ≤ gap (A a c) (B a c) from ⟨a,le_rfl,gap_nonneg ..⟩)
    | succ m ih =>
      obtain ⟨c,hc,g⟩ := ih
      have l : c ≤ b+(c-a) := by linarith
      refine ⟨_,hc.trans l, le_trans ?_ (strict_gap_super hX hA hB hc l)⟩
      rw [Nat.cast_succ, add_mul, one_mul]
      refine add_le_add g ?_
      have e := shift _ _ l (a-c)
      rw [show c+(a-c) = a by ring, show b+(c-a)+(a-c) = b by ring] at e
      exact e
  have hz : gap (A a b) (B a b) ≤ 0 := by
    by_contra! hp
    obtain ⟨t,ht⟩ := hb
    obtain ⟨m,hm⟩ := exists_nat_gt (t / gap (A a b) (B a b))
    obtain ⟨c,hc,g⟩ := grow m
    exact hm.not_ge ((le_div_iff₀ hp).mpr (g.trans (ht hc)))
  exact gap_eq_zero.mp (hz.antisymm (gap_nonneg ..))

end OAI.NumberTheory.Langlands.Win

namespace OAI.NumberTheory.Langlands.AR

variable {I : Type} {n : I → ℝ} {R : AR n} {X : R.C} {U V : Sb (R.gen X)}

lemma strict_cover_sup (S : R.Stationary) (v : I)
    (hu : R.d X U ≠ ⊥) (hv : R.d X V ≠ ⊥)
    {A : ∀ a b, Sb (R.win v X a b)} {r}
    (hA : Win.Strict (R.win v X) A r) (kA : (S.clock v X).Carries A)
    (h : ∀ ⦃a b⦄, a ≤ b → R.sp v U a b ⊔ R.sp v V a b ≤ A a b)
    {a b} (hab : a ≤ b) :
    R.sp v (U ⊔ V) a b ≤ A a b := by
  refine Win.strict_gap_zero (S.clock v X) (R.win_law v X).toExact (R.sp_strict ..)
    hA (fun _ _ _ t => S.move_sp v (U ⊔ V) t ..) kA ?_ hab
  obtain ⟨c,hc⟩ := R.exists_loss_cap v (aid X) hu hv
  refine ⟨c, fun a b hab => ?_⟩
  specialize hc a b
  rw [loss_aid, R.defect_eq_sup] at hc
  exact (sub_le_sub_left (rk_mono (le_inf (R.le_sp_sup ..) (h hab))) _).trans hc

end OAI.NumberTheory.Langlands.AR

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Engine

variable {o : OrdFrame} {T : PlaceTower} (G : Engine o T)
  {n : ℕ} (v : FinPlace (T.K n)) {X Y : o.plan.rows}
  {x y : Sb (G.gen X)} {z : Sb (G.gen Y)}

lemma finite_iff : G.h x < ⊤ ↔ G.d X x ≠ ⊥ := by
  simp [h, lt_top_iff_ne_top]

lemma finite_push (f : Mor X Y) (hx : G.h x < ⊤) : G.h ((G.gen.map f).push x) < ⊤ :=
  G.finite_iff.mpr ((G.ar 0).d_push_ne_bot f (G.finite_iff.mp hx))

lemma finite_sup (hx : G.h x < ⊤) (hy : G.h y < ⊤) : G.h (x ⊔ y) < ⊤ :=
  G.finite_iff.mpr (EReal.add_ne_bot_iff.mp (ne_bot_of_le_ne_bot
    (EReal.add_ne_bot_iff.mpr ⟨G.finite_iff.mp hx,G.finite_iff.mp hy⟩)
    ((G.ar 0).d_super X x y))).1

lemma detect_send (f : Mor X Y) (hx : G.h x < ⊤) (hz : G.h z < ⊤)
    (h : ∀ ⦃a b⦄, a ≤ b → (((G.win n v).map f).seg a b).push (G.sp n v x a b) ≤ G.sp n v z a b) :
    (G.gen.map f).push x ≤ z :=
  (G.ar n).detect_send v f (G.finite_iff.mp hx) (G.finite_iff.mp hz) h

lemma detect (hx : G.h x < ⊤) (hy : G.h y < ⊤)
    (h : ∀ ⦃a b⦄, a ≤ b → G.sp n v x a b ≤ G.sp n v y a b) :
    x ≤ y :=
  (G.ar n).detect_order v (G.finite_iff.mp hx) (G.finite_iff.mp hy) h

lemma rk_sp (x : Sb (G.gen X)) {a b : ℝ} (hab : a ≤ b) :
    rk (G.sp n v x a b) = (b-a) * rk x :=
  (G.sp_strict n v x).len hab

lemma sp_mono (h : x ≤ y) (a b : ℝ) :
    G.sp n v x a b ≤ G.sp n v y a b :=
  (G.ar n).sp_mono v h a b

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Engine
