module

public import OAI.NumberTheory.Langlands.AR.Boxes
import OAI.NumberTheory.Langlands.AR.Boxes.BoxesPrice
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Win.WinLaw

/-!
# Basic box properties

Floor raise and reading pivot isomorphism. Horizontal epis and
Chinese remaindering tested on a pivot. Translation of stack prices.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AR.Boxes

open scoped Ac

variable {I V Ω : Type} {n : I → ℝ} {e : V → I} [Fintype V]
  {Z : Ladder n Ω} {L : Panel.Law Ω} {i : ℕ}
  {M : Boxes e (Z.R i)} (hm : M.Proper Z i) (h : Z.Good L)
  {X Y W : (Z.R i).C} {a b : V → ℝ}

include hm in
theorem rk_zero (ha : degree n e a ≤ 0) (U : Sb (M.box X a)) : rk U = 0 :=
  le_antisymm ((rk_mono le_top).trans (by rw [Sb.rk_top, hm.len, max_eq_right ha, zero_mul]))
    ((len _).sb_nonneg U)

theorem span_top :
    M.span (⊤ : Stack e (Z.R i) X a b) =
      Finset.univ.sup fun v => (M.read v X a (a v) (b v)).range :=
  Finset.sup_congr rfl fun v _ => by
    simp only [Pi.top_apply, AF.sub_top, Mor.push_top]

include hm h

theorem rk_floor (hab : a ≤ b) :
    rk (Finset.univ.sup fun v => (M.read v X a (a v) (b v)).range) =
      (max (degree n e a) 0 - max (degree n e b) 0) * len _ ((Z.R i).gen X) := by
  rcases le_total 0 (degree n e a) with ha|ha
  · rw [← span_top, ← EReal.coe_eq_coe_iff, hm.span _ ha hab, price_top h i hab,
      max_eq_left ha]
  · have hb : degree n e b ≤ 0 := (neg_le_neg (dot_mono (R := Z.R i) hab)).trans ha
    rw [rk_zero hm ha, max_eq_right ha, max_eq_right hb, sub_self, zero_mul]

theorem cases_pivot (a : V → ℝ) :
    degree n e a ≤ 0 ∨ ∃ (v : V) (t : ℝ), ∀ X,
      (M.read v X a (a v) t).IsIso := by
  rcases le_total (degree n e a) 0 with ha|ha
  · exact Or.inl ha
  cases isEmpty_or_nonempty V
  · left; simp [degree, dot]
  obtain ⟨v⟩ := ‹Nonempty V›
  have hn := (Z.R i).n_pos (e v)
  let t := a v + degree n e a / n (e v)
  classical
  let b (u : V) := if u = v then t else a u
  have hv : b v = t := ite_eq_left rfl
  have hab : a ≤ b := by
    intro u
    by_cases hu : u = v
    · rw [hu, hv]; exact le_add_of_nonneg_right (div_nonneg ha hn.le)
    · simp [b, hu]
  have eq : n (e v) * (b v - a v) = degree n e a := by
    rw [hv, show t - a v = _ from add_sub_cancel_left .., mul_div_cancel₀ _ hn.ne']
  have de : dot n e b - dot n e a = degree n e a := by
    rw [← dot_sub, dot, Finset.sum_eq_single v]
    · exact eq
    · intro u _ hu; simp [b, hu]
    · simp
  have dz : degree n e b = 0 := by unfold degree at *; linarith only [de]
  refine Or.inr ⟨v, b v, fun X => ?_⟩
  let f (u) := (M.read u X a (a u) (b u)).range
  have e' : f v = Finset.univ.sup f := by
    apply le_antisymm (Finset.le_sup (Finset.mem_univ v))
    refine Finset.sup_le fun u _ => ?_
    by_cases hu : u = v
    · rw [hu]
    · have heu : b u = a u := ite_eq_right hu
      have z := (M.base u).map_isZero (((Z.R i).win_law (e u) X).toExact.isZero heu.le)
      unfold f
      rw [z.eq_from (M.read ..), Mor.range_zero]
      exact bot_le
  have rkf : (len _).rk (M.read v X a (a v) (b v)) =
      degree n e a * len _ ((Z.R i).gen X) := by
    change rk (f v) = _
    rw [e']
    unfold f
    rw [rk_floor hm h hab, max_eq_left ha, dz, max_self, sub_zero]
  rw [Mor.isIso_iff, (len_faithful _).monic_iff, (len_faithful _).epic_iff,
    rkf, hm.len, (hm.scales v).len_mul, AR.len_win, max_eq_left (sub_nonneg.mpr (hab v)),
    ← mul_assoc, eq, max_eq_left ha]; exact ⟨rfl, rfl⟩

theorem read_ext {T} {f g : Mor (M.box X a) T}
    (he : ∀ v t, M.read v X a (a v) t ≫ₐ f = M.read v X a (a v) t ≫ₐ g) : f = g := by
  rcases cases_pivot hm h a with ha|⟨v, t, e⟩
  · have z : IsZeroA (M.box X a) := len_faithful M.C (M.box X a) (by rw [hm.len, max_eq_right ha, zero_mul])
    exact (z.eq_from f).trans (z.eq_from g).symm
  · exact (e X).epic.cancel.mp (he v t)

theorem shrink_epi (f : Mor X Y) (hab : a ≤ b)
    (hf : ∀ v l t, ((((Z.R i).win (e v)).map f).seg l t).Epic) :
    (M.shrink f a b).Epic := by
  rcases cases_pivot hm h b with hb|⟨v, t, e'⟩
  · rw [(len_faithful _).epic_iff, hm.len, max_eq_right hb, zero_mul]
    exact rk_zero hm hb _
  apply Mor.Epic.of_seq (f := M.read v X a (a v) t)
  rw [hm.natural v f hab le_rfl, ← hm.ch v Y (hab v) le_rfl le_rfl]
  exact ((hm.scales v).exact.map_epic (hf v _ _)).seq
    (((hm.scales v).exact.map_epic (((Z.R i).win_law _ Y).toExact.epic (hab v) t)).seq
      (e' Y).epic)

theorem shrink_crt (f : Mor X Y) (g : Mor X W) (a : V → ℝ)
    (hg : ∀ v l t, ((((Z.R i).win (e v)).map f).seg l t).ker ⊓
      ((((Z.R i).win (e v)).map g).seg l t).ker = ⊥) :
    (M.shrink f a a).ker ⊓ (M.shrink g a a).ker = ⊥ := by
  rcases cases_pivot hm h a with ha|⟨v, t, e'⟩
  · exact (len_faithful _).sb_eq_zero.mp (rk_zero hm ha _)
  apply (e' X).epic.pull_injective
  have hv := (hm.scales v).exact
  rw [Mor.pull_inf, Mor.pull_bot, (e' X).monic.ker, ← Mor.ker_seq, ← Mor.ker_seq,
    hm.natural v f le_rfl le_rfl, hm.natural v g le_rfl le_rfl,
    (e' Y).monic.ker_seq, (e' W).monic.ker_seq,
    ← hv.sub_ker, ← hv.sub_ker, ← hv.sub_inf, hg, AF.sub_bot]

theorem floor_kernel (f : Mor X X) (hab : a ≤ b) (hf : (M.shrink f a b).Epic) :
    (M.shrink f a b).ker = Finset.univ.sup fun v => (M.read v X a (a v) (b v)).range := by
  symm
  apply (len_faithful _).sb_eq
  · refine Finset.sup_le fun v _ => Mor.range_le_ker_iff.mpr ?_
    rw [hm.natural v f hab le_rfl, ← hm.ch v X (hab v) le_rfl le_rfl,
      ((M.base v).map_isZero (((Z.R i).win_law _ X).toExact.isZero le_rfl)).eq_from
        (M.read v X b (b v) (b v)), Mor.seq_zero, Mor.seq_zero]
  · have r := (len _).ker_add_rk (M.shrink f a b)
    rw [Length.rk_epic _ hf, hm.len, hm.len] at r
    exact (rk_floor hm h hab).trans (by rw [sub_mul]; exact sub_eq_iff_eq_add.mpr r.symm)

omit hm h

theorem move_sup (v : I) (s : ℝ) {l t} {J : Type} (f : Finset J)
    (U : J → Sb ((Z.R i).win v X l t)) :
    ((Z.clock i).clock v X).move s (f.sup U) =
      f.sup fun j => ((Z.clock i).clock v X).move s (U j) := by
  simp only [Stationary.move_eq, sub_sup ((Z.clock i).shift_exact v s), push_sup]

theorem move_gap (v : I) (s : ℝ) {l t}
    (U W : Sb ((Z.R i).win v X l t)) :
    gap (((Z.clock i).clock v X).move s U) (((Z.clock i).clock v X).move s W) = gap U W := by
  let c := (Z.clock i).clock v X
  have len' T : rk (c.move s (T : Sb ((Z.R i).win v X l t))) = rk T := c.len_move s T
  have add : c.move s (U ⊔ W) = c.move s U ⊔ c.move s W := by
    simp only [c, Stationary.move_eq, ((Z.clock i).shift_exact v s).sub_sup, Mor.push_sup]
  rw [gap_eq, ← add, len', len', ← gap_eq]

variable (s : V → ℝ)

def move (D : Stack e (Z.R i) X a b) : Stack e (Z.R i) X (a+s) (b+s) :=
  fun v => ((Z.clock i).clock (e v) X).move (s v) (D v)

include h in
theorem drill_move (N : ℕ) (D : Stack e (Z.R i) X a b)
    (hs : degree n e (a+s) = degree n e a) :
    drill Z N i X (move s D) = drill Z N i X D := by
  induction N generalizing i with
  | zero =>
    rw [drill, drill]
    refine iInf_congr fun U => ?_
    have er : residue (move s D) U = residue D U := by
      funext v
      simp only [residue, move, Pi.add_apply]
      rw [← (Z.clock i).move_sp, move_gap]
    rw [score, hs, er, score]
  | succ N ih =>
    have eq : climb (Z.step i).toHom (move s D) = move s (climb (Z.step i).toHom D) :=
      funext fun _ => h.tower.clocks i ..
    rw [drill, drill, eq, ih]

include h in
theorem price_move (D : Stack e (Z.R i) X a b)
    (hs : degree n e (a+s) = degree n e a) :
    price Z i (move s D) = price Z i D :=
  iInf_congr fun N => drill_move h s N D hs

include hm h in
theorem span_move (D : Stack e (Z.R i) X a b)
    (hab : a ≤ b) (hs : degree n e (a+s) = degree n e a) :
    rk (M.span (move s D)) = rk (M.span D) := by
  rcases le_total (degree n e a) 0 with ha|ha
  · rw [rk_zero hm (hs.trans_le ha), rk_zero hm ha]
  · rw [← EReal.coe_eq_coe_iff, hm.span _ (ha.trans_eq hs.symm) (add_le_add_left hab _),
      price_move h s D hs, hm.span _ ha hab]

end OAI.NumberTheory.Langlands.AR.Boxes
