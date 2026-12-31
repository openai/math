module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.GrowShear
public import OAI.NumberTheory.Langlands.StrictSlope
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopesIn
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowRat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Strip
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetricBip
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormSlice

/-!
# Old decks: Keys

Part of P1 realization:F:comparison.

We describe strips using the criterion for mapping out (or in) by
integral morphisms. E.g., for a window [a,b] and a cut given
by a map from some bundle A (image on the window), the test on
the strip is equivalent to the test at a plus the test on A
shifted by b. Use the decomposition as a join after direct sum
with this shifted bundle (join of floor and its shear).

`Keys` picks a mesh of HN levels on a bounded-slopes bundle.
It gives a pair of approximating lattices on this mesh, a join
of strips and a meet of strips. Strip tests apply using the high
inclusion and low projection, themselves on bounded slopes.
-/

@[expose] public section

noncomputable section

/-! ## Mapping tests on strips via shear -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks

open Arith Place
open scoped Ac

variable {R : Arith} {P Q X : R.G}

lemma join_test {L M J : Form P} (h : IsLUB {L, M} J) (N : Form Q) (g : Mor P Q) :
    J.Integral N g ↔ L.Integral N g ∧ M.Integral N g := by
  refine ⟨fun k => ?_, fun ⟨u, v⟩ => .of_lub h u v⟩
  have a {T : Form P} (m : T ∈ ({L, M} : Set _)) : T.Integral N g := by
    simpa only [Mor.aid_seq] using ((Form.le_iff ..).mp (h.1 m)).seq k
  exact ⟨a (by simp), a (by simp)⟩

lemma meet_test {L M J : Form P} (h : IsGLB {L, M} J) (N : Form Q) (g : Mor Q P) :
    N.Integral J g ↔ N.Integral L g ∧ N.Integral M g := by
  refine ⟨fun k => ?_, fun ⟨u, v⟩ => .to_glb' h u v⟩
  have a {T : Form P} (m : T ∈ ({L, M} : Set _)) : N.Integral T g := by
    simpa only [Mor.seq_aid] using k.seq ((Form.le_iff ..).mp (h.1 m))
  exact ⟨a (by simp), a (by simp)⟩

private lemma push_aux {L : Form P} {M J : Form Q} (f : Mor P Q)
    (h : IsLUB {L.bip M, (L.bip M).reframe (bip.shear f)} (L.bip J))
    (N : Form X) (g : Mor Q X) :
    J.Integral N g ↔ M.Integral N g ∧ L.Integral N (f ≫ₐ g) := by
  have test := join_test h N (bip.snd ≫ₐ g)
  rw [((L.bip M).isQuot_reframe (bip.shear f)).test N] at test
  simpa [Form.integral_from_bip_iff, bip.inl_shear_hom_seq, and_assoc, and_left_comm,
    and_comm] using test

private lemma pull_aux {L J : Form P} {M : Form Q} (f : Mor P Q)
    (h : IsGLB {L.bip M, (L.bip M).reframe (bip.shear f).symm} (J.bip M))
    (N : Form X) (g : Mor X P) :
    N.Integral J g ↔ N.Integral L g ∧ N.Integral M (g ≫ₐ f) := by
  have test := meet_test h N (g ≫ₐ bip.inl)
  rw [((L.bip M).isSub_reframe (bip.shear f).symm).test N] at test
  simpa [Form.integral_to_bip_iff, Mor.seq_add, Mor.add_seq] using test

variable (v : R.Place) {a b : ℝ} (hab : a ≤ b)
    (A D : R.Bundle) (f : Mor A.inB D.inB) (N : Form X)

include hab

theorem push_test (g : Mor D.gen X) :
    (v.grow a b D (((v.reduce a b).map (R.obj.map f)).push ⊤)).form.Integral N g ↔
      (D.form.shift v a).Integral N g ∧
      (A.form.shift v b).Integral N (R.gen.map f ≫ₐ g) := by
  have glue := v.grow_push_shear a b A D f ⊤ ⊥
  rw [bot_sup_eq, grow_top, grow_bot, min_eq_left hab] at glue
  let w := (v.scalarLat A b).bip (v.scalarLat D a)
  have h := Lat.isLUB_form w (Lat.act (bip.shear f) w)
  erw [← glue, Lat.form_act, gen_iso_shear] at h
  exact push_aux _ h N g

theorem pull_test (g : Mor X A.gen) :
    N.Integral (v.grow a b A (((v.reduce a b).map (R.obj.map f)).pull ⊥)).form g ↔
      N.Integral (A.form.shift v b) g ∧
      N.Integral (D.form.shift v a) (g ≫ₐ R.gen.map f) := by
  have glue := v.grow_pull_shear a b A D f ⊤ ⊥
  rw [top_inf_eq, grow_top, grow_bot, min_eq_left hab] at glue
  let w := (v.scalarLat A b).bip (v.scalarLat D a)
  have h := Lat.isGLB_form w (Lat.act (bip.shear f).symm w)
  erw [← glue, Lat.form_act, show R.gen.iso (bip.shear f).symm =
    (R.gen.iso (bip.shear f)).symm by rfl, gen_iso_shear] at h
  exact pull_aux _ h N g

omit hab
variable {v} {A : R.Bundle} {I : Type}

lemma sup_test (x : I → v.Lat A) (g : Mor A.gen X)
    {s : Finset I} (h : s.Nonempty) :
    (s.sup' h x).form.Integral N g ↔ ∀ i ∈ s, (x i).form.Integral N g := by
  classical
  induction h using Finset.Nonempty.cons_induction with
  | singleton => simp
  | cons a s _ hs ih =>
      rw [Finset.sup'_cons hs, join_test (Lat.isLUB_form ..), ih]
      simp

lemma inf_test (x : I → v.Lat A) (g : Mor X A.gen)
    {s : Finset I} (h : s.Nonempty) :
    N.Integral (s.inf' h x).form g ↔ ∀ i ∈ s, N.Integral (x i).form g := by
  classical
  induction h using Finset.Nonempty.cons_induction with
  | singleton => simp
  | cons a s _ hs ih =>
      rw [Finset.inf'_cons hs, meet_test (Lat.isGLB_form ..), ih]
      simp

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks

/-! ## Level mesh for HN -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks

open Arith Place
open scoped Ac

variable {R : Arith} [Coherent R]

structure Keys (A : R.Bundle) (Z ε : ℝ) where
  pos : 0 < Z
  err : 0 < ε
  n : ℕ
  run : Fin (n+1) → ℝ
  mono : Monotone run
  step (i : Fin n) : run i.succ = run i.castSucc + ε * Z
  low : A.hn.ge (run 0) = ⊤
  high : A.hn.ge (run (Fin.last n)) = ⊥

variable {A : R.Bundle} {Z ε : ℝ}

lemma keys (h : A.BoundedSlopes) (pos : 0 < Z) (err : 0 < ε) :
    Nonempty (Keys A Z ε) := by
  have d := mul_pos err pos
  obtain ⟨a, b, h⟩ := h
  obtain ⟨n, hn⟩ := exists_nat_gt ((b-a) / (ε*Z))
  rw [div_lt_iff₀ d] at hn
  refine ⟨⟨pos, err, n, fun i => a + i.val * (ε*Z), ?_, ?_, ?_, ?_⟩⟩
  · intro i j hij
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hij) d.le)
  · intro i; simp [add_mul, add_assoc]
  · exact h.hn_ge_top (by simp)
  · exact h.hn_ge_bot (by simp; linarith)

namespace Keys

private theorem between {a b : ℝ} (l : A.hn.ge a = ⊤) (r : A.hn.ge b = ⊥) :
    A.hn.InRange a b := by
  constructor
  · intro t
    rw [Score.ge_constant]
    split
    · exact l.ge.trans (A.hn.ge_antitone (by assumption))
    · exact bot_le
  · intro t
    rw [Score.ge_constant]
    split
    · exact le_top
    · exact (A.hn.ge_antitone (le_of_not_ge (by assumption))).trans r.le

variable (k : Keys A Z ε)
abbrev I := Fin (k.n+1)
abbrev last : k.I := Fin.last k.n
abbrev U (i : k.I) := A.hn.ge (k.run i)

lemma range : A.hn.InRange (k.run 0) (k.run k.last) :=
  between k.low k.high

include k in
lemma good : A.BoundedSlopes :=
  ⟨_, _, Bundle.slopesIn_iff_inRange.mpr k.range⟩

variable (i : k.I)

lemma tight : A.degree.Tight (k.U i) :=
  (A.degree.opt_hn_ge _).tight

lemma rat : A.Rational (k.U i) :=
  Bundle.d_ne_bot.mp (k.tight i).ne_bot

abbrev sub := (k.rat i).subbundle
abbrev quot := (k.rat i).quotBundle
abbrev inc : Mor (k.sub i).inB A.inB := (A.sat (k.U i)).incl
abbrev drop : Mor A.inB (k.quot i).inB := (A.sat (k.U i)).proj

lemma map_inc : (k.sub i).map A (k.inc i) = (k.U i).incl :=
  (k.rat i).subbundle_map

lemma map_drop : A.map (k.quot i) (k.drop i) = (k.U i).proj :=
  (k.rat i).quotBundle_map

lemma range_inc : ((k.sub i).map A (k.inc i)).range = k.U i :=
  (k.map_inc i).symm ▸ (k.U i).range_incl
lemma ker_drop : (A.map (k.quot i) (k.drop i)).ker = k.U i :=
  (k.map_drop i).symm ▸ (k.U i).ker_proj

lemma sub_good : (k.sub i).BoundedSlopes := by
  have e (t) : (k.sub i).hn.ge t = (k.U i).incl.pull (A.hn.ge t) := by
    erw [← k.map_inc]
    exact (k.sub i).hn_of_tight_range A (k.rat i).satMono_incl
      ((k.range_inc i).symm ▸ k.tight i) t
  refine ⟨k.run 0, k.run k.last, Bundle.slopesIn_iff_inRange.mpr (between ?_ ?_)⟩
  · erw [e, k.low, Mor.pull_top]
  · erw [e, k.high, Mor.pull_bot, (k.U i).incl_monic.ker]

lemma quot_good : (k.quot i).BoundedSlopes := by
  have e (t) : (k.quot i).hn.ge t = (k.U i).proj.push (A.hn.ge t) := by
    erw [← k.map_drop]
    exact A.hn_of_tight_ker (k.quot i) (A.sat (k.U i)).proj_epic
      ((k.ker_drop i).symm ▸ k.tight i) t
  refine ⟨k.run 0, k.run k.last, Bundle.slopesIn_iff_inRange.mpr (between ?_ ?_)⟩
  · erw [e, k.low, Mor.push_top, (k.U i).proj_epic.range]
  · erw [e, k.high, Mor.push_bot]

variable {v : R.Place} (σ : Specialization v) [σ.Good]
    {a b : ℝ} (hab : a ≤ b) {X : R.G} (N : Form X)
include hab

lemma low_test (g : Mor A.gen X) :
    (σ.strip a b A (k.U i)).form.Integral N g ↔
      (A.form.shift v a).Integral N g ∧
      ((k.sub i).form.shift v b).Integral N (R.gen.map (k.inc i) ≫ₐ g) := by
  have t : ((v.reduce a b).map (R.obj.map (k.inc i))).push ⊤ = σ.sp a b A (k.U i) := by
    rw [Mor.push_top, σ.sp_of_sat a b (k.rat i)]
    rfl
  rw [Specialization.strip, ← t]
  exact push_test v hab (k.sub i) A (k.inc i) N g

lemma high_test (g : Mor X A.gen) :
    N.Integral (σ.strip a b A (k.U i)).form g ↔
      N.Integral (A.form.shift v b) g ∧
      N.Integral ((k.quot i).form.shift v a) (g ≫ₐ R.gen.map (k.drop i)) := by
  have t : ((v.reduce a b).map (R.obj.map (k.drop i))).pull ⊥ = σ.sp a b A (k.U i) := by
    have := (k.rat i).isSat.2
    rw [Mor.pull_bot, σ.sp_of_sat a b (k.rat i)]
    exact (v.short_reduce a b (A.sat (k.U i)).short).exact.range.symm
  rw [Specialization.strip, ← t]
  exact pull_test v hab A (k.quot i) (k.drop i) N g

omit hab

abbrev score (s : ℝ) (i : k.I) := s + k.run i / Z

abbrev w (s z : ℝ) (i : k.I) := z * k.score s i

lemma w_mono (s) {z} (hz : 0 ≤ z) : Monotone (k.w s z) :=
  fun _ _ h => mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (div_le_div_of_nonneg_right (k.mono h) k.pos.le)) hz

lemma score_eq (s) (i : k.I) : Z*(k.score s i - s) = k.run i := by
  rw [score, add_sub_cancel_left, mul_div_cancel₀ _ k.pos.ne']

lemma w_step (s z) (i : Fin k.n) :
    k.w s z i.succ = k.w s z i.castSucc + ε*z := by
  simp only [w, score, k.step, add_div, mul_div_cancel_right₀ _ k.pos.ne']
  ring

abbrev lo (s z : ℝ) : v.Lat A :=
  Finset.univ.sup' Finset.univ_nonempty fun i =>
    σ.strip (k.w s z 0) (k.w s z i) A (k.U i)

abbrev hi (s z : ℝ) : v.Lat A :=
  Finset.univ.inf' Finset.univ_nonempty fun i =>
    σ.strip (k.w s z i) (k.w s z k.last) A (k.U i)

end Keys
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks
