module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Roster
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Build
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Weft.Lens
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Powers
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Along

/-!
# Compatibility, signal extraction, and forcing a phase
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Timepiece.Comb

/-! ## Probe rejection as a term
Predictions are exact in the presence of translations.
-/

open BSD.SharedCat
open _root_.CategoryTheory CategoryTheory Limits Filter Topology
attribute [-simp] End.one_def End.mul_def
open scoped RankMetric

variable {C : Type*} [Category* C] [Abelian C] [Length C] {X Y : C}

open BSD.P3.Radial
open scoped Classical

variable {I : Type} [Fintype I]

namespace Probe

variable (Z : Probe)

def wordPiece (e : Bool ↪ I) (c : ℝ) (i : Fin Z.n) : Term I :=
  let S a b := Term.cut (slab (ax (e false)) a b)
  let piece := S (c * Z.lo i) (c * Z.hi i)
  let target := S (c * Z.left i) (c * Z.right i)
  let write := Term.wr (edge e) (c * Z.r)
  piece * write (c * Z.back i) * target * write (c * Z.go i) * piece

def word (e : Bool ↪ I) (c : ℝ) := ∑ i, Z.wordPiece e c i

def bad (e : Bool ↪ I) (c : I → ℝ) (m : Cell I) (b : Bool) : Term I :=
  let P := Term.cut (Comb.cell c m)
  P * reject b (Z.word e (c (e false))) * P

section

variable {G : Grid (End X)} (W : Weft G)

omit [Length C] in
lemma supported_run (P : G.Pair) :
    Z.run W P ∈ G.reg (Finset.univ.map P.axis) := by
  unfold run
  refine Grid.Frame.supported_sum (F := P) (fun i _ ↦ ?_) _ _
  repeat' first | apply Grid.Frame.Supported.mul | apply Grid.Frame.supported_strip | apply Slot.supported

variable [Length.Complete C] (F : G.Frame I)

lemma c_eq (e : Bool ↪ I) :
    (W.net F).c (e false) = ((F.along e).track false).scale := by
  rw [W.net_geo, F.geo_c, Grid.Frame.track, G.scale_rail]
  rfl

lemma eval_word_entry (e : Bool ↪ I) (m : Cell I) (hm : m ∘ e = Z.cell) :
    ((W.net F).eval (Z.word e ((W.net F).c (e false)))).entry m m =
      Z.run W (F.along e) := by
  have S (a b : ℝ) :
      F.geo.cut (slab (ax (e false)) a b) =
      onAxes e ((F.along e).strip false a b) := by
    rw [(F.along e).strip_eq, F.onAxes_cut, pull_slab, ax_comp_restrict]
  rw [c_eq]
  simp only [word, wordPiece, map_sum, map_mul, Net.eval_wr, Net.eval_cut,
    W.net_wr_edge, W.net_geo, S]
  simp only [← map_mul, ← map_sum, LM.entry_onAxes, hm]
  rw [_root_.ite_eq_left (by simp)]
  rfl

lemma bad_entry (e : Bool ↪ I) (m : Cell I) (hm : m ∘ e = Z.cell) (b) :
    ((W.net F).eval (Z.bad e (W.net F).c m b)).entry m m =
      reject b (Z.run W (F.along e)) := by
  rw [← eval_word_entry Z W F e m hm]
  cases b <;> simp [bad, reject, LM.entry_mul_delta, LM.entry_delta_mul]

end

lemma bad_diagonal (N : Net I X) (e m b) :
    (N.eval (Z.bad e N.c m b)).Diagonal := by
  intro i j ne
  simp only [bad, map_mul, Net.eval_cut, Geometry.cut_cell,
    LM.entry_mul_delta, LM.entry_delta_mul]
  split_ifs with h h'
  · exact (ne (h'.trans h.symm)).elim
  all_goals rfl

variable {N : Net I X} (e : Bool ↪ I) {c d r : ℝ}

private def box (c a b : ℝ) := slab (ax (e false)) (c*a) (c*b)

omit [Fintype I] in
private lemma mem_box (hc : 0 < c) (a b) (x) :
    x ∈ box e c a b ↔ x (e false) / c ∈ Set.Ico a b := by
  simp only [box, mem_slab, Set.mem_Ico, le_div_iff₀' hc, div_lt_iff₀' hc]
  rfl

private lemma wr_fix {a w} {z : Zone I} (h : z ≤ slab (ax (e false)) a (a+w)) :
    N.wr (edge e) w a * N.cut z = N.cut z := by
  rw [← N.mul_cut_of_le h, ← mul_assoc]
  rw [show e false = (edge e).i from rfl, N.fix]

private lemma eval_piece (hc : 0 < c) (hr : c*Z.r ≤ r)
    (t : Translation N r (c*d)) (b) (hd : d ∈ Z.offset b) (i) :
    N.eval (Z.wordPiece e c i) =
      if b then N.cut (box e c (Z.lo i) (Z.hi i)) else 0 := by
  let P := box e c (Z.lo i) (Z.hi i)
  let P' := box e c (Z.lo i + d) (Z.hi i + d)
  let T := box e c (Z.left i) (Z.right i)
  let go := box e c (Z.go i) (Z.go i + Z.r)
  let back := box e c (Z.back i) (Z.back i + Z.r)
  have hback : P ≤ back := fun x hx ↦
    (mem_box e hc ..).mpr (Z.fits i ((mem_box e hc ..).mp hx))
  have h (x) (hx : x ∈ P') : x ∈ go ∧ (x ∈ T ↔ b = true) := by
    obtain ⟨hl, hr⟩ := (mem_box e hc ..).mp hx
    simp only [go, T, mem_box e hc]
    simpa only [sub_add_cancel] using
      Z.hit b i (x (e false) / c - d) ⟨by linarith, by linarith⟩ d hd

  let U := t.U (edge e)
  let A := N.wr (edge e) (c*Z.r) (c*Z.go i)
  let B := N.wr (edge e) (c*Z.r) (c*Z.back i)
  have hb : B * N.cut P = N.cut P := by
    apply wr_fix
    rw [← mul_add]
    exact hback
  have ha : A * N.cut P' = N.cut P' := by
    apply wr_fix
    rw [← mul_add]
    exact fun x hx ↦ (h x hx).1
  have hv : U * N.cut P = N.cut P' * U := by
    simp only [P, P', box, mul_add]
    exact (t.slides_i (edge e)).cut_slab ..
  have gout : A * N.cut P = N.cut P' * U := by
    rw [← show A * U = A from t.fixed_down _ hr _, mul_assoc, hv, ← mul_assoc, ha]

  simp only [wordPiece, map_mul, Net.eval_cut, Net.eval_wr]
  change N.cut P * B * N.cut T * A * N.cut P = _
  rw [mul_assoc, gout, mul_assoc, ← mul_assoc (N.cut T)]
  split
  · rename_i he
    have hx : P' ≤ T := fun x hx ↦ (h x hx).2.mpr he
    rw [N.mul_cut_of_le hx, ← hv, mul_assoc, ← mul_assoc B,
      show B * U = B from t.fixed_down _ hr _, hb, N.cut_idem]
  · rename_i he
    have hx : T ⊓ P' = ⊥ :=
      le_bot_iff.mp fun x hx ↦ (he ((h x hx.2).2.mp hx.1)).elim
    rw [← N.cut_inf, hx, N.cut_bot, zero_mul, mul_zero]

private lemma cut_sum (D : Geometry I X) {J : Type} (s : Finset J) (P : J → Zone I)
    (h : Pairwise fun i j ↦ Disjoint (P i) (P j)) :
    ∑ i ∈ s, D.cut (P i) = D.cut (s.sup P) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sup_insert, ih]
    have e := congrArg D.cut (compl_sup (a := P i) (b := s.sup P))
    have hd : Disjoint (P i) (s.sup P) :=
      Finset.disjoint_sup_right.mpr fun j hj ↦ h (by rintro rfl; contradiction)
    rw [D.cut_inf, D.cut_compl, D.cut_compl, D.cut_compl, sub_mul, one_mul,
      mul_sub, mul_one, ← D.cut_inf, disjoint_iff.mp hd, D.cut_bot] at e
    linear_combination (norm := abel) e

lemma bad_void (m : Cell I) (hm : m ∘ e = Z.cell)
    (hr : N.c (e false) * Z.r ≤ r) (t : Translation N r (N.c (e false) * d))
    (b) (hd : d ∈ Z.offset b) :
    N.eval (Z.bad e N.c m b) = 0 := by
  let c := N.c (e false)
  have hc : 0 < c := N.pos _
  let P := fun i ↦ box e c (Z.lo i) (Z.hi i)
  have hw := Z.eval_piece e hc hr t b hd
  dsimp [c] at hw
  cases b
  · simp [bad, reject, word, hw]
  have hP : Pairwise fun i j ↦ Disjoint (P i) (P j) := by
    intro i j ne
    rw [disjoint_iff, ← le_bot_iff]
    exact fun x hx ↦ Set.disjoint_left.mp (Z.disjoint ne)
      ((mem_box e hc ..).mp hx.1) ((mem_box e hc ..).mp hx.2)
  have h : Comb.cell N.c m ≤ Finset.univ.sup P := by
    intro x hx
    have hx' := mem_cell.mp hx (e false)
    have hc' : x (e false) / c ∈ Set.Ico (Z.cell false : ℝ) ((Z.cell false : ℝ) + 1) := by
      rw [← hm, Set.mem_Ico, le_div_iff₀ hc, div_lt_iff₀ hc]
      exact hx'
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (Z.cover.ge hc')
    exact Zone.mem_finset_sup.mpr ⟨i, Finset.mem_univ _, (mem_box e hc ..).mpr hi⟩
  simp only [bad, reject, word, Bool.cond_true, map_mul, map_sub, map_one, map_sum,
    Net.eval_cut, hw, ↓reduceIte]
  rw [cut_sum _ _ P hP, mul_sub, mul_one, N.cut_mul_of_le h, sub_self, zero_mul]

lemma bad_prediction (m : Cell I) (hm : m ∘ e = Z.cell)
    {p : Nat.Primes} {q : Phase p}
    (tr : ∀ r > 0, phase p r = q → Nonempty (Translation N r r))
    (b) (hb : q - phase p (N.c (e false)) ∈ Z.region p b) :
    N.eval (Z.bad e N.c m b) = 0 := by
  obtain ⟨h, hh, eqn, k, hd⟩ := hb
  have hc := N.pos (e false)
  have hh' := Z.pos.trans hh
  obtain ⟨t⟩ := tr _ (mul_pos hc hh') (by rw [phase_mul p hc hh', eqn]; abel)
  exact Z.bad_void e m hm (mul_le_mul_of_nonneg_left hh.le hc.le)
    ((t.power k).relabel (by ring)) b hd

end Probe

end BSDSpec.Timepiece.Comb

/-! ## The compatibility argument and consequences -/

namespace BSDSpec.Timepiece.Comb

open BSD.SharedCat
open _root_.CategoryTheory CategoryTheory Limits Filter Topology
attribute [-simp] End.one_def End.mul_def
open scoped RankMetric

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C] {X : C}
variable {I : Type} [Fintype I] {p : Nat.Primes}
variable {G : Grid (End X)} {W : Weft G} {F : G.Frame I}

namespace Focus

variable {D : Type*} [Category* D] [Abelian D] [Length D] {Y : D}
variable {N : Net I Y} {q : Phase p} {e : Bool ↪ I}

/-- At focus, exact realization of a prediction. -/
lemma vanishes (h : Focus p (W.net F) N q) (Z : Probe) (m : Cell I) (hm : m ∘ e = Z.cell)
    (b) (hb : q ∈ Z.predict p (F.along e) b) :
    N.eval (Z.bad e (W.net F).c m b) = 0 := by
  rw [← h.c_eq]
  refine Z.bad_prediction e m hm (fun r hr er ↦ ?_) b (p := p) (q := q) ?_
  · obtain ⟨t,_⟩ := h.translation r hr er
    exact ⟨t⟩
  · rw [h.c_eq, Probe.c_eq]
    exact hb

theorem eq_of_approves (h : Focus p (W.net F) N q)
    {q' : Phase p} (ha : Approves p W (F.along e) q') : q = q' := by
  by_contra ne
  obtain ⟨Z,hq,hq'⟩ := Probe.separates (F.along e) ne
  let m := Function.extend e Z.cell (fun _ ↦ 0)
  have hm : m ∘ e = Z.cell := funext fun b ↦ e.injective.extend_apply Z.cell (fun _ ↦ 0) b
  have u := h.units (Z.bad e (W.net F).c m false) m (by
    rw [Z.bad_entry W F e m hm]
    exact (unit_opposite_iff true _).mp (ha Z true hq'))
  rw [h.vanishes Z m hm false hq, LM.entry_zero, isUnit_zero_iff] at u
  exact len_pos.mp h.pos ((IsZero.iff_id_eq_zero _).mpr u.symm)

end Focus

namespace Weft

variable {mode : Option (Phase p)}

theorem finds_phase (hk : ((p:ℕ) : End X) = 0) (k : G.Kind)
    (hs : W.Seek p mode)
    {s : Set (Test G)} (hf : s.Finite) (hd : s.Pairwise Test.Apart)
    (l : List (s × Bool))
    (survives : stableRank (l.map (fun i ↦ reject i.2 (Test.run W i.1))).prod ≠ 0) :
    ∃ q, (mode ≠ none → mode = some q) ∧ ∀ i ∈ l, q ∉ Test.forecast p i.1.1 i.2 := by
  let := hf.fintype
  -- Configuration and cell tuple, probes side by side.
  let F : G.Frame (s × Bool) := {
    kind := fun (t,b) ↦ t.1.pair.kind b
    axis := ⟨fun (t,b) ↦ t.1.pair.axis b, by
      rintro ⟨⟨t,ht⟩,b⟩ ⟨⟨u,hu⟩,c⟩ h
      by_cases e : t = u
      · subst u
        cases t.pair.axis.injective h
        rfl
      · exact (Set.disjoint_left.mp (hd ht hu e) (Set.mem_range_self b) ⟨c,h.symm⟩).elim⟩
  }
  let m : Cell (s × Bool) := fun (t,b) ↦ t.1.recipe.cell b
  let e (t : s) : Bool ↪ s × Bool := ⟨Prod.mk t, fun _ _ h ↦ congrArg Prod.snd h⟩
  let z (i : s × Bool) :=
    i.1.1.recipe.bad (e i.1) (W.net F).c m i.2
  have actual (l' : List (s × Bool)) :
      ((W.net F).eval (l'.map z).prod).entry m m =
        (l'.map (fun i ↦ reject i.2 (Test.run W i.1))).prod := by
    induction l' with
    | nil => simp
    | cons i l' ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, map_mul,
        (i.1.1.recipe.bad_diagonal (W.net F) (e i.1) m i.2).mul_entry, ih,
        Probe.bad_entry _ _ _ _ _ rfl]
      rfl

  -- Maximize stable rank of the rejection product.
  rw [← actual] at survives
  have hp := (stableRank_nonneg _).lt_of_ne survives.symm
  have hX := hp.trans_le (stableRank_le_len _)
  obtain ⟨_,_,_,_,_,N,q,focus,hmode,high⟩ :=
    W.focus hX hk ⟨k⟩ hs F (.high (l.map z).prod m)
  refine ⟨q, hmode, ?_⟩
  intro i hi hb
  have hz : N.eval (z i) = 0 :=
    focus.vanishes i.1.1.recipe m rfl i.2 hb
  have vanish : N.eval (l.map z).prod = 0 := by
    rw [map_list_prod, List.map_map]
    exact List.prod_eq_zero (List.mem_map.mpr ⟨i,hi,hz⟩)
  simp only [Aim.score, vanish, LM.entry_zero, stableRank_zero, zero_div] at high
  exact high.not_gt (div_pos hp hX)

theorem compatible (hk : ((p:ℕ) : End X) = 0) (tune : Tuning p W)
    (s : Set (Test G)) (hf : s.Finite) (hd : s.Pairwise Test.Apart) :
    Compatible (Test.run W) (Test.forecast p) s := by
  intro l h
  obtain ⟨q,_,hq⟩ := finds_phase hk (tune.chart 0)
    (show W.Seek p none from ⟨tune⟩) hf hd l h
  exact ⟨q,hq⟩

theorem approves_of_transitive (hk : ((p:ℕ) : End X) = 0)
    (q) (ht : W.TransitiveAt p q) (P : G.Pair) :
    Approves p W P q := by
  intro Z b hb
  rw [unit_opposite_iff, reject_not, ← live_eq_one]
  have hz : live (reject b (Z.run W P)) = 0 := by
    rw [live_eq_zero]
    by_contra h
    let t : Test G := ⟨P,Z⟩
    let i : ({t} : Set (Test G)) × Bool := (⟨t,rfl⟩,b)
    obtain ⟨q',eqn,hq'⟩ := finds_phase hk (P.kind false)
      (show W.Seek p (some q) from ht) (Set.finite_singleton t) (by simp)
      [i] (by rw [List.map_singleton, List.prod_singleton]; exact h)
    cases Option.some.inj (eqn (by simp))
    exact hq' i (by simp) hb
  simpa [hz] using live_one_sub (reject b (Z.run W P))

theorem signals (hk : ((p:ℕ) : End X) = 0) (tune : Tuning p W) :
    ∃ S : Spin len p X, Signals W S :=
  exists_signals (tune.chart 0) (compatible hk tune)
    (fun t ↦ t.recipe.supported_run W t.pair)
    (approves_of_transitive hk)

end Weft

end BSDSpec.Timepiece.Comb

end OAI.NumberTheory.BirchSwinnertonDyer
