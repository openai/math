module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp.Duel

/-!
# Balanced saturation and simultaneous clearance
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Classical

/-! ### Enlarging windows -/

namespace Quad

private lemma longer (X : Seg) (x : ℝ) : ∃ Z, X.Pre Z ∧ x < Z.hi :=
  ⟨⟨X.lo, max X.hi (x + 1), X.le.trans (le_max_left ..)⟩, ⟨rfl, le_max_left ..⟩,
    (lt_add_one x).trans_le (le_max_right ..)⟩

lemma center_layer (R : Quad) (k r a : ℝ) :
    ∃ X Z Y : Seg, R.Pre ⟨Z, Y⟩ ∧ Z.Suf X ∧ (Quad.mk X Y).Tall r ∧
      X.lo + k * r ≤ a ∧ a < X.hi := by
  obtain ⟨Z, i, hi⟩ := longer R.x a
  let X : Seg := ⟨min Z.lo (a - k * r), Z.hi, (min_le_left ..).trans Z.le⟩
  obtain ⟨Y, j, L⟩ := (Quad.mk X R.y).exists_tall r
  refine ⟨X, Z, Y, ⟨i, j⟩, ⟨min_le_left .., rfl⟩, L, ?_, hi⟩
  rw [← le_sub_iff_add_le]
  exact min_le_right ..

lemma ready (R : Quad) (w d : ℝ) {ι : Type*} (s : Finset ι) (r a : ι → ℝ) :
    ∃ u S, R.Pre S ∧ R.x.hi + R.y.hi ≤ u ∧ S.Focus w d u ∧
      ∀ i ∈ s, S.Tall (r i) ∧ a i < S.x.hi := by
  obtain ⟨A, hA⟩ := (s.finite_toSet.image a).bddAbove
  obtain ⟨B, hB⟩ := (s.finite_toSet.image r).bddAbove
  let u := max (R.x.hi + R.y.hi) (R.x.lo + R.y.lo + w)
  obtain ⟨X, x, hx⟩ := longer R.x (max (u + d - R.y.lo) A)
  obtain ⟨Y, y, hy⟩ := longer R.y (max (u + d - X.lo) (X.w + B + R.y.lo))
  rw [max_lt_iff, y.1] at hx hy
  refine ⟨u, ⟨X, Y⟩, ⟨x, y⟩, le_max_left .., ⟨?_, sub_lt_iff_lt_add.mp hx.1,
    by rw [add_comm _ Y.hi]; exact sub_lt_iff_lt_add.mp hy.1⟩, ?_⟩
  · simpa only [← x.1, ← y.1] using (le_max_right _ _ : R.x.lo + R.y.lo + w ≤ u)
  exact fun i hi => ⟨(add_le_add le_rfl (hB ⟨i, hi, rfl⟩)).trans_lt (lt_sub_iff_add_lt.mpr hy.2),
    (hA ⟨i, hi, rfl⟩).trans_lt hx.2⟩

end Quad

/-! ### Saturation at a split -/

private lemma both {X : Type*} [Lattice X] [BoundedOrder X] [MetricSpace X] [LengthLattice X]
    {P Q S U : X} (lo : S ≤ P ⊓ Q) (hi : U ≤ P ⊔ Q)
    (balance : cost S + cost U = cost P + cost Q) :
    S = P ⊓ Q ∧ U = P ⊔ Q := by
  rw [← cost_inf_add_cost_sup P Q] at balance
  exact ⟨eq_of_cost_le lo (by linarith [cost_anti hi]),
    eq_of_cost_le hi (by linarith [cost_anti lo])⟩

namespace Room
open WSys Subobject Quad

variable {C : Type*} [Category* C] [Abelian C]
variable {P : Type*} [PartialOrder P] [AddCommGroup P] [IsOrderedAddMonoid P]
variable {U : Room P C} {m : Market P} {d : ℝ}
variable {R S : Quad} {p q v : P} {t : P} {a b u k : ℝ}

variable [Length C] [Length.Complete C] [Module ℝ P]

namespace Fair
variable (h : U.Fair d m)
include h

omit [Length.Complete C] in
lemma price {M E : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hM : 1 ≤ M)
    (contact : m.touch p q M E) (w : R.Wide (M * (m.mass p + m.mass q))) :
    cost (U.ink t p R ⊔ U.ink t q R) = d * E := by
  have e := h.wide hp hq hM contact 1 zero_le_one t R
  rw [one_smul, one_mul] at e
  exact e w

variable [PosSMulMono ℝ P]

lemma restrict (g : m.Spring p q k) :
    U.layer m t (p + q) k a R ≤ U.layer m t p k a R := by
  refine layer_restrict g.first g.second g.mass (fun u hu => ?_)
  rw [← h.mass_smul]
  exact h.reaches g.first (smul_nonneg hu.1 g.second) g.angle le_rfl (g.pq u hu)

omit [Length.Complete C] [PosSMulMono ℝ P] in
private lemma stages (g : m.Spring p q k) (L : R.Tall (m.mass (p + q))) :
    m.mass p ≤ m.mass (p + q) ∧ m.mass q ≤ m.mass (p + q) ∧
      R.Tall (m.mass p) ∧ R.Tall (m.mass q) := by
  rw [g.mass] at L ⊢
  have lp := le_add_of_nonneg_right (a := m.mass p) (h.mass_nonneg g.second)
  have lq := le_add_of_nonneg_left (a := m.mass q) (h.mass_nonneg g.first)
  exact ⟨lp, lq, lt_of_le_of_lt (by gcongr) L, lt_of_le_of_lt (by gcongr) L⟩

/-- At a central score, both the simultaneous test and matching of
representatives are exact. -/
lemma saturated (g : m.Spring p q k) (L : R.Tall (m.mass (p + q)))
    (lo : R.x.lo + k * m.mass (p + q) ≤ a) (hi : a < R.x.hi) (t : P) :
    U.layer m t (p + q) k a R = U.layer m t p k a R ⊓ U.layer m t q k a R ∧
    U.ink t p R ⊔ U.ink t q R = U.layer m t p k a R ⊔ U.layer m t q k a R := by
  refine both (le_inf (h.restrict g) (by rw [add_comm]; exact h.restrict g.symm))
    (sup_le_sup ink_le_layer ink_le_layer) ?_
  have hk := zero_lt_one.trans_le g.angle
  obtain ⟨lp, lq, P, Q⟩ := h.stages g L
  have nn := add_nonneg g.first g.second
  have w : R.Wide (k * (m.mass p + m.mass q)) := by
    have x : k * m.mass (p + q) < R.x.w := by unfold Seg.w; linarith
    rw [← g.mass]
    exact ⟨x, x.trans ((le_add_of_nonneg_right (h.mass_nonneg nn)).trans_lt L)⟩
  rw [h.layer_cost nn hk L t lo hi.le,
    h.layer_cost g.first hk P t (le_trans (by gcongr) lo) hi.le,
    h.layer_cost g.second hk Q t (le_trans (by gcongr) lo) hi.le,
    h.price g.first g.second g.angle g.fairway w, g.mass]
  ring

lemma merge (g : m.Spring p q k) (hv : 0 ≤ v)
    (gp : U.Reaches m p v k b) (gq : U.Reaches m q v k b) :
    U.Reaches m (p + q) v k b := by
  intro t R
  obtain ⟨X, Z, Y, i, j, L, lo, hi⟩ := R.center_layer k (m.mass (p + q)) (R.x.lo + b)
  obtain ⟨-, -, P, Q⟩ := h.stages g L
  have hk := zero_lt_one.trans_le g.angle
  have nn := add_nonneg g.first g.second
  rw [← (h.deep _ hv).pre i]
  refine (push_mono _ ?_).trans (layer_push nn i.le)
  rw [← h.layer_suf nn hk L j, (h.saturated g L lo hi t).1, pull_inf,
    h.layer_suf g.first hk P j, h.layer_suf g.second hk Q j, i.1.1]
  exact le_inf (gp _ _) (gq _ _)

lemma gain (g : m.Gain p q k b) : U.Reaches m p q k b := by
  induction g with
  | free hp _ hr => exact h.reaches_free hp hr
  | zero hp => exact U.reaches_zero m hp _
  | proportional hp _ hu =>
    rw [h.mass_smul]
    exact U.reaches_smul m hp _ hu
  | contact hp hq hM le x => exact h.reaches hp hq hM le x
  | add gp gq up uq => exact up.add uq gp.first gp.second gq.second
  | merge s gp _ up uq => exact h.merge s gp.second up uq
  | down _ hl le ih => exact ih.down hl le
  | anti _ le ih => exact ih.anti le


-- One summand p; complement q; numerator v.
private lemma lift (dv : m.Cable p q k b)
    (w : R.x.w ≤ a) (e : R.Pre S) (L : S.Tall (m.mass p))
    (hi : R.x.lo + (a + k * m.mass p + b) < S.x.hi)
    (g : U.ink t v S ≤ U.layer m t p k (S.x.lo + (a + k * m.mass p + b)) S) :
    U.ink t v S ≤ U.ink t p S ⊔
      (U.ink t q S ⊓ (U.ink t (p + q) R).pull ((U.atTwist t).arr e.le)) := by
  let z := R.x.lo + (a + k * m.mass p)
  have lo : S.x.lo + k * m.mass p ≤ z := by
    unfold z
    rw [e.1.1]
    linarith only [R.x.w_nonneg.trans w]
  have late : R.x.hi + k * m.mass p ≤ z := by
    unfold z
    unfold Seg.w at w
    linarith only [w]
  rw [← add_assoc] at hi
  have dv' := h.cable dv (sub_le_self t dv.second) (sub_sub_cancel ..) L lo hi
  rw [← e.1.1, ← add_assoc] at g
  refine ((g.trans dv'.1).trans (sup_le_sup le_rfl (le_inf ?_ ?_)))
  · rw [U.ink_eq t dv.second]
    exact push_le_image _ _
  rw [← push_le_iff_le_pull, ← push_comp, ← U.natural, push_comp,
      ← U.grow_ink_add t dv.second dv.first]
  exact push_mono _ ((layer_push dv.first e.le).trans
    (h.clears dv.first (zero_le_one.trans dv.angle) late))

omit [PosSMulMono ℝ P] in
private lemma high (t : P) (q : P) (hq : 0 ≤ q) (e : R.Pre S) (hi : R.x.hi + R.y.hi ≤ u) :
    U.ink t q S ⊔ (U.atTwist t).F S u ≤
      (U.ink t q R).pull ((U.atTwist t).arr e.le) := by
  rw [← push_le_iff_le_pull, push_sup, ((h.exact t).normal S).pre_F e]
  refine sup_le (U.ink_push _ hq _) (F_le fun T i high => ?_)
  exact (high.not_ge ((add_le_add (T.x.le.trans i.1.2.le)
    (T.y.le.trans i.2.2.le)).trans hi)).elim

open Finset

/-- Effective profile v clears a window if, on larger windows with
the same starts, it reaches in each branch the layer covering
all *other* branches' division lags, plus the full weighted
width of that branch and the desired clearance. -/
theorem clearance {ι : Type*} [DecidableEq ι] {s : Finset ι} {p : ι → P} {k : ι → ℝ}
    {b : ι → ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i) (hv : 0 ≤ v) (hk : ∀ i ∈ s, 1 ≤ k i)
    (cb : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → m.Cable (p i) (p j) (k i) (b i j)) (w : R.x.w ≤ a)
    (g : ∀ i ∈ s, ∀ S, R.Pre S → U.ink t v S ≤ U.layer m t (p i) (k i)
      (S.x.lo + (a + k i * m.mass (p i) + ∑ j ∈ s.erase i, b i j)) S) :
    U.ink t v R ≤ U.ink t (∑ i ∈ s, p i) R := by
  have bunch {i u} (ne : i ∉ u) (sub : insert i u ⊆ s) :
      m.Cable (p i) (∑ j ∈ u, p j) (k i) (∑ j ∈ u, b i j) := by
    have hi := sub (mem_insert_self ..)
    exact .sum (hp i hi) (hk i hi) u (fun j hj =>
      cb i hi j (sub (mem_insert_of_mem hj)) (fun e => ne (e ▸ hj)))
  let K (u : Finset ι) := U.ink t (∑ i ∈ u, p i)
  have single i : K {i} = U.ink t (p i) := by simp [K]
  have base A : K ∅ A = ⊤ := by
    unfold K
    rw [sum_empty, h.ink_top le_rfl (by simpa using h.mass_smul 0 0)]
  have step i u (ne : i ∉ u) (sub : insert i u ⊆ s) :
      ∃ w δ, (U.atTwist t).Knot (K {i}) (K u) (K (insert i u)) w δ := by
    rw [single]
    unfold K
    rw [sum_insert ne]
    exact ⟨_, _, h.knot t (bunch ne sub) (le_max_left ..) (le_max_right ..)⟩
  obtain ⟨z, δ, kernel⟩ := raw_kernel s K base step
  obtain ⟨u, S, e, hi, f, room⟩ := R.ready z δ s (fun i => m.mass (p i)) (fun i =>
    R.x.lo + (a + k i * m.mass (p i) + ∑ j ∈ s.erase i, b i j))
  let good := (K s R).pull ((U.atTwist t).arr e.le)
  have ker : (⨅ i ∈ s, K {i} S) ≤ good :=
    (kernel f).trans (h.high t _ (sum_nonneg hp) e hi)
  rw [← (h.deep _ hv).pre e, push_le_iff_le_pull]
  refine (corrections s (fun i => K {i} S) (fun i => K (s.erase i) S ⊓ good) _
    ?_ ?_).trans (sup_le ker (iSup₂_le fun _ _ => inf_le_right))
  · intro i hi
    have cab := bunch (notMem_erase i s) (insert_erase hi).subset
    have one := h.lift cab w e (room i hi).1 (room i hi).2 (g i hi S e)
    rw [single]
    rwa [add_sum_erase s p hi] at one
  · intro i _ j hj ne
    rw [single]
    refine inf_le_left.trans (U.ink_anti t (hp j hj) ?_ S)
    exact single_le_sum (fun l hl => hp l (mem_of_mem_erase hl))
      (mem_erase.mpr ⟨ne.symm, hj⟩)

lemma over (t : P) (c : m.Over p q a) (w : R.x.w ≤ a) :
    U.ink t p R ≤ U.ink t q R := by
  cases c with
  | «enough» hq le => exact U.ink_anti _ hq le _
  | coalition g =>
    exact h.clearance g.first g.second g.angle g.cable w (fun i hi S _ => h.gain (g.gain i hi) t S)

theorem license_aux (t : P) : (U.atTwist t).License d m (U.ink t) where
  strong := h.strong t
  wide hp hq hM touch _ w := h.price hp hq hM touch w
  knot := h.knot t
  over g _ w := h.over t g w

end Fair
end Room
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp
