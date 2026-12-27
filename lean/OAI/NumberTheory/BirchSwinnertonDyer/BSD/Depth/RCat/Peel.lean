module
import Mathlib.Analysis.Normed.Group.Tannery
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.WeightSum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Coordinates

/-!
# Null families in arithmetic depth

Families subject to a *fixed* control and converging entrywise to
zero in rank. This is an ideal among uniformly controlled families.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.RCat
open CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound RankCat Filter Topology

variable {C : Type*} [Category* C] [Preadditive C] [RankCat C]
variable {T : TameSys C} [T.Law] {r : Regime}
variable {X Y Z : RCat T r} {I : Type}

/-- Uniform bound. -/
def Uniform (f : I → (X ⟶ Y)) : Prop :=
  ∃ l, RWt T r (fun _ => 0) (fun _ => l) (fun i => (f i).mat)

/-- Uniform net converging entrywise to zero. -/
structure Fades (L : Filter I) (f : I → (X ⟶ Y)) : Prop where
  uniform : Uniform f
  entry (y : Y.ι) (x : X.ι) : Tendsto (fun i => f i y x) L (𝓝 0)

namespace Uniform

variable {f g : I → (X ⟶ Y)}

lemma const (f : X ⟶ Y) : Uniform (fun _ : I => f) :=
  ⟨_, f.rbound.choose_spec.const _⟩

lemma reindex (h : Uniform f) {J : Type} (a : J → I) :
    Uniform (fun j => f (a j)) :=
  ⟨_, h.choose_spec.reindex a⟩

variable [T.RankComplete]

lemma comp (h : Uniform f) {g : I → (Y ⟶ Z)} (k : Uniform g) :
    Uniform (fun i => f i ≫ g i) :=
  ⟨_, h.choose_spec.comp k.choose_spec (.const ..) (.const ..)⟩

lemma add (h : Uniform f) (k : Uniform g) : Uniform (fun i => f i + g i) :=
  ⟨_, h.choose_spec.add_sup k.choose_spec⟩

lemma neg (h : Uniform f) : Uniform (fun i => -f i) :=
  ⟨_, h.choose_spec.neg⟩

lemma sub (h : Uniform f) (k : Uniform g) : Uniform (fun i => f i - g i) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

lemma sum {J : Type*} {f : J → I → (X ⟶ Y)} (s : Finset J)
    (h : ∀ j ∈ s, Uniform (f j)) : Uniform (fun i => ∑ j ∈ s, f j i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact const _
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h _ (by simp)).add (ih (fun k hk => h k (by simp [hk])))

end Uniform

private lemma envelope (S : Shape) (p : S.ι → Prop)
    (z : I → S.ι → ℝ) (D : S.ι → ℝ) (hz : ∀ i j, z i j ≤ D j)
    (P : Growth) (charge : ∀ i j t, p j → 1 ≤ t → Real.exp (-t) < z i j →
      |(S.d j : ℝ)| ≤ P (ell (S.d j) + t)) :
    ∃ a, Summable a ∧ (∀ j, 0 ≤ a j) ∧ ∀ i j, p j → z i j ≤ a j := by
  let G : Grading (fun _ : Unit => 0) (fun _ => S.ι) :=
    ⟨fun _ j => (S.d j).natAbs, fun _ => S.finite, Format.const (fun _ : Unit => 0) S⟩
  obtain ⟨a,⟨Q,hQ⟩,ha,hs⟩ := G.allocation
  obtain ⟨c,-,hc⟩ := (P.comp (.id + (1 + Q))).ell_absorb (show (0 : ℝ) < 1/2 by norm_num)
  obtain ⟨N,hN⟩ := exists_nat_gt (2*c)
  refine ⟨fun j => if (S.d j).natAbs ≤ N then |D j| else Real.exp (-a ⟨(),j⟩), ?_, ?_, ?_⟩
  · refine (summable_of_sum_le (fun _ => (Real.exp_pos _).le) (hs ())).congr_cofinite ?_
    have h : Set.Finite {j | (S.d j).natAbs ≤ N} := Set.finite_coe_iff.mp (S.finite _)
    filter_upwards [h.compl_mem_cofinite] with j hj
    exact (_root_.ite_eq_right hj).symm
  · intro j; beta_reduce; split <;> positivity
  · intro i j hj
    beta_reduce; split
    · exact (hz i j).trans (le_abs_self (D j))
    rename_i hi
    by_contra! ht
    have h := charge i j (1 + a ⟨(),j⟩) hj (by linarith [ha ⟨(),j⟩])
      ((Real.exp_le_exp.mpr (show -(1+_) ≤ _ by linarith)).trans_lt ht)
    specialize hQ ⟨(),j⟩
    simp [G, Grading.param, ell_abs, abs_of_nonneg (ell_nonneg _)] at hQ
    simp only [Growth.comp_apply,Growth.add_apply,Growth.one_apply,Growth.id_apply] at hc
    have w := h.trans ((P.mono (add_le_add (le_max_right 0 _)
      (add_le_add le_rfl ((le_abs_self _).trans hQ)))).trans (hc (S.d j)))
    have : |(S.d j : ℝ)| ≤ N := by linarith
    apply hi
    rw [← Int.cast_abs, ← Nat.cast_natAbs] at this
    exact_mod_cast this

private def ballast (A B : Shape) (n : ℕ) :
    {p : A.ι × B.ι // (|A.d p.1| + |B.d p.2|).natAbs ≤ n} ↪ A.Ball n × B.Ball n where
  toFun
    | ⟨⟨x,y⟩, h⟩ =>
      have h' : (A.d x).natAbs + (B.d y).natAbs ≤ n := by
        simpa [← Int.ofNat_le, abs_of_nonneg (show 0 ≤ |A.d x| + |B.d y| by positivity)] using h
      (⟨x,by omega⟩, ⟨y,by omega⟩)
  inj' _ _ h := Subtype.ext (congrArg (fun p => (p.1.val,p.2.val)) h)

private abbrev grid (A B : Shape) : Shape where
  ι := A.ι × B.ι
  d p := |A.d p.1| + |B.d p.2|
  finite n := Finite.of_injective _ (ballast A B n).injective
  moderate := (A.moderate.mul B.moderate).of_le' fun n => by
    rw [abs_of_nonneg (Nat.cast_nonneg _), ← Nat.cast_mul, ← Nat.card_prod, Nat.cast_le]
    exact Nat.card_le_card_of_injective _ (ballast A B n).injective

namespace Uniform

variable {f : I → (X ⟶ Y)}

omit [T.Law]
lemma deviation (h : Uniform f) :
    ∃ (l : Label) (P : Growth), ∀ i y x t, 1 ≤ t →
      Real.exp (-t) < rk (f i y x) →
        X.d x - l.s (Y.d y) ≤ P (ell (X.d x) + ell (Y.d y) + t) := by
  obtain ⟨l,w⟩ := h
  obtain ⟨P,k⟩ := w.charge
  refine ⟨l,P * .const l.K,fun i y x t ht hz => ?_⟩
  specialize k ⟨i,x,y⟩ t ht hz
  rw [abs_of_nonneg (Entry.param_nonneg ..)] at k
  simp only [Entry.param,abs_zero,zero_add,Label.phi, neg_neg] at k
  rw [Growth.mul_apply,Growth.const_apply,abs_of_pos l.pos]
  exact (le_max_left ..).trans ((div_le_iff₀ l.pos).mp k)

private lemma cost (l : Label) (P : Growth) (r s : ℝ) :
    ∃ Q : Growth, ∀ x y t : ℝ, r ≤ x → y ≤ s → 1 ≤ t →
    x - l.s y ≤ P (ell x + ell y + t) → |x| + |y| ≤ Q (ell (|x| + |y|) + t) := by
  let q := P.comp (.id + .id)
  refine ⟨((q + .const (l.s s)) + .const r)
    + (.const s + (q + .const r) * .const (Real.exp (-l.b))⁻¹),
    fun x y t hx hy ht h => ?_⟩
  set w := ell (|x| + |y|)
  have hq : x - l.s y ≤ q (w+t) := by
    have a : ell x ≤ w := ell_le_iff.mpr ((le_add_of_nonneg_right (abs_nonneg _)).trans (le_abs_self _))
    have b : ell y ≤ w := ell_le_iff.mpr ((le_add_of_nonneg_left (abs_nonneg _)).trans (le_abs_self _))
    simp only [q,Growth.comp_apply,Growth.add_apply,Growth.id_apply]
    exact h.trans (P.mono (by linarith [le_max_right 0 (w+t)]))
  simp only [Growth.add_apply, Growth.mul_apply, Growth.const_apply]
  have ha := q.nonneg (w+t)
  apply add_le_add
  · have h' : l.s y ≤ l.s s := by unfold Label.s; gcongr
    rw [abs_le]
    constructor
    · linarith [neg_le_abs r, abs_nonneg (l.s s)]
    · linarith [le_abs_self (l.s s), abs_nonneg r]
  · rcases le_total 0 y with e|e
    · rw [abs_of_nonneg e]
      exact le_add_of_le_of_nonneg (hy.trans (le_abs_self _)) (mul_nonneg
        (add_nonneg ha (abs_nonneg _)) (abs_nonneg _))
    · rw [abs_of_nonpos e]
      refine le_add_of_nonneg_of_le (abs_nonneg _) ?_
      rw [abs_of_pos (inv_pos.mpr (Real.exp_pos _)), ← div_eq_mul_inv,
        le_div_iff₀ (Real.exp_pos _)]
      rw [l.s_of_nonpos e] at hq
      linarith [neg_le_abs r]

/-- Through the opposite quadrant the entry ranks have a *doubly*
summable envelope. -/
lemma quadrant (h : Uniform f) (d e : ℤ) :
    ∃ a, Summable a ∧ (∀ p, 0 ≤ a p) ∧ ∀ i (p : X.ι × Y.ι),
      (d ≤ X.d p.1 ∧ Y.d p.2 ≤ e) → rk (f i p.2 p.1) ≤ a p := by
  obtain ⟨l,P,k⟩ := h.deviation
  obtain ⟨Q,w⟩ := cost l P d e
  refine envelope (grid X.seq.toShape Y.seq.toShape) _ _
    (fun p => rk (𝟙 (Y.obj p.2))) (fun i p => ?_) Q ?_
  · simpa using rk_comp_le_right (f i p.2 p.1) (𝟙 _)
  rintro i ⟨x,y⟩ t ⟨a,b⟩ ht hr
  change |(↑(|X.d x| + |Y.d y|) : ℝ)| ≤ _
  rw [abs_of_nonneg (by positivity)]
  simpa [grid] using w (X.d x) (Y.d y) t
    (Int.cast_le.mpr a) (Int.cast_le.mpr b) ht (k i y x t ht hr)

lemma row (h : Uniform f) (y : Y.ι) :
    ∃ a, Summable a ∧ (∀ x, 0 ≤ a x) ∧
      ∀ i x, 0 ≤ X.d x → rk (f i y x) ≤ a x := by
  obtain ⟨a,ha,n,k⟩ := h.quadrant 0 (Y.d y)
  exact ⟨fun x => a (x,y), ha.comp_injective (i := fun x => (x,y)) (by intro x x'; simp),
    fun _ => n _, fun i x e => k i (x,y) ⟨e,le_rfl⟩⟩

lemma col (h : Uniform f) (x : X.ι) :
    ∃ a, Summable a ∧ (∀ y, 0 ≤ a y) ∧
      ∀ i y, Y.d y ≤ 0 → rk (f i y x) ≤ a y := by
  obtain ⟨a,ha,n,k⟩ := h.quadrant (X.d x) 0
  exact ⟨fun y => a (x,y), ha.comp_injective (i := fun y => (x,y)) (by intro y y'; simp),
    fun _ => n _, fun i y e => k i (x,y) ⟨le_rfl,e⟩⟩

lemma through (h : Uniform f) {g : I → (Y ⟶ Z)} (k : Uniform g)
    (x : X.ι) (z : Z.ι) :
    ∃ a, Summable a ∧ ∀ i y, rk (f i y x ≫ g i z y) ≤ a y := by
  obtain ⟨a,ha,na,ra⟩ := h.col x
  obtain ⟨b,hb,nb,rb⟩ := k.row z
  refine ⟨_,ha.add hb,fun i y => ?_⟩
  rcases le_total (Y.d y) 0 with w|w
  · exact (rk_comp_le_left ..).trans ((ra i y w).trans (le_add_of_nonneg_right (nb y)))
  · exact (rk_comp_le_right ..).trans ((rb i y w).trans (le_add_of_nonneg_left (na y)))

end Uniform

variable [T.RankComplete]
variable {L : Filter I} {f g : I → (X ⟶ Y)} {a : I → (Y ⟶ Z)}

private lemma rk_tsum_le {U V : C} {j : I → (U ⟶ V)}
    {p : I → ℝ} (hp : Summable p) (h : ∀ i, rk (j i) ≤ p i) :
    rk (∑' i, j i) ≤ ∑' i, p i := by
  change ∀ i, ‖j i‖ ≤ p i at h
  have e := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h hp
  exact (norm_tsum_le_tsum_norm e).trans (e.tsum_le_tsum h hp)

/-- Entry rank bounded through any summable majorant. -/
lemma comp_bound (f : X ⟶ Y) (a : Y ⟶ Z) (x : X.ι) (z : Z.ι)
    {p : Y.ι → ℝ} (hp : Summable p) (h : ∀ y, rk (f y x ≫ a z y) ≤ p y) :
    rk ((f ≫ a) z x) ≤ ∑' y, p y := by
  rw [MatSystem.mat_comp, Mat.comp_apply]
  exact rk_tsum_le hp h

lemma Uniform.fades_comp (h : Uniform f) (k : Uniform a)
    (t : ∀ x y z, Tendsto (fun i => rk (f i y x ≫ a i z y)) L (𝓝 0)) :
    Fades L (fun i => f i ≫ a i) := by
  refine ⟨h.comp k, fun z x => ?_⟩
  obtain ⟨p,hp,j⟩ := h.through k x z
  have d := tendsto_tsum_of_dominated_convergence hp (fun y => t x y z)
    (Eventually.of_forall fun i y => by rw [Real.norm_of_nonneg (rk_nonneg _)]; exact j i y)
  rw [tsum_zero] at d
  exact squeeze_zero_norm (fun i => comp_bound _ _ _ _
    (Summable.of_nonneg_of_le (fun _ => rk_nonneg _) (j i) hp) (fun _ => le_rfl)) d

namespace Fades

omit [T.Law] [T.RankComplete] in
lemma rank (h : Fades L f) (y x) :
    Tendsto (fun i => rk (f i y x)) L (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mp (h.entry y x)

lemma post (h : Fades L f) (k : Uniform a) : Fades L (fun i => f i ≫ a i) :=
  h.uniform.fades_comp k (fun x y _ =>
    squeeze_zero (fun _ => rk_nonneg _) (fun _ => rk_comp_le_left ..) (h.rank y x))

lemma pre (k : Fades L a) (h : Uniform f) : Fades L (fun i => f i ≫ a i) :=
  h.fades_comp k.uniform (fun _ y z =>
    squeeze_zero (fun _ => rk_nonneg _) (fun _ => rk_comp_le_right ..) (k.rank z y))

lemma zero : Fades L (fun _ => (0 : X ⟶ Y)) :=
  ⟨.const _,fun _ _ => tendsto_const_nhds⟩

lemma const_iff [L.NeBot] (f : X ⟶ Y) : Fades L (fun _ => f) ↔ f = 0 := by
  constructor
  · intro h
    exact MatSystem.hom_ext (Mat.ext fun y x =>
      tendsto_nhds_unique tendsto_const_nhds (h.entry y x))
  · rintro rfl; exact zero

lemma add (h : Fades L f) (k : Fades L g) :
    Fades L (fun i => f i + g i) :=
  ⟨h.uniform.add k.uniform, fun y x => by simpa only [add_zero] using! (h.entry y x).add (k.entry y x)⟩

lemma neg (h : Fades L f) : Fades L (fun i => -f i) :=
  ⟨h.uniform.neg, fun y x => by
    simpa only [neg_zero] using! (h.entry y x).neg⟩

lemma sub (h : Fades L f) (k : Fades L g) :
    Fades L (fun i => f i - g i) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

lemma sum {J : Type*} {f : J → I → (X ⟶ Y)} (s : Finset J)
    (h : ∀ j ∈ s, Fades L (f j)) :
    Fades L (fun i => ∑ j ∈ s, f j i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h _ (by simp)).add (ih (fun k hk => h k (by simp [hk])))

omit [T.RankComplete] in
lemma reindex (h : Fades L f) {J : Type} {M : Filter J} {i : J → I} (k : Tendsto i M L) :
    Fades M (fun j => f (i j)) :=
  ⟨h.uniform.reindex i, fun y x => (h.entry y x).comp k⟩

end Fades

lemma cutoff {J : Type} (d : J → ℤ) {p : J → ℝ} (hp : Summable p) (np : ∀ j, 0 ≤ p j)
    {ε : ℝ} (e : 0 < ε) :
    ∃ n : ℤ, ∃ q : J → ℝ, Summable q ∧ (∀ j, 0 ≤ q j) ∧ (∑' j, q j) ≤ ε ∧
      n ≤ 0 ∧ ∀ j, d j < n → q j = p j := by
  let a (n : ℤ) j := if d j < n then p j else 0
  have na n j : 0 ≤ a n j := by unfold a; split <;> [exact np _; rfl]
  have le n j : a n j ≤ p j := by unfold a; split <;> [exact le_rfl; exact np _]
  have t : Tendsto (fun n => ∑' j, a n j) atBot (𝓝 (∑' _ : J, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence hp (fun j => tendsto_const_nhds.congr' ?_)
      (.of_forall fun n j => by rw [Real.norm_of_nonneg (na n j)]; exact le _ _)
    filter_upwards [eventually_le_atBot (d j)] with n hn
    exact (_root_.ite_eq_right hn.not_gt).symm
  rw [tsum_zero] at t
  obtain ⟨n,hn,h⟩ := ((eventually_le_atBot 0).and (t.eventually (ge_mem_nhds e))).exists
  exact ⟨n,a n,Summable.of_nonneg_of_le (na n) (le n) hp,na n,h,hn,fun _ l => _root_.ite_eq_left l⟩

/-- A far-negative source-supported row after a bounded family
is negligible on any fixed column. -/
lemma Uniform.early (h : Uniform f) (x : X.ι) {ε : ℝ} (e : 0 < ε) :
    ∃ n : ℤ, ∀ {Z : RCat T r} (a : Y ⟶ Z) (z : Z.ι),
      (∀ y, n ≤ Y.d y → a z y = 0) → ∀ i, rk ((f i ≫ a) z x) ≤ ε := by
  obtain ⟨p,hp,np,k⟩ := h.col x
  obtain ⟨n,q,hq,nq,b,hn,l⟩ := cutoff Y.d hp np e
  refine ⟨n,fun a z s i => (comp_bound _ _ _ _ hq (fun y => ?_)).trans b⟩
  rcases lt_or_ge (Y.d y) n with w|w
  · rw [l y w]
    exact (rk_comp_le_left ..).trans (k i y (w.le.trans hn))
  · rw [s y w,Limits.comp_zero,rk_zero]
    exact nq _

/-- A far-positive target-supported column before a bounded family
is negligible on any fixed row. -/
lemma Uniform.late (h : Uniform f) (y : Y.ι) {ε : ℝ} (e : 0 < ε) :
    ∃ n : ℤ, ∀ {Z : RCat T r} (a : Z ⟶ X) (z : Z.ι),
      (∀ x, X.d x < n → a x z = 0) → ∀ i, rk ((a ≫ f i) y z) ≤ ε := by
  obtain ⟨p,hp,np,k⟩ := h.row y
  obtain ⟨n,q,hq,nq,b,hn,l⟩ := cutoff (fun x => -X.d x) hp np e
  refine ⟨1 - n,fun a z s i => (comp_bound _ _ _ _ hq (fun x => ?_)).trans b⟩
  rcases lt_or_ge (X.d x) (1 - n) with w|w
  · rw [s x w,Limits.zero_comp,rk_zero]
    exact nq _
  · rw [l x (by omega)]
    exact (rk_comp_le_right ..).trans (k i x (by omega))

open MatSystem

variable {J : Type} [Finite J] {U V : J → RCat T r}

lemma sigmaMap_sum [Fintype J] (f : ∀ j, U j ⟶ V j) :
    sigmaMap f = ∑ j, σπ U j ≫ f j ≫ σι V j := by
  conv => lhs; rw [← Category.id_comp (sigmaMap f), ← sigma_total U, Preadditive.sum_comp]
  simp only [Category.assoc, σι_map]

lemma Uniform.sigma {f : I → ∀ j, U j ⟶ V j} (h : ∀ j, Uniform (fun i => f i j)) :
    Uniform (fun i => sigmaMap (f i)) := by
  let := Fintype.ofFinite J
  simp_rw [sigmaMap_sum]
  exact .sum _ fun j _ => (.const _ : Uniform _).comp ((h j).comp (.const _))

lemma Fades.sigma {f : I → ∀ j, U j ⟶ V j} (h : ∀ j, Fades L (fun i => f i j)) :
    Fades L (fun i => sigmaMap (f i)) := by
  let := Fintype.ofFinite J
  simp_rw [sigmaMap_sum]
  exact .sum _ fun j _ => ((h j).post (.const _)).pre (.const _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.RCat
