module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.BNLens

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RecordPrice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Diagonal

/-!
# Pricing rules in a lens
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology

namespace BSD.H

open BSD.Flat
variable {ι κ K L M N D : Type} [NormedField K] [Finite L] [Finite M] [Finite N]


lemma Zoom.Live.nonempty {z : Zoom ι} {F : Reel ι K L} (h : z.Live F) :
    Nonempty L := by
  obtain ⟨_,_,_,b⟩ := h.exists
  cases isEmpty_or_nonempty L with
  | inl _ =>
    exfalso
    apply b.ne_bot
    rw [Factor.price, TF.price_eq_bot]
    let := Fintype.ofFinite L
    ext
    simp [finsum_eq_sum_of_fintype]
  | inr e => exact e

private lemma raw_pair {t} {p : TF Point K} (hp : LocalTF t p)
    (L : Type) [Finite L] [Nonempty L] (x y) :
    (Factor.record x (id : L → L) * Factor.record y id).price p =
      ((dist x y * Real.log (Nat.card L) : ℝ) : EReal) := by
  classical
  by_cases e : x = y
  · rw [e, (Factor.holds_record _ _).mul_record]; simp
  · simpa [e,p.width_pair,hp.realizes x y] using
      (Factor.price_diag (Λ := L) p {x,y} (by simp))

namespace Lens

variable {l : Lens ι K} {F G H : Reel ι K L} {P : Reel ι K M} {Q : Reel ι K N}
  {x y : ι → Point} {s : L → D}

lemma good_of_eq {a : ℝ} {f : ι → ℝ} (lim : Tendsto f l.ul (𝓝 a))
    (e : l.Each fun i p ↦ (F i).price p = (f i : EReal)) :
    l.Good F ∧ l.press F = a := by
  apply good_of_tendsto
  · filter_upwards [e] with i h
    exact ⟨fun j ↦ Factor.bdd_of_eq (h j),
      ⟨|f i|, fun j ↦ by simp [Factor.cost_of_eq (h j)]⟩⟩
  · apply lim.congr'
    filter_upwards [e] with i h
    simp [avg, Ensemble.avg, fun j ↦ Factor.cost_of_eq (h j)]

lemma Good.cash (h : l.Good F) {a : ℝ} {f : ι → ℝ}
    (lim : Tendsto f l.ul (𝓝 a)) :
    l.Range F (Reel.cash f) a a :=
  h.range lim lim <| .of_forall fun _ _ ↦
    ⟨(Factor.price_mul_cash ..).ge,(Factor.price_mul_cash ..).le⟩

lemma record_pair [Nonempty L] (l : Lens ι K) {d : ℝ}
    (hd : Tendsto (fun i ↦ dist (x i) (y i)) l.ul (𝓝 d)) :
    l.Good (Reel.record x (id : L → L) * Reel.record y id) ∧
    l.press (Reel.record x (id : L → L) * Reel.record y id) = d * Real.log (Nat.card L) :=
  good_of_eq (hd.mul_const _) (l.each_tf.mono fun _ t j ↦ raw_pair (t j) _ _ _)

lemma record_id [Nonempty L] (l : Lens ι K) (x : ι → Point) :
    l.Good (Reel.record x (id : L → L)) ∧
    l.press (Reel.record x (id : L → L)) = 0 := by
  have e : let f := (Reel.record x (id : L → L) : Reel ι K L); f * f = f :=
    funext fun _ ↦ (Factor.holds_record _ _).mul_record
  simpa only [e, zero_mul] using l.record_pair (L := L) (x := x) (y := x) (d := 0)
    (by simp)

lemma good_one [Unique L] (l : Lens ι K) :
    l.Good (1 : Reel ι K L) ∧ l.press (1 : Reel ι K L) = 0 := by
  simpa only [show (id : L → L) = fun _ ↦ default from Subsingleton.elim ..,
    Reel.record_const] using l.record_id (L := L) 0

lemma Good.record_nonneg (h : l.Good F) (h' : l.Good (F * Reel.record x s)) :
    0 ≤ l.inc F (Reel.record x s) :=
  sub_nonneg.mpr (h.mono h' (.of_forall fun _ _ ↦ Factor.le_price_record ..))

private lemma raw_record_hi [Finite D] {A : Factor Point K L}
    {t} {p : TF Point K} (hp : LocalTF t p) {x y : Point} (k : A.Holds x s)
    {d : ℝ} (le : dist x y ≤ d) :
    (A * Factor.record y s).price p ≤
      A.price p + ((d * Real.log (Nat.card D) : ℝ) : EReal) := by
  have nonneg (n : ℕ) : 0 ≤ Real.log n := by
    rcases n.eq_zero_or_pos with e|e
    · simp [e]
    · exact Real.log_nonneg (by exact_mod_cast e)
  refine (k.price_copy hp.realizes hp.large y).trans
    (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr
      (mul_le_mul le ?_ (nonneg _) (dist_nonneg.trans le))))
  rcases (Nat.card (Set.range s)).eq_zero_or_pos with e|e
  · simpa [e] using nonneg (Nat.card D)
  · apply Real.log_le_log (by exact_mod_cast e)
    exact_mod_cast Nat.card_le_card_of_injective _ Subtype.val_injective

lemma Good.record_of_limit [Finite D] (h : l.Good F) (k : l.Holds F x s)
    {d : ℝ} {f : ι → ℝ}
    (lim : Tendsto f l.ul (𝓝 d))
    (le : ∀ᶠ i in l.ul, dist (x i) (y i) ≤ f i) :
    l.Range F (Reel.record y s) 0 (d * Real.log (Nat.card D)) := by
  refine h.range tendsto_const_nhds (lim.mul_const _) ?_
  filter_upwards [k, le, l.each_tf] with i k d t
  intro j
  exact ⟨by simpa using Factor.le_price_record ((l.atStep i).p j) (F i) (y i) s,
    raw_record_hi (t j) k d⟩

lemma Good.record [Finite D] (h : l.Good F) (k : l.Holds F x s)
    {d : ℝ} (le : ∀ᶠ i in l.ul, dist (x i) (y i) ≤ d) :
    l.Range F (Reel.record y s) 0 (d * Real.log (Nat.card D)) :=
  h.record_of_limit k tendsto_const_nhds le

lemma Good.record_range (h : l.Good F) (k : l.Holds F x s)
    {d : ℝ} (le : ∀ᶠ i in l.ul, dist (x i) (y i) ≤ d) :
    l.Range F (Reel.record y s) 0 (d * Real.log (Nat.card (Set.range s))) := by
  rw [Reel.record_congr y (s := s) (t := Set.rangeFactorization s) (fun _ _ ↦ by rw [Subtype.ext_iff]; rfl)]
  exact h.record (k.of fun _ _ e ↦ by exact Subtype.ext e) le

private lemma raw_move [Finite D] (A : Factor Point K L)
    {t} {p : TF Point K} (hp : LocalTF t p) {x y : Point}
    {d : ℝ} (le : dist x y ≤ d) (s : L → D) :
    (A * Factor.record y s).price p ≤
      (A * Factor.record x s).price p + ((d * Real.log (Nat.card D) : ℝ) : EReal) := by
  refine (Factor.le_price_record p _ x s).trans ?_
  rw [mul_right_comm]
  exact raw_record_hi hp ((Factor.holds_record x s).dvd (dvd_mul_left _ _)) le

lemma Good.move_of_limit [Finite D] (h : l.Good (F * Reel.record x s))
    {d : ℝ} {f : ι → ℝ}
    (lim : Tendsto f l.ul (𝓝 d))
    (le : ∀ᶠ i in l.ul, dist (x i) (y i) ≤ f i) :
    l.Good (F * Reel.record y s) ∧
    |l.press (F * Reel.record y s) - l.press (F * Reel.record x s)| ≤
      d * Real.log (Nat.card D) := by
  rw [abs_le]
  refine h.transfer (lim.mul_const _).neg (lim.mul_const _) ?_
  filter_upwards [le,l.each_tf] with i d t
  intro j
  refine ⟨?_,raw_move _ (t j) d _⟩
  rw [dist_comm] at d
  refine le_trans (add_le_add (raw_move (F i) (t j) d s) le_rfl) ?_
  rw [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero]
  exact le_rfl

lemma Good.move [Finite D] (h : l.Good (F * Reel.record x s))
    {d : ℝ} (le : ∀ᶠ i in l.ul, dist (x i) (y i) ≤ d) :
    l.Good (F * Reel.record y s) ∧
    |l.press (F * Reel.record y s) - l.press (F * Reel.record x s)| ≤
      d * Real.log (Nat.card D) :=
  h.move_of_limit tendsto_const_nhds le

lemma Good.move_range (h : l.Good (F * Reel.record x s))
    {d : ℝ} (le : ∀ᶠ i in l.ul, dist (x i) (y i) ≤ d) :
    l.Good (F * Reel.record y s) ∧
    |l.press (F * Reel.record y s) - l.press (F * Reel.record x s)| ≤
      d * Real.log (Nat.card (Set.range s)) := by
  have e (x) : (Reel.record x s : Reel ι K L) = Reel.record x (Set.rangeFactorization s) :=
    Reel.record_congr x (fun _ _ ↦ by rw [Subtype.ext_iff]; rfl)
  rw [e] at h
  rw [e,e x]
  exact h.move le

lemma Good.of_price_add (h : l.Good F) (g : l.Good P)
    (e : l.Each fun i p ↦ (Q i).price p = (F i).price p + (P i).price p) :
    l.Good Q ∧ l.press Q = l.press F + l.press P := by
  have key : ∀ᶠ i in l.ul, (l.atStep i).OK (Q i) ∧ l.avg Q i = l.avg F i + l.avg P i := by
    filter_upwards [e,h.ok,g.ok] with i e f p
    let t := (l.atStep i).p
    have w j : (Q i).price (t j) = (((F i).cost (t j) + (P i).cost (t j) : ℝ) : EReal) := by
      rw [e j,(f.bdd j).price_eq,(p.bdd j).price_eq,EReal.coe_add]
    have eq : (fun j ↦ (Q i).cost (t j)) =
        (fun j ↦ (F i).cost (t j)) + (fun j ↦ (P i).cost (t j)) :=
      funext fun j ↦ Factor.cost_of_eq (w j)
    exact ⟨⟨fun j ↦ Factor.bdd_of_eq (w j), eq.symm ▸ f.dom.add p.dom⟩,
      (congrArg (l.atStep i).mean eq).trans (map_add _ _ _)⟩
  exact good_of_tendsto (key.mono fun _ ↦ And.left)
    ((h.limit.add g.limit).congr' (key.mono fun _ p ↦ p.2.symm))

lemma Good.prod (h : l.Good F) (g : l.Good P) :
    l.Good (Reel.pull Prod.fst F * Reel.pull Prod.snd P) ∧
    l.press (Reel.pull Prod.fst F * Reel.pull Prod.snd P) = l.press F + l.press P :=
  h.of_price_add g (.of_forall fun _ _ ↦ Factor.price_prod ..)

private lemma each_equiv (l : Lens ι K) (F : Reel ι K L) (e : M ≃ L) :
    l.Each fun i p ↦ (Reel.pull e F i).price p = (F i).price p :=
  .of_forall fun _ _ ↦ Factor.price_pull_equiv ..

@[simp] lemma press_equiv (l : Lens ι K) (F : Reel ι K L) (e : M ≃ L) :
    l.press (Reel.pull e F) = l.press F :=
  press_eq (each_equiv ..)

@[simp] lemma good_equiv (e : M ≃ L) : l.Good (Reel.pull e F) ↔ l.Good F :=
  ⟨fun h ↦ (h.of_eq ((each_equiv l F e).mono fun _ h j ↦ (h j).symm)).1,
    fun h ↦ (h.of_eq (each_equiv ..)).1⟩

lemma Good.prod' (h : l.Good F) (g : l.Good P) (e : N ≃ L × M) :
    let Q := Reel.pull (fun n ↦ (e n).1) F * Reel.pull (fun n ↦ (e n).2) P
    l.Good Q ∧ l.press Q = l.press F + l.press P := by
  let R := Reel.pull Prod.fst F * Reel.pull Prod.snd P
  have w : l.Good (Reel.pull e R) ∧ l.press (Reel.pull e R) = _ :=
    ⟨(good_equiv e).mpr (h.prod g).1, (press_equiv ..).trans (h.prod g).2⟩
  simpa [R] using w

lemma good_pi {I : Type} [Fintype I] {J : I → Type} [∀ i, Finite (J i)]
    (V : ∀ i, Reel ι K (J i)) (h : ∀ i, l.Good (V i)) :
    let R := ∏ i, Reel.pull (fun f : ∀ j, J j ↦ f i) (V i)
    l.Good R ∧ l.press R = ∑ i, l.press (V i) := by
  classical
  dsimp only
  induction hn : Fintype.card I using Nat.strong_induction_on generalizing I with
  | h n ih =>
    cases isEmpty_or_nonempty I with
    | inl _ =>
      simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_empty]
      exact good_one _
    | inr e =>
      let i := e.some
      have lt : Fintype.card {j // j ≠ i} < n := by
        rw [← hn]
        exact Fintype.card_subtype_lt (by simp : ¬ i ≠ i)
      obtain ⟨g,q⟩ := ih _ lt (fun j : {j // j ≠ i} ↦ V j) (fun j ↦ h j) rfl
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, Fintype.sum_eq_add_sum_subtype_ne _ i,
        ← q]
      simpa only [map_prod, Reel.pull_pull, Equiv.piSplitAt_apply] using (h i).prod' g (Equiv.piSplitAt i J)

private lemma each_map (F : Reel ι K L) {g : ι → Base → Base}
    (hg : ∀ᶠ i in l.ul, Isometry (g i)) :
    l.Each fun i p ↦ (Reel.map (fun i ↦ Space.map (g i)) F i).price p = (F i).price p :=
  (l.each_tf.and hg).mono fun _ t j ↦ Factor.price_invariant ((t.1 j).invariant _ t.2) _

lemma press_map (F : Reel ι K L) {g : ι → Base → Base}
    (hg : ∀ᶠ i in l.ul, Isometry (g i)) :
    l.press (Reel.map (fun i ↦ Space.map (g i)) F) = l.press F :=
  press_eq (each_map F hg)

lemma good_map {g : ι → Base → Base}
    (hg : ∀ᶠ i in l.ul, Isometry (g i)) :
    l.Good (Reel.map (fun i ↦ Space.map (g i)) F) ↔ l.Good F :=
  ⟨fun h ↦ (h.of_eq ((each_map F hg).mono fun _ h j ↦ (h j).symm)).1,
    fun h ↦ (h.of_eq (each_map F hg)).1⟩

@[simp] lemma press_shift (l : Lens ι K) (F : Reel ι K L) (d) :
    l.press (Reel.shift d F) = l.press F :=
  press_map _ (.of_forall fun _ ↦ isometry_add_right _)

@[simp] lemma good_shift (d) :
    l.Good (Reel.shift d F) ↔ l.Good F :=
  good_map (.of_forall fun _ ↦ isometry_add_right _)

private lemma avg_interp {t} {E : Ensemble K t} {A B C : Factor Point K L}
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (interp : Factor.Interp r A B C)
    (hA : E.OK A) (hB : E.OK B) (hC : E.OK C) :
    E.avg C ≤ (1-r)*E.avg A + r*E.avg B := by
  simp only [Ensemble.avg, ← smul_eq_mul, ← map_smul, ← map_add]
  exact E.mean.mono hC.dom ((hA.dom.smul _).add (hB.dom.smul _))
    fun j ↦ (interp.cost_le (E.tf j).realizes hr (hA.bdd j) (hB.bdd j)).2

lemma press_interp {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (interp : l.Interp r F G H)
    (hF : l.Good F) (hG : l.Good G) (hH : l.Good H) :
    l.press H ≤ (1-r)*l.press F + r*l.press G := by
  refine le_of_tendsto_of_tendsto hH.limit
    ((hF.limit.const_mul _).add (hG.limit.const_mul _)) ?_
  filter_upwards [interp,hF.ok,hG.ok,hH.ok] with i e a b c
  exact avg_interp hr e a b c

lemma inc_interp {X : Reel ι K L} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (interp : l.Interp r F G H)
    (hF : l.Good (X*F)) (hG : l.Good (X*G)) (hH : l.Good (X*H)) :
    l.inc X H ≤ (1-r)*l.inc X F + r*l.inc X G := by
  have e := press_interp hr ((Zoom.Interp.refl ..).mul interp) hF hG hH
  unfold inc
  linarith

end Lens

end BSD.H

end OAI.NumberTheory.BirchSwinnertonDyer
