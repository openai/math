module

public import OAI.NumberTheory.BSD.C11.E.Init.Panel
public import OAI.NumberTheory.BSD.C11.C.GrLim.Mass
public import OAI.NumberTheory.BSD.C11.D.Random.Row
public import OAI.NumberTheory.BSD.C11.C.Gauge.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C11

open HeckeWeil.AR ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj D

namespace D.Row

variable {C : Stage} {X : C.Obj} [C.Full] {T : Type}

/-- Excess rank on an interval with test points. -/
def strike (R : Row T X) (A B : X.Cut) (P : Finset T) : ℝ :=
  len (R.thru B ⊓ R.test P A) - len (R.thru A)

/-- To bound graded projection losses, it suffices to bound the through-cut
test excess on each cell. -/
lemma gapLoss_le_strike {ι : Type} [LinearOrder ι] [Fintype ι] (R : Row T X)
    (N : Net ι X.Cut) (D : Finset T) (P : ι → Finset T) (hp : ∀ i, P i ⊆ D) :
    gapLoss N (Hom.pi (fun t : D => R.eval t)).range
      (fun i => {t : D | (t : T) ∈ P i}) ≤
      ∑ i, R.strike (N.lo i) (N.hi i) (P i) := by
  let c : R.W ⟶ₒ C.copies D X := Hom.pi (fun t : D => R.eval t)
  -- Compare range length to len ⊤ − len(thru ⊥).
  have hm (A) : c.map (R.thru A) ≤ Cut.pi (fun _ => A) := by
    rintro _ ⟨x, hx, rfl⟩
    exact Cut.mem_pi.mpr fun t => R.map_eval_thru_le A t ⟨x, hx, rfl⟩
  have hlen : len c.range ≤ ∑ i, (len (R.thru (N.hi i)) - len (R.thru (N.lo i))) := by
    have h0 : R.thru ⊥ ≤ c.comap ⊥ :=
      (c.gc _ _).mp ((hm _).trans_eq Cut.pi_bot)
    rw [N.sum_hi_sub_lo (fun A => len (R.thru A)), R.thru_top]
    have he := gap_anti_right (⊤ : R.W.Cut) h0
    rwa [← Hom.gap_map, Hom.map_top, gap_eq, gap_eq, inf_bot_eq, top_inf_eq,
      Cut.len_bot, sub_zero] at he
  rw [gapLoss]
  refine (sub_le_sub_right hlen _).trans ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [sub_right_comm, strike, sub_le_sub_iff_right, sub_le_comm, ← gap_eq, projMass]
  have ht : c.comap (testCut (N.lo i) {t | (t : T) ∈ P i}) ≤ R.test (P i) (N.lo i) :=
    fun _ hx => R.mem_test.mpr fun t h => mem_testCut.mp (Hom.mem_comap.mp hx) ⟨t, hp i h⟩ h
  refine (gap_anti_right _ ht).trans ?_
  rw [← Hom.gap_map]
  exact gap_mono_left (le_inf ((c.map_mono le_top).trans_eq c.map_top) (hm _)) _

lemma strike_eq (R : Row T X) {A B : X.Cut} (h : A ≤ B) (P) :
    R.strike A B P = gap (R.thru B ⊓ R.test P A) (R.thru A) := by
  rw [strike, gap_eq, inf_eq_right.mpr (le_inf (R.thru_mono h) (R.thru_le_test _ _))]

end D.Row

namespace Gardening
variable {C : Stage} {X : C.Obj} {J I T T' : Type} [Fintype J]

/-- Covering of section rows with internal columns: after choosing a branch,
the extracted evaluations come from a row upstairs. Also allow summing over
outputs in distinct columns. -/
structure SplitCover (p : Panel J X.End) (R : Row T X) (S : Row T' X)
    (v : T' → T) (w : I → T' → J) where
  cover (t j) : ∃ i s, v s = t ∧ w i s = j
  send (i : I) : C.copies J R.W ⟶ₒ S.W
  reflects (i s x) (A : X.Cut) :
    S.eval s (send i x) ∈ A ↔ ∑ k, p.e k (w i s) (R.eval (v s) (x k)) ∈ A

/-- The panel preserves a cut. -/
def Panel.Keeps (p : Panel J X.End) (A : X.Cut) : Prop :=
  ∀ i j, ∀ ⦃x⦄, x ∈ A → p.e i j x ∈ A

lemma Panel.keeps_sum_mem_iff (p : Panel J X.End) {A : X.Cut} (ha : p.Keeps A) (y : J → X) :
    (∀ j, ∑ k, p.e k j (y k) ∈ A) ↔ ∀ k, y k ∈ A := by
  constructor
  · intro h k
    rw [← Hom.one_apply (y k), ← p.sum, Hom.sum_apply]
    refine sum_mem fun j _ => ?_
    have hx := ha j k (h j)
    rw [map_sum, Fintype.sum_eq_single k, ← Hom.mul_apply, p.mul] at hx
    exact hx
    intro k' h
    rw [← Hom.mul_apply, p.orth h.symm]
    rfl
  · exact fun h j => sum_mem fun k _ => ha k j (h k)

variable [C.Full]
variable {p : Panel J X.End} {R : Row T X} {S : Row T' X} {v : T' → T} {w : I → T' → J}
variable (c : SplitCover p R S v w) {A B : X.Cut}

lemma SplitCover.recovers (ha : p.Keeps A) :
    (⨅ i, (c.send i).comap (S.thru A)) ≤ Cut.pi (fun _ => R.thru A) := by
  let D := ⨅ i, (c.send i).comap (S.thru A)
  have hm (k : J) : (eval _ k).map D ≤ R.thru A := by
    refine R.le_thru.mpr fun t => ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine (p.keeps_sum_mem_iff ha (fun k => R.eval t (x k))).mp (fun j => ?_) k
    obtain ⟨i, s, rfl, rfl⟩ := c.cover t j
    apply (c.reflects i s x A).mp
    have : D ≤ (c.send i).comap (S.thru A) := iInf_le _ i
    exact S.map_eval_thru_le A s ⟨_, Hom.mem_comap.mp (this hx), rfl⟩
  exact fun _ hx => Cut.mem_pi.mpr fun k => hm k ⟨_, hx, rfl⟩

include c in
theorem SplitCover.strike [Fintype I] (ha : p.Keeps A) (hb : p.Keeps B)
    (hab : A ≤ B) (P : Finset T) (Q : Finset T') (hq : ∀ s ∈ Q, v s ∈ P) :
    Fintype.card J * R.strike A B P ≤ Fintype.card I * S.strike A B Q := by
  let D : (C.copies J R.W).Cut := Cut.pi fun _ => R.thru B ⊓ R.test P A
  have hi : Cut.pi (fun _ => R.thru A) ≤ D := by
    have h : R.thru A ≤ R.thru B ⊓ R.test P A := le_inf (R.thru_mono hab) (R.thru_le_test ..)
    exact fun _ hx => Cut.mem_pi.mpr fun k => h (Cut.mem_pi.mp hx k)
  rw [show (Fintype.card J : ℝ) * R.strike A B P = gap D (Cut.pi fun _ => R.thru A) from by
    rw [gap_eq, inf_eq_right.mpr hi]
    dsimp only [D]
    rw [Cut.len_pi, Cut.len_pi]
    simp [Row.strike, mul_sub]]
  refine (gap_anti_right D (c.recovers ha)).trans ((Row.gap_iInf_le D _).trans ?_)
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Hom.gap_map, S.strike_eq hab]
  apply gap_mono_left _ _
  refine le_inf (S.le_thru.mpr fun s => ?_) (S.le_test.mpr fun s hs => ?_)
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact (c.reflects i s x _).mpr (sum_mem fun k _ =>
      hb _ _ (R.map_eval_thru_le _ _ ⟨_, (Cut.mem_pi.mp hx k).1, rfl⟩))
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact (c.reflects i s x _).mpr (sum_mem fun k _ =>
      ha _ _ (R.mem_test.mp (Cut.mem_pi.mp hx k).2 _ (hq _ hs)))

end Gardening

namespace Gardening.Branch

abbrev Set2 := Fin 2 → Tors

abbrev Tags (n : ℕ) := Fin 2 → Tors.grid n

lemma card_tags (n : ℕ) [NeZero n] : Fintype.card (Tags n) = n ^ 4 := by
  rw [Fintype.card_fun, Tors.card_grid, Fintype.card_fin, ← pow_mul]

variable {n : ℕ} [NeZero n]

def toSet (j : Tags n) : Set2 := fun i => j i

def atTag (t : Set2) (j : Tags n) : Set2 :=
  (fun i => Tors.lift n (t i)) + toSet j

lemma mul_atTag (t) (j : Tags n) : n • atTag t j = t := by
  funext i
  rw [Pi.smul_apply, atTag, Pi.add_apply, smul_add, Tors.nsmul_lift (NeZero.ne _)]
  change _ + n • (j i : Tors) = _
  rw [Tors.mem_grid.mp (j i).property, add_zero]

def tag (z : Set2) : Tags n := fun i =>
  ⟨z i - Tors.lift n (n • z i), Tors.mem_grid.mpr (by
    rw [smul_sub, Tors.nsmul_lift (NeZero.ne _), sub_self])⟩

lemma atTag_tag (t z : Set2) (hz : n • z = t) : atTag t (tag (n := n) z) = z := by
  subst t
  funext i
  exact add_sub_cancel ..

lemma tag_atTag (t) (j : Tags n) : tag (atTag t j) = j := by
  ext i
  change atTag t j i - Tors.lift n ((n • atTag t j) i) = _
  rw [mul_atTag]
  exact add_sub_cancel_left ..

lemma nsmul_walk (t : Set2) (w) (s) (m : ℕ) :
    m • walk t w s = walk (m • t) w (m • s) := by
  funext i
  rw [Pi.smul_apply, walk, walk, smul_add, smul_comm m (w i), Pi.smul_apply]

/-- Only n² starts are needed in a primitive direction. -/
lemma starts (n : ℕ) [NeZero n] (t : Set2) (w) (hw : Prim w) :
    ∃ z : Tors.grid n → Set2, (∀ i, n • z i = t) ∧
      ∀ r (j : Tags n), ∃ i s, n • s = r ∧ tag (walk (z i) w s) = j := by
  obtain ⟨a, b, hab⟩ := hw
  let u : Fin 2 → ℤ := ![-b, a]
  let y := atTag t (0 : Tags n)
  have hy : n • y = t := mul_atTag ..
  refine ⟨fun i => walk y u i, fun i => ?_, fun r j => ?_⟩
  · rw [nsmul_walk, hy, Tors.mem_grid.mp i.property, walk_zero]
  let d := atTag (walk t w r) j - y
  have hd (k) : n • d k = w k • r := by
    change ((n • (_ - y)) : Set2) k = _
    rw [smul_sub, mul_atTag, hy]
    exact add_sub_cancel_left ..
  let v := w 0 • d 1 - w 1 • d 0
  have hv : v ∈ Tors.grid n := Tors.mem_grid.mpr (by
    rw [smul_sub, smul_comm n (w 0), smul_comm n (w 1), hd, hd, smul_comm (w 0) (w 1), sub_self])
  let s := a • d 0 + b • d 1
  refine ⟨⟨v, hv⟩, s, ?_, ?_⟩
  · rw [smul_add, smul_comm n a, smul_comm n b, hd, hd,
      ← mul_smul, ← mul_smul, ← add_smul, hab, one_smul]
  have hd' (k) : u k • v + w k • s = d k := by
    calc
      _ = (a * w 0 + b * w 1) • d k := by
        rw [smul_sub, smul_add, smul_comm (w k) a, smul_comm (w k) b,
            add_smul, mul_smul, mul_smul]
        rcases show k = 0 ∨ k = 1 by omega with rfl | rfl
        · rw [show u 0 = -b from rfl, neg_smul, neg_smul]; abel
        · rw [show u 1 = a from rfl]; abel
      _ = _ := by rw [hab, one_smul]
  have hz : walk (walk y u v) w s = atTag (walk t w r) j := by
    funext k
    rw [walk, walk, add_assoc, hd']
    exact add_sub_cancel ..
  exact (congrArg tag hz).trans (tag_atTag ..)

lemma pull_pts (n : ℕ) [NeZero n] (P : Finset Tors) :
    ∃ Q : Finset Tors, Q.card = n ^ 2 * P.card ∧ ∀ s ∈ Q, n • s ∈ P := by
  classical
  refine ⟨P.biUnion (Tors.fiber n), ?_, fun s hs => ?_⟩
  · rw [Finset.card_biUnion]
    · simp [Tors.card_fiber, mul_comm]
    · intro t _ u _ h
      exact Finset.disjoint_left.mpr fun _ h1 h2 =>
        h (((Tors.mem_fiber (NeZero.ne n)).mp h1).symm.trans
          ((Tors.mem_fiber (NeZero.ne n)).mp h2))
  · obtain ⟨t, ht, hs⟩ := Finset.mem_biUnion.mp hs
    rwa [(Tors.mem_fiber (NeZero.ne n)).mp hs]

variable {C : Stage} {X : C.Obj}

def Sends (p : Panel (Tags n) X.End) (R S : Row Tors X) (t : Set2) (w : Fin 2 → ℤ) : Prop :=
  ∀ z, n • z = t → ∃ f : C.copies (Tags n) R.W ⟶ₒ S.W, ∀ s x (A : X.Cut),
    S.eval s (f x) ∈ A ↔
      ∑ k, p.e k (tag (walk z w s)) (R.eval (n • s) (x k)) ∈ A

lemma strike [C.Full] {p : Panel (Tags n) X.End} {R S : Row Tors X}
    {t w} (hw : Prim w) (h : Sends p R S t w)
    {A B : X.Cut} (ha : p.Keeps A) (hb : p.Keeps B) (hab : A ≤ B)
    (P : Finset Tors) :
    ∃ Q : Finset Tors, Q.card = n ^ 2 * P.card ∧
      (n : ℝ) ^ 2 * R.strike A B P ≤ S.strike A B Q := by
  obtain ⟨Q, hcard,
    hq⟩ := pull_pts n P
  obtain ⟨z, hz, hc⟩ := starts n t w hw
  choose send hs using fun i => h (z i) (hz i)
  let c : SplitCover p R S (n • ·) (fun i s => tag (walk (z i) w s)) := ⟨hc, send, hs⟩
  refine ⟨Q, hcard, (mul_le_mul_iff_of_pos_left (pow_pos (Nat.cast_pos.mpr (NeZero.pos n)) 2)).mp ?_⟩
  have hv := c.strike ha hb hab P Q hq
  rwa [card_tags, Tors.card_grid, Nat.cast_pow, Nat.cast_pow, show 4 = 2 + 2 from rfl,
    pow_add, mul_assoc] at hv

end Gardening.Branch

end OAI.NumberTheory.BSD.C11
