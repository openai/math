module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Koszul.Draft
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.KoszulStatic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.BanTower
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Entire

/-!
# Tail estimates for jet comparison

We prepare the `Draft` for a detector's pivot and column. Here we supply
the two masks and the estimates involving the full lists. We use matrix
emission to read entries after masking; to control the operator composed with
masks it thus suffices to track the gains on entries in the relevant regions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Koszul
open _root_.CategoryTheory CategoryTheory Depth _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P3.Vol P3.Precision

variable {P : Probe} [P.Saturated] {W : Ban ℂ P} {X Y : RList}

abbrev Tables (W : Ban ℂ P) (X Y : RList) :=
  Mat (X.seq W).formal (Y.seq W).formal

abbrev Posts (M : Tables W X Y) (a : X.floor W ⟶ Y.floor W) :=
  Emits M 0 0 a.series

private theorem sqrt_depth (k : ℕ) :
    Real.sqrt |((k : ℤ) : ℝ)| ≤ k := by
  push_cast
  rw [abs_of_nonneg (by positivity), Real.sqrt_le_iff]
  exact ⟨by positivity, by exact_mod_cast Nat.le_self_pow (by decide) k⟩

private theorem build_region {f : RM W X Y} {g : Y → X → ℝ} {b : ℝ}
    (hf : f.mat.Decay b g) (hg : ∀ y x, RMat.gain X Y y x ≤ g y x)
    (r : ℕ → ℝ)
    {M : ℕ → Tables W X Y}
    (h : ∀ n y x, M n y x ≠ 0 → M n y x = f y x ∧ r n ≤ g y x) :
    ∃ c, 0 < c ∧ ∃ a, (∀ n, Posts (M n) (a n)) ∧ Family (fun n => -c * r n) a := by
  obtain ⟨_, c, _, hc, hw⟩ := Decays.pm hf
  have hk := half_pos hc
  refine ⟨_, hk, ?_⟩
  suffices hm : EDecay size M (fun _ => 0) (fun _ => 0) (fun _ => c/2) (fun n => -(c/2)*r n) by
    exact ⟨fun n => ⟨_,hm.emit.eweight.isEntire n⟩,hm.emits,hm.emit.eweight⟩
  refine ⟨Format.const .., Format.const .., DecayRate.const _ hk, ?_⟩
  let I := {e : RList.Pack X Y ℕ // M e.i e.y e.x ≠ 0}
  refine WSys.Good.of_support (fun e : I => e.val) (fun e he => ⟨⟨e, he⟩, rfl⟩) ?_
  apply of_eweight
  have he := (hw.entire (.const ..) (.const ..)).reindex
    (fun e : I => (e.val.y, e.val.x))
  have hu : Poly (fun e : I => Entry.param size e.val)
      (fun e => RMat.size X Y (e.val.y, e.val.x)) := by
    apply (Poly.refl _).of_le'
    intro e
    have hs : 0 ≤ RMat.size X Y (e.val.y, e.val.x) :=
      add_nonneg (ell_nonneg _) (ell_nonneg _)
    rw [abs_of_nonneg hs, RList.param_eq]
    exact le_add_of_nonneg_left (abs_nonneg _)
  refine ((he.mono hu).congr (fun e => (h _ _ _ e.property).1.symm)).of_le ?_
  rintro ⟨e, he'⟩
  simp only [Pi.zero_apply, sub_zero, add_zero]
  have hd : Real.sqrt |((Entry.dx e) : ℝ)| + Real.sqrt |((Entry.dy e) : ℝ)| ≤ g e.y e.x := by
    rw [add_comm]
    exact le_trans (add_le_add (sqrt_depth _) (sqrt_depth _)) (hg _ _)
  linarith only [mul_le_mul_of_nonneg_left hd hk.le,
    mul_le_mul_of_nonneg_left (h _ _ _ he').2 hk.le]

/-! ### Masks -/

abbrev loft (W : Ban ℂ P) (X : RList) := (X.seq W).tower

variable (W)

def lamp (b : Bool) : W ⟶ W := if b then 𝟙 _ else 0

theorem cost_lamp (b : Bool) : ocost (lamp W b) 0 = 0 := by
  cases b <;> simp [lamp]
  exact ocost_id W le_rfl

/-- Projection onto the indicated part of the tower. -/
def screen (p : X → Bool) : loft W X ⟶ loft W X :=
  Ban.bmapPi (fun x => lamp W (p x))
    (Ban.canMapPi_of_ocost_zero (fun _ => cost_lamp ..))

theorem screen_cost (p : X → Bool) : ocost (screen W p) 0 = 0 :=
  (Ban.ocost_bmapPi_eq_zero _).mpr (fun _ => cost_lamp ..)

theorem screen_π (p : X → Bool) (x : X) :
    screen W p ≫ (X.seq W).tπ x = if p x then (X.seq W).tπ x else 0 := by
  change (X.seq W).tπ x ≫ lamp W (p x) = _
  cases p x <;> simp [lamp]

def screenE (p : X → Bool) : X.floor W ⟶ X.floor W :=
  Entire.const (.of_ocost_zero (screen_cost W p))

def screenM (p : X → Bool) : Tables W X X :=
  Mat.diag fun x => Formal.const (lamp W (p x))

theorem family_screen (p : ℕ → X → Bool) :
    Family 0 (fun n => screenE W (p n)) :=
  EWeight.const (ScaledWeight.of_ocost_zero (fun _ => screen_cost ..))

theorem soft_screen (p : ℕ → X → Bool) :
    Soft (fun n => screenE W (p n)) :=
  soft_zero (family_screen W p)

theorem posts_screen (p : X → Bool) : Posts (screenM W p) (screenE W p) := by
  refine Emits.of_pick id (fun _ _ h => Mat.diag_ne _ h.symm) ?_
  intro y
  rw [id_eq, screenM, Mat.diag_self, DSeq.rProj, Linear.comp_smul,
    Linear.smul_comp]
  change _ • (Formal.const _ ≫ Formal.const _) = _ • (Formal.const _ ≫ Formal.const _)
  rw [← Formal.const_comp, ← Formal.const_comp]
  rfl

variable {W}

private theorem postM (U : Tables W X Y) (p : Y → Bool) (y : Y) (x : X) :
    U.comp (screenM W p) y x = if p y then U y x else 0 := by
  rw [screenM, Mat.comp_diag_apply]
  cases p y <;> simp [lamp]

private theorem preM (U : Tables W X Y) (p : X → Bool) (y : Y) (x : X) :
    (screenM W p).comp U y x = if p x then U y x else 0 := by
  rw [screenM, Mat.diag_comp_apply]
  cases p x <;> simp [lamp]

theorem Posts.comp {Z : RList} {M : Tables W X Y} {N : Tables W Y Z} {a b}
    (h : Posts M a) (k : Posts N b) : Posts (M.comp N) (a ≫ b) :=
  Emits.comp h k

theorem Posts.sub {M N : Tables W X Y} {a b} (h : Posts M a) (k : Posts N b) :
    Posts (M-N) (a-b) := Emits.sub h k

/-! ### Grid crossings -/

variable (G : Grid X)

def mid (n : ℕ) (x : X) : Bool :=
  decide (G.a x ≤ n ∧ n < G.b x)

def tail (n : ℕ) (x : X) : Bool :=
  decide (n < G.a x)

theorem mid_deep {n : ℕ} {x : X} (hx : mid G n x) :
    n < X.d x :=
  ((of_decide_eq_true hx).2).trans_le (G.b_le x)

theorem tail_deep {n : ℕ} {x : X} (hx : tail G n x) :
    n < X.d x :=
  (of_decide_eq_true hx).trans_le (G.a_le x)


private theorem Posts.unique {M N : Tables W X Y} {a b} (h : Posts M a) (k : Posts N b)
    (e : ∀ y x, M y x = N y x) : a = b := by
  ext : 1
  exact h.unique_of_eq k (by ext y x : 1; exact e y x)

private theorem Posts.zero {M : Tables W X Y} {a} (h : Posts M a)
    (e : ∀ y x, M y x = 0) : a = 0 :=
  Posts.unique h Emits.zero e

private theorem two_trim {f : RM W X Y} {g : Y → X → ℝ} {b : ℝ}
    (hf : f.mat.Decay b g) (hr : f.Rapid)
    (hg : ∀ y x, RMat.gain X Y y x ≤ g y x)
    (keep : ℕ → Y → X → Bool)
    (hp : ∀ n y x, ¬ keep n y x → cutoff n ≤ g y x) :
    ∃ (u v : ℕ → (X.floor W ⟶ Y.floor W)) (L : ℕ → Tables W X Y),
      Fleck (fun n => f.operator - u n) ∧ Fleck (fun n => u n - v n) ∧
      Family 0 v ∧ (∀ n, Posts (L n) (v n)) ∧
      ∀ n y x, L n y x ≠ 0 → Y.d y ≤ big n ∧ X.d x ≤ big n ∧ keep n y x := by
  -- First the polynomial cutoff, then discard the selected entries.
  let K (n) : Tables W X Y :=
    ⟨fun y x => if Y.d y ≤ big n ∧ X.d x ≤ big n then f y x else 0⟩
  let L (n) : Tables W X Y := ⟨fun y x => if keep n y x then K n y x else 0⟩
  have hK n y x (h : K n y x ≠ 0) :
      K n y x = f y x ∧ Y.d y ≤ big n ∧ X.d x ≤ big n := by
    dsimp only [K] at *
    split at h <;> simp_all
  have hL n y x (h : L n y x ≠ 0) :
      L n y x = f y x ∧ Y.d y ≤ big n ∧ X.d x ≤ big n ∧ keep n y x := by
    change (if _ then _ else _) ≠ _ at h
    change (if _ then _ else _) = _ ∧ _
    split_ifs at h ⊢ with he
    · exact ⟨(hK _ _ _ h).1,(hK _ _ _ h).2.1,(hK _ _ _ h).2.2,he⟩
    · contradiction
  have h0 y x : 0 ≤ g y x := le_trans (by unfold RMat.gain; positivity) (hg y x)
  obtain ⟨_,_,u,a,_⟩ := build_region hf hg 0 (M := K) (fun n y x h => ⟨(hK n y x h).1,h0 y x⟩)
  obtain ⟨_,_,v,c,d⟩ := build_region hf hg 0 (M := L) (fun n y x h => ⟨(hL n y x h).1,h0 y x⟩)
  simp only [Pi.zero_apply,mul_zero] at d
  have aux {M : ℕ → Tables W X Y} {w} (hw : ∀ n : ℕ, Posts (M n) (w n))
      (h : ∀ n y x, M n y x ≠ 0 → M n y x = f y x ∧ cutoff n ≤ g y x) : Fleck w := by
    obtain ⟨_,hc,w',e,d⟩ := build_region hf hg (fun n => cutoff n) h
    rw [show w = w' from funext fun n => Posts.unique (hw n) (e n) (fun _ _ => rfl)]
    exact fleck_cutoff hc d
  refine ⟨u,v,L,aux (fun n => Posts.sub hr.emits (a n)) ?_,
    aux (fun n => Posts.sub (a n) (c n)) ?_,d,c,
    fun n y x h => (hL n y x h).2⟩
  · intro n y x
    rw [Mat.sub_apply, RM.table_apply]
    dsimp only [K]
    split
    · simp
    rw [sub_zero]
    rename_i h
    refine fun _ => ⟨rfl, le_trans ?_ (hg y x)⟩
    have e : cutoff n ≤ (big n).sqrt :=
      (Nat.sqrt_eq (n*n)).symm ▸ Nat.mul_le_mul_left n (Nat.sqrt_le_self n)
    rw [RMat.gain]
    rcases not_and_or.mp h with h | h
    · exact le_add_of_le_of_nonneg (Nat.cast_le.mpr
        (e.trans (Nat.sqrt_le_sqrt (le_of_not_ge h)))) (by positivity)
    · rw [add_comm]
      exact le_add_of_le_of_nonneg (Nat.cast_le.mpr
        (e.trans (Nat.sqrt_le_sqrt (le_of_not_ge h)))) (by positivity)
  · intro n y x
    rw [Mat.sub_apply]
    dsimp only [L]
    split
    · simp
    · rw [sub_zero]
      exact fun h => ⟨(hK n y x h).1,hp n y x ‹_›⟩

open Limits

private theorem cut_nil {N : ℕ} (M : Tables W X X) (a : End (X.floor W))
    (ha : Posts M a) (r : ℕ → X → X → Prop)
    (h : ∀ y x, M y x ≠ 0 → r 1 x y)
    (comp : ∀ k x y z, r k x y → r 1 y z → r (k+1) x z)
    (done : ∀ x y, ¬ r (span N) x y) : a ^ span N = 0 := by
  have all (k : ℕ) (hk : 1 ≤ k) : ∃ B : Tables W X X, Posts B (a ^ k) ∧
      ∀ y x, B y x ≠ 0 → r k x y := by
    induction k,hk using Nat.le_induction with
    | base => rw [pow_one]; exact ⟨_,ha,h⟩
    | succ k _ ih =>
      obtain ⟨B,b,g⟩ := ih
      rw [pow_succ']
      refine ⟨_,Posts.comp b ha, fun z x => ?_⟩
      contrapose!
      intro hn
      rw [Mat.comp_apply]
      have e (y : X) : B y x ≫ M z y = 0 := by
        by_cases h₁ : B y x = 0
        · rw [h₁, zero_comp]
        by_cases h₂ : M z y = 0
        · rw [h₂, comp_zero]
        exact (hn (comp k x y z (g y x h₁) (h z y h₂))).elim
      simp [e]
  obtain ⟨B,b,g⟩ := all (span N) (Nat.succ_pos _)
  exact Posts.zero b (fun y x => by_contra (fun e => done x y (g y x e)))


private def Path (n k x y : ℕ) : Prop :=
  0 < x ∧ 2 ^ k * x ≤ y ∧ y ≤ big n

private theorem Path.comp {n k x y l z} (h : Path n k x y) (g : Path n l y z) :
    Path n (k+l) x z := by
  refine ⟨h.1, ?_, g.2.2⟩
  rw [add_comm,pow_add,mul_assoc]
  exact (Nat.mul_le_mul_left _ h.2.1).trans g.2.1

private theorem Path.done {n x y} : ¬ Path n (span n) x y :=
  fun h => (span_ge n).not_ge (((Nat.le_mul_of_pos_right _ h.1).trans h.2.1).trans h.2.2)

private theorem Fleck_in {a b : ℕ → ((1 : RList).floor W ⟶ X.floor W)}
    (h : Fleck (fun n => a n - b n)) :
    Fleck (fun n => ((RList.floorOne W).hom ≫ a n) - ((RList.floorOne W).hom ≫ b n)) := by
  obtain ⟨_,k,e⟩ := h
  refine ⟨_,?_,e⟩
  simp_rw [← Preadditive.comp_sub]
  exact (((RList.floorOne W).hom.isEntire.eWeight size).comp k).of_le (by simp)

variable {G}

/-- MS double-depth discard rule forces triangularity and short nilpotence. -/
theorem triangle (mode : Bool) {T : RM W X X} {h : RM W 1 X}
    (ht : G.Step T) (hh : G.Col h) (hr : h.Rapid) :
    Triangle T.operator (RList.column h)
      (fun n => screenE W (mid G (height mode n)))
      (fun n => screenE W (tail G (height mode n))) := by
  let H := height mode
  let m n := mid G (H n)
  let l n := tail G (H n)
  have he n := (heights mode n).1
  have ht' := ht.flat.rapid
  obtain ⟨_,_,hd⟩ := ht
  obtain ⟨F,B,L,e,e',wt,b,hL⟩ := two_trim hd ht' G.gain_le_stepGain
    (fun n y x => decide (G.penalty y x ≤ H n)) (by
      intro n y x hy
      rw [Grid.stepGain,RMat.gain]
      exact (Nat.cast_le.mpr ((he n).trans (le_of_not_ge
        (fun h => hy (decide_eq_true h))))).trans
          (le_add_of_nonneg_left (by positivity)))
  obtain ⟨f,g,M,u,u',_,q,hM⟩ := two_trim hh hr G.gain_le_colGain
    (fun n y _ => !(m n y)) (by
      intro n y x hy
      simp only [m,mid,Bool.not_eq_eq_eq_not,Bool.not_true,decide_eq_false_iff_not,
        not_not] at hy
      rw [Grid.colGain,Grid.colPenalty,_root_.ite_eq_left (hy.1.trans_lt hy.2),RMat.gain]
      exact (Nat.cast_le.mpr ((he n).trans hy.2.le)).trans
        (le_add_of_nonneg_left (by positivity)))
  simp only [decide_eq_true_eq, Grid.penalty, max_le_iff] at hL
  have into n y x (e : L n y x ≠ 0) (h : m n y) :
      m n x ∧ Path n 1 (G.b y) (G.b x) := by
    simp only [m,mid,decide_eq_true_eq] at h ⊢
    obtain ⟨_,d,h₁,h₂⟩ := hL n y x e
    refine ⟨?_,?_,?_,(G.b_le x).trans d⟩
    all_goals split_ifs at h₁ h₂ <;> omega
  have away n y x (e : L n y x ≠ 0) (h : l n x) :
      l n y ∧ Path n 1 (G.a x) (G.a y) := by
    simp only [l,tail,decide_eq_true_eq] at h ⊢
    obtain ⟨d,_,h₁,_⟩ := hL n y x e
    refine ⟨?_,?_,?_,(G.a_le y).trans d⟩
    all_goals split_ifs at h₁ <;> omega

  let pm n := posts_screen W (m n)
  let pl n := posts_screen W (l n)
  refine ⟨F,B,_,_,e,e',Fleck_in u,Fleck_in u',?_,?_,?_,
    (wt.comp (family_screen W m)).of_le (by simp),
    ((family_screen W l).comp wt).of_le (by simp),?_,?_⟩
  · intro n
    apply Posts.unique (Posts.comp (b n) (pm n)) (Posts.comp (pm n) (Posts.comp (b n) (pm n)))
    intro y x
    rw [preM,postM]
    split_ifs with hy hx <;> try rfl
    exact by_contra fun e => hx (into n y x e hy).1
  · intro n
    apply Posts.unique (Posts.comp (pl n) (b n)) (Posts.comp (pl n) (Posts.comp (b n) (pl n)))
    intro y x
    rw [preM,preM,postM]
    split_ifs with hx hy <;> try rfl
    exact by_contra fun e => hy (away n y x e hx).1
  · intro n
    rw [Category.assoc, Posts.zero (Posts.comp (q n) (pm n)), comp_zero]
    intro y x
    rw [postM]
    split
    · rename_i hy
      exact by_contra fun e => by simpa [hy] using (hM n y x e).2.2
    · rfl
  · intro n
    refine cut_nil _ _ (Posts.comp (b n) (pm n))
      (fun k x y => Path n k (G.b y) (G.b x)) ?_ ?_ (fun _ _ => Path.done)
    · intro y x
      rw [postM]
      split
      · exact fun e => (into n y x e ‹_›).2
      · simp
    · intro k x y z r s
      rw [add_comm]
      exact s.comp r
  · intro n
    refine cut_nil _ _ (Posts.comp (pl n) (b n))
      (fun k x y => Path n k (G.a x) (G.a y)) ?_ (fun _ _ _ _ => Path.comp) (fun _ _ => Path.done)
    intro y x
    rw [preM]
    split
    · exact fun e => (away n y x e ‹_›).2
    · simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Koszul
