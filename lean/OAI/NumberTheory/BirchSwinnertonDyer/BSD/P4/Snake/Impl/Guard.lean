module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Scene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.RegularSES


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Impl
open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject
open Category Preadditive

variable {ι T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C] {S : Scene ι T}

attribute [local instance_reducible] tw
 Sat.translate
open QSlot
variable {X Y Z : T ⥤ C}

lemma tw_quot {f : X ⟶ Y} {ps : List (Cut T)} (h : IsQuotient X ps f) (d : T) :
    IsQuotient (tw X d) ps (twMap f d) := by
  intro t
  refine ⟨?_, (h (t+d)).epi, ?_⟩
  · intro p hp
    exact (h.kills _).comp_zero _ hp <| le_of_eq <| show (t - p + d) + p = t + d from by abel
  · intro B g hg
    refine (h _).factors g ?_
    intro p hp
    rw [← cancel_epi (X.map (eqToHom (show t - p + d = t + d - p from by abel))),
      comp_zero, ← X.map_comp_assoc]
    exact hg p hp

omit [Abelian C] in
lemma reg_tw {p : Cut T} (h : Reg X p) (d : T) :
    Reg (tw X d) p :=
  fun t => h.mono_map _ <| le_of_eq <| show t + d = t - p + d + p from by abel

lemma regular_good {ps : List (Edge ι)} (h : Good S X) (w : Forest ps) :
    Regular X (S.cuts ps) := by
  induction h with
  | zero hz =>
    intro p qs _ t
    exact ((evaluation T C).obj _ |>.map_isZero (IsZero.of_epi (π _ qs) hz)).mono _
  | cell c => exact c.regular w
  | ext s _ _ i j => exact Regular.ext s i j
  | twist _ d ih =>
    intro p qs g
    exact (reg_tw (ih p qs g) d).of_iso
      ((tw_quot (π_isQuotient _ _) d).iso (π_isQuotient _ _))


/-- Margin iteration as a shift on the index of a simplex.

In the grid of twists `d-i*p-j*q-k*r`, test any compatible family of
arrows to B defined on the region `i+j+k ≥ m`. If zero on the base
`k = 0`, the family must vanish on `i+j+k ≥ m + N`.
-/
def Escapes (X : T ⥤ C) (p q r : Cut T) (N : ℕ) : Prop :=
  ∀ (t : ℕ → ℕ → ℕ → T),
    (∀ i j k, t (i+1) j k = t i j k - p) →
    (∀ i j k, t i (j+1) k = t i j k - q) →
    (∀ i j k, t i j (k+1) = t i j k - r) →
  ∀ (B : C) (m : ℕ) (f : ∀ i j k, m ≤ i+j+k → (X.obj (t i j k) ⟶ B)),
    (∀ ⦃i j k i' j' k'⦄ (g : t i j k ⟶ t i' j' k') h h',
      X.map g ≫ f _ _ _ h' = f _ _ _ h) →
    (∀ i j h, f i j 0 h = 0) →
  ∀ i j k (h : m + N ≤ i+j+k), f i j k (by omega) = 0

namespace Escapes

variable {p q r : Cut T} {N N' : ℕ}

lemma twist (hx : Escapes X p q r N) (d : T) : Escapes (tw X d) p q r N := by
  intro t x y z B m f hf
  refine hx (fun i j k => t i j k + d) ?_ ?_ ?_ B m f
    (fun _ _ _ _ _ _ g => hf (homOfLE (le_of_add_le_add_right g.le)))
  · intros; rw [x]; abel
  · intros; rw [y]; abel
  · intros; rw [z]; abel

omit [IsOrderedAddMonoid T] in
lemma ext {a : X ⟶ Y} {b : Y ⟶ Z} (s : IsSES a b)
    (hx : Escapes X p q r N) (hz : Escapes Z p q r N') :
    Escapes Y p q r (N + N') := by
  intro t x y z B m f hf e
  have h := hx t x y z B m (fun i j k h => a.app _ ≫ f _ _ _ h)
    (by intros i j k _ _ _ _ u _; rw [a.naturality_assoc, hf _ u]) (by intros; rw [e, comp_zero])
  let g := fun i j k u => (s.app _).desc _ (h i j k u)
  have fac (i j k u) : b.app _ ≫ g i j k u = f i j k (by omega) :=
    (s.app _).g_desc _ _
  have : ∀ t, Epi (b.app t) := fun t => (s.app t).epi
  intro i j k u
  rw [← fac i j k (by omega)]
  rw [hz t x y z B (m + N) g ?_ ?_ i j k (by omega), comp_zero]
  · intro i j k i' j' k' l u u'
    rw [← cancel_epi (b.app _), ← b.naturality_assoc, fac _ _ _ u', fac _ _ _ u]
    exact hf _ _ _
  · intro i' j' u'
    rw [← cancel_epi (b.app _), fac _ _ _ u', e, comp_zero]

lemma cell (h : Killed (QSlot X [p,q]) r) : Escapes X p q r 1 := by
  intro t x y z B m f hf e i j k
  induction k generalizing i j with
  | zero => intro; exact e ..
  | succ k ih =>
    intro u
    have u' : m ≤ i+j+k := by omega
    have kills : Kills X [p,q] (f i j k u') := by
      intro s hs
      simp at hs
      rcases hs with rfl | rfl
      · rw [← cancel_epi (X.map (eqToHom (x i j k))), comp_zero,
          ← X.map_comp_assoc, hf _ (by omega)]
        exact ih _ _ (by omega)
      · rw [← cancel_epi (X.map (eqToHom (y i j k))), comp_zero,
          ← X.map_comp_assoc, hf _ (by omega)]
        exact ih _ _ (by omega)
    let a : t i j (k+1) ⟶ t i j k := homOfLE (by rw [z]; exact sub_le_self _ r.2)
    rw [← hf a _ u', ← π_desc _ _ _ kills, (π ..).naturality_assoc,
      h.eq_zero a (by rw [z, sub_add_cancel]), zero_comp, comp_zero]

end Escapes

variable {x y z : Edge ι}

lemma escapes_good (g : Good S X) (h : S.guard x y z) :
    ∃ N, ∀ n : ℕ, 0 < n → Escapes X (S.slice x n) (S.slice y n) (S.slice z (3*n)) N := by
  induction g with
  | zero hz =>
    exact ⟨0, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      ((evaluation ..).obj _ |>.map_isZero hz).eq_of_src ..⟩
  | cell c => exact ⟨_, fun _ hn => .cell (c.margin h hn)⟩
  | ext s _ _ i j =>
    obtain ⟨_, i⟩ := i; obtain ⟨_, j⟩ := j
    exact ⟨_, fun _ hn => .ext s (i _ hn) (j _ hn)⟩
  | twist _ d i =>
    obtain ⟨_, i⟩ := i
    exact ⟨_, fun _ hn => .twist (i _ hn) d⟩

lemma endgame {p q r : Cut T} {N n : ℕ} (h : Escapes X p q r N) (hn : N ≤ n) :
    Killed (QSlot X [n • p, n • q]) ((3*n) • r) := by
  intro d
  let t (i j k : ℕ) := d - (↑(i • p + j • q + k • r) : T)
  let ps := [n • p, n • q]
  let lift (i j k : ℕ) : t i j k ⟶ d :=
    homOfLE (sub_le_self _ (i • p + j • q + k • r).2)
  have win : X.map (lift 0 0 (3*n)) ≫ (π X ps).app d = 0 := by
    refine h t ?_ ?_ ?_ _ (2*n)
      (fun i j k _ => X.map (lift i j k) ≫ (π X ps).app d) ?_ ?_ _ _ _ (by omega)
    · intros; simp [t, add_smul]; abel
    · intros; simp [t, add_smul]; abel
    · intros; simp [t, add_smul]; abel
    · intros; rw [← X.map_comp_assoc]; rfl
    · intro i j u
      rcases (show n ≤ i ∨ n ≤ j from by omega) with v | v
      · refine (π_kills _ _ _).comp_zero _ (p := n • p) (by simp [ps]) ?_
        simp [t, sub_add_eq_add_sub]
        exact (nsmul_le_nsmul_left p.2 v).trans (le_add_of_nonneg_right (nsmul_nonneg q.2 j))
      · refine (π_kills _ _ _).comp_zero _ (p := n • q) (by simp [ps]) ?_
        simp [t, sub_add_eq_add_sub]
        exact (nsmul_le_nsmul_left q.2 v).trans (le_add_of_nonneg_left (nsmul_nonneg p.2 i))
  change inc (QSlot X ps) _ _ = 0
  rw [← cancel_epi ((π X ps).app _), comp_zero, ← (π ..).naturality,
    ← cancel_epi (X.map (eqToHom (show t 0 0 (3*n) = _ from by simp [t]))),
    ← X.map_comp_assoc, comp_zero]
  exact win

lemma regular (X : Bundle S C) {F : List (Edge ι)} (h : Forest F) :
    Regular X.obj (S.cuts F) := regular_good X.good h

lemma guard (X : Bundle S C) (h : S.guard x y z) :
    Killed (X.slot [x,y]) (S.cut z) := by
  obtain ⟨N,a⟩ := escapes_good X.good h
  have k := endgame (a (N+1) (by omega)) (Nat.le_succ N)
  rw [S.full _ (by omega), S.full _ (by omega), S.full _ (by omega)] at k
  exact k

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Impl
