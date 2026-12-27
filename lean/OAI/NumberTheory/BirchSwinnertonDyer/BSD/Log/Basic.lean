module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.LogDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.ScaledModerateAPI

/-! # Basic tameness API -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Bound

namespace BSD.Log

universe v

variable {I J K : Type}

namespace Budget

variable (b : Budget I)

@[simp] lemma comp_v (r : J → I) : (b.comp r).v = fun j => b.v (r j) := rfl
@[simp] lemma comp_T (r : J → I) : (b.comp r).T = fun j => b.T (r j) := rfl
@[simp] lemma comp_u (r : J → I) : (b.comp r).u = fun j => b.u (r j) := rfl
lemma comp_id : b.comp (fun i => i) = b := rfl
lemma comp_comp (r : J → I) (s : K → J) :
    (b.comp r).comp s = b.comp (fun k => r (s k)) := rfl

lemma one_le_u (i : I) : 1 ≤ b.u i :=
  one_le_mul_of_one_le_of_one_le (one_le_scale _) (by simp)

lemma u_pos (i : I) : 0 < b.u i := zero_lt_one.trans_le (b.one_le_u i)

lemma scale_le_u (i : I) : scale (b.T i) ≤ b.u i :=
  le_mul_of_one_le_right (scale_pos _).le (by simp)

lemma v_le_u (i : I) : 1 + |b.v i| ≤ b.u i :=
  le_mul_of_one_le_left (by positivity) (one_le_scale _)

lemma v_lin : Lin b.u b.v :=
  (Lin.refl _).of_le' fun i => (le_add_of_nonneg_left zero_le_one).trans (b.v_le_u i)

lemma scale_lin : Lin b.u (fun i => scale (b.T i)) :=
  (Lin.refl _).of_le' fun i => by rw [abs_of_pos (scale_pos _)]; exact b.scale_le_u i

lemma scaledModerate_of_expLin {f} (h : ExpLin b.u f) : ScaledModerate b.v b.T f := by
  obtain ⟨C, hC, hc⟩ := h.bound
  refine ScaledModerate.of_bound (Growth.const C * (2 + Growth.id)) (fun i =>
    (hc i).trans (Real.exp_le_exp.mpr ?_))
  simp only [Growth.mul_apply, Growth.add_apply, Growth.const_apply, Growth.two_apply,
    Growth.id_apply, max_eq_right (abs_nonneg (b.v i)), abs_of_pos (b.u_pos _), abs_of_nonneg hC]
  rw [mul_left_comm (scale _)]
  apply mul_le_mul_of_nonneg_left _ hC
  dsimp [u]
  linarith [one_le_scale (b.T i)]

lemma moderate {f} (h : ScaledModerate b.v b.T f) : Moderate b.u f := by
  refine ((b.v_lin.poly.trans h).mul b.scale_lin.poly).congr (fun i => ?_)
  rw [div_mul_cancel₀ _ (scale_pos _).ne']

@[simp] lemma basic_v (w : I → ℝ) : (basic w).v = w := rfl
@[simp] lemma basic_T (w : I → ℝ) : (basic w).T = 0 := rfl
lemma basic_u (w : I → ℝ) (i : I) : (basic w).u i = 1 + |w i| := by simp [u]

@[simp] lemma bump_v : b.bump.v = fun k => |b.v k.1| + k.2 := rfl
@[simp] lemma bump_T : b.bump.T = fun k => b.T k.1 := rfl
lemma bump_u (i : I) (j : ℕ) : b.bump.u (i,j) = b.u i + scale (b.T i) * j := by
  simp only [u,bump_T,bump_v]; rw [abs_of_nonneg (by positivity)]; ring


variable {b} {b' b'' : Budget I}

lemma Le.of_same_scale (hv : Poly b'.v b.v) (hT : b.T = b'.T) : b.Le b' := by
  have hc : Poly b'.v (fun i => scale (b'.T i) / scale (b'.T i)) :=
    (Poly.const _ 1).congr (fun _ => (div_self (scale_pos _).ne').symm)
  exact ⟨hv, by rw [hT]; exact hc, by rw [hT]; exact hc⟩

@[refl] lemma Le.refl (b : Budget I) : b.Le b := .of_same_scale (Poly.refl _) rfl

lemma Le.rfl : b.Le b := .refl _

lemma Le.trans (h : b.Le b') (h' : b'.Le b'') : b.Le b'' := by
  refine ⟨h'.rel.trans h.rel, ((h'.rel.trans h.scaleRatio).mul h'.scaleRatio).congr (fun i => ?_),
    (h'.scaleRatio'.mul (h'.rel.trans h.scaleRatio')).congr (fun i => ?_)⟩ <;>
    rw [div_mul_div_cancel₀ (scale_pos _).ne']

instance : Preorder (Budget I) where
  le := Le
  le_refl := Le.refl
  le_trans := fun _ _ _ => Le.trans

lemma Le.comp (h : b.Le b') (r : J → I) : (b.comp r).Le (b'.comp r) :=
  ⟨h.rel.comp r, h.scaleRatio.comp r, h.scaleRatio'.comp r⟩

lemma Le.then {r : J → I} {s : K → J} {c : Budget J} {d : Budget K}
    (h : (b.comp r).Le c) (h' : (c.comp s).Le d) :
    (b.comp (fun k => r (s k))).Le d := (h.comp s).trans h'


lemma Le.u_ratio (h : b.Le b') : Poly b'.v (fun i => b.u i / scale (b'.T i)) := by
  refine (h.scaleRatio.mul ((Poly.const _ 1).add h.rel.abs)).congr (fun i => ?_)
  rw [div_mul_eq_mul_div]; rfl

lemma Le.size (h : b.Le b') : Poly b'.u b.u := by
  refine ((b'.v_lin.poly.trans h.u_ratio).mul b'.scale_lin.poly).congr (fun i => ?_)
  rw [div_mul_cancel₀ _ (scale_pos _).ne']

lemma le_bump (b : Budget I) : (b.comp Prod.fst).Le b.bump :=
  .of_same_scale ((Poly.refl _).of_le' fun _ => le_add_of_nonneg_right (Nat.cast_nonneg _)) rfl

lemma bump_bound (b : Budget I) : Lin b.bump.v (fun k => k.2) :=
  (Lin.refl _).of_le' fun _ => by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact le_add_of_nonneg_left (abs_nonneg _)

lemma bump_le {r : J → I × ℕ} {c : Budget J}
    (h : (b.comp (fun j => (r j).1)).Le c) (hk : Poly c.v (fun j => (r j).2)) :
    (b.bump.comp r).Le c :=
  ⟨h.rel.abs.add hk, h.scaleRatio, h.scaleRatio'⟩

namespace Fits

variable {m n : I → Shape}

lemma const (b : Budget I) (n : Shape) : b.Fits (fun _ => n) := ScaledModerate.const _ _ _
lemma one (b : Budget I) : b.Fits 1 := const b _
lemma zero (b : Budget I) : b.Fits 0 := const b _

lemma mono (h : b.Fits n) (le : b.Le b') : b'.Fits n := ScaledModerate.mono h le.rel le.scaleRatio

lemma comp (h : b.Fits n) (r : J → I) : (b.comp r).Fits (fun j => n (r j)) := ScaledModerate.comp h r

lemma reindex (h : b.Fits n) (r : J → I) {c} (le : (b.comp r).Le c) :
    c.Fits (fun j => n (r j)) := (h.comp r).mono le

lemma of_le (h : b.Fits n) (h' : ∀ i, Fintype.card (m i) ≤ Fintype.card (n i)) : b.Fits m :=
  ScaledModerate.of_le' h fun i => by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast h' i

lemma add (hm : b.Fits m) (hn : b.Fits n) : b.Fits (m + n) :=
  (ScaledModerate.add hm hn).congr fun i => by
    change _ = (Fintype.card (m i ⊕ n i) : ℝ)
    simp

lemma mul (hm : b.Fits m) (hn : b.Fits n) : b.Fits (m * n) :=
  (ScaledModerate.mul hm hn).congr fun i => by
    change _ = (Fintype.card (m i × n i) : ℝ)
    simp

lemma sigma {u : (Σ i, m i) → Shape} (hm : b.Fits m) (hu : (b.comp Sigma.fst).Fits u) :
    b.Fits (fun i => Shape.sigma (fun x => u ⟨i,x⟩)) :=
  (ScaledModerate.sum (fun i (x : m i) => Fintype.card (u ⟨i,x⟩)) hm hu).congr fun i => by
    change _ = (Fintype.card (Σ x : m i, u ⟨i,x⟩) : ℝ)
    simp

lemma cover {κ : Type*} [Finite κ] (A : κ → Set I) (hc : ∀ i, ∃ k, i ∈ A k)
    (h : ∀ k, (b.comp Subtype.val).Fits (fun i : A k => m i)) : b.Fits m :=
  ScaledModerate.cover A hc h

end Fits

end Budget


variable {R : Type v} [Ring R] {L : Plot R} {b b' : Budget I}

namespace Plot

namespace Tame

variable {x y : I → R}

lemma zero : L.Tame b 0 := L.bit (fun _ => .inl rfl)
lemma one : L.Tame b 1 := L.bit (fun _ => .inr rfl)

lemma reindex (h : L.Tame b x) (r : J → I) {c} (le : (b.comp r).Le c) :
    L.Tame c (fun j => x (r j)) := L.reindex r le h

lemma comp (h : L.Tame b x) (r : J → I) : L.Tame (b.comp r) (fun j => x (r j)) :=
  h.reindex r .rfl

lemma mono (h : L.Tame b x) (le : b.Le b') : L.Tame b' x :=
  h.reindex (fun i => i) le

lemma congr (h : L.Tame b x) (e : ∀ i, x i = y i) : L.Tame b y := funext e ▸ h

lemma sub (hx : L.Tame b x) (hy : L.Tame b y) : L.Tame b (fun i => x i - y i) := L.sub hx hy

lemma mul (hx : L.Tame b x) (hy : L.Tame b y) : L.Tame b (fun i => x i * y i) := L.mul hx hy

lemma neg (h : L.Tame b x) : L.Tame b (fun i => -x i) := by simpa using zero.sub h

lemma add (hx : L.Tame b x) (hy : L.Tame b y) : L.Tame b (fun i => x i + y i) := by
  simpa using hx.sub hy.neg


lemma finiteSum {κ : Type*} (s : Finset κ) (f : κ → I → R)
    (h : ∀ k ∈ s, L.Tame b (f k)) : L.Tame b (fun i => ∑ k ∈ s, f k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [Pi.zero_def] using (zero : L.Tame b 0)
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using
      (h a (by simp)).add (ih (fun k hk => h k (by simp [hk])))

lemma extendZero {p : I → Prop} [DecidablePred p] {g : Subtype p → R}
    (h : L.Tame (b.comp Subtype.val) g) :
    L.Tame b (fun i => if hi : p i then g ⟨i,hi⟩ else 0) := by
  let n : I → Type := fun i => { _u : Unit // p i }
  have hc : ScaledModerate b.v b.T (fun i => Fintype.card (n i)) :=
    (ScaledModerate.const _ _ 1).of_le' fun _ => by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast Fintype.card_le_one_iff_subsingleton.mpr inferInstance
  refine (L.sum (fun i (j : n i) => g ⟨i,j.property⟩) hc
    (h.comp (fun ij : (Σ i, n i) => ⟨ij.1,ij.2.property⟩))).congr fun i => ?_
  split
  · next hi =>
      rw [Fintype.sum_eq_single (⟨(),hi⟩ : n i)]
      intro j hj
      exact (hj (Subsingleton.elim ..)).elim
  · next hi =>
      have : IsEmpty (n i) := ⟨fun j => hi j.property⟩
      simp


/-- Tameness can be checked separately on finitely many pieces. -/
lemma cover {κ : Type*} [Finite κ] (A : κ → Set I) (hc : ∀ i, ∃ k, i ∈ A k)
    (h : ∀ k, L.Tame (b.comp Subtype.val) (fun i : A k => x i)) : L.Tame b x := by
  classical
  let := Fintype.ofFinite κ
  choose f hf using hc
  have hy (k : κ) : L.Tame b (fun i => if f i = k then x i else 0) := by
    let j : {i // f i = k} → A k := fun i => ⟨i, (congrArg (fun t => i.val ∈ A t) i.property).mp (hf i)⟩
    have := extendZero (b := b) ((h k).comp j)
    simpa [j] using this
  simpa using finiteSum Finset.univ _ (fun k _ => hy k)

lemma ite (p : I → Prop) [DecidablePred p] (hx : L.Tame b x) (hy : L.Tame b y) :
    L.Tame b (fun i => if p i then x i else y i) := by
  have ht : L.Tame b (fun i => if p i then 1 else 0) := L.bit (fun _ => by split <;> simp)
  refine (hy.add (ht.mul (hx.sub hy))).congr fun i => ?_
  split <;> simp

lemma sum {m : I → Shape} (hm : b.Fits m) (x : ∀ i, m i → R)
    (h : L.Tame (b.comp Sigma.fst) (fun ij : (Σ i, m i) => x ij.1 ij.2)) :
    L.Tame b (fun i => ∑ j, x i j) :=
  L.sum x hm h


lemma natCast {f : I → ℕ} (h : ScaledModerate b.v b.T (fun i => f i)) :
    L.Tame b (fun i => (f i : R)) := by
  simpa using L.sum (b := b) (fun i (_ : Fin (f i)) => 1) (by simpa using h) one

lemma intCast {f : I → ℤ} (h : ScaledModerate b.v b.T (fun i => f i)) :
    L.Tame b (fun i => (f i : R)) := by
  have hn : L.Tame b (fun i => ((f i).natAbs : R)) :=
    natCast (by simpa using h.abs)
  refine (ite (fun i => 0 ≤ f i) hn hn.neg).congr fun i => ?_
  split
  · next hi => rw [← Int.cast_natCast, Int.natAbs_of_nonneg hi]
  · next hi => rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos (le_of_not_ge hi), Int.cast_neg, neg_neg]

end Tame


end Plot

/-- Constant-ring matrix family. -/
abbrev CMat (R : Type v) (m n : I → Shape) := MF (fun _ => R) m n

namespace Plot.Good

variable {m k n : I → Shape} {x y : CMat R m n}

lemma bit (hm : b.Fits m) (hn : b.Fits n) (hx : ∀ i u v, x i u v = 0 ∨ x i u v = 1) :
    L.Good b x :=
  ⟨hm, hn, L.bit (fun _ => hx _ _ _)⟩

lemma zero (hm : b.Fits m) (hn : b.Fits n) :
    L.Good b (0 : CMat R m n) :=
  bit hm hn (fun _ _ _ => .inl rfl)

lemma one (hm : b.Fits m) :
    L.Good b (1 : CMat R m m) :=
  bit hm hm (fun _ _ _ => by rw [MF.one_apply, Matrix.one_apply]; split <;> simp)

lemma congr (hx : L.Good b x) (e : ∀ i, x i = y i) : L.Good b y :=
  MF.ext e ▸ hx

lemma entry_reindex (hx : L.Good b x) (r : J → I) {c} (le : (b.comp r).Le c)
    (u : ∀ j, m (r j)) (v : ∀ j, n (r j)) :
    L.Tame c (fun j => x (r j) (u j) (v j)) :=
  hx.tame.reindex (fun j => ⟨r j, u j, v j⟩) le

lemma entry (hx : L.Good b x) (u : ∀ i, m i) (v : ∀ i, n i) :
    L.Tame b (fun i => x i (u i) (v i)) :=
  hx.entry_reindex (fun i => i) .rfl u v


lemma reindex (hx : L.Good b x) (r : J → I) {c} (le : (b.comp r).Le c) :
    L.Good (m := fun j => m (r j)) (n := fun j => n (r j)) c (fun j => x (r j)) :=
  ⟨hx.row.reindex r le, hx.col.reindex r le,
    hx.entry_reindex (fun ij : (Σ j, m (r j) × n (r j)) => r ij.1) (le.comp Sigma.fst)
      (fun ij => ij.2.1) (fun ij => ij.2.2)⟩

lemma comp (hx : L.Good b x) (r : J → I) :
    L.Good (m := fun j => m (r j)) (n := fun j => n (r j)) (b.comp r) (fun j => x (r j)) :=
  hx.reindex r .rfl

lemma mono (hx : L.Good b x) (le : b.Le b') : L.Good b' x := hx.reindex (fun i => i) le

lemma neg (hx : L.Good b x) : L.Good b (-x) := ⟨hx.row, hx.col, hx.tame.neg⟩

lemma add (hx : L.Good b x) (hy : L.Good b y) : L.Good b (x+y) :=
  ⟨hx.row, hx.col, hx.tame.add hy.tame⟩

lemma sub (hx : L.Good b x) (hy : L.Good b y) : L.Good b (x-y) :=
  ⟨hx.row, hx.col, hx.tame.sub hy.tame⟩

/-- To test goodness, bound the sizes and check the entries after
arbitrary reindexing. -/
lemma test (hm : b.Fits m) (hn : b.Fits n)
    (h : ∀ {J : Type} (r : J → I) (u : ∀ j, m (r j)) (v : ∀ j, n (r j)),
      L.Tame (b.comp r) (fun j => x (r j) (u j) (v j))) :
    L.Good b x :=
  ⟨hm, hn, h (J := (Σ i, m i × n i)) Sigma.fst (fun ij => ij.2.1) (fun ij => ij.2.2)⟩


lemma mul {x : CMat R m k} {y : CMat R k n} (hx : L.Good b x) (hy : L.Good b y) :
    L.Good b (x*y) := by
  apply test hx.row hy.col
  intro J r u v
  apply Tame.sum (hx.col.comp r) (fun j t => x (r j) (u j) t * y (r j) t (v j))
  let s := fun jt : (Σ j, k (r j)) => r jt.1
  exact (hx.entry_reindex s .rfl (fun jt => u jt.1) (fun jt => jt.2)).mul
    (hy.entry_reindex s .rfl (fun jt => jt.2) (fun jt => v jt.1))

lemma cover {κ : Type*} [Finite κ] (A : κ → Set I) (hc : ∀ i, ∃ k, i ∈ A k)
    (h : ∀ k, L.Good (b.comp Subtype.val) (m := fun i : A k => m i) (n := fun i => n i)
      (fun i => x i)) : L.Good b x := by
  apply test (.cover A hc (fun k => (h k).row)) (.cover A hc (fun k => (h k).col))
  intro J r u v
  apply Tame.cover (fun k => r ⁻¹' A k) (fun j => hc (r j))
  intro k
  exact (h k).entry_reindex (fun j : ↥(r ⁻¹' A k) => ⟨r j, j.property⟩) .rfl (fun j => u j) (fun j => v j)

end Plot.Good

end BSD.Log

end OAI.NumberTheory.BirchSwinnertonDyer
