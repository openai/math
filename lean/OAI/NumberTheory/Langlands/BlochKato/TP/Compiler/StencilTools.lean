module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stencil

/-!
# Building stencils
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Compiler

variable {ι R S : Type*}

section box

lemma pad_add (d d' : ℝ) : pad (ι := ι) (d+d') = pad d + pad d' := rfl
lemma pad_zero : pad (ι := ι) 0 = 0 := rfl
lemma pad_nonneg {d : ℝ} (hd : 0 ≤ d) : 0 ≤ pad (ι := ι) d :=
  fun _ => ⟨hd,hd⟩
lemma pad_mono {d d' : ℝ} (h : d ≤ d') : pad (ι := ι) d ≤ pad d' :=
  fun _ => ⟨h,h⟩

lemma point_zero : point (ι := ι) 0 = 0 := by ext <;> simp [point]
lemma point_add (x y : ι → ℝ) : point (x+y) = point x + point y := by
  ext <;> simp [point, add_comm]
lemma point_neg (x : ι → ℝ) : point (-x) = - point x := by ext <;> rfl

lemma post_zero (N : ℕ) : post (ι := ι) N 0 = 0 := by ext <;> simp [post, point]

lemma post_add (N : ℕ) (z z' : ι → ℤ) : post N (z+z') = post N z + post N z' := by
  rw [post, post, post, ← point_add]
  apply congrArg
  ext i
  simp [add_div]

lemma post_neg (N : ℕ) (z : ι → ℤ) : post N (-z) = - post N z := by
  rw [post, post, ← point_neg]
  apply congrArg
  ext i
  simp [neg_div]

end box

variable [Ring R] [Ring S] {shift : R → Box ι → Prop} {N : ℕ} {D : ℝ} {b : Box ι}

lemma Laws.sum (h : Laws shift) {J : Type*} {w : Finset J} {x : J → R}
    (hx : ∀ j ∈ w, shift (x j) b) :
    shift (∑ j ∈ w, x j) b := by
  classical
  induction w using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact h.zero _
  | insert j w hj ih =>
    rw [Finset.sum_insert hj]
    exact h.add (hx j (Finset.mem_insert_self ..))
      (ih fun k hk => hx k (Finset.mem_insert_of_mem hk))

namespace Stencil

/-- Carrying just one actor. -/
abbrev single (z : ι → ℤ) (x : R) : Stencil ι R :=
  Finsupp.single z x

lemma total_zero : total (0 : Stencil ι R) = 0 := Finsupp.sum_zero_index
lemma total_single (z : ι → ℤ) (x : R) : total (single z x) = x := by
  unfold total
  exact Finsupp.sum_single_index rfl
lemma total_add (s t : Stencil ι R) : total (s+t) = s.total + t.total :=
  Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl

lemma slice_zero (i : ι) (k : ℤ) : slice (0 : Stencil ι R) i k = 0 := Finsupp.sum_zero_index
lemma slice_single (z : ι → ℤ) (x : R) (i : ι) (k : ℤ) :
    slice (single z x) i k = if z i = k then x else 0 :=
  Finsupp.sum_single_index (by simp)
lemma slice_add (s t : Stencil ι R) (i : ι) (k : ℤ) :
    slice (s+t) i k = s.slice i k + t.slice i k :=
  Finsupp.sum_add_index' (by simp) fun _ _ _ => by split <;> simp

variable {J : Type*}

lemma total_sum (w : Finset J) (s : J → Stencil ι R) :
    total (∑ j ∈ w, s j) = ∑ j ∈ w, (s j).total :=
  map_sum (⟨⟨total,total_zero⟩,total_add⟩ : Stencil ι R →+ R) s w
lemma slice_sum (w : Finset J) (s : J → Stencil ι R) (i : ι) (k : ℤ) :
    slice (∑ j ∈ w, s j) i k = ∑ j ∈ w, (s j).slice i k :=
  map_sum (⟨⟨fun t => slice t i k,slice_zero i k⟩,
    fun s t => slice_add s t i k⟩ : Stencil ι R →+ R) s w

/-- Repeated anchors combine. -/
def pour (w : Finset J) (z : J → ι → ℤ) (x : J → R) : Stencil ι R :=
  ∑ j ∈ w, single (z j) (x j)

lemma total_pour (w : Finset J) (z : J → ι → ℤ) (x : J → R) :
    total (pour w z x) = ∑ j ∈ w, x j := by
  simp only [pour, total_sum, total_single]
lemma slice_pour (w : Finset J) (z : J → ι → ℤ) (x : J → R) (i : ι) (k : ℤ) :
    slice (pour w z x) i k = ∑ j ∈ w, if z j i = k then x j else 0 := by
  simp only [pour, slice_sum, slice_single]

lemma single_used {v z : ι → ℤ} {x : R} (hv : single z x v ≠ 0) :
    z = v ∧ x ≠ 0 := by
  classical
  by_cases h : z = v
  · subst z; simpa [single] using hv
  exact (hv (Finsupp.single_eq_of_ne (Ne.symm h))).elim

lemma thin_single [Nonempty ι] (z : ι → ℤ) (x : R) :
    (single z x).Thin := by
  refine ⟨Classical.ofNonempty,z,?_⟩
  intro v hv j _
  exact congrFun (single_used hv).1.symm j

lemma on_single {i : ι} {z : ι → ℤ} (h : ∀ j ≠ i, z j = 0) (x : R) :
    (single z x).On i := by
  intro v hv; rw [← (single_used hv).1]; exact h

lemma on_zero (i : ι) : On (0 : Stencil ι R) i :=
  fun _ hv => (hv rfl).elim
lemma thin_zero [Nonempty ι] : Thin (0 : Stencil ι R) :=
  (on_zero Classical.ofNonempty).thin

lemma fits_zero (h : Laws shift) :
    Fits (0 : Stencil ι R) shift N D b :=
  ⟨fun _ hz => (hz rfl).elim, fun _ => h.zero _⟩

lemma fits_single (h : Laws shift) {z : ι → ℤ} {x : R}
    (hprice : post N z ≤ b + pad (D/N))
    (hx : shift x (post N z + pad (D/N))) :
    (single z x).Fits shift N D b := by
  constructor
  · intro v hv; rw [← (single_used hv).1]; exact hprice
  intro v
  by_cases he : v = z
  · rw [he, single, Finsupp.single_eq_same]; exact hx
  rw [single, Finsupp.single_eq_of_ne he]; exact h.zero _

variable {w : Finset J} {z : J → ι → ℤ} {x : J → R}

lemma pour_used {v : ι → ℤ} (hv : pour w z x v ≠ 0) :
    ∃ j ∈ w, z j = v ∧ x j ≠ 0 := by
  rw [pour, Finsupp.finsetSum_apply] at hv
  obtain ⟨j,hj,hjv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
  exact ⟨j,hj,single_used hjv⟩

lemma on_pour {i : ι} (h : ∀ j ∈ w, ∀ k ≠ i, z j k = 0) :
    (pour w z x).On i := by
  intro v hv
  obtain ⟨j,hj,rfl,_⟩ := pour_used hv
  exact h j hj

lemma onPair_pour {i i' : ι} (h : ∀ j ∈ w, ∀ k, k ≠ i → k ≠ i' → z j k = 0) :
    (pour w z x).OnPair i i' := by
  intro v hv
  obtain ⟨j,hj,rfl,_⟩ := pour_used hv
  exact h j hj

lemma fits_pour' (h : Laws shift)
    (hprice : ∀ j ∈ w, x j ≠ 0 → post N (z j) ≤ b + pad (D/N))
    (hx : ∀ j ∈ w, shift (x j) (post N (z j) + pad (D/N))) :
    (pour w z x).Fits shift N D b := by
  constructor
  · intro v hv
    obtain ⟨j,hj,rfl,hjv⟩ := pour_used hv
    exact hprice j hj hjv
  intro v
  rw [pour, Finsupp.finsetSum_apply]
  apply h.sum
  intro j hj
  by_cases e : v = z j
  · rw [e, single, Finsupp.single_eq_same]
    exact hx j hj
  rw [single, Finsupp.single_eq_of_ne e]
  exact h.zero _

lemma fits_pour (h : Laws shift)
    (hprice : ∀ j ∈ w, post N (z j) ≤ b + pad (D/N))
    (hx : ∀ j ∈ w, shift (x j) (post N (z j) + pad (D/N))) :
    (pour w z x).Fits shift N D b :=
  fits_pour' h (fun j hj _ => hprice j hj) hx

variable {s : Stencil ι R}

lemma Fits.mono (hs : s.Fits shift N D b) (h : Laws shift)
    {D' : ℝ} {b' : Box ι} (hd : D ≤ D') (hb : b ≤ b') :
    s.Fits shift N D' b' := by
  have hpad : pad (ι := ι) (D/N) ≤ pad (D'/N) :=
    pad_mono (div_le_div_of_nonneg_right hd (Nat.cast_nonneg _))
  exact ⟨fun v hv => (hs.price v hv).trans (add_le_add hb hpad),
    fun v => h.mono (hs.piece v) (add_le_add le_rfl hpad)⟩

variable (φ : R →+* S)

/-- Transport each piece. -/
def along (s : Stencil ι R) : Stencil ι S :=
  s.mapRange φ (map_zero _)

lemma along_apply (s : Stencil ι R) (v : ι → ℤ) : s.along φ v = φ (s v) := rfl

lemma along_used {v : ι → ℤ} (hv : s.along φ v ≠ 0) : s v ≠ 0 :=
  fun he => hv (by rw [along_apply, he, map_zero])

lemma total_along (s : Stencil ι R) : (s.along φ).total = φ s.total := by
  rw [total, total, along, Finsupp.sum_mapRange_index (by simp)]
  simp only [Finsupp.sum, map_sum]

lemma slice_along (s : Stencil ι R) (i : ι) (k : ℤ) :
    (s.along φ).slice i k = φ (s.slice i k) := by
  rw [slice, slice, along, Finsupp.sum_mapRange_index (by simp)]
  simp only [Finsupp.sum, map_sum, apply_ite φ, map_zero]

lemma On.along {i : ι} (hs : s.On i) : (s.along φ).On i :=
  fun v hv => hs v (along_used φ hv)

lemma OnPair.along {i j : ι} (hs : s.OnPair i j) : (s.along φ).OnPair i j :=
  fun v hv => hs v (along_used φ hv)

lemma Thin.along (hs : s.Thin) : (s.along φ).Thin := by
  obtain ⟨i,a,hs⟩ := hs
  exact ⟨i,a, fun v hv => hs v (along_used φ hv)⟩

lemma Narrow.along (hs : s.Narrow) : (s.along φ).Narrow := by
  obtain ⟨i,j,a,hs⟩ := hs
  exact ⟨i,j,a, fun v hv => hs v (along_used φ hv)⟩

lemma Fits.along {shift' : S → Box ι → Prop} (hs : s.Fits shift N D b)
    (hφ : ∀ x c, shift x c → shift' (φ x) c) :
    (s.along φ).Fits shift' N D b :=
  ⟨fun v hv => hs.price v (along_used φ hv), fun v => hφ _ _ (hs.piece v)⟩

end Stencil

open Spec

variable {T : Type*} {s s' : T → Stencil ι R} {q : Word T}

lemma Checked.along (h : Checked s q) (φ : R →+* S) :
    Checked (fun t => (s t).along φ) q := by
  cases h with
  | exact _ ht eq =>
    apply Checked.exact _ (fun t h => (ht t h).along φ)
    simp only [Stencil.total_along]
    rw [show (fun t => φ (s t).total) = φ ∘ (fun t => (s t).total) from rfl,
      ← q.via_map, eq, map_zero]
  | fold l i j hne hd hx eq =>
    apply Checked.fold l i j hne (fun p h => (hd p h).along φ) (fun p h => (hx p h).along φ)
    intro k
    have : φ _ = 0 := (congrArg φ (eq k)).trans (map_zero _)
    rw [map_list_sum, List.map_map] at this
    simpa only [Stencil.total_along, Stencil.slice_along, Function.comp_def, map_mul] using this

lemma Checked.congr (h : Checked s q) (hss : ∀ t ∈ q.vars, s t = s' t) :
    Checked s' q := by
  cases h with
  | exact _ ht eq =>
    apply Checked.exact _ (fun t h => (hss t h) ▸ ht t h)
    exact (q.via_eq fun t h => congrArg Stencil.total (hss t h).symm).trans eq
  | fold l i j hne hd hx eq =>
    have h1 (p) (hp : p ∈ l) : s p.1 = s' p.1 :=
      hss _ <| Word.mem_vars_bilinear.mpr ⟨p,hp,.inl rfl⟩
    have h2 (p) (hp : p ∈ l) : s p.2 = s' p.2 :=
      hss _ <| Word.mem_vars_bilinear.mpr ⟨p,hp,.inr rfl⟩
    apply Checked.fold l i j hne (fun p hp => h1 p hp ▸ hd p hp) (fun p hp => h2 p hp ▸ hx p hp)
    intro k
    rw [← eq k]
    apply congrArg List.sum
    exact List.map_congr_left fun p hp => by rw [h1 p hp, h2 p hp]

end OAI.NumberTheory.Langlands.BlochKato.TP.Compiler
