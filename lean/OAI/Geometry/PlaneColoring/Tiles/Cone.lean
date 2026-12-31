module

public import OAI.Geometry.PlaneColoring.Grid.TilesGrid

/-!
# Sampling an axis junction
-/

namespace OAI.Geometry.PlaneColoring.Tiles

open Grid

private def top (i j : ℤ) : Face := ⟨(i,j), true⟩

private lemma top_sw (i j : ℤ) : (top i j).vert 2 = (i,j) := add_zero _
private lemma top_ne (i j : ℤ) : (top i j).vert 0 = (i+1,j+1) := rfl
private lemma top_nw (i j : ℤ) : (top i j).vert 1 = (i,j+1) :=
  Prod.ext (add_zero _) rfl

/-- Shift the horizontal threshold up by one grid step (reflecting
center priority on any box meeting the center). Vertical ties between
`l` and `r` are arbitrary. -/
@[expose] public def ConeRule {α : Type*} (z : ℂ) (c l r : α) (v : V) (a : α) : Prop :=
  (↑v.2 ≤ z.im + 1 → a = c) ∧
  (z.im + 1 < v.2 → a = l ∧ (v.1 : ℝ) ≤ z.re ∨ a = r ∧ z.re ≤ (v.1 : ℝ))

private def Rule {α : Type*} (m n : ℤ) (c l r : α) (v : V) (a : α) : Prop :=
  (v.2 ≤ n → a = c) ∧
  (n < v.2 → a = l ∧ v.1 ≤ m ∨ a = r ∧ m ≤ v.1)

variable {α : Type*} {m n : ℤ} {c l r : α} {g : V → α}

/-- A tricolor face must be an upper triangle straddling the threshold. -/
private lemma must_top {f : Face} (hp : ∀ i, Rule m n c l r (f.vert i) (g (f.vert i)))
    (ht : Function.Injective fun i => g (f.vert i)) :
    ∃ k, f = top k n := by
  have high : f.base.2 ≤ n := by
    by_contra! h
    have hj i : n < (f.vert i).2 := by
      have aux : ∀ b i, 0 ≤ (offset b i).2 := by decide
      exact h.trans_le (le_add_of_nonneg_right (aux ..))
    have hx i : g (f.vert i) = l ∨ g (f.vert i) = r :=
      ((hp i).2 (hj i)).imp And.left And.left
    have diff (i j) (hne : i ≠ j) : g (f.vert i) ≠ g (f.vert j) := ht.ne hne
    have aux (a b d : α) (ha : a=l ∨ a=r) (hb : b=l ∨ b=r) (hd : d=l ∨ d=r)
        (h1 : a≠b) (h2 : b≠d) (h3 : a≠d) : False := by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hd with rfl | rfl <;>
        contradiction
    exact aux _ _ _ (hx 0) (hx 1) (hx 2)
      (diff _ _ (by decide)) (diff _ _ (by decide)) (diff _ _ (by decide))
  have nlow : n < (f.vert 0).2 ∨ n < (f.vert 1).2 := by
    by_contra! hn
    have : g (f.vert 0) = g (f.vert 1) := ((hp 0).1 hn.1).trans ((hp 1).1 hn.2).symm
    exact (by decide : (0 : Fin 3) ≠ 1) (ht this)
  obtain ⟨⟨x,y⟩,b⟩ := f
  show ∃ k, (⟨(x,y),b⟩ : Face) = top k n
  cases b
  · simp [Face.vert, offset] at nlow
    exact (nlow.not_ge high).elim
  · simp [Face.vert, offset] at nlow
    change y ≤ n at high
    have : y = n := by omega
    subst y
    exact ⟨x,rfl⟩

private lemma split (g : V → α) (m n : ℤ) (c l r : α) :
    ∃ d ∈ Set.Icc (m-1) m, ∀ k, Rule m n c l r (k,n+1) (g (k,n+1)) →
      g (k,n+1) = if k ≤ d then l else r := by
  by_cases h : g (m,n+1) = l
  · refine ⟨m, ⟨by omega,le_rfl⟩, ?_⟩
    intro k hk
    rcases hk.2 (by simp) with ⟨e,hle⟩|⟨e,hge⟩
    · rwa [ite_eq_left hle]
    rcases lt_or_eq_of_le hge with hlt|rfl
    · rwa [ite_eq_right hlt.not_ge]
    · rwa [ite_eq_left le_rfl]
  · refine ⟨m-1, ⟨le_rfl,by omega⟩, ?_⟩
    intro k hk
    rcases hk.2 (by simp) with ⟨e,hle⟩|⟨e,hge⟩
    · have : k < m := lt_of_le_of_ne hle (by rintro rfl; exact h e)
      rwa [ite_eq_left (by omega)]
    · change m ≤ k at hge
      rwa [ite_eq_right (by omega)]

private lemma sampling {G : Face → Prop} (near : ∀ i ∈ Set.Icc (m-1) m, G (top i n))
    (cl : c ≠ l) (cr : c ≠ r) (lr : l ≠ r)
    (hp : ∀ f, G f → ∀ i, Rule m n c l r (f.vert i) (g (f.vert i))) :
    ∃! f, G f ∧ Function.Injective (fun i => g (f.vert i)) := by
  obtain ⟨d,hd,h⟩ := split g m n c l r
  have hl i (hi : G (top i n)) : g ((top i n).vert 1) = if i ≤ d then l else r := by
    have hh := hp _ hi 1
    rw [top_nw] at hh ⊢
    exact h _ hh
  have hr i (hi : G (top i n)) : g ((top i n).vert 0) = if i+1 ≤ d then l else r := by
    have hh := hp _ hi 0
    rw [top_ne] at hh ⊢
    exact h _ hh
  refine ⟨top d n, ⟨near _ hd, ?_⟩, ?_⟩
  · have e1 := hl _ (near _ hd)
    have e0 := hr _ (near _ hd)
    rw [ite_eq_left le_rfl] at e1
    rw [ite_eq_right (by omega)] at e0
    have e2 := (hp _ (near _ hd) 2).1 (by rw [top_sw])
    intro i j
    fin_cases i <;> fin_cases j <;> simp [e0,e1,e2,cl,cr,lr,Ne.symm cl,Ne.symm cr,Ne.symm lr]
  · rintro f ⟨hf,ht⟩
    obtain ⟨k,rfl⟩ := must_top (hp f hf) ht
    congr 1
    by_contra hne
    have hsame : (k ≤ d) = (k+1 ≤ d) := by apply propext; omega
    exact (by decide : (1 : Fin 3) ≠ 0)
      (ht (by dsimp only; rw [hl _ hf, hr _ hf]; simp only [hsame]))

/-- Exact unique tricolor triangle from the junction. `G` isolates the
triangles sampled in the junction chart. -/
public theorem sampling_cone (z : ℂ) (G : Face → Prop)
    (near : ∀ f, dist (pt f.base) z ≤ 10 → G f)
    (cl : c ≠ l) (cr : c ≠ r) (lr : l ≠ r)
    (hp : ∀ f, G f → ∀ i, ConeRule z c l r (f.vert i) (g (f.vert i))) :
    ∃! f, G f ∧ Function.Injective (fun i => g (f.vert i)) := by
  refine sampling (m := ⌊z.re⌋) (n := ⌊z.im+1⌋) ?_ cl cr lr ?_
  · rintro i ⟨h1,h2⟩
    apply near
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    change |(i : ℝ) - z.re| + |↑⌊z.im+1⌋ - z.im| ≤ 10
    have hr : |(i : ℝ) - z.re| ≤ 2 := by
      have : (⌊z.re⌋ : ℤ) - (1:ℝ) ≤ i := by exact_mod_cast h1
      have : (i:ℝ) ≤ ⌊z.re⌋ := by exact_mod_cast h2
      rw [abs_le]
      constructor <;> linarith [Int.lt_floor_add_one z.re, Int.floor_le z.re]
    have hi : |↑⌊z.im+1⌋ - z.im| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [Int.lt_floor_add_one (z.im+1), Int.floor_le (z.im+1)]
    linarith
  · intro f hf i
    refine ⟨fun h => (hp f hf i).1 (Int.le_floor.mp h), ?_⟩
    intro h
    rcases (hp f hf i).2 (Int.floor_lt.mp h) with ⟨e,h'⟩|⟨e,h'⟩
    · exact Or.inl ⟨e,Int.le_floor.mpr h'⟩
    · exact Or.inr ⟨e,by exact_mod_cast (Int.floor_le z.re).trans h'⟩

end OAI.Geometry.PlaneColoring.Tiles
