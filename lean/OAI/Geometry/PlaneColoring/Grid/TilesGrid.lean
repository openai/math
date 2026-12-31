module

public import Mathlib.Analysis.Complex.Basic

/-!
# The rising-diagonal grid

The combinatorial replacement of the surface triangulation step will keep the same grid
throughout sampling, extraction of pure systems and both skeleton arguments. Geometry will
enter via a homeomorphism making every local group of vertices fit in an authenticator's
neighborhood.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.PlaneColoring.Grid

open Set

abbrev V := ℤ × ℤ

@[ext] structure Face where
  base : V
  upper : Bool
  deriving DecidableEq

def offset : Bool → Fin 3 → V
  | false, 0 => (0,0)
  | false, 1 => (1,0)
  | false, 2 => (1,1)
  | true,  0 => (1,1)
  | true,  1 => (0,1)
  | true,  2 => (0,0)

def Face.vert (f : Face) (i : Fin 3) : V := f.base + offset f.upper i

/-- Triangle sharing the side from `i` to `i+1`. -/
def Face.rev (f : Face) (i : Fin 3) : Face where
  base := f.vert (i+1) - offset (!f.upper) i
  upper := !f.upper

def Adj (u v : V) : Prop := ∃ (f : Face) (i : Fin 3), f.vert i = u ∧ f.vert (i+1) = v

def pt (v : V) : ℂ := ⟨v.1, v.2⟩

def box (v : V) : Set ℂ :=
  {x | |x.re - v.1| ≤ 1 ∧ |x.im - v.2| ≤ 1}

namespace Face

variable (f : Face)

theorem vert_injective : Function.Injective f.vert := by
  have : ∀ b i j, offset b i = offset b j → i = j := by decide
  intro i j h
  exact this _ _ _ (add_left_cancel h)

@[simp] theorem rev_vert (i : Fin 3) : (f.rev i).vert i = f.vert (i+1) := sub_add_cancel ..

theorem vert_diff (i j : Fin 3) :
    f.vert i - f.vert j = offset f.upper i - offset f.upper j :=
  add_sub_add_left_eq_sub ..

@[simp] theorem rev_vert_next (i : Fin 3) : (f.rev i).vert (i+1) = f.vert i := by
  have aux : ∀ b i, offset (!b) (i+1) - offset (!b) i = offset b i - offset b (i+1) := by decide
  have h : (f.rev i).vert (i+1) - (f.rev i).vert i = f.vert i - f.vert (i+1) := by
    rw [vert_diff, vert_diff]
    exact aux _ _
  rw [rev_vert] at h
  exact sub_left_inj.mp h

theorem side_unique {f g : Face} {i j : Fin 3}
    (h : f.vert i = g.vert j) (h' : f.vert (i+1) = g.vert (j+1)) : f = g ∧ i = j := by
  have aux : ∀ b i c j, offset b i - offset b (i+1) = offset c j - offset c (j+1) →
      b = c ∧ i = j := by decide
  obtain ⟨hb,rfl⟩ := aux f.upper i g.upper j (by rw [← vert_diff, ← vert_diff, h, h'])
  unfold vert at h
  rw [hb] at h
  exact ⟨Face.ext (add_right_cancel h) hb, rfl⟩

@[simp] theorem rev_rev (i : Fin 3) : (f.rev i).rev i = f :=
  (side_unique (i := i) (j := i) (by simp) (by simp)).1

theorem adj (i : Fin 3) : Adj (f.vert i) (f.vert (i+1)) := ⟨_, _, rfl, rfl⟩

end Face

variable {u v : V}

theorem Adj.symm (h : Adj u v) : Adj v u := by
  obtain ⟨f,i,rfl,rfl⟩ := h
  exact ⟨_, _, f.rev_vert i, f.rev_vert_next i⟩

theorem Adj.ne (h : Adj u v) : u ≠ v := by
  obtain ⟨f,i,rfl,rfl⟩ := h
  exact f.vert_injective.ne ((by decide : ∀ i : Fin 3, i ≠ i+1) i)

theorem adj_horiz (v : V) : Adj v (v + (1,0)) :=
  ⟨⟨v,false⟩, 0, add_zero _, rfl⟩

theorem adj_vert (v : V) : Adj v (v + (0,1)) :=
  Adj.symm ⟨⟨v,true⟩, 1, rfl, add_zero _⟩

theorem adj_diag (v : V) : Adj v (v + (1,1)) :=
  ⟨⟨v,true⟩, 2, add_zero _, rfl⟩

theorem Face.adj_any (f : Face) {i j} (hne : i ≠ j) : Adj (f.vert i) (f.vert j) := by
  have aux : ∀ i j : Fin 3, i ≠ j → j = i+1 ∨ i = j+1 := by decide
  rcases aux _ _ hne with rfl|rfl
  · exact f.adj i
  · exact (f.adj j).symm

theorem Face.finite_incident {s : Set V} (hs : s.Finite) :
    {f : Face | ∃ i, f.vert i ∈ s}.Finite := by
  have h : (⋃ b, ⋃ i, (fun v => Face.mk (v - offset b i) b) '' s).Finite :=
    finite_iUnion fun _ => finite_iUnion fun _ => hs.image _
  apply h.subset
  rintro f ⟨i,hi⟩
  exact mem_iUnion.mpr ⟨f.upper, mem_iUnion.mpr ⟨i, f.vert i, hi, by simp [vert]⟩⟩

theorem pt_mem_box (v : V) : pt v ∈ box v := by simp [pt, box]

theorem Adj.step_bound (h : Adj u v) : |v.1 - u.1| ≤ 1 ∧ |v.2 - u.2| ≤ 1 := by
  obtain ⟨f,i,rfl,rfl⟩ := h
  change |(f.vert (i+1) - f.vert i).1| ≤ 1 ∧ |(f.vert (i+1) - f.vert i).2| ≤ 1
  rw [Face.vert_diff]
  generalize f.upper = b
  cases b <;> fin_cases i <;> decide

theorem Adj.pt_mem_box (h : Adj u v) : pt v ∈ box u := by
  simp only [box, pt, mem_ofPred_eq]
  exact_mod_cast h.step_bound

theorem Face.pt_mem_box (f : Face) (i j : Fin 3) :
    pt (f.vert i) ∈ box (f.vert j) := by
  by_cases h : j = i
  · subst j; exact Grid.pt_mem_box _
  exact (f.adj_any h).pt_mem_box

theorem dist_le_of_mem_box {x : ℂ} (hx : x ∈ box v) : dist x (pt v) ≤ 2 := by
  rw [dist_eq_norm]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    ((add_le_add hx.1 hx.2).trans_eq (by norm_num))

theorem finite_norm_le (R : ℝ) : {v | ‖pt v‖ ≤ R}.Finite := by
  obtain ⟨n,hn⟩ := exists_int_gt R
  apply ((finite_Icc (-n) n).prod (finite_Icc (-n) n)).subset
  intro v hv
  have h : ‖pt v‖ ≤ n := le_trans hv hn.le
  change ((-n ≤ v.1 ∧ v.1 ≤ n) ∧ (-n ≤ v.2 ∧ v.2 ≤ n))
  rw [← abs_le, ← abs_le]
  have hr : |(v.1 : ℝ)| ≤ n := (Complex.abs_re_le_norm _).trans h
  have hi : |(v.2 : ℝ)| ≤ n := (Complex.abs_im_le_norm _).trans h
  exact_mod_cast And.intro hr hi

theorem finite_touching {s : Set ℂ} (hs : Bornology.IsBounded s) :
    {v | ∃ x ∈ s, x ∈ box v}.Finite := by
  obtain ⟨R,hR⟩ := hs.exists_norm_le
  apply (finite_norm_le (R+2)).subset
  rintro v ⟨x,hx,hv⟩
  change ‖pt v‖ ≤ _
  linarith [hR x hx, dist_le_of_mem_box hv, norm_sub_norm_le (pt v) x,
    dist_eq_norm (pt v) x, dist_comm x (pt v)]

private def obox (v : V) : Set ℂ :=
  {x | |x.re - v.1| < 1 ∧ |x.im - v.2| < 1}

private theorem obox_open (v : V) : IsOpen (obox v) :=
  (isOpen_lt ((Complex.continuous_re.sub continuous_const).abs) continuous_const).inter
    (isOpen_lt ((Complex.continuous_im.sub continuous_const).abs) continuous_const)

private theorem obox_sub (v : V) : obox v ⊆ box v :=
  fun _ h => ⟨h.1.le,h.2.le⟩

private theorem exists_obox (x : ℂ) : ∃ v, x ∈ obox v := by
  have h (a : ℝ) : |a - ⌊a⌋| < 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le a))]
    linarith [Int.lt_floor_add_one a]
  exact ⟨(⌊x.re⌋,⌊x.im⌋), h _, h _⟩

theorem exists_box (x : ℂ) : ∃ v, x ∈ box v :=
  let ⟨v,hv⟩ := exists_obox x
  ⟨v,obox_sub v hv⟩

private theorem rect_adj (u v : V)
    (hu : |v.1 - u.1| < 2) (hv : |v.2 - u.2| < 2) (h : u.1=v.1 ∨ u.2=v.2) :
    u = v ∨ Adj u v := by
  rw [abs_lt] at hu hv
  rcases h with h|h
  · rcases lt_trichotomy u.2 v.2 with h'|h'|h'
    · have : v = u + (0,1) := by ext <;> simp <;> omega
      exact Or.inr (this.symm ▸ adj_vert u)
    · exact Or.inl (Prod.ext h h')
    · have : u = v + (0,1) := by ext <;> simp <;> omega
      exact Or.inr (this.symm ▸ (adj_vert v).symm)
  · rcases lt_trichotomy u.1 v.1 with h'|h'|h'
    · have : v = u + (1,0) := by ext <;> simp <;> omega
      exact Or.inr (this.symm ▸ adj_horiz u)
    · exact Or.inl (Prod.ext h' h)
    · have : u = v + (1,0) := by ext <;> simp <;> omega
      exact Or.inr (this.symm ▸ (adj_horiz v).symm)

/-- Induction over the boxes meeting a preconnected set. -/
theorem box_induction {s : Set ℂ} (hs : IsPreconnected s) (P : V → Prop)
    (hu : ∃ x ∈ s, x ∈ box u) (hv : ∃ x ∈ s, x ∈ box v)
    (step : ∀ i j, Adj i j → (∃ x ∈ s, x ∈ box i ∧ x ∈ box j) → P i → P j)
    (pu : P u) : P v := by
  have aux (i j) (x) (hx : x ∈ s) (hi : x ∈ box i) (hj : x ∈ obox j) : P i ↔ P j := by
    have coord (a b : ℤ) (r : ℝ) (ha : |r - a| ≤ 1) (hb : |r - b| < 1) :
        |b-a| < 2 := by
      have hz : |(b : ℝ)-a| < 2 := by
        rw [abs_lt] at hb ⊢
        rw [abs_le] at ha
        constructor <;> linarith
      exact_mod_cast hz
    have iff (a b) (ha : x ∈ box a) (hb : x ∈ box b) (hab : a=b ∨ Adj a b) : P a ↔ P b := by
      rcases hab with rfl|hab
      · rfl
      exact ⟨step a b hab ⟨x,hx,ha,hb⟩, step b a hab.symm ⟨x,hx,hb,ha⟩⟩
    have hk : x ∈ box (i.1,j.2) := ⟨hi.1,hj.2.le⟩
    exact (iff _ _ hi hk <| rect_adj _ _ (by simp) (coord _ _ _ hi.2 hj.2) (.inl rfl)).trans
      (iff _ _ hk (obox_sub _ hj) <| rect_adj _ _ (coord _ _ _ hi.1 hj.1) (by simp) (.inr rfl))
  by_contra pv
  let U (p : V → Prop) := ⋃ i, ⋃ (_ : p i), obox i
  have hop p : IsOpen (U p) := isOpen_iUnion fun i => isOpen_iUnion fun _ => obox_open i
  have cov : s ⊆ U P ∪ U (fun i => ¬P i) := by
    intro x _
    obtain ⟨i,hi⟩ := exists_obox x
    by_cases h : P i
    · exact .inl <| mem_iUnion₂.mpr ⟨i,h,hi⟩
    · exact .inr <| mem_iUnion₂.mpr ⟨i,h,hi⟩
  obtain ⟨x,hx,hxu⟩ := hu
  obtain ⟨y,hy,hyv⟩ := hv
  obtain ⟨i,hi⟩ := exists_obox x
  obtain ⟨j,hj⟩ := exists_obox y
  obtain ⟨z,hz,h1,h2⟩ := hs _ _ (hop _) (hop _) cov
    ⟨x,hx,mem_iUnion₂.mpr ⟨i, (aux u i x hx hxu hi).mp pu, hi⟩⟩
    ⟨y,hy,mem_iUnion₂.mpr ⟨j, (aux v j y hy hyv hj).not.mp pv, hj⟩⟩
  obtain ⟨a,pa,ha⟩ := mem_iUnion₂.mp h1
  obtain ⟨b,pb,hb⟩ := mem_iUnion₂.mp h2
  exact pb ((aux a b z hz (obox_sub _ ha) hb).mp pa)

end OAI.Geometry.PlaneColoring.Grid
