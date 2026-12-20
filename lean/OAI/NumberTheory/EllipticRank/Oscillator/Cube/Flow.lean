module
public import OAI.NumberTheory.EllipticRank.Oscillator.Cube.Fork

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {d : ℕˢ} {A : Arena topS} {V : A.Obj}

theorem Fork.bound (a : d ≤ full)
    (f : Fork d → topS.R) (lf : Legal f) {b : topS.R}
    (base : ∀ u, u.k = d → f u ≤ b)
    (step : ∀ u, u.k < d → f u ≤ max (f u.left) (f u.right))
    (u : Fork d) : f u ≤ b := by
  have := forks_test a
  apply rankDescent (p:=fun _ => True) (r:=fun v : Fork d => -(v.k : ℝˢ))
    (by legal) (by legal) (fun v _ => by trop [cube_mod ((Fork.le v).trans a)])
    lf _ u trivial
  intro v _ h
  change Fork d at v
  have l : v.k < d := lt_of_le_of_ne v.le (fun e => h.not_ge (base v e))
  have low (w : Fork d) (e : w.k = v.k+1) :
      topS.res (-(w.k : ℝˢ)) < topS.res (-(v.k : ℝˢ)) := by
    rw [e,hnatCast_add,hnatCast_one,Scale.res_neg,Scale.res_neg,
      Scale.res_add (cube_mod (v.le.trans a)) topS.mod_one,Scale.res_one]
    cash
  rcases le_max_iff.mp (step v l) with h | h
  · exact ⟨_,trivial,low _ (v.coords l).1,h⟩
  · exact ⟨_,trivial,low _ (v.coords l).2.1,h⟩

theorem cube_bound (a : d ≤ full) (f : ℕˢ → ℕˢ → topS.R)
    (lf : Legal f) {b}
    (base : ∀ j, j < 2^d → f d j ≤ b)
    (step : ∀ k j, k < d → j < 2^k →
      f k j ≤ max (f (k+1) j) (f (k+1) (j+2^k)))
    {k j} (hk : k ≤ d) (hj : j < 2^k) : f k j ≤ b := by
  let v := Fork.pack d k j
  rw [show k = v.k from (Fork.proj hk hj).1.symm, show j = v.j from (Fork.proj hk hj).2.symm]
  -- use projections
  apply Fork.bound a (fun u => f u.k u.j) (by legal)
  · intro u hu; rw [hu]; exact base _ (by simpa only [hu] using u.lt)
  · intro u hu; obtain ⟨h,l,m,n⟩ := u.coords hu
    rw [h,l,m,n]; exact step _ _ hu u.lt

open Arena.Pt

variable {f g : ℕˢ → V.Pt} {x y : V.Pt}

theorem Fired.d_bound (a : d ≤ full) (hx : Fired d f x) (hy : Fired d g y)
    {b} (h : ∀ j < 2^d, (f j).d (g j) ≤ b) : x.d y ≤ b := by
  obtain ⟨u,B,rfl,X⟩ := hx; obtain ⟨v,C,rfl,Y⟩ := hy
  have lu := B.legal; have lv := C.legal
  refine cube_bound a (fun k j => (u k j).d (v k j)) (by legal) ?_ ?_
    (by standardize; omega) base_lt

  · intro j hj; rw [X _ hj,Y _ hj]; exact h _ hj
  · intro k j hk hj; rw [B.step hk hj,C.step hk hj]
    exact le_trans (d_seg_diag _ _ _ _ (by cash) (by cash)) (by cash)

open Classical in
/-- Dyadic cube midpoint evaluation. -/
def bake (d : ℕˢ) (f : ℕˢ → V.Pt) :=
  if h : d ≤ full ∧ ∃ x, Fired d f x then h.2.choose else (0 : V.Pt)

theorem Fired.bake (a : d ≤ full) (hx : Fired d f x) : bake d f = x := by
  rw [Ramp.bake,dite_eq_left (show d ≤ full ∧ ∃ y, Fired d f y from ⟨a,x,hx⟩),← d_eq_zero]
  exact le_antisymm (Fired.d_bound a (Exists.choose_spec _) hx (by simp)) (d_nonneg ..)

theorem bake_long (a : ¬ d ≤ full) : bake d f = 0 := by simp [bake,a]

theorem bake_const (a : d ≤ full) (x : V.Pt) : bake d (fun _ => x) = x :=
  Fired.bake a ⟨fun _ _ => x, ⟨by legal,by simp⟩, rfl, fun _ _ => rfl⟩

@[simp] theorem bake_zero : bake (V:=V) d (fun _ => 0) = 0 := by
  by_cases a : d ≤ full
  · exact bake_const a _
  · exact bake_long a
