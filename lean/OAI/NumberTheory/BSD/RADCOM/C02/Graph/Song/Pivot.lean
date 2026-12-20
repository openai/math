module
public import OAI.NumberTheory.BSD.RADCOM.C02.Graph.Song.Flat

/-! # Common apartment by weighted elimination -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Graph.Song

namespace Cost

open scoped Classical

variable {K R : Type} [Field K] [Fintype R] [DecidableEq R]
variable {C : Cost K}

private lemma shear (x : Flat K R) (A : Matrix R R K) (nil : A * A = 0)
    (h : C.Bound x.wt x.wt A) :
    ∃ z, C.Same x z ∧ z.wt = x.wt ∧ x.trans z = 1 + A ∧ z.trans x = 1 - A := by
  have e : (1 + A) * (1 - A) = 1 := by rw [mul_sub, mul_one, add_mul, nil, one_mul]; abel
  let z : Flat K R :=
    { x with
      mat := x.mat * (1 + A)
      det := by
        have ne := congrArg Matrix.det e
        rw [Matrix.det_mul, Matrix.det_one] at ne
        rw [Matrix.det_mul]
        exact mul_ne_zero x.det (left_ne_zero_of_mul_eq_one ne) }
  have p : x.trans z = 1 + A := by simp [Flat.trans, z, ← mul_assoc]
  have q : z.trans x = 1 - A := by
    calc
      _ = z.trans x * (x.trans z * (1 - A)) := by rw [p, e, mul_one]
      _ = _ := by rw [← mul_assoc]; simp
  have o := (C.bound_one (a := x.wt)).mpr fun _ => le_rfl
  refine ⟨z,⟨?_,?_⟩,rfl,p,q⟩
  · rw [Fits,q,sub_eq_add_neg]
    exact fun i j => (o i j).add (h i j).neg
  · rw [Fits,p]
    exact fun i j => (o i j).add (h i j)

private def pivot (M : Matrix R R K) (i j : R) : Matrix R R K :=
  Matrix.of fun r s => if r = i ∧ s = j then M r s else M r s - M r j * M i s / M i j

private lemma do_pivot (x y : Flat K R) (M : Matrix R R K) (e : M = x.trans y)
    (i j : R) (h : M i j ≠ 0)
    (col : ∀ r, C.Pay (M r j / M i j) (x.wt r - x.wt i))
    (row : ∀ s, C.Pay (M i s / M i j) (y.wt j - y.wt s)) :
    ∃ x' y', C.Same x x' ∧ C.Same y y' ∧ x'.wt = x.wt ∧ x'.trans y' = pivot M i j := by
  let a r := if r = i then 0 else M r j / M i j
  let b s := if s = j then 0 else -(M i s / M i j)
  let A : Matrix R R K := Matrix.of fun r s => if s = i then a r else 0
  let B : Matrix R R K := Matrix.of fun r s => if r = j then b s else 0
  have a_mul (X : Matrix R R K) (r s) : (A * X) r s = a r * X i s := by
    simp [Matrix.mul_apply, A]
  have b_mul (X : Matrix R R K) (r s) : (X * B) r s = X r j * b s := by
    simp [Matrix.mul_apply, B]
  have nil_a : A * A = 0 := by ext; rw [a_mul]; simp [A,a]
  have nil_b : B * B = 0 := by ext; rw [b_mul]; simp [B,b]
  have bd_a : C.Bound x.wt x.wt A := by
    intro r s
    by_cases h₁ : r = i <;> by_cases h₂ : s = i <;> simp [A,a,h₁,h₂,col]
  have bd_b : C.Bound y.wt y.wt B := by
    intro r s
    by_cases h₁ : r = j <;> by_cases h₂ : s = j <;> simp [B,b,h₁,h₂]
    exact (row s).neg
  obtain ⟨x',sx,w,_,px⟩ := shear x _ nil_a bd_a
  obtain ⟨y',sy,_,py,_⟩ := shear y _ nil_b bd_b
  refine ⟨_,_,sx,sy,w,?_⟩
  rw [← x'.trans_mul y, ← x'.trans_mul x y, px, ← e, py, sub_mul, one_mul, mul_add, mul_one]
  ext r s
  rw [Matrix.add_apply, b_mul, Matrix.sub_apply, Matrix.sub_apply, a_mul, a_mul]
  by_cases h₁ : r = i <;> by_cases h₂ : s = j <;>
    simp [a,b,pivot,h₁,h₂] <;> field_simp <;> ring

private def iso (M : Matrix R R K) : Finset (R × R) :=
  Finset.univ.filter fun (i,j) =>
    M i j ≠ 0 ∧ (∀ r, r ≠ i → M r j = 0) ∧ (∀ s, s ≠ j → M i s = 0)

private lemma mem_iso {M : Matrix R R K} {i j : R} :
    (i,j) ∈ iso M ↔ M i j ≠ 0 ∧ (∀ r, r ≠ i → M r j = 0) ∧ (∀ s, s ≠ j → M i s = 0) := by
  simp [iso]

private lemma iso_pivot {M : Matrix R R K} {i j : R} (h : M i j ≠ 0)
    (hn : (i,j) ∉ iso M) : iso M ⊂ iso (pivot M i j) := by
  have p : (i,j) ∈ iso (pivot M i j) := by
    rw [mem_iso]
    refine ⟨by simp [pivot,h], fun r hr => ?_, fun s hs => ?_⟩
    · simp [pivot,hr,h]
    · simp [pivot,hs,h]
  refine ⟨?_,fun le => hn (le p)⟩
  rintro ⟨r,s⟩ q
  have ⟨ne,a,b⟩ := mem_iso.mp q
  have hi : i ≠ r := by
    rintro rfl
    by_cases hj : j = s
    · exact hn (hj ▸ q)
    · exact h (b _ hj)
  have hj : j ≠ s := by rintro rfl; exact h (a _ hi)
  rw [mem_iso]
  simpa [pivot,a _ hi,b _ hj] using mem_iso.mp q

private lemma isolate (C : Cost K) (X Y : Flat K R) :
    ∃ x y, C.Same X x ∧ C.Same Y y ∧ x.wt = X.wt ∧
      ∀ i j, x.trans y i j ≠ 0 → (i,j) ∈ iso (x.trans y) := by
  let P : Set (Finset (R × R)) := {s | ∃ x y, C.Same X x ∧ C.Same Y y ∧
    x.wt = X.wt ∧ iso (x.trans y) = s}
  obtain ⟨_, ⟨x,y,hx,hy,hw,rfl⟩, best⟩ :=
    P.toFinite.exists_maximal ⟨_,X,Y,.refl _ _,.refl _ _,rfl,rfl⟩
  refine ⟨_,_,hx,hy,hw,?_⟩
  by_contra! bad
  let M := x.trans y
  let Hole := {p : R × R // M p.1 p.2 ≠ 0 ∧ p ∉ iso M}
  have : Nonempty Hole := let ⟨i,j,h⟩ := bad; ⟨⟨(i,j),h⟩⟩
  obtain ⟨⟨⟨i,j⟩, ne, gap⟩, top⟩ := Finite.exists_max
    (fun p : Hole => C.val (M p.val.1 p.val.2) - (x.wt p.val.1 - y.wt p.val.2))
  simp only at ne top
  have col (r) : C.Pay (M r j / M i j) (x.wt r - x.wt i) := by
    intro wh
    have h : M r j ≠ 0 := by contrapose! wh; simp [wh]
    have g : (r,j) ∉ iso M := by
      intro g
      by_cases e : i = r
      · exact gap (e ▸ g)
      · exact ne ((mem_iso.mp g).2.1 _ e)
    rw [C.val_div h ne]
    linarith [top ⟨(r,j),h,g⟩]
  have row (s) : C.Pay (M i s / M i j) (y.wt j - y.wt s) := by
    intro wh
    have h : M i s ≠ 0 := by contrapose! wh; simp [wh]
    have g : (i,s) ∉ iso M := by
      intro g
      by_cases e : j = s
      · exact gap (e ▸ g)
      · exact ne ((mem_iso.mp g).2.2 _ e)
    rw [C.val_div h ne]
    linarith [top ⟨(i,s),h,g⟩]
  obtain ⟨x',y',sx,sy,w,e⟩ := do_pivot x y M rfl i j ne col row
  have mem : iso (pivot M i j) ∈ P :=
    ⟨x',y',hx.trans sx,hy.trans sy,w.trans hw,congrArg iso e⟩
  have ss := iso_pivot ne gap
  exact ss.2 (best mem ss.1)

/-- Simultaneous diagonalization of two scored lattices. -/
lemma common (C : Cost K) (X Y : Flat K R) :
    ∃ z b, C.Same X z ∧ C.Same Y (z.set b) ∧ z.wt = X.wt := by
  obtain ⟨x,y,hx,hy,w,h⟩ := C.isolate X Y
  have nr (i) : ∃ j, x.trans y i j ≠ 0 := by
    by_contra! he
    have : ((x.trans y) * (y.trans x)) i i = _ := Matrix.mul_apply
    simp [he] at this
  choose j ne using nr
  refine ⟨x,fun i => y.wt (j i) + C.val (x.trans y i (j i)), hx, hy.trans ⟨?_,?_⟩, w⟩
  · intro i k nk
    have e : k = j i := by
      by_contra g
      exact nk ((mem_iso.mp (h i _ (ne i))).2.2 _ g)
    subst k
    change C.val (x.trans y i (j i)) ≤ y.wt (j i) + _ - y.wt (j i)
    linarith
  · intro k i nk
    change y.trans x k i ≠ 0 at nk
    have u : ((y.trans x) * (x.trans y)) k (j i) = _ := Matrix.mul_apply
    rw [Finset.sum_eq_single i, Flat.trans_mul, Flat.trans_self, Matrix.one_apply] at u
    · split at u
      · subst k
        have := congrArg C.val u
        rw [val_one,C.val_mul nk (ne i)] at this
        change C.val (y.trans x (j i) i) ≤ _ - (y.wt (j i) + _)
        linarith
      · exact (mul_ne_zero nk (ne i) u.symm).elim
    · exact fun r _ g => by rw [(mem_iso.mp (h i _ (ne i))).2.1 _ g, mul_zero]
    · simp

/-- Origin chart, with levels in [-t,0]. -/
structure Based (C : Cost K) (t : ℝ) (X : Flat K R) : Prop where
  zero : C.Same (X.set 0) (Flat.std K R 0)
  wt (i) : -t ≤ X.wt i ∧ X.wt i ≤ 0

variable {t : ℝ} {x y : Flat K R}

lemma Based.of_integral (mat : ∀ i j, C.Pay (x.mat i j) 0)
    (inv : ∀ i j, C.Pay (x.inv i j) 0)
    (wt : ∀ i, -t ≤ x.wt i ∧ x.wt i ≤ 0) : C.Based t x := by
  refine ⟨⟨?_,?_⟩,wt⟩
  · rw [Fits,Flat.std_trans]
    exact fun i j => (mat i j).mono (by simp)
  · rw [Fits,Flat.trans_std]
    exact fun i j => (inv i j).mono (by simp)

lemma Based.vol (h : C.Based t x) : C.vol x = ∑ i, x.wt i := by
  have e := h.zero.vol
  simp [Cost.vol] at e
  simp [Cost.vol,e]

lemma Based.upper (h : C.Based t x) : C.Fits x (Flat.std K R 0) :=
  Fits.trans (.of_eq (y := x.set 0) rfl fun i => (h.wt i).2) h.zero.1

lemma Based.lower (h : C.Based t x) : C.Fits ((Flat.std K R 0).shift (-t)) x :=
  (h.zero.2.shift _).trans (.of_eq rfl fun i => by simpa using (h.wt i).1)

lemma Based.cross (hx : C.Based t x) (hy : C.Based t y) : C.Fits (x.shift (-t)) y :=
  (hx.upper.shift _).trans hy.lower

/-- Common apartment. -/
structure Chart (C : Cost K) (x y : Flat K R) where
  z : Flat K R
  b : R → ℝ
  first : C.Same x z
  second : C.Same y (z.set b)
  wt : z.wt = x.wt

def chart (C : Cost K) (x y : Flat K R) : C.Chart x y := Classical.choice (by
  obtain ⟨z,b,h,g,w⟩ := C.common x y
  exact ⟨z,b,h,g,w⟩)

namespace Chart

variable (p : C.Chart x y)

lemma b_bound (hx : C.Based t x) (hy : C.Based t y) (i) : |p.b i| ≤ 2*t := by
  have h := (p.first.2.shift (-t)).trans ((hx.cross hy).trans p.second.1)
  have g := (p.second.2.shift (-t)).trans ((hy.cross hx).trans p.first.1)
  rw [C.fits_of_eq] at h g
  · specialize h i; specialize g i
    simp [p.wt] at h g
    rw [abs_le]; constructor <;> linarith [(hx.wt i).1, (hx.wt i).2]
  all_goals rfl

lemma mat_bound (hx : C.Based t x) (i j) : C.Pay (p.z.mat i j) t := by
  have h := p.first.2.trans hx.upper
  rw [Fits,Flat.std_trans,p.wt] at h
  exact (h i j).mono (by simpa using neg_le.mp (hx.wt j).1)

lemma inv_bound (hx : C.Based t x) (i j) : C.Pay (p.z.inv i j) t := by
  have h : C.Fits (Flat.std K R (0 + -t)) _ := hx.lower.trans p.first.1
  rw [Fits,Flat.trans_std,p.wt] at h
  exact (h i j).mono (by simpa using (hx.wt i).2)

abbrev sup : Flat K R := p.z.set (fun i => max (p.z.wt i) (p.b i))

lemma lub : C.Lub x y p.sup := lub_of_same p.first p.second

lemma sup_vol (hx : C.Based t x) :
    C.vol p.sup = ∑ i, max (x.wt i) (p.b i) := by
  have h := p.first.vol
  rw [hx.vol, vol, p.wt] at h
  have e : C.val p.z.mat.det = 0 := by linarith
  simp [vol,e,p.wt]

end Chart
end Cost

variable {K R S : Type} [Field K] [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]

abbrev Flat.pull (x : Flat K R) (e : S ≃ R) : Flat K S where
  mat := x.mat.submatrix e e
  det := by rw [Matrix.det_submatrix_equiv_self]; exact x.det
  wt i := x.wt (e i)

lemma Flat.pull_inv (x : Flat K R) (e : S ≃ R) :
    (x.pull e).inv = x.inv.submatrix e e := Matrix.inv_submatrix_equiv ..

lemma Flat.pull_trans (x y : Flat K R) (e : S ≃ R) :
    (x.pull e).trans (y.pull e) = (x.trans y).submatrix e e := by
  rw [trans,pull_inv]; exact Matrix.submatrix_mul_equiv ..

namespace Cost

variable {C : Cost K} {x y : Flat K R}

lemma Fits.pull (h : C.Fits x y) (e : S ≃ R) : C.Fits (x.pull e) (y.pull e) := by
  rw [Fits,Flat.pull_trans]
  exact fun i j => h _ _

lemma Same.pull (h : C.Same x y) (e : S ≃ R) : C.Same (x.pull e) (y.pull e) :=
  ⟨h.1.pull _,h.2.pull _⟩

def Chart.pull (p : C.Chart x y) (e : S ≃ R) : C.Chart (x.pull e) (y.pull e) where
  z := p.z.pull e
  b i := p.b (e i)
  first := p.first.pull e
  second := p.second.pull e
  wt := funext fun i => congrFun p.wt (e i)

lemma Lub.vol {z w} (h : C.Lub x y z) (g : C.Lub x y w) : C.vol z = C.vol w :=
  Same.vol ⟨h.least g.left g.right, g.least h.left h.right⟩

def joinVol (C : Cost K) (x y : Flat K R) : ℝ := C.vol (C.chart x y).sup

lemma joinVol_pull (C : Cost K) (x y : Flat K R) (e : S ≃ R) :
    C.joinVol (x.pull e) (y.pull e) = C.joinVol x y := by
  rw [joinVol, (chart ..).lub.vol ((C.chart x y).pull e).lub]
  let z := (C.chart x y).sup
  change C.vol (z.pull e) = C.vol z
  simp [vol, Matrix.det_submatrix_equiv_self, Equiv.sum_comp]

lemma vol_le_joinVol {z} (h : C.Fits z (C.chart x y).sup) :
    C.vol z ≤ C.joinVol x y := h.vol

end Cost

end OAI.NumberTheory.BSD.RADCOM.Graph.Song
