module

public import OAI.Combinatorics.Langlands.Crossing.Pack.Layout

/-!
# The packed identity

We implement the telescoping identity with bundles on each block band.
-/

@[expose] public section
noncomputable section

namespace OAI.Combinatorics.Langlands.Crossing.Pack.Layout

open Finset OPlan

variable {N : ℕ} (l : Layout N) {W : Bool → Type*} [∀ i, DecidableEq (W i)]
variable (J : ∀ i, Junction ℚ (W i) N)

/-! ### Bins -/

def weight (c : l.g.Case) (b : Bool) (s : ℤ) : ℚ :=
  if b then 1 else l.g.check c.1 c.2.1 s

def xSet (c : l.g.Case) : Step W l.B (l.M c) :=
  fun b i a j p q =>
    let s := l.shift c b a.1 j.1
    l.weight c b s * xstep (J b) c.1 (s * l.s.scale) i (l.entry b a p)
      (l.via c j.1 b (j.2 b,q))

def ySet (c : l.g.Case) : Step W l.B (l.M c) :=
  fun b i a j p q =>
    ystep (J b) c.1 i (l.entry b a p) (l.via c j.1 b (j.2 b,q))

def cell (c : l.g.Case) : Bin W l.B.dim :=
  bin l.g.token_pos c.1 (l.xSet J c) (l.ySet J c)

variable (j k : ∀ i, W i)

def slice (x y : Pair l.B.dim) (c : l.g.Case) (i : Fin l.g.w)
    (b : Bool) (d : l.g.Short i b) : ℚ :=
  let s := l.shift c b (l.B.slot x).1 i
  ∑ q, let v := l.via c i b (d,q)
       l.weight c b s * xstep (J b) c.1 (s*l.s.scale) (j b) (l.boundary x b) v *
         ystep (J b) c.1 (k b) (l.boundary y b) v

theorem termLeg_eq (x y : Pair l.B.dim) (c : l.g.Case) (i : Fin l.g.w)
    (d : ∀ b, l.g.Short i b) (b : Bool) :
    termLeg (l.xSet J c) (l.ySet J c) j k x y ⟨i,d⟩ b =
      l.slice J j k x y c i b (d b) := rfl

theorem sum_slice (x y : Pair l.B.dim) (c : l.g.Case) (i : Fin l.g.w) (b : Bool) :
    ∑ d, l.slice J j k x y c i b d =
      let s := l.shift c b (l.B.slot x).1 i
      l.weight c b s *
        path (J b) (j b) (k b) c.1 (l.boundary x b) (l.boundary y b) (s*l.s.scale) := by
  dsimp only
  rw [← walk_eq _ _ _ _ _ _ _ _ (l.covers_via c i b x), walk, Fintype.sum_prod_type]
  simp only [slice, mul_assoc, ← mul_sum]

variable (a d : Pair l.B.dim)

def arcs : Curves :=
  fun b r s => path (J b) (j b) (k b) r (l.boundary (if r then a else d) b)
    (l.boundary (if r then d else a) b) (s*l.s.scale)

def off (r : Bool) :=
  l.g.left (l.B.slot (if r then a else d)).1 false

theorem cell_term (c : l.g.Case) :
    term (l.cell J c) j k a d =
      ∑ i, l.g.term (l.arcs J j k a d) c.1 c.2.1
        (dir c.1 (l.g.loc c.2.2 i - l.off a d c.1)) := by
  rw [cell, term_bin, Fintype.sum_sigma]
  refine sum_congr rfl (fun i _ => ?_)
  simp_rw [termLeg_eq]
  rw [← Fintype.prod_sum]
  simp only [Fintype.prod_bool, sum_slice, weight, Bool.false_eq_true, ite_false, ite_true, one_mul,
    l.shift_true, l.shift_false]
  rw [mul_comm]
  rfl

/-! ### Endpoints -/

def narrow := l.s.K + 4 + l.g.w - l.g.R

def table (r : Bool) (x y : l.g.Token) (i j : W false) :
    Matrix (Fin (l.B.base false)) (Fin (l.B.base false)) ℚ :=
  Matrix.of fun p q => path (J false) i j r (l.entry false x p) (l.entry false y q)
    (l.g.endpoint r * l.s.scale)

theorem near_cover (r : Bool) (x : l.g.Token) :
    ∃ v : Fin (size l.narrow) ↪ World, ∀ p, Covers v N (l.entry false x p)
      (dir r (l.g.endpoint r * l.s.scale)) := by
  let a := l.g.left x.1 false
  let c := a - l.g.R
  have ha : |a| ≤ l.s.H := (l.g.left_ok ..).trans l.fits
  have had : a ≤ l.g.w := by
    rw [show a = x.1.val from l.g.left_false x.1]
    exact_mod_cast x.1.isLt.le
  have han : 0 ≤ a := by
    rw [show a = x.1.val from l.g.left_false x.1]
    exact Int.natCast_nonneg _
  have hc : |c| ≤ l.s.H := by
    have := l.g.need_ge.trans l.fits
    have := l.g.ok
    rw [abs_le]
    omega
  have cnt : #(l.s.mid c) ≤ Fintype.card (Fin (size l.narrow)) := by
    rw [Fintype.card_fin]
    exact (l.s.upper c hc).trans (size_mono (by unfold narrow; omega))
  obtain ⟨v,hv⟩ := fill_world _ _ cnt
  refine ⟨v,?_⟩
  have he : dir r (l.g.endpoint r * l.s.scale) = (c-a)*l.s.scale := by
    rw [show c-a = -l.g.R by omega]
    cases r <;> simp [Grid.endpoint,dir]
  rw [he]
  intro p z hz
  exact hv _ (l.s.cover ha hc (l.entry false x p) (l.start_mem ..) z hz)

theorem narrow_table (r : Bool) (x y : l.g.Token) (i j : W false) :
    Width (size l.narrow) (l.table J r x y i j) := by
  obtain ⟨v,hv⟩ := l.near_cover r x
  refine ⟨fun p c => xstep (J false) r (l.g.endpoint r * l.s.scale) i (l.entry false x p) (v c),
    fun q c => ystep (J false) r j (l.entry false y q) (v c), ?_⟩
  intro p q
  rw [table,Matrix.of_apply, ← walk_eq _ _ _ _ _ _ _ _ (hv p)]
  rfl

def tails (r : Bool) : Pieces W l.B
  | x,y,false,i,j => if r then l.table J r x y i j else (l.table J r y x i j).transpose
  | x,y,true,i,j =>
      Matrix.of fun p q => delta i j (l.entry true x p) (l.entry true y q)

private theorem width_transpose {A : Type} {n : ℕ} {x : Matrix A A ℚ} (h : Width n x) :
    Width n x.transpose := by
  obtain ⟨f,g,h⟩ := h
  refine ⟨g,f,fun p q => (h q p).trans ?_⟩
  exact sum_congr rfl (fun _ _ => mul_comm ..)

theorem narrow_tails (r : Bool) (x y : l.g.Token) (i j : W false) :
    Width (size l.narrow) (l.tails J r x y false i j) := by
  simp only [tails]
  split
  · exact l.narrow_table ..
  · exact width_transpose (l.narrow_table ..)

abbrev Ends := Bool × l.g.Token × l.g.Token

def tailError (e : l.Ends) : Error W l.B.dim :=
  pieceError (l.tails J e.1) e.2

def unit (b : Bool) := delta (j b) (k b) (l.boundary a b) (l.boundary d b)

theorem tail_sum :
    ∑ e, error (l.tailError J e) j k a d =
      ∑ r, l.arcs J j k a d false r (l.g.endpoint r) * l.unit j k a d true := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl (fun r _ => ?_)
  dsimp only [tailError]
  rw [error_sum, Fintype.prod_bool, mul_comm]
  cases r <;>
    simp only [tails,Bool.false_eq_true,ite_false,ite_true,arcs,table,Matrix.transpose_apply,
      Matrix.of_apply,unit,boundary]

/-! ### Overall identity -/

private theorem prod_pair {A : Bool → Type} [∀ i, DecidableEq (A i)] (a d : ∀ i, A i) :
    (∏ i, if j i = k i ∧ a i = d i then (1:ℚ) else 0) =
      if j = k ∧ a = d then 1 else 0 := by
  split
  next h =>
    obtain ⟨rfl,rfl⟩ := h
    simp
  next h =>
    have : ∃ i, ¬(j i = k i ∧ a i = d i) := by
      by_contra! h'
      exact h ⟨funext fun i => (h' i).1,funext fun i => (h' i).2⟩
    obtain ⟨i,hi⟩ := this
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem unit_prod :
    (∏ i, if j i = k i ∧ a i = d i then (1:ℚ) else 0) = ∏ i, l.unit j k a d i := by
  unfold unit delta
  rw [prod_pair, prod_pair]
  simp only [l.boundary_inj.eq_iff]

theorem plan_eq :
    (∏ i, if j i = k i ∧ a i = d i then (1:ℚ) else 0) =
      (∑ c, term (l.cell J c) j k a d) + ∑ e, error (l.tailError J e) j k a d := by
  rw [unit_prod, Fintype.prod_bool, mul_comm, tail_sum]
  simp_rw [cell_term]
  apply Grid.telescope
  · intro b s
    simp only [arcs,Bool.false_eq_true,ite_false,ite_true,path_add,unit]
  · intro
    rw [off, Grid.left_false]
    exact Int.natCast_nonneg _
  · intro
    rw [off, Grid.left_false]
    exact_mod_cast (Fin.isLt _).le

end OAI.Combinatorics.Langlands.Crossing.Pack.Layout
