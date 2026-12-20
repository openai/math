module

public import OAI.NumberTheory.BSD.RADCOM.C05.Law.Prefix
public import OAI.NumberTheory.BSD.RADCOM.C05.Law.Moment
import OAI.NumberTheory.BSD.RADCOM.C05.Law.Polarize

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Law
open Energy Filter Topology

variable {n : ℕ} {l : Filter ℕ} {D E : ℕ → Deck}
  {G : Labels n D} {H H' : Labels n E} {M : ℕ → ℝ} {β : ℝ}

private theorem expand (A : Palette n) (x : Test n) :
    eval A x = ∑ a, x.vec a * ∑ b, (A x.idx).mat a b * x.vec b := by
  rw [eval, Probe.sq, Form.sq_dot, Form.ev_eq]
  rfl

private theorem eval_moments (h : Bounded l M G) (x : Test n) :
    Deck.Moments l D (fun i s => eval (G i s) x) := by
  simp only [expand]
  refine Deck.moments_sum fun a _ => (Deck.moments_const l D _).mul (Deck.moments_sum fun b _ => ?_)
  refine Deck.Moments.mul ?_ (Deck.moments_const l D _)
  exact fun j => ⟨M j, h j _ _ _⟩

/-- The allocation bound holds on evaluation at each x, with vanishing error. -/
@[expose] public def Allocated (l : Filter ℕ)
    (G : Labels n D) (H : Labels n E) : Prop :=
  ∃ r : ∀ i, Deck.Allocation (D i) (E i), ∀ x : Test n, ∃ err : ℕ → ℝ,
    Tendsto err l (𝓝 0) ∧
    ∀ i, (r i).Bound (fun s => eval (G i s) x) (fun e => eval (H i e) x) (err i)

private theorem match_sum (h : Bounded l M G) (covary : Covary l β G H)
    (alloc : Allocated l G H) {m : ℕ} (x : Fin m → Test n)
    (orth : ∀ a b, link (x a) (x b) = 0) (t : Finset (Fin m)) :
    Deck.Match l D E
      (fun i s => ∑ j ∈ t, eval (G i s) (x j))
      (fun i e => ∑ j ∈ t, eval (H i e) (x j)) := by
  obtain ⟨r, hr⟩ := alloc
  choose err herr bound using hr
  have err_sum := tendsto_finsetSum t fun j _ => herr (x j)
  rw [Finset.sum_const_zero] at err_sum
  refine Deck.match_of_allocation (Deck.moments_sum fun j _ => eval_moments h (x j))
    ?_ err_sum (fun i => Deck.Allocation.bound_sum fun j _ => bound (x j) i)
  have lim := tendsto_finsetSum t fun a _ => tendsto_finsetSum t fun b _ => covary (x a) (x b)
  simpa only [sq, Finset.sum_mul_sum, Deck.avg_sum, ← Finset.sum_sub_distrib,
    orth, mul_zero, Finset.sum_const_zero] using lim

private theorem moments (h : Bounded l M G) (covary : Covary l β G H)
    (alloc : Allocated l G H) (h' : Bounded l M H')
    (tiny : ∀ x, Deck.Tiny l E (fun i e => eval (H' i e) x - eval (H i e) x)) :
    Moments l β M G H' where
  lane := h
  step := h'
  covary x y := by
    have er := Deck.cross_compare (tiny x).sub_symm (tiny y).sub_symm
      (eval_moments h' x).bdd (eval_moments h' y).bdd
    simpa only [sub_zero, sub_sub_sub_cancel_left] using (covary x y).sub er
  orth x orth := by
    apply Deck.prod_limit
    intro t _
    refine Deck.Match.compare ?_
      (Deck.moments_sum fun j _ => eval_moments h (x j))
      (Deck.moments_sum fun j _ => eval_moments h' (x j)) _
    refine (match_sum h covary alloc x orth t).trans ?_
    simp only [← Finset.sum_sub_distrib]
    exact Deck.small_sum fun j _ => tiny (x j)

private def one (c : kindBlocks) (a : Fin n) : Test n :=
  ⟨c, Pi.single a 1⟩

private def two (c : kindBlocks) (a b : Fin n) : Test n :=
  ⟨c, Pi.single a 1 + Pi.single b 1⟩

private def paint (f : Test n → ℝ) : Palette n :=
  ⟨fun c =>
    ⟨Matrix.of fun a b => (1/2) * (f (two c a b) + (-f (one c a) + -f (one c b))), by
      ext a b
      simp only [Matrix.transpose_apply, Matrix.of_apply]
      rw [show two c b a = two c a b from by unfold two; rw [add_comm]]
      rw [add_comm (-f (one c b))]⟩⟩

private theorem eval_one (A : Palette n) (c : kindBlocks) (a : Fin n) :
    eval A (one c a) = (A c).mat a a := by
  rw [eval, one, Probe.mk_sq, Form.sq_dot, Form.ev_eq, SymMat.ev_single]

private theorem eval_two (A : Palette n) (c : kindBlocks) (a b : Fin n) :
    eval A (two c a b) =
      ((A c).mat a a + (A c).mat a b) + ((A c).mat b a + (A c).mat b b) := by
  rw [eval, two, Probe.mk_sq, Form.sq_dot, Form.ev_eq]
  rw [map_add ((A c).ev), LinearMap.add_apply]
  simp only [map_add, SymMat.ev_single]

private theorem paint_eval (A : Palette n) : paint (eval A) = A := by
  ext c a b
  simp only [paint, Form.mk_apply, Matrix.of_apply, eval_one, eval_two, (A c).isSymm.apply a b]
  ring

private theorem paint_sub (f g : Test n → ℝ) :
    paint (fun x => f x - g x) = paint f - paint g := by
  ext c a b
  simp only [paint, Form.mk_apply, Matrix.of_apply, Form.sub_apply, SymMat.mat_sub, Matrix.sub_apply]
  ring

private theorem tiny_eval {f : ∀ i, (E i).α → Test n → ℝ}
    (tiny : ∀ x, Deck.Tiny l E (fun i e => f i e x - eval (H i e) x)) (x) :
    Deck.Tiny l E (fun i e => eval (paint (f i e)) x - eval (H i e) x) := by
  have t : Deck.Tiny l E (fun i e => eval (paint (fun y => f i e y - eval (H i e) y)) x) := by
    simp only [expand (paint _) x]
    simp only [paint, Matrix.of_apply]
    refine Deck.small_sum fun a _ => Deck.Tiny.const_mul _ (Deck.small_sum fun b _ => ?_)
    exact (Deck.Tiny.const_mul _ ((tiny _).add ((tiny _).neg.add (tiny _).neg))).mul_const _
  apply t.congr
  intro i e
  rw [paint_sub (f i e) (eval (H i e)), paint_eval, eval, map_sub]
  rfl

/-- Worsening of moment bounds in passing to two laws. -/
public def inflate (M : ℕ → ℝ) (j : ℕ) : ℝ :=
  let m := M j
  let m₂ := 2^j * (m + m)
  let m₄ := 2^j * (m₂ + m₂)
  max (max 1 m) (|1/2|^j * (2^j * (m₄ + m₂)))

public theorem one_le_inflate (M : ℕ → ℝ) (j : ℕ) : 1 ≤ inflate M j :=
  (le_max_left ..).trans (le_max_left ..)

private theorem pair_bound {D : Deck} {a b : ℝ} {j : ℕ} {f g : D.α → ℝ}
    (hf : (D.avg fun s => |f s| ^ j) ≤ a) (hg : (D.avg fun s => |g s| ^ j) ≤ b) :
    (D.avg fun s => |f s + g s| ^ j) ≤ 2^j * (a+b) :=
  (D.avg_add_pow_le f g j).trans (mul_le_mul_of_nonneg_left (add_le_add hf hg)
    (pow_nonneg (by norm_num) _))

private theorem paint_bounded {f : ∀ i, (E i).α → Test n → ℝ}
    (h : Bounded l M G)
    (bound : ∀ x i j, ((E i).avg fun e => |f i e x| ^ j) ≤
      (D i).avg fun s => |eval (G i s) x| ^ j) :
    Bounded (D := E) l (inflate M) (fun i e => paint (f i e)) := by
  intro j c a b
  filter_upwards [h j c a a, h j c a b, h j c b a, h j c b b] with i aa ab ba bb
  refine le_trans ?_ (le_max_right ..)
  simp only [paint, Form.mk_apply, Matrix.of_apply, abs_mul, mul_pow, Deck.avg_const_mul]
  refine mul_le_mul_of_nonneg_left (pair_bound ?_ (pair_bound ?_ ?_)) (pow_nonneg (abs_nonneg _) _)
  · apply (bound _ i j).trans
    simp only [eval_two]
    exact pair_bound (pair_bound aa ab) (pair_bound ba bb)
  · simp only [abs_neg]
    apply (bound _ i j).trans
    simpa only [eval_one]
  simp only [abs_neg]
  apply (bound _ i j).trans
  simpa only [eval_one]

/-- Numerical moment comparison. Lane and step matrix labels have an
allocation bound on each evaluation, and a covariance gain; the lane
law has moment bounds. We can relabel the steps by a mean-square tiny
amount to achieve all the higher orthogonal moment properties and bounds.
The worsening of bounds here is uniform in dimension. -/
public theorem relabel (wpos : ∀ i e, 0 < (E i).w e) (h : Bounded l M G)
    (covary : Covary l β G H) (alloc : Allocated l G H) :
    ∃ H' : Labels n E, Moments l β (inflate M) G H' ∧
      ∀ x, Deck.Tiny l E (fun i e => eval (H' i e) x - eval (H i e) x) := by
  have single (x : Test n) : Deck.Match l D E
      (fun i s => eval (G i s) x) (fun i e => eval (H i e) x) := by
    simpa only [Finset.sum_singleton] using
      match_sum h covary alloc (fun _ : Fin 1 => x) (fun _ _ => link_self _) {0}
  choose f bound tiny using fun x => (single x).exists_label wpos
  let g := fun i e x => f x i e
  have t := tiny_eval (f := g) tiny
  refine ⟨_, moments ?_ covary alloc (paint_bounded (f := g) h bound) t, t⟩
  intro j c a b
  filter_upwards [h j c a b] with i hi
  exact (hi.trans (le_max_right ..)).trans (le_max_left ..)

end OAI.NumberTheory.BSD.RADCOM.C05.Law
